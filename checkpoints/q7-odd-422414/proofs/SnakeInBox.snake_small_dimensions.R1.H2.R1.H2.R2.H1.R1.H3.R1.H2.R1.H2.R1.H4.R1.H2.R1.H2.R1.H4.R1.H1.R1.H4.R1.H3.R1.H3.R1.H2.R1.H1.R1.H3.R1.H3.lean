import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 123155503644696) (lf 155659) (lf 155659)) (lf 1384489) (lf 50033081278475) (lf 110016824881924623227781164)) (node (node (lf 113811198828687) (lf 13825851470) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849681) (lf 132505178595473) (lf 991319)) (node (node (lf 118209782145159) (lf 131955220676686) (lf 118209782145159) (lf 118209782145159)) (lf 136901614297269) (lf 16711852185) (lf 3309861)) (node (lf 88521357615255) (lf 1532063) (lf 193520556703776) (lf 3211625))) (node (node (node (lf 13355835527) (lf 131951865233436) (lf 13355835527) (lf 13355835527)) (lf 58827831861259) (lf 981897982156300426) (lf 1657386792527921232)) (node (node (lf 3422724115) (lf 119858981978166) (lf 3422724115) (lf 3422724115)) (lf 133602945179827) (lf 120410953392339) (lf 136905574121656)) (node (node (lf 32437673631771) (lf 128657491050586) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 121510733439179) (lf 3522875)) (node (lf 53330676293663) (lf 106115557171361) (lf 7047274595) (lf 3482023))) (node (node (node (lf 5033517067) (lf 131951999451166) (lf 5033517067) (lf 5033517067)) (lf 3288702989) (lf 15906480269) (lf 7852679251)) (node (node (lf 15944596496403) (lf 126456320278586) (lf 15944596496403) (lf 15944596496403)) (lf 12416622771) (lf 5704933397) (lf 3195139)) (node (node (lf 120407060603027) (lf 131956831289446) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026805) (lf 51133398229021) (lf 3375433)) (node (lf 123705863938193) (lf 56630151012359) (lf 136905372803303) (lf 3416479))) (node (node (node (lf 43431850270727) (lf 15033720928) (lf 43431850270727) (lf 43431850270727)) (lf 97318524477583) (lf 62127843434569) (lf 68727597867093)) (node (node (lf 30238650327047) (lf 138551351017536) (lf 30238650327047) (lf 30238650327047)) (lf 12282388631) (lf 1540278906820018198) (lf 3522841)) (node (lf 103914654638235) (lf 139100906021021) (lf 139103322218701) (lf 3473755)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 1630361895557480490) (lf 123154966773776)))) (node (node (node (node (lf 1335431) (lf 136349643374616) (lf 1335431) (lf 1335431)) (lf 7046897705) (lf 99740291179273090748661770) (lf 139104127639757)) (node (node (lf 44533509398537) (lf 1425509) (lf 44533509398537) (lf 44533509398537)) (lf 106114751733905) (lf 132506252353737) (lf 942135)) (node (node (lf 31337759301653) (lf 119861129461846) (lf 31337759301653) (lf 31337759301653)) (lf 136901614297257) (lf 16711753881) (lf 3309867)) (node (lf 10671546511) (lf 864793395251757214) (lf 15101206689) (lf 3391851))) (node (node (node (lf 40133852209159) (lf 10940039198) (lf 40133852209159) (lf 40133852209159)) (lf 129205167038635) (lf 6241787981) (lf 132507057856721)) (node (node (lf 3422773267) (lf 128655075131446) (lf 3422773267) (lf 3422773267)) (lf 133602945163411) (lf 133604958691475) (lf 1711436585662906428)) (node (node (lf 50031738724379) (lf 138553095848026) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272303001626) (lf 120960977617050) (lf 3440961)) (node (lf 35736342732817) (lf 811075) (lf 127008828350631) (lf 3309941))) (node (node (node (lf 13624270987) (lf 1425443) (lf 13624270987) (lf 13624270987)) (lf 11879686315) (lf 44535523139599) (lf 134706483716307)) (node (node (lf 86321931657363) (lf 138550948364346) (lf 86321931657363) (lf 86321931657363)) (lf 12685090997) (lf 1745107) (lf 3326211)) (node (node (lf 120407194820747) (lf 131957099724906) (lf 120407194820747) (lf 120407194820747)) (lf 68723570860085) (lf 68725987057693) (lf 3359055)) (node (lf 123708011454609) (lf 113812943986823) (lf 136904835915945) (lf 3383707))) (node (node (node (lf 87420906365067) (lf 16107044899) (lf 87420906365067) (lf 87420906365067)) (lf 11745452175) (lf 62128917192781) (lf 136905641320661)) (node (node (lf 100615582834835) (lf 15033172035) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558581) (lf 118211594469526) (lf 3490077)) (node (lf 6936696433977169445004) (lf 139101174472877) (lf 139103053652125) (lf 3375457)) (node (lf 1482925) (lf 5436416009) (lf 129758144512170) (lf 133050571571216)))) (node (node (node (node (lf 89070240874630) (lf 100066027552796) (lf 89070240874630) (lf 89070240874630)) (lf 15637749927) (lf 113813212455051) (lf 139104396091565)) (node (node (lf 6493974569610265067656) (lf 16241770610) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7084346957107568115856) (lf 8265082710607389065360) (lf 13798705061769037660214)) (node (node (lf 10330428900450345598984) (lf 128657222615126) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136901614280857) (lf 1117015867118911640) (lf 3309875)) (node (lf 18144022470673) (lf 1441187618913452064) (lf 133606435250403) (lf 3178861))) (node (node (node (lf 110511187435657) (lf 105563719991326) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022219) (lf 14832738507) (lf 132506990739664)) (node (node (lf 12013707411) (lf 138550679928886) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 133605361344659) (lf 139104664395965)) (node (node (lf 50029859659787) (lf 131956428636256) (lf 50029859659787) (lf 50029859659787)) (lf 12685107371) (lf 1810525) (lf 3547567)) (node (lf 53330676293657) (lf 1745097) (lf 127558852591782) (lf 3277175))) (node (node (node (lf 9887797121270329483274) (lf 12482723875) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15906250925) (lf 1504245711217672206) (lf 134156727894226)) (node (node (lf 1237015) (lf 119859653066816) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 2007253) (lf 3547567)) (node (node (lf 6862900449933387776138) (lf 136355548954736) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723839311925) (lf 123709890977949) (lf 3293521)) (node (lf 352291) (lf 127008023109831) (lf 1080992019110232232) (lf 11678122000))) (node (node (node (lf 113809185431687) (lf 16643981347) (lf 113809185431687) (lf 113809185431687)) (lf 35737416605713) (lf 123709085573325) (lf 134706483601589)) (node (node (lf 118208171548823) (lf 16643981379) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136281) (lf 15101255881) (lf 3440927)) (node (lf 8117414155484147122316) (lf 7084401006900703232156) (lf 9298167940976811278492) (lf 3490145)) (node (lf 127005875314855) (lf 15638012103) (lf 129207784521898) (lf 86871619387416)))) (node (node (node (node (lf 9597689991) (lf 117658213859356) (lf 9597689991) (lf 9597689991)) (lf 15637881001) (lf 129207314800843) (lf 1135037413930401964)) (node (node (lf 7674638256168252850312) (lf 105565330604086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32439284441139) (lf 63228026200147) (lf 1693419988130267192)) (node (node (lf 12416458905) (lf 138552827412566) (lf 12416458905) (lf 12416458905)) (lf 7084382990303170461848) (lf 1558296054712647754) (lf 3359035)) (node (lf 35736342749209) (lf 12953559217) (lf 860261) (lf 3285391))) (node (node (node (lf 1812062219) (lf 119857371365406) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 15906513101) (lf 132506722107568)) (node (node (lf 12013756563) (lf 117660227125306) (lf 12013756563) (lf 12013756563)) (lf 7852204085) (lf 1089990970954113170) (lf 139104060407996)) (node (node (lf 85231410240267290920763402) (lf 15435874405) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12550824107) (lf 53332555816989) (lf 3293509)) (node (lf 123705863954577) (lf 47834058006599) (lf 66528037642313) (lf 3187075))) (node (node (node (lf 112711552966797) (lf 14362632278) (lf 112711552966797) (lf 112711552966797)) (lf 97318524510375) (lf 113813011087502) (lf 133605831098546)) (node (node (lf 47830836387863) (lf 128655746220096) (lf 47830836387863) (lf 47830836387863)) (lf 11437233557518980268054) (lf 1761367) (lf 3211543)) (node (lf 51131384569877) (lf 103916399665309) (lf 121510733389981) (lf 3359063)) (node (lf 1400995) (lf 963883583378350214) (lf 59930564976683) (lf 9664225296))) (node (node (node (lf 113810124955787) (lf 12215238710) (lf 113810124955787) (lf 113810124955787)) (lf 62126769446929) (lf 132505178595529) (lf 1135041812513849524)) (node (node (lf 118208171532435) (lf 123159127523406) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023593) (lf 14430052505) (lf 3178789)) (node (lf 17044242358287) (lf 1581231) (lf 53332555735073) (lf 3195235)) (node (lf 127005875298439) (lf 1908937) (lf 68726792478765) (lf 105563317338136))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126454038577176) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825606697) (lf 58829174300683) (lf 139104396091627)) (node (node (lf 6420178585566483398790) (lf 14362722390) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106114751766673) (lf 132506252353741) (lf 991287)) (node (node (lf 6715326495144419672198) (lf 133054732320846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288719513) (lf 16711950537) (lf 3326245)) (node (lf 10805829787) (lf 1499311) (lf 1585320401323032608) (lf 3309929))) (node (node (node (lf 11208417415) (lf 133051376877596) (lf 11208417415) (lf 11208417415)) (lf 10994520700901422022666) (lf 1053955576194228362) (lf 1657386792527921200)) (node (node (lf 5570207763) (lf 123157516910646) (lf 5570207763) (lf 5570207763)) (lf 133603213615283) (lf 133605092925651) (lf 2072701)) (node (node (lf 50029859676187) (lf 131956025983066) (lf 50029859676187) (lf 50029859676187)) (lf 33539064487963) (lf 121510733373595) (lf 3350935)) (node (lf 18143888220177) (lf 581699) (lf 6913024071) (lf 3506545))) (node (node (node (lf 11476770955) (lf 133051511095326) (lf 11476770955) (lf 11476770955)) (lf 7315267629) (lf 8707854109071898132620) (lf 7852679219)) (node (node (lf 29139004497941) (lf 128655343566906) (lf 29139004497941) (lf 29139004497941)) (lf 12685058227) (lf 7852499029) (lf 3227907)) (node (node (lf 120407060603019) (lf 133056342933606) (lf 120407060603019) (lf 120407060603019)) (lf 35738222026797) (lf 68725718605853) (lf 3424585)) (node (lf 123708011454621) (lf 98531217821732469624815622) (lf 132506789404873) (lf 3473789))) (node (node (node (lf 43432789811215) (lf 15435874339) (lf 43432789811215) (lf 43432789811215)) (lf 11879702671) (lf 62128917192783) (lf 68727597867061)) (node (node (lf 47832447049751) (lf 13825065027) (lf 47832447049751) (lf 47832447049751)) (lf 12282290327) (lf 14430134471) (lf 3244315)) (node (lf 121506840682651) (lf 106115557138589) (lf 123709890863261) (lf 3490139)) (node (lf 1417379) (lf 7047028807) (lf 130307900334283) (lf 126453501706256)))) (node (node (node (node (lf 1204363) (lf 138548666662936) (lf 1204363) (lf 1204363)) (lf 11879653543) (lf 99740291233316286277107722) (lf 139104127639725)) (node (node (lf 114908697059469) (lf 15436464230) (lf 114908697059469) (lf 114908697059469)) (lf 132504104607913) (lf 123709085524113) (lf 843863)) (node (node (lf 31337759285257) (lf 123159664394326) (lf 31337759285257) (lf 31337759285257)) (lf 136901614297241) (lf 1117015867253227720) (lf 3326251)) (node (lf 720663361889681550) (lf 1581121) (lf 123709823778976) (lf 3457387))) (node (node (node (lf 40134926082057) (lf 11678236702) (lf 40134926082057) (lf 40134926082057)) (lf 129204227498123) (lf 6241755149) (lf 132507057856689)) (node (node (lf 5570256915) (lf 131953610063926) (lf 5570256915) (lf 5570256915)) (lf 133603213598867) (lf 133605361377491) (lf 1711436585126035516)) (node (node (lf 32437673615379) (lf 15033213024) (lf 32437673615379) (lf 32437673615379)) (lf 1414163272302936090) (lf 120960977551514) (lf 3473729)) (node (lf 53330676293661) (lf 696393) (lf 127558852821190) (lf 3342709))) (node (node (node (lf 11476885643) (lf 1425571) (lf 11476885643) (lf 11476885643)) (lf 12684992683) (lf 1504246261309063238) (lf 134706483716275)) (node (node (lf 99516339658901) (lf 12885450816) (lf 99516339658901) (lf 99516339658901)) (lf 12416622741) (lf 14832804051) (lf 3350935)) (node (node (lf 120409073901723) (lf 136355146301546) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860077) (lf 123709890978005) (lf 3408207)) (node (lf 7084274890716363292816) (lf 127008023060679) (lf 128108608430249) (lf 83572547584016))) (node (node (node (lf 113809185431691) (lf 16107462768) (lf 113809185431691) (lf 113809185431691)) (lf 11745419407) (lf 62128917192777) (lf 136905641320629)) (node (node (lf 118207768879251) (lf 15435874371) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558569) (lf 15101255893) (lf 3522845)) (node (lf 8117288054694580748428) (lf 139101174472861) (lf 9298167940976811344076) (lf 3408225)) (node (lf 98967590600866) (lf 12101532530700077023240) (lf 1062978719843958954) (lf 136349106503696)))) (node (node (node (node (lf 1006706695) (lf 102265050841116) (lf 1006706695) (lf 1006706695)) (lf 12416589993) (lf 129207314784459) (lf 132507057627309)) (node (node (lf 7674566190327676371080) (lf 16644423800) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827497320616) (lf 8855378520966094717072) (lf 2039929)) (node (node (lf 84122774184073) (lf 131955757547606) (lf 84122774184073) (lf 84122774184073)) (lf 106115288604825) (lf 1794139) (lf 3326259)) (node (lf 35736342749213) (lf 1441187618913386528) (lf 128658297348258) (lf 3244397))) (node (node (node (lf 900812294115631238) (lf 10603749406) (lf 900812294115631238) (lf 900812294115631238)) (lf 6862972516324592599178) (lf 15906480331) (lf 132506990739632)) (node (node (lf 10403111059) (lf 105565599039546) (lf 10403111059) (lf 10403111059)) (lf 3825639475) (lf 981902380739747986) (lf 139104597410012)) (node (node (lf 50031738740763) (lf 133055940280416) (lf 50031738740763) (lf 50031738740763)) (lf 12685107355) (lf 53332555817045) (lf 3178821)) (node (lf 53330676293649) (lf 1745101) (lf 127008761233574) (lf 3342711))) (node (node (node (lf 86321394720907) (lf 12885426211) (lf 86321394720907) (lf 86321394720907)) (lf 12684992653) (lf 114363102478534) (lf 134156727894194)) (node (node (lf 17044108140563) (lf 123158187999296) (lf 17044108140563) (lf 17044108140563)) (lf 3825655859) (lf 1745045) (lf 3383707)) (node (node (lf 8043618172539877081226) (lf 138554572243056) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 68723839311917) (lf 139103053766869) (lf 3162451)) (node (lf 417827) (lf 118211393151111) (lf 1117020816129196200) (lf 100065222246416))) (node (node (node (lf 96217938927759) (lf 16644333688) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446957) (lf 132505178595533) (lf 139104933028053)) (node (node (lf 100615582834823) (lf 16912449603) (lf 100615582834823) (lf 100615582834823)) (lf 35737953542169) (lf 16711950551) (lf 3473695)) (node (lf 8117414157133615890572) (lf 9298023808194401697964) (lf 9298154428528259072156) (lf 3514795)) (node (lf 127004935774343) (lf 13490512009) (lf 1941613) (lf 11678187544)))) (node (node (node (node (lf 13355786375) (lf 119857237147676) (lf 13355786375) (lf 13355786375)) (lf 15637749897) (lf 120410416439435) (lf 1135039063399170220)) (node (node (lf 7674638256168252833928) (lf 12214362166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878470707) (lf 50033618214931) (lf 16712114409)) (node (node (lf 12416393353) (lf 123159932829786) (lf 12416393353) (lf 12416393353)) (lf 9150449853405433594024) (lf 1558296054712647706) (lf 3391803)) (node (lf 53328528793625) (lf 12953559201) (lf 893029) (lf 3375473))) (node (node (node (lf 2885804043) (lf 123155906297886) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 14027432077) (lf 1085497268139327664)) (node (node (lf 14161240211) (lf 119859250413626) (lf 14161240211) (lf 14161240211)) (lf 4094074901) (lf 1744981) (lf 1139544861982818492)) (node (node (lf 87421711769747) (lf 16107044965) (lf 87421711769747) (lf 87421711769747)) (lf 12550824091) (lf 68725718605909) (lf 3342661)) (node (lf 123708011454623) (lf 56630151028807) (lf 66528037642281) (lf 3219847))) (node (node (node (lf 1171471) (lf 14630469667) (lf 1171471) (lf 1171471)) (lf 11879702699) (lf 1712209) (lf 2007157)) (node (node (lf 47832447000599) (lf 131954281152576) (lf 47832447000599) (lf 47832447000599)) (lf 12416639155) (lf 5839151175) (lf 3375385)) (node (lf 85835946946058649289785356) (lf 139100906021045) (lf 139103053766813) (lf 3424599)) (node (lf 1466531) (lf 1035941177416278150) (lf 1630362445917470794) (lf 113259361976336))) (node (node (node (lf 113811198697611) (lf 12483674170) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849709) (lf 114912858284177) (lf 1135043461982617780)) (node (node (lf 118209782145171) (lf 13825253454) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023577) (lf 16711868569) (lf 3195173)) (node (lf 1288047087694594070) (lf 1581215) (lf 193520556802128) (lf 3260771)) (node (lf 6715398561535624495238) (lf 1646729) (lf 68727060930637) (lf 113259898847256))))) (node (node (node (node (node (lf 1138823) (lf 131951596797976) (lf 1138823) (lf 1138823)) (lf 3288670217) (lf 58829979607051) (lf 132507057873101)) (node (node (lf 7600842271574514024582) (lf 14631157850) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 132504104607917) (lf 123709085556881) (lf 942183)) (node (node (lf 7896026205551422750854) (lf 136353267253326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184567) (lf 15101141145) (lf 3162411)) (node (lf 10805829775) (lf 1499295) (lf 15101305041) (lf 3342697))) (node (node (node (lf 13355901063) (lf 136349911810076) (lf 13355901063) (lf 13355901063)) (lf 10994736873683535806474) (lf 1053962173263995018) (lf 1657386792527724592)) (node (node (lf 3422740499) (lf 12214640694) (lf 3422740499) (lf 3422740499)) (lf 133602810945683) (lf 133605361361107) (lf 1711436585663037532)) (node (node (lf 32437539397651) (lf 133055537627226) (lf 32437539397651) (lf 32437539397651)) (lf 33539064422427) (lf 120410684874907) (lf 3375425)) (node (lf 35736342732825) (lf 614467) (lf 128108608643271) (lf 3539313))) (node (node (node (lf 10403045515) (lf 136350046027806) (lf 10403045515) (lf 10403045515)) (lf 7315365933) (lf 1695823) (lf 7718330451)) (node (node (lf 46731190542357) (lf 131953878499386) (lf 46731190542357) (lf 46731190542357)) (lf 12148170901) (lf 6241820693) (lf 3260675)) (node (node (lf 120409073885339) (lf 136354877866086) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026781) (lf 68725987057749) (lf 3162443)) (node (lf 123705863905425) (lf 118211393167559) (lf 132506789404841) (lf 3506557))) (node (node (node (lf 43432789794827) (lf 15436374118) (lf 43432789794827) (lf 43432789794827)) (lf 11745452199) (lf 53331750412305) (lf 112434528969722038816768052)) (node (node (lf 84023517546404981246148614) (lf 14362001475) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 828762948696850582) (lf 14430134423) (lf 3375389)) (node (lf 86322065875085) (lf 139101174472885) (lf 139103322218653) (lf 3539291)) (node (lf 1417385) (lf 4899528713) (lf 130307900137643) (lf 128652524994576)))) (node (node (node (node (lf 1335435) (lf 86871887822876) (lf 1335435) (lf 1335435)) (lf 12416524455) (lf 120410416455883) (lf 130307900154029)) (node (node (lf 114910844559501) (lf 15704899690) (lf 114910844559501) (lf 114910844559501)) (lf 132503030800529) (lf 132505178546321) (lf 843831)) (node (node (lf 10330320810210796666888) (lf 14362124374) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115288703129) (lf 1008923978503880856) (lf 3162419)) (node (lf 1318945) (lf 35738221944865) (lf 1859683) (lf 3506539))) (node (node (node (lf 84122371432583) (lf 100066161770526) (lf 84122371432583) (lf 84122371432583)) (lf 129205167055019) (lf 7315496973) (lf 132507057660081)) (node (node (lf 5570453523) (lf 133053121708086) (lf 5570453523) (lf 5570453523)) (lf 6863008549520194945170) (lf 120410953375891) (lf 139104664527069)) (node (node (lf 50029859659795) (lf 126458870415456) (lf 50029859659795) (lf 50029859659795)) (lf 1414162721943142426) (lf 990912328639266970) (lf 3506497)) (node (lf 35736342700049) (lf 11953940565911115726914) (lf 127558852821158) (lf 3211639))) (node (node (node (lf 13624369291) (lf 12214255651) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 1504246261309063182) (lf 134706483585203)) (node (node (lf 117108525703317) (lf 113262583201856) (lf 117108525703317) (lf 117108525703317)) (lf 12685058197) (lf 16443416787) (lf 3482023)) (node (node (lf 120409073868947) (lf 138554169589866) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860061) (lf 123709890977997) (lf 3457359)) (node (lf 8265006124671624773784) (lf 118210990497927) (lf 136905372803273) (lf 85771570872336))) (node (node (node (lf 87420906365063) (lf 16241279011) (lf 87420906365063) (lf 87420906365063)) (lf 792729753094504590) (lf 62128917192721) (lf 139104664576213)) (node (node (lf 87421443301511) (lf 16107044931) (lf 87421443301511) (lf 87421443301511)) (lf 35737953558553) (lf 16711868629) (lf 3359007)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 8265136760400524181660) (lf 3440993)) (node (lf 1368103) (lf 14027399367) (lf 129758144315562) (lf 138548129792016)))) (node (node (node (node (lf 1543626759) (lf 105563585773596) (lf 1543626759) (lf 1543626759)) (lf 11879653513) (lf 120410282221707) (lf 139104127393965)) (node (node (lf 7674638247921714299016) (lf 16912859260) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827363070096) (lf 8855446076609772716176) (lf 8121131113)) (node (node (lf 12416393367) (lf 133055269191766) (lf 12416393367) (lf 12416393367)) (lf 136902151184553) (lf 51133398278171) (lf 3359031)) (node (lf 53328528793629) (lf 1441187618644951072) (lf 133056612294818) (lf 3260781))) (node (node (node (lf 900812294652502150) (lf 113260301500446) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633913990596238000266) (lf 13758980237) (lf 1085497268139327664)) (node (node (lf 12013723795) (lf 12482797626) (lf 12013723795) (lf 12013723795)) (lf 7852171315) (lf 1089988771796639890) (lf 139104597409980)) (node (node (lf 50031738707987) (lf 136354475212896) (lf 50031738707987) (lf 50031738707987)) (lf 103916399648939) (lf 53332555817037) (lf 3195205)) (node (lf 88521357631633) (lf 14228750536) (lf 1908841) (lf 3424633))) (node (node (node (lf 95118293082253) (lf 12886237248) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 114363102478478) (lf 134156727763122)) (node (node (lf 17044108140551) (lf 12885729344) (lf 17044108140551) (lf 17044108140551)) (lf 3825655831) (lf 16443482325) (lf 3293453)) (node (node (lf 1286173) (lf 136355683172466) (lf 1286173) (lf 1286173)) (lf 68723839311901) (lf 121510733455517) (lf 3277139)) (node (lf 811043) (lf 127007486173319) (lf 1117024664621220008) (lf 102264245534736))) (node (node (node (lf 113810124972175) (lf 16912449571) (lf 113810124972175) (lf 113810124972175)) (lf 35737416572945) (lf 114912858316945) (lf 139104933028021)) (node (node (lf 118207768879239) (lf 117661569302606) (lf 118207768879239) (lf 118207768879239)) (lf 66524816023605) (lf 15101255833) (lf 3490079)) (node (lf 1302559) (lf 1581243) (lf 9298167940976408625308) (lf 3539297)) (node (lf 127005875364007) (lf 1712329) (lf 68727060930667) (lf 100065759117336)))) (node (node (node (node (lf 10134610055) (lf 123155772080156) (lf 10134610055) (lf 10134610055)) (lf 1400875) (lf 129206509461643) (lf 1974385)) (node (node (lf 1204243) (lf 113261912113206) (lf 1204243) (lf 1204243)) (lf 63225878437907) (lf 63228026183699) (lf 136905641238713)) (node (node (lf 6789122479188201341064) (lf 14630559834) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9150449853405433594008) (lf 1558296054712582170) (lf 3473723)) (node (lf 35736342749201) (lf 12953526449) (lf 958565) (lf 3408241))) (node (node (node (lf 5033287691) (lf 126454441230366) (lf 5033287691) (lf 5033287691)) (lf 7315234859) (lf 15906611405) (lf 1990771)) (node (node (lf 14161436819) (lf 123157785346106) (lf 14161436819) (lf 14161436819)) (lf 7852236853) (lf 6241820755) (lf 3162371)) (node (node (lf 87421711769739) (lf 16241279077) (lf 87421711769739) (lf 87421711769739)) (lf 12550758555) (lf 51133398294557) (lf 3211591)) (node (lf 88521223381137) (lf 43435608825863) (lf 62129453998121) (lf 3375485))) (node (node (node (lf 17043571204107) (lf 14631067738) (lf 17043571204107) (lf 17043571204107)) (lf 97318524510351) (lf 53331750412365) (lf 68727597867123)) (node (node (lf 30238650327059) (lf 133053792796736) (lf 30238650327059) (lf 30238650327059)) (lf 12416639143) (lf 5839151127) (lf 3424537)) (node (lf 85837127663781805736280084) (lf 103916399599773) (lf 139103322218709) (lf 3359067)) (node (lf 1859747) (lf 1035945575462789254) (lf 1630362445917470762) (lf 117657408552976))) (node (node (node (lf 113810124955783) (lf 12886327360) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849705) (lf 132506252353743) (lf 991347)) (node (node (lf 118208171532423) (lf 126457662455886) (lf 118208171532423) (lf 118208171532423)) (lf 94300641405253634983526424) (lf 16711950549) (lf 3227941)) (node (lf 1288047087694594062) (lf 1532087) (lf 193520556802080) (lf 3309923)) (node (lf 8486285992611741450374) (lf 1663051) (lf 68727060930605) (lf 117657945423896))))) (node (node (node (node (node (lf 1204359) (lf 133051108442136) (lf 1204359) (lf 1204359)) (lf 7046832169) (lf 99739700883462732043010058) (lf 132507057873069)) (node (node (lf 1187857) (lf 15033811040) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 132505178579089) (lf 942167)) (node (node (lf 1253401) (lf 138552290541646) (lf 1253401) (lf 1253401)) (lf 101717107875993) (lf 16711950489) (lf 3244331)) (node (lf 10671579287) (lf 1433759) (lf 15101304993) (lf 3359083))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 1679437) (lf 1657386792259289136)) (node (node (lf 5570224147) (lf 126456051843126) (lf 5570224147) (lf 5570224147)) (lf 133603213631667) (lf 120410819158163) (lf 1711436585663037500)) (node (node (lf 32437539397643) (lf 136354072559706) (lf 32437539397643) (lf 32437539397643)) (lf 1414163272303001642) (lf 120960977617098) (lf 3408193)) (node (lf 53328528777241) (lf 680003) (lf 128108608413863) (lf 3277173))) (node (node (node (lf 11476787339) (lf 138549069316126) (lf 11476787339) (lf 11476787339)) (lf 7315234829) (lf 44535523139655) (lf 7718199347)) (node (node (lf 10182981059645553156114) (lf 136351925076026) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16443154611) (lf 7852433429) (lf 3293443)) (node (node (lf 120407194820755) (lf 138553901154406) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311931) (lf 68725987057741) (lf 3342667)) (node (lf 123708011454617) (lf 127007486189767) (lf 136904835915977) (lf 3539325))) (node (node (node (lf 43432789794823) (lf 15704342563) (lf 43432789794823) (lf 43432789794823)) (lf 96218744414351) (lf 62127843434513) (lf 139104933028083)) (node (node (lf 87421443301523) (lf 14630469699) (lf 87421443301523) (lf 87421443301523)) (lf 1515577) (lf 14430036119) (lf 3391773)) (node (lf 103914386186381) (lf 106115557073053) (lf 139103053717661) (lf 3318163)) (node (lf 1482921) (lf 7047094345) (lf 129758144512202) (lf 131951059927056)))) (node (node (node (node (lf 1335443) (lf 11678220316) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 129206509478091) (lf 139104396091597)) (node (node (lf 114910844690577) (lf 16107552880) (lf 114910844690577) (lf 114910844690577)) (lf 132504104607889) (lf 132506252353681) (lf 712759)) (node (node (lf 10330428900450345598996) (lf 126458199326806) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 136902151184565) (lf 1117010369560772760) (lf 3195187)) (node (lf 18144022470681) (lf 1441187618913452080) (lf 106994141352965631956762658) (lf 3539307))) (node (node (node (lf 92919001391241) (lf 102265185058846) (lf 92919001391241) (lf 92919001391241)) (lf 129204361715851) (lf 14027432139) (lf 132506789224625)) (node (node (lf 10403094675) (lf 136351656640566) (lf 10403094675) (lf 10403094675)) (lf 8929061900174174208146) (lf 133605092909203) (lf 139104664527037)) (node (node (lf 32437673615371) (lf 128657893703776) (lf 32437673615371) (lf 32437673615371)) (lf 12685107379) (lf 120410617757850) (lf 3522881)) (node (lf 53328528744465) (lf 1679561) (lf 1044962122311188646) (lf 3252619))) (node (node (node (lf 13624500363) (lf 12215148598) (lf 13624500363) (lf 13624500363)) (lf 12685025453) (lf 1504246261309030414) (lf 133605898215603)) (node (node (lf 954862087250813074) (lf 117660629778496) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443220149) (lf 1810645) (lf 3514795)) (node (node (lf 120409073868939) (lf 133057014022256) (lf 120409073868939) (lf 120409073868939)) (lf 35738221977629) (lf 139103322218715) (lf 3539279)) (node (lf 8265006124671624741008) (lf 127007083520135) (lf 136905372803241) (lf 86871082516496))) (node (node (node (lf 96216999387271) (lf 16241680498) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 101553310987325458780586000) (lf 139104664576181)) (node (node (lf 100615985504407) (lf 16241279043) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023607) (lf 14430150809) (lf 3408159)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 9298167940976811344028) (lf 3473761)) (node (lf 127005338443943) (lf 1646791) (lf 1062978719843958954) (lf 85772107743256)))) (node (node (node (node (lf 4764852231) (lf 113260167282716) (lf 4764852231) (lf 4764852231)) (lf 15637815465) (lf 129206375243915) (lf 1080994218401956012)) (node (node (lf 7674638256168252850316) (lf 102266795671606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 1728595) (lf 8121131065)) (node (node (lf 12416393365) (lf 136353804124246) (lf 12416393365) (lf 12416393365)) (lf 136901614182553) (lf 50033349713947) (lf 3211577)) (node (lf 18144022437905) (lf 12953559225) (lf 827491) (lf 3342701))) (node (node (node (lf 1006739467) (lf 117658348077086) (lf 1006739467) (lf 1006739467)) (lf 1417261) (lf 14832771277) (lf 132506990543024)) (node (node (lf 14161207443) (lf 113262180548666) (lf 14161207443) (lf 14161207443)) (lf 4094107701) (lf 1089990970819895442) (lf 139104597278908)) (node (node (lf 50031738707979) (lf 138553498501216) (lf 50031738707979) (lf 50031738707979)) (lf 103916399648923) (lf 68725987057755) (lf 3227973)) (node (lf 123705863954589) (lf 1630279) (lf 62129454243913) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 14362001443) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 114363102445710) (lf 1099011914909499570)) (node (node (lf 30238650343447) (lf 126456722931776) (lf 30238650343447) (lf 30238650343447)) (lf 3691405335) (lf 16443416725) (lf 3277077)) (node (node (lf 33537051025429) (lf 138555109113976) (lf 33537051025429) (lf 33537051025429)) (lf 139101174472891) (lf 139103053766861) (lf 3342675)) (node (lf 1368227) (lf 127008023044231) (lf 1925227) (lf 105562780467216))) (node (node (node (lf 113811198713999) (lf 16912769148) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446953) (lf 123709085573321) (lf 1117027414004367540)) (node (node (lf 118209782161559) (lf 119860592590926) (lf 118209782161559) (lf 118209782161559)) (lf 35737953443865) (lf 16711868617) (lf 3522847)) (node (lf 18144022454287) (lf 1581239) (lf 1843297) (lf 3162467)) (node (lf 127005338427527) (lf 15638077641) (lf 62129722712109) (lf 102264782405656)))) (node (node (node (node (lf 11208351879) (lf 126454307012636) (lf 11208351879) (lf 11208351879)) (lf 58827831877675) (lf 129207314768011) (lf 62129722695761)) (node (node (lf 1812111379) (lf 117659958689846) (lf 1812111379) (lf 1812111379)) (lf 92487031301390908245950482) (lf 102158438002440724053245970) (lf 16712114361)) (node (node (lf 1269787) (lf 126458467762266) (lf 1269787) (lf 1269787)) (lf 9150449853405433495704) (lf 1558295504352788506) (lf 3506491)) (node (lf 53328528793617) (lf 12953460897) (lf 1892455) (lf 3457393))) (node (node (node (lf 2885902347) (lf 128653464518686) (lf 2885902347) (lf 2885902347)) (lf 4094042157) (lf 14832738445) (lf 7852679267)) (node (node (lf 1220629) (lf 12483076154) (lf 1220629) (lf 1220629)) (lf 7852171285) (lf 7852433491) (lf 3187075)) (node (node (lf 120407194837147) (lf 128658296356966) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 68725718605901) (lf 3342663)) (node (lf 123705863938201) (lf 47834057990151) (lf 108807751456828358694338600) (lf 3391869))) (node (node (node (lf 17043571204103) (lf 15033172003) (lf 17043571204103) (lf 17043571204103)) (lf 11879702695) (lf 53331750412361) (lf 68727329415221)) (node (node (lf 47830836371475) (lf 136352327729216) (lf 47830836371475) (lf 47830836371475)) (lf 12282388647) (lf 5839052823) (lf 3490073)) (node (lf 85837127663781805736280076) (lf 139100906021037) (lf 123709890928797) (lf 3391835)) (node (lf 368681) (lf 1646665) (lf 1630362445917274154) (lf 119856431841296))) (node (node (node (lf 113811198697607) (lf 1425475) (lf 113811198697607) (lf 113811198697607)) (lf 132504104607919) (lf 123709085573265) (lf 991335)) (node (node (lf 118209782210711) (lf 128656685744206) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974297) (lf 15101239449) (lf 3260709)) (node (lf 1288047087694561294) (lf 1532079) (lf 1585320401323032608) (lf 3342691)) (node (lf 8486322021408760414342) (lf 58829979639883) (lf 110016824868412175078228012) (lf 119856968712216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f22ffc59b0bfd 0x256e3e8895984f2 0x24144aec4630895 0xed24afc951126a) (w 0xfb422a496187ea 0x1f24376496388b2 0x5ec4b3c72512cb 0x25ae3e4872492d3)) (q (w 0x5ea4b6c9670725 0x11d422a496f8266 0x1b44397497180ee 0x1cb24b9c3950e5f) (w 0x25d637a83950d9e 0x1ca43dac7b70f69 0x25e609988bc92ef 0xed24bdc5910b55))) (q (q (w 0x6842c0497d89f2 0x26064b2876892ff 0x1da44c1c7c90e31 0x210423687ce930b) (w 0x26260d98580930f 0x17524c5c4190a4d 0x10bc4b0498d8422 0x1e6a4c7c45712c3)) (q (w 0x11ec1da49918f92 0x1b4437b499388ea 0x26561a288208def 0x265e23681af0b01) (w 0x266633f8681121d 0x26644a2868b122d 0x266e099817c9333 0x1a04441499d8342)))) (q (q (q (w 0x1a3c457499f9126 0x1a0c44f49a18d02 0x26964d089a3922e 0x229a4c7c98f08b1) (w 0x25124d3c67f0d06 0x25164d388af0d1a 0x269e0d0819d0fc1 0x26a60ed82ab0021)) (q (w 0x19fc4928591123d 0x1ee438649258cfa 0x78414f86f90e1b 0x26b61a3838e9357) (w 0x26be0cd80d702fd 0x1ad24d8c2c10559 0x1c924d9c24b049a 0x180c31849b59306))) (q (q (w 0x26e62648960936f 0x26ee29585290b16 0x5fa4dec6670ca9 0x1daa4dfc39312ce) (w 0x20aa4e0c7bf0f82 0x424e1c37b06f2 0x1b4c3de49c590b2 0x27263b98770938f)) (q (w 0x27362bf89cb8e5a 0x1bb23a6c7a10e99 0x26042bf46ed938e 0x1efc3e08726938f) (w 0x27463e4875c939f 0x1b3c38f49d38ed2 0x1c6e3e0871a93ab 0x27543b149d78dde))))) (q (q (q (q (w 0x217642e801093ab 0x424ecc9d10f79 0x2154008487790ee 0x2186430801090ab) (w 0x1c0c1d686cb0e75 0x277623b83b493b7 0x27724efc3d108a5 0x11c42c549dd8a9a)) (q (w 0x141427f83b50ac2 0x15842ae83b493c3 0x2796206852a93c7 0x13bc4be49e78aae) (w 0x27a623883b492fb 0x27ae0a381490021 0xca238ac7c90e29 0x1edc3ad49ed852e))) (q (q (w 0x1d663e487588eb7 0x22724f7c4390d65 0x22624f8c9050d06 0x20da4f9c8cf0d1e) (w 0x424fac82d0d1e 0xbbc48b484f909e 0x22c24fbc8cf113e 0x155c1da49f98d1e)) (q (w 0x1d663ac876893f7 0x1bd24fec7c10f7d 0x1a0449a46cf8d9e 0x21640f546f59216) (w 0x27fe39983ac90b3 0x280641b86811089 0x13d4501c5071349 0x20b43418844940b)))) (q (q (q (w 0x7843658702940f 0x1c0e4e583928d97 0x17b2504c60f0c61 0x1a0c46f422d845a) (w 0x1a0c49a4a0b9132 0x199c3294a0d9146 0x28462c885e8941f 0x1da4509c7c90e91)) (q (w 0x285e3e0875e942b 0x113c50cc74d0de5 0x244c2e0890e9437 0x287e3078636943b) (w 0x7bc510c5c50b61 0x114c02480829447 0x106c293408388ae 0x289e0fa85b0944b))) (q (q (w 0x28a61a38345104d 0x28ae40783551129 0x42516c97502fd 0x15640b54a2f9096) (w 0x89c30685ea9463 0x75c0fe45eb881e 0x82c108863883fb 0xfd41fc86389467)) (q (w 0xfd42178494946b 0x1e7a51bc45708b2 0x17b42ca4a398d9a 0x150c48d4a3b809a) (w 0x17b251ec81d126e 0x1e1a51fc24b04aa 0xf5422b4a418f92 0xc7c0f3831c9487)))))) (q (q (q (q (q (w 0xe444b58786863b 0x7940f4831a863f 0x3f407c80108637 0x291622d84568f0f) (w 0xe44523c9b50651 0x292e3dc86bc9493 0x29360f080030df2 0xa527c26f0c6d)) (q (w 0xf7235ec6bf0d7a 0x27f43ce46bf87da 0x294601284568f3b 0x1152529c65b0d4d) (w 0x202235fc4590d7e 0xcaa52ac2ed05de 0xbbc43e49b5936a 0x11e41da4a5790f2))) (q (q (w 0x1b46368872094b3 0x1a9a390c9830f79 0x106422c4a5b8be6 0x297e30185e894bb) (w 0x1caa4c8c9910e91 0xe54366c79f0d9a 0x180c359479f8c4a 0x27ee2a989fa94c3)) (q (w 0x5342944a638a4e 0x1e2e3d0878a94cb 0x1e8635c82cf0d65 0x1ae23c4c7c10f11) (w 0x18c2533c33f0be6 0x1ee43a94a698b86 0x1ee43a247538e66 0xeb420387330e8b)))) (q (q (q (w 0x27762a589dc94d7 0x29b603e8081145d 0x223a537c4190a5d 0x17d43554a7192b6) (w 0xbc617888de94e7 0x189253ac4ab0a5d 0xf4422c4a778bea 0x29ee022845494f3)) (q (w 0x149a53ec54d0769 0xd3440a4a7f8a9a 0x8c01384e89503 0x2a1626783b49507) (w 0x1152543c43707ea 0xf142294a898102 0x2a361f783da9517 0x174a547c4310a51))) (q (q (w 0x174e3188637042e 0xed2548c4d10769 0x13a2549c4eb09e2 0x6dc2c54a9587a6) (w 0xed42678528952f 0x2a6e28183b49533 0xed254ec5f3149d 0x11c0084a9f8996)) (q (w 0x2a8e16183709543 0x27a22a5c54b14f9 0x1ef4355447788ee 0x292c39946d38da6) (w 0x19ea4f4c3ad0006 0xed2525c6b1059e 0x16d435044898912 0x276e4ed81e094fb))))) (q (q (q (q (w 0x1ae2552c3f50b15 0x13443594aa7867e 0x2aae26485269553 0x2ab643c82ed0fe5) (w 0x15f2557c3ef07b1 0xecc2b847038e06 0x11b42c0456f8ade 0x2ac63b987a28ae3)) (q (w 0x2ace2ab84130a55 0x14a455ac4d50ca1 0x10642294ab7894a 0x2aee1f784e89573) (w 0x10cc12a85e30c2d 0x2af635b86b30ca2 0x5ec55fc9810af9 0x149c08f85311583))) (q (q (w 0x14ba561c4ab14ea 0xcdc0a84a8f951e 0x3640bd4ac58172 0x2b261a6832a958f) (w 0x1bba565c2a70cb1 0x275c0be4acd8f82 0x2b3e1a3819d0652 0x7260e484850b15)) (q (w 0x2b461fb83ed0b61 0xcaa569c5910ca1 0x275e0908ac713ae 0x108a56ac2550d65) (w 0x2b5e2948527009a 0x186256cc3550721 0x1b4c3ae4adb887a 0x15ea56ec5190da7)))) (q (q (q (w 0x2b7e231844d142a 0xd2570c5f50bb5 0x18e21f9c01b07e6 0x2b343af4ae38b82) (w 0x4cc28e896f0ebf 0x141427f83b4959b 0x2a6e27e8a9a95cb 0x1472244c4830911)) (q (w 0x2b6a573c3ff0246 0x2b6e31c863104a2 0x28d431986130769 0x2bae4c0858095d3) (w 0x18c2328aed82fa 0x2bc6090817a95df 0x2bce3e581910fdd 0x26c04b80190069))) (q (q (w 0x2bd61e884e88033 0x20a57bc5370a39 0x29ea041c457003e 0x274c2be4a7b809a) (w 0x21ea57dc51b15f3 0x18242f34afd854e 0x2ac6558877095ff 0x194a580c2770c45)) (q (w 0x16ec5804b03854e 0x2c0625588848b77 0x2c162c08a150895 0x1882583caeb02f5) (w 0x17142d64b0988c6 0x2c36231888e9617 0x15f2587c19b0fe5 0xd844074b118ed6))))))) (q (q (q (q (q (q (w 0x14dc29c88951627 0x1cee39d83ac962b 0x7ac30d81f31615 0x2c2e33f889283e7) (w 0x19fc4454b179116 0x2c6e07b87f29633 0x21e258ec4ed162d 0x2c864458b1f8d1a)) (q (w 0x21f2591c9cf0d55 0xd1c43d4b259386 0xe04594c87d164f 0x220a595c82b1386) (w 0x222c58e8b2d8d16 0x2cbe345888a963b 0x8ca598c2311351 0x5ea599c2ad0016))) (q (q (w 0xe044154b359302 0x2ce63978ad8966f 0x842294b3b8eea 0x7422c4b3d88aa) (w 0x2ca259fca9507a6 0x21e4594c37d06ee 0x2d0e1a683289683 0x15ea5a2cb2f1105)) (q (w 0x18825a3c6211562 0x2d26231895d1322 0x21e25a5c18d0b15 0xb861708b4d8d06) (w 0x16445a7c4d10ca1 0x17c258ecb1d16a3 0x2a8659f84551542 0x2d4e44084630af5)))) (q (q (q (w 0xaa4596884b1542 0x1efc3e0876b163e 0x194432c865b0d4a 0x20aa550c88b112a) (w 0x2d5e3e88b5580ea 0x2d662298b3d07b9 0x67c2bf898102f9 0x20ac3e8813308da)) (q (w 0x16c008807900d6 0x21ec4258455167a 0x2d6e0998b069303 0x3fc3f9882b0336) (w 0x21ec27484fb01a2 0xc2453e8b4696bb 0x222c585888108c6 0xa8415381eb1302))) (q (q (w 0x212c3258b210552 0x21f25afc537111e 0x20ac0d08b6186ee 0x15f423687d100ea) (w 0xdf44c04b638af6 0x2d4c5b184549303 0x1efc3e0876b163e 0x2d7c32a865b0d4a)) (q (w 0x10e421985f31542 0x1814445888f0c1a 0xed430488950a6e 0x2cc411947bf963a) (w 0x13cc5964aa1808e 0x2d7e4458b0b16a7 0x22123dfc7bf110e 0x10f421987bf0a4e))))) (q (q (q (q (w 0x2cca3dfcb1d076a 0x16b401381f11662 0x7ac33d85c90b56 0x194432c85f1058e) (w 0x182430687bf0b22 0x212c58e83b50866 0x2d6425789808f7f 0x2c764e9857e9303)) (q (w 0x21f409981a10a36 0xe141bb887b1056 0x6844154b3386fa 0x22042318b3296c7) (w 0x225429b8b211302 0x1efc24b86090872 0x13241da4981911e 0x221c3df89811643))) (q (q (w 0xed42518b2c9303 0x1efc4c086051667 0x67c41549819116 0x10cc5994b658fa2) (w 0x260644587bf1302 0x260444284ab1659 0x222c5a9888b0f7e 0x1ddc3dc87329303)) (q (w 0x26045854733875a 0x138c2d549819116 0x22042318b470b6a 0x10e444a89df0a6e) (w 0xed444284330c12 0x1efc2f984a30956 0x2bea599c9810b22 0x20ac43e81330342)))) (q (q (q (w 0xdf41c2837710f6 0x21e424b853716cf 0x8ca5b4c8830d1e 0x17c4295804b06fa) (w 0xed4219843d0c1a 0x2c825b5c591094a 0x22145b488950c12 0x220c347887916d6)) (q (w 0x26043df884b1666 0x1a3c43c4b33911e 0x12ac5b5888316d3 0x2dae4c087bf1096) (w 0x183400582330be1 0x13241da84b30866 0x220c347887906fa 0x2dac599888709e6))) (q (q (w 0x26042c887bf1096 0x17240f885ac9667 0x1cde39b83ac96d7 0x2db6310879d0d49) (w 0x2dbe2d6802707b1 0x2dce2da8b718b56 0x16ca5bac3d50b65 0x18824c6c5ab131a)) (q (w 0x12ac4cf4b778b6a 0x267c27187be96f3 0x2ccc4c08591131a 0x2cce00f84569303) (w 0x1efc4c086051641 0x26060998b2a8f7f 0x1c7c5bdc327065a 0x1dc419c877310f6)))))) (q (q (q (q (q (w 0x103c44084630af6 0x14dc2f485e7043a 0x19643338297112a 0x2df644787bf0ca2) (w 0x8044d580ad0a35 0x7ac1a583490646 0x195432d866b0d52 0x1f143ae8b7b052e)) (q (w 0x1da43b987c90e3e 0x212429b857b0ee2 0xc8e31e88891096 0xc8a1a5c6670d65) (w 0x10dc1a588950d1a 0x11c43d845508b6 0x17b410e82310456 0x7940fe4231881e))) (q (q (w 0x1a7c1be82e50466 0x7f615480fb0caa 0x212c1188011163e 0x103c59f85ed1116) (w 0xc8e587882a8463 0x212c008878701d6 0x67c0d98b248f0f 0x8c25bfc7d1161f)) (q (w 0xdf45ae42318f7e 0x222c346887907b6 0x195434f82e496bb 0x8741fe85ec9703) (w 0x1c7c3a48b7b12ba 0x1dc43b487730f92 0x1d2623185370af6 0x10c451f837706e1)))) (q (q (q (w 0x22541a586b50ad2 0xa5c32582a10e92 0xedc1be887b1702 0x2d74541810109d2) (w 0x222c3df868d10f2 0x2df4118888108c6 0x1fca118c88f076a 0x13ec43c8ac301ae)) (q (w 0x4441581fd032a 0x2cfc53d85ed13d6 0x2b2443d41fd9096 0x1c7c2f6821d067a) (w 0x118c2bd87710ee6 0x203c44a81fd1102 0x14c42ac843713f6 0x2a3c209811f0a4e))) (q (q (w 0xed43df8231110a 0x13cc44341fd911e 0x6cc3e841fd83fa 0x1d262078b588463) (w 0x2cb23b8c41314fd 0x1f420fec88b03fa 0x116c233858b0382 0x19ac150865493d7)) (q (w 0x1a84185850c94ff 0x2d76099851c9593 0x2df627480f70a21 0x149a39cc7390759) (w 0x7f458b4b818826 0x2e0e2c6865083fb 0x194432c82c70cf5 0x2e1e3668392970b))))) (q (q (q (q (w 0x7ac550866b0ca9 0x18c431b85cf0492 0x11cc2f68455167a 0x121c31b4aa1881e) (w 0x2bbc38187d104de 0x21ec0cd83470266 0xddc1be882b10fa 0x2c925c4c537070a)) (q (w 0x2c7a5c5c19b0362 0x222c27d87f31712 0x2a844458b2d1102 0x212c3df83b503fa) (w 0x2a845a988869543 0x6cc5ab4aa19116 0x2a8458b4b538342 0x18c42e781ea9543))) (q (q (w 0x10c421b82c3147e 0x199c1a586550d6a 0x212c55088951616 0x7f41da888b0f7e) (w 0x113450a857e9543 0x2c4c43d4b1780c6 0x18da589c1330246 0x12c21b82330492)) (q (w 0x212c5478527067a 0xeb219ec4130bda 0xcf444247538ea6 0x1efc1da81fd1542) (w 0x21f414787d083fb 0x21ea19ec1a1033e 0xa5c10e833916f6 0x2d5e3b987629543)))) (q (q (q (w 0x7f444584ed1659 0x2dee59b887a83fb 0x1d761c8896b0eb9 0x7f644581fd1615) (w 0x25ae091812916f5 0x4cc2be89850651 0x15f2585c1a1130b 0x13c2104b3b9676)) (q (w 0x2c6a5bdc5e90bce 0x295e43e8a5705f6 0x19b458dc55d0d65 0x14dc35988949713) (w 0x278c3594b8d8a62 0xcd41258232971f 0x13cc34d8b709723 0x103c35c8b851727))) (q (q (w 0x19445a783b50862 0x19642f3804f1722 0x1efc0fe8a110b22 0x260457b4b4f9096) (w 0x1dcc3de87630d52 0x21ec38c871f0f92 0x1c6629b83391542 0x22523b1cb5103f9)) (q (w 0x10c444286b90e32 0x221c3b183b50826 0xff4328865b169e 0x19642f3804f1722) (w 0x1efc0fe8a110b22 0x170431841fd9096 0x1d8e031817c8e33 0x1f260318a1b02f9)))))))) (q (q (q (q (q (q (q (w 0xaba2c9c1dd0b25 0x75c0fd42af83b6 0x16560ee859483f7 0x8d2119c1d90465) (w 0x75c0ff423583b2 0xab60ed82ac83ff 0x29c2425c1db1361 0x1e453649b18716)) (q (w 0x286e26a8a4a80f3 0x892525c1db1721 0xe8c1e1422583a2 0x102e1d2840a8787) (w 0x101a204c3a50811 0x16642df4407874a 0x19962ce86648b7f 0x180214fc1d3053d))) (q (q (w 0xe9c24f46018b36 0x88e0e88222893f 0x26aa2c7c1d50b1d 0x77451d41d383a6) (w 0x7ce00481f29357 0xa363c6c70005 0x1b0400146c98d92 0x1b0e36180028d83)) (q (w 0x782001c6c50005 0x1bec0f046c58df2 0x1bee37e81e08df3 0x78237ec6ff03c1) (w 0x1cd41d641e18e02 0x1bfe3a183ea875b 0x1a421f5c74107d5 0x1eb434847018f62)))) (q (q (q (w 0x1a463d986908e6b 0x1b72373c7c10dcd 0x1edc37f46dd8f6e 0x1b7e3b986de8dff) (w 0x1b82374c7730dd1 0x1cc437546e18e62 0x1cc63dc87768dd7 0x1de2382c7b90e09)) (q (w 0x1eec38747418f76 0x1b063dd86c08e1f 0xeb237cc7bb0df1 0x1ebc36143ad8f76) (w 0x1bee3d786fa8d87 0x1dea39bc7af0e6d 0x1e643ca47438f32 0xe3cc80028ee7))) (q (q (w 0x1b5237ec7990df9 0x1d9c3a846d58ece 0x1b1e3b386c68ea3 0x1c2a39cc7670e71) (w 0x1c8c389470b8e46 0x1b2639186c88e27 0x420ebc1d70021 0x76400841dd83ba)) (q (w 0x76e0ed801083b3 0x420f1c1e30021 0x219400847239052 0x1dde43780108ecf) (w 0x423bcc86b0021 0x240f5401190e6 0x3600681ea8013 0x163a007c00f03d5))))) (q (q (q (q (w 0x26aa0f5c5970752 0x63c4eb43a98096 0x165e0cf8aee8b1f 0x16cc0f481f90559) (w 0xce425983d70466 0x2d323bdc0bd03b6 0x138c0ec85b303f2 0x2e4c449899f095e)) (q (w 0xecc027877b0ca6 0x28445908413081e 0x1efc2c885e703fa 0xf5c259477b96be) (w 0xca23cac0bd03b6 0x4a45a147998e36 0x3400481da8f5b 0x20ac0998ac68f5f))) (q (q (w 0x6340df81b70fe6 0x1ece298858a8f63 0x203a3dbc3450721 0x2f432947b98252) (w 0x10f431b47bb8966 0x20a63078b8e8f83 0x1892432c3250bbd 0x20aa435c3930d9a)) (q (w 0x484194486f870a 0x10345ac4873868a 0x1f4403188809357 0x203c29581c1081a) (w 0x2b1c0bf8af1023e 0x275e0c6854d01b2 0x2ad23ccc7990ddd 0x133432c4a3b8996)))) (q (q (q (w 0x28640be4a6d8ca6 0x21e2550c45114e3 0x5f44154ab586ee 0x2d0e024842495df) (w 0x224a5a7c45708a6 0x2a6c4cf4b51969a 0x18625c8c3b509d6 0x2e4e318863904a2)) (q (w 0x185a3afc75f0a3d 0x2e5e35b8b9584aa 0x276428e4b1b9636 0xd342a181290d56) (w 0xefc1dc89e89733 0x2e1e1a38b86877f 0x2b9a5cdc3d5145d 0x125c5c14b9d8a86))) (q (q (w 0x2e7e3c58ae09707 0xedc5d0c58d1319 0x284c520844b0bb6 0x12144ad86250f36) (w 0x16342ed4ba388b6 0x150c3698ae6974b 0x1b4e351880f1456 0x256c17d84670f3d)) (q (w 0x6fc0e087f30fa2 0x2bd23cfc18d10fa 0x267c52b8ba7892e 0x1cbc4e88ad90a36) (w 0x48c35587c70f7a 0x1a8c4078a2b0a86 0x16c25d4c89310fa 0x188c1e885b50106)))))) (q (q (q (q (q (w 0xe543958a39133e 0x7043f9895b05f6 0x21f44158ba9037e 0xe4a041c18d1126) (w 0x16345b94b239646 0x1e243cd8ae10c42 0x2dce2fa874b1426 0x2b825d4c0b70965)) (q (w 0x163432c4bab8b1a 0x7ac364877e975b 0x12140e0858a975f 0x1e2c5d54bb18ac6) (w 0x20ac369887c9757 0x2e6443d838106ea 0x2ad2369c3ff02aa 0x224c4ad8bb38d06))) (q (q (w 0x2dcc3cd84f30c4a 0x22342fa8b5f1426 0x2ab41c74b738ef6 0x2e8c3d285070e5e) (w 0x21f44ad858b0c4a 0x270c5958385036e 0x2dcc22680631056 0x158c4f58bb10fa2)) (q (w 0x11141ff86d3101e 0x223c2fa8b9116be 0x5f21c7c77b111a 0xd340c986ab0dda) (w 0xdf41bb887b10fa 0x2da2369c68f10f2 0x1b4c376c82b070a 0x2c9a369c54312d6)))) (q (q (q (w 0x21e44df89eb86fa 0x20ac3f9868f01b2 0x6dc0df895910fa 0x162c3e8818d0386) (w 0x1b4c40785631762 0x277c22a888300b6 0xd5435546d388e2 0x27441ba87bd10fa)) (q (w 0x25ac5cc851d10f6 0xd1c4b6496b8a86 0x2da41be887b0f62 0x21f404184f31106) (w 0x2ec40e181b712b6 0x162c0c6896b101e 0x11c436983fd0862 0x2e445af838f1102))) (q (q (w 0x1dec446888f0bea 0xffc4ef88808107 0x25b44b7438f87fa 0x2da41be887b068e) (w 0x21f437687f301b2 0x9bc2c5818d073e 0x1704283863915b6 0x1a8c3bd8883133e)) (q (w 0x1b4e5c8848316be 0x1d5a1cfc39f0c6d 0x14ec24f87b18d92 0x147c00a80d30442) (w 0x5ec0be832b0a3a 0x1c944b2898313a2 0x21ec09983470722 0x664341887906fa))))) (q (q (q (q (w 0x136431e884910fe 0x25ae17d8483071e 0x2ab641583851699 0x1fcc5d9887d12d6) (w 0x1b4c27984f51126 0x20c5af877b111a 0x2451740839722 0x1952369c00d001e)) (q (w 0x2c9e14b896b892e 0xca40ad80c103a5 0x1774202822300a2 0x1b5440781eb0bb6) (w 0x7840e087310e0a 0x256413982f30d8a 0xe44347820312b6 0x1c6c3c487250726))) (q (q (w 0x5ec37789650dce 0x212444480d91626 0x1bb443e818d067e 0x162c28387f30736) (w 0x17cc3078439111e 0x267c333834b0d6e 0x2d7c2cf863d1106 0x15843bd888d084e)) (q (w 0x3065c88083112a 0x18c202ca710899 0x270c382cb130ddb 0x1f441b5880f0346) (w 0x1c144374a719102 0x21e4538887d035a 0xffc27a87f30d06 0x11c43e886b91102)))) (q (q (q (w 0x223422d84850872 0x30444985610ef6 0x1c165c88083112a 0x29c603184670809) (w 0x10cc5b9c39b0d71 0x183c5b94ba393be 0x2e8c4408a71111e 0x20ac3e8880f0246)) (q (w 0xe3c0dd81c90386 0x2dce2b0858b031a 0x34c25e85b913d1 0x147c34c8065002a) (w 0x1ed40be817b0a3a 0x1c94394896513a2 0x196c19f8b130722 0x21fc4448b8f0d72))) (q (q (w 0x22542b084271092 0x5617d8b910106 0x176c14b84971759 0x274452083290a3e) (w 0xd141c887251306 0x16c0be4ba390f6 0xf44392845712ca 0xcfc58988810722)) (q (w 0x6341c786b9002a 0x2dcc43e82fb0b16 0x224c3bd888d16be 0x158438284f50fe6) (w 0x30404188951722 0x21e41be8ba2802b 0x1e7c40781230d06 0x17cc21989df1102))))))) (q (q (q (q (q (q (w 0x162c0c6838f002a 0x2d7c5b9887d05f6 0x13d43f98893111a 0x22545c885610e0a) (w 0x1dec44780c10106 0x1a6200ac893155a 0xcfc2da839112ee 0x2e3c35c86310cb6)) (q (w 0x21f417d80150c1e 0x13d40c687f316e6 0x223444987050b16 0x22542b08b5f0ef6) (w 0x13cc0608b910106 0x83c01940158182 0x20e0cb8a708067 0x2c8a060c5c115b5))) (q (q (w 0x18c431c85f304de 0x1e242ed420f8b82 0x10bc5bc85268ac3 0x2e4400a88850a9a) (w 0x20c1cf888e8e0b 0xff420684331102 0x12ac5478527023e 0x1f4441587f30a1e)) (q (w 0xecc0e481bb038e 0xa42041c54d0b16 0x18dc35c85c5049e 0x203a0e3c60f0c62) (w 0x2b843cf878f1672 0x72643e818d0bea 0xe7e07d8101145d 0x223c31885a509d2)))) (q (q (q (w 0x163434188790392 0x224c4468895170a 0xedc30f844a8393 0x3442c684e90bb6) (w 0x20ac562817b0cb2 0xf5c517450f823e 0x6060c0814709d2 0x6042878631111d)) (q (w 0x29043da86990b6a 0x1c9439489651426 0x196c19f81610722 0x22040e48b8f0d72) (w 0xff420a840d0866 0x1fcc547852705f6 0x21f44cf84f50956 0x22342c5818d0106))) (q (q (w 0x15341d98b5f0ef6 0x224c5c88015110a 0x51443d40838e0a 0x2b641c8880f068e) (w 0x72609f882a8303 0x28aa287c68f1569 0x6b41c98ac70392 0x141c3f941c9823e)) (q (w 0x1e9439786f70392 0x223c4d885f50c4a 0x10bc24187d10a56 0x1534446845b090a) (w 0x130c4ed41c9912a 0xcac35586a7043e 0x220443d83b9068e 0xbcc17b837d08a6))))) (q (q (q (q (w 0x1c942708181076e 0x259438d89fd0eb6 0x36456386ef0de2 0x47c424887f1112) (w 0x606293852b092e 0x1634353865b0ca1 0x27f40e08ae11456 0x29c437787d10f12)) (q (w 0x634547811f158e 0x27fa382c8950bea 0x1aac35387310986 0x13840f583b9068e) (w 0x1e244fe875b15c2 0x22244eb86ef0de2 0x3642fa842710fe 0x1e961be887a8f3f))) (q (q (w 0x220438284970f3e 0x20ac0c083fd081a 0x17d43478879070a 0x167c446863d111e) (w 0x162c0c68895084e 0x6045b447058a9a 0x10cc29581831056 0x1c142e086310be6)) (q (w 0x162c0c685070fe6 0x109c287887d0392 0x60644688950a9a 0x1a840a885c90019) (w 0xd941ab83a10376 0x111c23741bb82c2 0x18840f583e10bb6 0x1b142da87510e62)))) (q (q (q (w 0xbdc13986a103c2 0xe441c982e705e6 0x1d6c51c872509c2 0x1bcc4b280870f12) (w 0x2b1c0e586ef0de2 0x21e0c6817501b2 0x21f404381831055 0x47c28387f30376)) (q (w 0xcfc0b084970962 0x223c293852b0b16 0x10cc21c86150d6e 0xd2c33385f30c1e) (w 0x20c27988830302 0x222400a88850a9a 0x223431e85771092 0x109c5af859f0ef6))) (q (q (w 0xf5c27440159722 0x21e4fe86a88107 0xe420b0c3b70895 0x19f444941818e5e) (w 0x1d2a0ddc8910307 0xffc56e41c98ac2 0x1a2443c43578bea 0x111e2f986368743)) (q (w 0x112a237c9670721 0x20aa287c6211322 0xd8435b456182f6 0x1cc6126861a8e0b) (w 0x1dee2f387518be2 0x1e7e35985f30c41 0x28ba4bbc60316f5 0x14962928a7b167a)))))) (q (q (q (q (q (w 0x28ba0b6c36b02d9 0x18824c8c149028e 0x1b443d649d78bea 0x276e5cb86b28f5b) (w 0x1a1c4414aad8ce6 0x2b161fe8526956b 0x189a3bdc4190ef5 0x146a56ec3950d9a)) (q (w 0x1ae2591c1230a86 0xb3c33b4b39859e 0x2d7e01084e88cef 0x19de35986770d71) (w 0x2e3435b87bf1729 0x2dce1da866d0a62 0x2ac24f80170f61 0x146428e844d0442))) (q (q (w 0xffc2f0844b10f6 0x1954446858d054e 0x21e425181fd0ca2 0x2904341899f0d02) (w 0x15ec3b48a1313a2 0xed425d866d16e6 0x2244449884910fe 0x20aa3d8c88f08c6)) (q (w 0x274c28f4b798336 0x21f4415813312fe 0xdf41bb838510f6 0xf0c1d5849e9723) (w 0x2ac364873f0eae 0x146428e80170072 0x10c42f34b9592ba 0x121c1188392972f)))) (q (q (q (w 0x8c6319863104de 0x18025d1c45b0c61 0x2e9211ec5db047a 0x27244c44ba58be6) (w 0x8c4243872d0fa2 0x1714318845b0c62 0xdac1b7887d0da6 0x2e3435c866f067e)) (q (w 0x14e440785310c1e 0x26260d587028463 0x93c369836510fa 0x18dc40785c504de) (w 0x10dc2b4833f0c62 0x2eb630786b30d6a 0x1ae23a9c753093d 0xf0a58ac531162a))) (q (q (w 0x11344ae83c3802e 0x27242bd4bb388c6 0x2ede1c8887c976b 0xe400b86c90e7d) (w 0x25742268bb3093a 0x2ee623185190a3a 0x159e2b385690769 0x21f41b58bbb8d72)) (q (w 0x2ef60ca81a1101e 0x48c5898bbb101d 0x179c1fe85189627 0x2eee0fe8591092e) (w 0x1b225dfc72f0e9d 0xfc00b873f0156 0x257428c851d0e7f 0xffc2ef8adf1766))))) (q (q (q (q (w 0x1efc5a3888d0b72 0x118c424887f0be6 0x2f0e24b84e89783 0xffc4ae8519076e) (w 0x3dc5e08bbb111a 0x222c43c83b30a22 0x1a0c4cf86810f62 0x29044e88a130cfe)) (q (w 0x15ec33e88910ed2 0x224c447888708c6 0x1e5e36587968f63 0x7223d8c7b11129) (w 0x1cf43be8bb303d6 0x176a0e4c3ad0e72 0x1e6c1db8a411742 0x7242dc86211692))) (q (q (w 0x22341ff867f1116 0x21fc44485f30f7e 0x136444784631126 0xffc58245b99122) (w 0x13a45de888d076e 0xe14326882b03fa 0x3dc0f8830705ca 0x2c64369868310f2)) (q (w 0x2e3435c866f06de 0xecc288850b0b72 0x203c0c1889116e6 0x14c429a85330a72) (w 0x221c44784630f62 0x16e644a88811126 0x15f23d8c4cf1551 0x1e344e48aa99716)))) (q (q (q (w 0x25f42c687f30bb6 0x19b4264899f0ca2 0x183c44683b507fe 0x2d9a5a4c5f30f7e) (w 0xedc2744b73892e 0x15ec3b48a130896 0x2ece14386d29743 0x119431b87d1051a)) (q (w 0x22341ff8ba108b6 0x3dc3378b7303fa 0x1a0c4458879175a 0x1ec41da88930cfe) (w 0x1ec4288850b1692 0x221c0c188911692 0x22142dc88951102 0xc7e18f85da8a17))) (q (q (w 0x1fcc2c681b105f6 0x21f44cf897d0ca2 0x132435b833f06d6 0x22341da83ff0cda) (w 0x224c2f987bf0c1e 0x225444888851102 0xed41188b189693 0x60c4488b490f62)) (q (w 0x142c2988539101e 0x221444988870b72 0x6c41c8450b912a 0xf2c2e185aa8b73) (w 0x2e861e585aa9693 0x2d225e2c3af16f5 0xfdc3194bc78b22 0x2f1c3df4bc98c6e))))))))) (q (q (q (q (q (q (q (q (w 0xf5c0fc85b29797 0x7f420b84af145e 0x16445e385e716f6 0x11341e1844a979b) (w 0x14744ae873f0787 0xffc2ef8adf0a32 0xf2c2da897b111a 0x17cc5e08b4707be)) (q (w 0x222c231884910fe 0x16445e28bba8e7f 0x2e5456f4bc18a26 0x1cfc5e0888d07fe) (w 0x222c50989d11482 0x19fc4cf86810ed2 0x212443f84630af6 0x60c4488893088a))) (q (q (w 0x2e5614786388e7f 0xed4352860f1129 0x2f062f984bb097e 0x2f325e2c5911709) (w 0x2ac5d74bcd9796 0x14642ed8039002e 0x2904225844d0a3a 0x15ec3b48a1313a2)) (q (w 0x16345c24baf87fe 0x1ef43078a410bb6 0x1d4c25d8bc1076a 0x147428c80ab092e) (w 0x17cc448887f1112 0x1ce433086a49783 0x176c0f5877d0a16 0x1d844e8878b0f7a)))) (q (q (q (w 0x224c43f88891782 0x222c5e6888d0aee 0x19862f985131122 0x18e45e0c33d10dd) (w 0x176c3c689c90afa 0x19845a485c30b1a 0x2ebc22d845f08ba 0x1a04424887f0be6)) (q (w 0x21e45e6888d07fe 0x224c33f888b0d06 0x224439f888f133e 0x198622285130306) (w 0x1cf424f83ab0785 0x2ac00186c10eaa 0x147428c8039002e 0x284c4e8844b089a))) (q (q (w 0x18da5e7c57b0ed2 0x21e42be8bc19782 0xb942d38b7c97a3 0x1b4c1738a570542) (w 0x1714143828f0d32 0x224c31886370b6a 0x2f443b687b514af 0x125c3a984bb097e)) (q (w 0x222428e85190156 0x22341ff857710fe 0x144c4488879179a 0x1da44e88a69088a) (w 0x11943e88bc10afa 0x2f3c22d845f08ba 0x2f3444683ff0cc2 0x267c340888b10f2))))) (q (q (q (q (w 0x1cfc447867f0d06 0x224c222884910fe 0x11760c188910a26 0x194222fc5910bcd) (w 0xed426884bb8946 0xffc2ed858d1692 0x8c42f98bcb111a 0x16c2330c537112a)) (q (w 0x12ea39fc3cb03e2 0x13e43f944bb8cda 0xe5443e82fb1783 0x18e4137828f10fa) (w 0x15e43e8850b0b86 0x14dc2bb845b08ca 0x1e3c39784450a26 0x267c33f888b0cc2))) (q (q (w 0x224c0c1889108ba 0x2e2c5e0850a8af3 0x1e344e485790b02 0x117429b85770cc2) (w 0x224c4cf867f1116 0x111428981831122 0x19861e585b08af3 0x1b4c1da85c50e7d)) (q (w 0x2e341b7836d0cda 0x14c411885790d72 0x14dc44a8539101e 0x267c0c1889108ba) (w 0x1a0c43c867f1116 0x1e6c5bb45799126 0xf0c4468a1312f6 0x118c44588910392)))) (q (q (q (w 0x21fc44483ad0e7a 0xa8433786528393 0x25ec30585cb0da6 0x7241ff888d0b22) (w 0x222c44883df0796 0x15dc222850b0be6 0x14cc29a81830a26 0x19fc22e8537112a)) (q (w 0x1a0c43c8681133e 0x7262bc888f1126 0x1b4c0f885cb0b61 0x222c1e5836f06da) (w 0x15dc28543ad8d72 0x7241d685370a26 0x19fc341899f10f2 0x14dc29c8895101e))) (q (q (w 0x224c222845d0a62 0x6540d58b248393 0xed425281fc875b 0x142e0a08a2e88bb) (w 0x15e62558bc703f9 0x172e30284130bcd 0x14ac2568143145d 0xf4205473f8a4e)) (q (w 0xc8a205c44f0896 0xc8e3c380fd01ea 0x24a041c1010105 0xb9421a81190236) (w 0x1f444b08ad70a22 0x13442c883ef0b52 0x195432c84e90b2e 0x2e407d882b010a)))))) (q (q (q (q (q (w 0x1340418a2f1322 0x12ac2938529023e 0x19f444588791122 0x224c222867f0d06) (w 0x22144cf85310aee 0x1b2c3c240838392 0x29d40a18574810b 0x46e35686308233)) (q (w 0x1aa42d4c9c10af9 0x20ac1a381a10f0f 0xdf41c2887d10f6 0x272c2be499186ee) (w 0x6845bbc391164b 0xe1443e882b068e 0x1954153887b06ee 0x21e44c8865b0d2e))) (q (q (w 0x19f444884ab0d06 0x22144cf88930106 0x183c52b4bc18392 0x16c252bc3af0766) (w 0xf2c2e18abb05c6 0x71c32d8a5685c7 0x2b5c2938bad085e 0x1db43da82e313f6)) (q (w 0x21f441581a10afa 0x15dc2bc8377070a 0xfe44bd41c78956 0x2df22bcc1fd0796) (w 0xebc1d983fd02c2 0x295e2228ad70a4e 0x20ac0cd8af10f49 0x25f406880ff0fe6)))) (q (q (q (w 0x156c1e5880f09d2 0x15e452b89fb0aae 0x1dd43b486f71426 0x71c44784630af6) (w 0x22442558bc1112a 0x1a0c33e888b10f2 0x224c222899f0cfe 0x20c0e488850aee)) (q (w 0xebc1d881188107 0x46625581fd083e 0x1efc12683af0c35 0x71e2c8845f0be2) (w 0x62a0e4c3cf0b65 0x1f44076813f00da 0x6ac0d987f3101e 0x21f4415818d1716))) (q (q (w 0x7e40e445799386 0x164415481c9945e 0x16cc1f885ac8f4b 0x26261a2898894af) (w 0x164422f843116f5 0x2f3606884e89783 0x5ea19bc3370d71 0xfe44db4bd1938e)) (q (w 0xdd443e4bd387ea 0x3d40758a2e97ab 0x14ac05d84b497af 0x2f6e244858a97b3) (w 0x14a432a811f13d9 0x2f7e432851c97bb 0x2f86210800b0965 0x2f6a2fdc5fb0c41))))) (q (q (q (q (w 0x170c5c94be389d6 0x13c400a4be5875e 0x20c443899f0376 0x6ee1fe852a8107) (w 0x267a5f3c60f0ced 0x1b2c3d54be989e2 0x3540328a4c97d7 0xd3c13b80d317db)) (q (w 0xe540bd817d047e 0xd3e39786f70722 0xed25f7c21d064d 0x1cc22aac5590aaa) (w 0x1cc62f385f1087a 0x1a825f8c4f70769 0x1aa41738bf38cb6 0x1dac39789fd0722))) (q (q (w 0x83c22d857f0eea 0x1bec383822497eb 0x22441c283a097ef 0x1a144454bf99056) (w 0x2fd62e08bf497f7 0xd342bf89c10d55 0x9c0fd49c18a92 0x2ffe30786b297fb)) (q (w 0x2ff62d68bfd0b55 0x223a600c28d0fa1 0x116c2318c038182 0x27042aa880e980b) (w 0x100c2df822307be 0x2b842ee87850e0e 0x197c31f86cb0df6 0x1a943558207047e)))) (q (q (q (w 0x22242fa86210c4a 0x28e43b48a411092 0x15fc3b589fd0ede 0xb9c1ca4c078a62) (w 0x302e07c8a2e9813 0x9c51784ad155d 0x18c2606c5ab0b5a 0x107c60685e31372)) (q (w 0x30362e085290a56 0x13b429384130769 0x9c55783ef09c6 0x1242607c5ab0b5a) (w 0x18cc31882131766 0x304617386a09767 0x258443e84d1072a 0x18cc318826f051e))) (q (q (w 0x121c318428f8bc6 0x272c1474c138c0a 0x178c319833d0b02 0x13245f884b4851f) (w 0xa3a19ec5270176 0x304c19e85e31746 0x303c08f85970fa2 0x20c22285c1181a)) (q (w 0x18142f3428f910e 0x12d62e683b4867b 0x2e8e27b84ed0769 0x9cc15980a517d9) (w 0x5ec0be832904ee 0x1b4408f83930722 0x1dd4295872f0dee 0x13ec4bf84130fe6))))))) (q (q (q (q (q (q (w 0x118c0d083471746 0xdf4447887d10f6 0x222c43c828f06ee 0x1a1c34286891106) (w 0x20c424887f1112 0x22145fc88871122 0x171c2d5428f912a 0x2e862e38ba097db)) (q (w 0x2fc62d583ef16e1 0xed2604c72f1811 0x18c2606c5090a02 0x17045d18a870c0a) (w 0x1a1c34288831116 0xcaa607c8910106 0x21f443d8a2b0242 0x874407837706fa))) (q (q (w 0x104c21e85590bda 0x220c43c86d11746 0x15ec34386890eea 0x118c29888910106) (w 0xa3c4438c0f111e 0x149a147c88517f2 0x28fc35c4bd997b2 0x18241da4c0f8c16)) (q (w 0x179c1d48232982b 0x18241be8c0f0bda 0x21e45d184131566 0x224434386891106) (w 0xea614788850106 0xe54369828510f9 0xb9c5e4826f0426 0x20c27b8ab49793)))) (q (q (q (w 0x224414783a913f6 0xd1c1c8428f910a 0x305e0a085288753 0x1cfc20a8a2f095a) (w 0x25842a4820e9833 0x149c43e880f1456 0x2e8c44a83771832 0xd1c1c9420f89da)) (q (w 0x1a2410788789457 0x138c1eb87f30336 0x17045f885ab09f6 0x16540418891088a) (w 0x138c5628b04841f 0x16d42d58ac5876e 0x1a1c51c88830c42 0x306e23185810ede))) (q (q (w 0x66c3f984fb1569 0x17d460d8c1d8106 0x1654448820f111e 0x22445fd8895111a) (w 0xa3c5fc8887110a 0x19c14e8a4c841f 0xe440be83290566 0xa7639786f70da2)) (q (w 0x149c30789610c61 0x2fc42718ba309da 0x160260dc5c10b56 0x1e7a60ec463183a) (w 0x1a823cfc5b50d36 0xa7260fc6750602 0xcac1c982770442 0xd7c43e887b0242))))) (q (q (q (q (w 0x185435c833f06d2 0x203c60f86d3046e 0x16bc0fc81f11832 0x1fcc0cd8ac50f3e) (w 0x220c43c8ba309f6 0x1b4451c86870d12 0x30743ba876f0e5e 0x222460d888f08c6)) (q (w 0x20c222884910fe 0x2214448820f17f6 0x22342ca8bf9110e 0x301c601420f851e) (w 0x220c27d87f30336 0x1a4c2cf8c050d0e 0x2a1c44a888d0106 0x220a14ec89117f6))) (q (q (w 0xa742ab86871746 0x2244041828f041e 0x83e5fc8887110a 0x1ada147c41315fd) (w 0x28aa14ec67506b6 0x16aa57fc87d12b6 0x13cc55a4bf98b6a 0x2244041820f1807)) (q (w 0x30161b786b8841f 0xc243694c078c16 0x15a41a7880e9833 0x21fc44483b51626) (w 0xe4419f86b91092 0x19d4369434f8e5e 0x307612482909837 0x179a5c3cb870c4d)))) (q (q (q (w 0x29045704c218b4a 0x2db43cd863f1847 0x223c23185f50c42 0x16d4342888b0b82) (w 0x22341ff88910106 0x1b4a5b6c20f0a6e 0x88a612c36d06de 0x20aa613c82b0266)) (q (w 0x116c0b04c299626 0x31a0b0c6310b56 0x5dc088810d056e 0x34407f882b0246) (w 0xc36b84e9018f 0x12741db83e50d52 0xe424b86410932 0x14642258bb9002e))) (q (q (w 0x212443f8adf15ee 0x1a2443c86871106 0x274450987750dc2 0x15ec3b589fd0ed2) (w 0x1582086c53708c6 0x13a20bbc0d101fe 0x2de40bb42b79842 0x125c28b82b701fe)) (q (w 0x4cc43742b787fa 0x146c1be887b0ac3 0x1bdc4e8810d056e 0x2d1c3ba87690be6) (w 0x170444784630af6 0x14dc2cf85b516da 0x1fcc3448879041e 0x2244343888309f6)))))) (q (q (q (q (q (w 0xf94063410d8106 0x13a435486d713fe 0x126424e80030d7a 0x5c01c84970c82) (w 0x113457b8519076e 0x284c4e889fd0896 0x1dd43b4876b0dc2 0x212443f88890af6)) (q (w 0x21e434388830a6e 0x27ac38140c78d12 0x21f40d8863904de 0x1f4427d87f3172a) (w 0x116c2318465111e 0x31e0638890856f 0xa41de85bd0dfd 0x1c1c36187370df6))) (q (q (w 0xcb42fe8349044a 0x191c28b86a50d52 0x22243208499093a 0x10041ff884910fe) (w 0xef61a387028053 0x21e401485610a35 0x1fcc5d184270d12 0x2244343888309f6)) (q (w 0x1dd4368876d0106 0x1dac4fe876913a2 0xa610785370af6 0x1f440d78a2b16c1) (w 0x18cc318826f090e 0x21ec014888f0c0a 0x15ec3ba872f06fa 0xadc06383ff111a)))) (q (q (q (w 0x43429b868910f2 0x2e8c21384fb0fe6 0x20c44886871106 0x644ad4029841e) (w 0x73443e82930e06 0xe145c5833f147e 0x10c42b4843f06ee 0x2e3435986b5150e)) (q (w 0x223c3f988870c12 0x1c2407f8c268033 0x191436384e90bc2 0x5c01c8497093a) (w 0x112c28e8519076e 0x1da450989d11482 0x2b7c5a3857b0bee 0x1a1c441884910fe))) (q (q (w 0x31e231868910f2 0x14e44078c250d6d 0x2234063810d8a62 0x17042e4888f0032) (w 0x225410785b50d36 0x1a2443c88870052 0x220c27d84f71746 0xade04188910d0e)) (q (w 0x274427484970a3d 0x2c1c3b483b701a2 0x223c2318581160a 0x2c4c2cb87d11826) (w 0x18241c28b8b1056 0x21e40148895041e 0x1fcc27b8ba30d12 0x2244343888309f6))))) (q (q (q (q (w 0xf8c5dc43e58106 0x1da450989d10896 0x212443f857b018e 0x4ec06740c78d0e) (w 0x66c0b781731056 0x30945828059031a 0x16ac5b583b70da6 0x14e44078c1f0fe6)) (q (w 0x13ec2768ba30a62 0x284c30781608933 0x15ec0638769111e 0x1a2443c859f0932) (w 0x31e34388831746 0x116c2318a09111d 0xf944468595018e 0xa444a820f056e))) (q (q (w 0x1a1c4418ba3110e 0x203a063c0831122 0x5862988539180e 0x1a6c2e085c90031) (w 0xbcc1a186c48033 0xd3c35e832b05ee 0x1dd406980d50da2 0x223c2318581160e)) (q (w 0x165c3e880191826 0x2e2c43e882b1626 0xdf443d8377070a 0x21e4424887f1112) (w 0x1fcc27684f70d12 0x17b410e840109f6 0x1a1c4418ba30c12 0x22341fe80831122)))) (q (q (q (w 0x225410780c707fe 0x18e200cc8870052 0x645fd402988b6 0x20c4488c031122) (w 0x118c3b5857a8033 0x17045dd888f142e 0x2dcc43c40c78f7e 0x31c445820f8d1a)) (q (w 0xfe40fe8537018f 0x1a2c22f888a856f 0x221425584131106 0x1efc26483b5056e) (w 0x7f215bc3f903fa 0x16441f78bf109c6 0x83c0fe434f92f6 0x222c345888309ee))) (q (q (w 0x6404182b7069e 0x7f45808537088a 0x222c345888309ee 0x6422282b7069e) (w 0x12c432c420f8106 0x221c1078894856f 0x1efc5c680c6841f 0x2bea063c3f903fa)) (q (w 0x6c42b4887b0f72 0x1ad45c6849706be 0x1fcc369887d0696 0xc24182860903fa) (w 0x2e8c27b84fb183e 0x1a2c346888310f2 0x31c1a786a11116 0x31e4438667088a)))))))) (q (q (q (q (q (q (w 0x1efc1a7c9fb0695 0x13dc4bd8b4486bf 0x22141af83ef07f2 0x20c00c820f018e) (w 0x2f3c2e08b0c818f 0x83e424887f1116 0x118c1f2c5f5168d 0x21e45b986508803)) (q (w 0x83c2cf868d0b26 0xffc00c863d09b2 0x20c44685370d36 0x12642e08b448933) (w 0x20c2da8401111e 0x1a8224cc537111a 0x15f433587751812 0xa1c14681b10da6))) (q (q (w 0x2e5431c887d04de 0x118c232888f0fa2 0x212443f8bcf08b6 0x127604180190c7a) (w 0x15ec2d08c230ed1 0xef228bc4630802 0xa14137887d0362 0xc942f0456195d2)) (q (w 0x112c28e86a90b46 0x284c4e88a4113fa 0xffc2bd87690ed6 0x300431c45a18a6e) (w 0x1b4c2d0845b08ca 0x194443d865b0ac2 0x645b98a7f1596 0x223c346887909da)))) (q (q (q (w 0x13ec3f9849d0a2e 0xffc29b84d90106 0x15861a3875c8a2f 0x168630982870c75) (w 0x12742cf85930a2d 0x20c26c84fb0fe6 0x126429b888d07fe 0x118c2fa8bae8a2f)) (q (w 0xd1c5fa45a38a6e 0xa9c4b585188b7b 0xd1c3b4887b13a2 0x1fcc0d88bf50afa) (w 0x1a84182830b10fa 0x17de29b80830032 0x26422fec3f517c9 0xffc2fb86418cb6))) (q (q (w 0x223c34788790a6e 0x212431e888d0b46 0x222c00c849910fe 0x225428b88830d16) (w 0x43224cc887018e 0x83e445820f0b92 0x183c44784631721 0x194424b8b73171a)) (q (w 0x167c346859310f2 0x160228bc88d07fe 0x6c42d1c3911396 0xcfc1b5846310fa) (w 0x8c435b880f111e 0x127417385310a72 0x145c445820f0d42 0x13645d184fb0fe6))))) (q (q (q (q (w 0x199c44683ff0c7a 0x1462107c0190106 0x284c4e8895d09b6 0x1276231857b0ed2) (w 0x17042e4888f021a 0x2eca26dc68b1116 0x2eb4308872f1792 0x12742be888f0eea)) (q (w 0x1b4c345888b088a 0x21f40d88309183e 0x1a8418587f3060a 0x199c44683ff09b6) (w 0x1a3c43c80830032 0x31c24c820f1106 0x95435b449d910e 0x1b4c24e8531171a))) (q (q (w 0x136c3508c1f0612 0x83c441868f10f2 0x20c00c84990cce 0x31c44683ff110e) (w 0x223c2e08592841f 0x16d434d84010ca2 0xeac2df4499911a 0x1e042cf83ab8cca)) (q (w 0x1bf437c85930f4e 0x196c15e823f0ca2 0x189435286ab040e 0x1dbc3b58a3913fa) (w 0x118c2fa84010af6 0xcec156449d8c7a 0x195416080b905b6 0x35c0bd44db8d42)))) (q (q (q (w 0x27f43548b2b0a2f 0x15f43ba876b0dee 0x17de4c88b8b10f2 0x1b5e21e84330a4d) (w 0x1f4414685a10da5 0x116c232863b0b43 0x136c32d85f68dff 0x47c27d87f30932)) (q (w 0x12ac0418ba3151e 0x155c1a544998032 0x1b5c24c88950bef 0x6404184ab1746) (w 0x1704200888e8933 0xf7c2df47078b6a 0x1be418587810a1a 0x8fc32d82bd0d42))) (q (q (w 0x189435286ab040e 0x1dbc3b58a3913fa 0x100424e857b0992 0x100634984630bea) (w 0x21f40d889eb17e9 0x20c18583050fe6 0x1904350449d912a 0x2224200888f093a)) (q (w 0x1a3c43c80191092 0x1a2c44588950e0e 0x83c44284991106 0x20c44380c7111a) (w 0x118c2f98b468803 0x17044fd888f0696 0x73224ec5b507f2 0x26c404a809b030a)))))) (q (q (q (q (q (w 0x2a1c308825707f6 0x1adc35a89fb0ab6 0xe541c8826f067e 0x6c42be87750e5e) (w 0xc243f9887d0da6 0x1a84173830b060a 0x1004333849d183e 0x1a3c34588791116)) (q (w 0x221c04184991106 0x641078885018e 0x3442318b06830b 0x16942e084e9111e) (w 0x66c34d86510b26 0x2c1a200c4fb0fe6 0x14a408f8ac5179a 0x136c33586fe8933))) (q (q (w 0x100424c8463111e 0x47c09f882b0336 0x13ec29486d70fe6 0x7aa200c4ab1746) (w 0x2b841dc84998e66 0x2d8224ec5f50a1e 0x14ac09f882b12fe 0x29044e4849d07fa)) (q (w 0x16d4310879b0f46 0x151431e887f1112 0x1a2c34788790a8e 0x152440784011106) (w 0x83c44281850a62 0x221c23180830032 0x1276063888d0bea 0x21ec0d883470b45)))) (q (q (q (w 0xc1415387f310fa 0x1a8432a82e70616 0x2fc226dc0830032 0x3cc0fc82e50c96) (w 0x50c0a0850d145e 0x19a456b8529075e 0x1114079c4db0d3e 0x1a2c445868f10f2)) (q (w 0x152440784011106 0x83c44281850a62 0x118c0418019018e 0x88a26dc49d110e) (w 0x2b842ee83470806 0x7ac3978a410722 0x1c2c3be87750ed2 0x8dc39d87390b02))) (q (q (w 0x21f436983df0362 0xc1418487f30a1a 0x222417383010616 0x151c2a2863d10fe) (w 0x220c34788790d16 0x14c42a4880f0802 0x641078885030a 0x17d444384630106)) (q (w 0x2fc211bc0c7111a 0x132411b86a10c92 0x1a2c445844509b6 0x152440784011106) (w 0x83c44281850a62 0x31c44380830032 0x3cc43c4237893a 0x8dc44785c10d1e))))) (q (q (q (q (w 0x1004441868b1116 0x6142988549101e 0x221c063820f110a 0x3ce22280830032) (w 0x11945c985a10c71 0x21e453f80f308b6 0x8dc44785c10d1e 0x1004441868b1116)) (q (w 0x14c444a8549101e 0x31c1078885030a 0x3ce0418019110e 0x3cc26486491591) (w 0x223c2e08bf10bfa 0x1a2c43c888b046e 0x203c20088830d1e 0x6422288950a92))) (q (q (w 0x221406388870106 0x31e0c28531041e 0x3ce25586d71745 0x1e8c1d689c90b01) (w 0x3094231879f101e 0x8de2e085c9111e 0x8dc60f8c190d41 0x1a3c34588791116)) (q (w 0x1adc12a80f31106 0x14c406386670696 0x22144438083030a 0xed2063c019041e) (w 0x118c4eb4185886e 0x2e8c07985f6841f 0x8de0d08b3681e7 0xd2a182c6110d69)))) (q (q (w 0x27ec200c3b50c1e 0x1eec3284403894a 0x136e2c88ba0893b 0x6406385030029) (w 0xddc4ac40198106 0x1f443b78a390c4e 0x223c22d84750af6 0xf442e0840f08a6)) (q (w 0x220c44588791746 0x224434386850d12 0x20e00c88810b6a 0x1fcc22a819b16a9) (w 0x31e5d184fb081e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1116972981198831736),(10,133605763907758),(12,1425487),(20,132506721845329),(25,900811744359817350),(60,113810124980367),(65,75264561553616358762881116),(66,13318999609771288756258),(67,1878069771875614780),(96,76171514199766513923891408),(99,5050901888115167646453839581421601),(121,1139547611231641815),(134,76473560885451966210875483),(140,5111768930011970680768722793513099),(141,9335156015712461103312),(176,76473228844061388218015835),(182,76472675527300427052957844),(187,86446129026652080552804378),(192,1950094376806318112),(193,16644423795),(194,121510263660744),(221,120960977158219),(227,76171292834334579537559726),(228,69823804916390293650161802),(233,282280554095039643588122443794),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(240,14905419600110310195234),(241,95117554827398),(245,194621209362531),(249,623993417178057513059625566343),(253,819750800968704134),(254,1094503916161794222),(255,1035927981128999046),(263,111225787599529900205940815),(273,1342104577746755594),(274,1342130966025822218),(278,1062978718233223343),(280,5132051341429269262949304771518555),(281,837765199746654346),(282,1053944578930204810),(283,842268794339991585),(286,7383693401798483610300883088785451),(327,1139539913509396685),(334,1139547609687875765),(335,11289920813158069854226),(342,837769598330101906),(343,1089973376486105234),(347,1094498968963268755),(368,98417968865401),(369,8892371093253520957623),(376,9150449786876590481433),(386,1139544862318100653),(397,1116998273120780461),(398,1116998273120780440),(399,267427390867211971266286649376),(401,7932883661052659376161),(411,9335115471767922434203),(414,1085496717980836042),(421,1139547611231781084),(423,9335174031210750632136),(427,309519165923766794971811274812),(431,76473745663677919422644398),(455,69823399119540917132550219),(463,968374536876777610),(464,12215238771),(468,11806479192865622130720),(469,7545947725658798511526516850327592),(470,95664021446685),(478,37782510945674365168386080),(479,16617114724944771795730637837180223498),(481,827042477460455760500823244872),(498,37783101309060161311834192),(501,15200585535083281694728),(505,109412682498185),(512,76473745663681218024734920),(513,76473745663681217957617864),(514,24181431311140196295327758),(515,12175256455500821782538),(516,12175328513094859710474),(517,827043686533867342118183862342),(547,132505111232621),(558,8966176086145489240238),(559,1094504467595583690),(567,1292568831210225696),(571,123709286916303),(580,132506252378321),(588,282281160255261593010564563010),(590,9003105606939157643476),(591,12470512451469814947858),(602,1121528814004502732),(605,1139544311555875029),(621,9187573052624927908041),(645,8080457616942011859078),(651,10551785325735635533849),(658,66196474086762586370695314),(677,123709890977992),(682,121510733349021),(688,12802603372845937917984),(691,139103053611165),(695,1135030266232520860),(696,1585329197751205905),(700,8080457604843490779166),(711,26296350451642499535708185),(713,15705358563),(714,16242262243),(715,436892596644823057),(724,209463475404832),(732,11806353092076122865689),(733,13577348635934797078569),(734,5050916748228279694518374927654944),(735,13282196222757367775272),(741,1085496717980950733),(745,9150670557827942711496),(757,8670987641972487217325),(765,13577366650333038248013),(766,1135039612953878729),(767,13429788191944845393964),(768,13429788193594314162220),(816,1044962121573015718),(818,13724918087124272185396),(827,9335169527061367455956),(840,15053083658781287170102),(862,14351864145614343323654),(863,8486466158039661658246),(864,14499438098204019736582),(865,14647012050793696149510),(866,14315123789751604543522),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,3023169),(871,3514655),(872,3547451),(873,98967724851368),(874,3318029),(875,130306826453197),(878,3449113),(879,3514649),(880,3547417),(883,3416349),(884,3514653),(885,3547421),(886,24181431311140196295327761),(890,136354475982944),(891,3547423),(892,14499591230488700059682),(893,14647165183078376472610),(894,14794739135668052885538),(896,14757935753601934344246),(897,3579082717203525926944),(898,1139544860908806301),(901,3350827),(902,3186995),(903,3219763),(905,3350835),(906,3383607),(908,1121528814205984976),(909,3416379),(912,3121467),(913,711649014735487006),(919,3547457),(920,9298240006267967611082),(922,14462787848422581518390),(924,14942313105852063088706),(925,15052993570294320398402),(927,66499000721093871629738118),(928,3219811),(929,3285347),(930,3187019),(932,71032878368518053767520456),(934,3481935),(936,76171182140359338062610634),(937,2312442308819152052944432278290450),(940,2892119),(941,3449175),(943,1292583126337929242),(945,10551893412126692425745),(947,1035908187906162790),(952,1058469622188753101),(953,3285357),(955,1089951383434608754),(956,1080944184179867760),(957,76171182131347190535807180),(963,4612208489316651335712),(964,3416427),(965,3481963),(970,69823509818040105039192202),(971,13466573562360965169186),(972,1292566082363998234),(974,3121521),(976,139104060407989),(978,601709892007898259261230530698),(982,15975443367817631907869),(983,810746350761476242),(984,16980476117),(985,123709018079325),(986,3449209),(987,11806208973589243494429),(991,1094505017351143598),(992,1085489020191482032),(996,24181431293125797785845777),(1044,9335151512112363839688),(1061,837771247731761298),(1063,819735405792378934),(1066,864771402066083904),(1068,963869287847886934),(1070,981864992377716826),(1072,1008886590141939808),(1074,109411771653769707727052827),(1077,34156139261156903793066016),(1081,11584848044704326213661),(1083,1134987379708313724),(1170,1058470721632542810),(1186,16644882614),(1198,12322934001327489499206),(1199,827018908498896205596313862214),(1200,14228791499),(1201,113813011112078),(1202,3383583),(1203,2629919),(1204,1445673074652561430),(1205,134156727500883),(1206,1292568831210160160),(1207,10551947470165694996502),(1208,932357836364963985),(1209,1950094376537817120),(1210,1292568830941724704),(1211,76473450479738995181469900),(1212,8264979067335235330075),(1213,1094503917638443206),(1214,14430077081),(1215,1585320400517603359),(1216,6420029937636218462235),(1217,3383611),(1218,240188176272792579633177690143),(1219,8855148803293056737310),(1220,3579082717203458818077),(1221,1058466873409683663),(1222,9150666051479267770566),(1223,116562125701262),(1225,116562259992721),(1226,8855139778499468304443),(1227,1585329197751148561),(1228,16644882646),(1229,10551947470165694996494),(1230,86441775180659589822799886),(1231,16644751534),(1232,16644489303),(1233,136353804632150),(1234,16644751542),(1235,1008885485730537503),(1236,1094477525801844870),(1237,69521315265630145689002184),(1238,11806479192865622130736),(1239,10551974489564368805902),(1241,139104596893867),(1242,1445688469694529562),(1243,1139543212648366288),(1244,14161682635),(1245,1013430877135569050),(1246,1139547611231568050),(1247,19647258394216945615552526),(1248,37782916796570231252451357),(1249,1581086),(1250,963850593868234838),(1251,1292586425543950368),(1252,3514721),(1253,2892097),(1254,1445708812874547232),(1255,3121473),(1256,3383643),(1257,2892123),(1258,2842939),(1260,3121499),(1261,9335151511563212128460),(1262,1013431426891784399),(1263,1040449725382910154),(1264,1139534414675706009),(1265,139103322218696),(1266,990912328437964954),(1267,1139531116141191322),(1268,2028448957264014187361744988487686),(1270,1414228693312036890),(1271,1139544860908986573),(1272,136353267761230),(1273,117660630564928),(1274,117659959279646),(1275,9150548936445525671993),(1276,138550679928919),(1277,139103053766856),(1278,3416445),(1279,14315123807345938333762),(1280,136353804435486),(1281,123709420912793),(1282,15100985497),(1283,136351656951838),(1285,136352328237120),(1286,136354475720800),(1287,1139547611231699122),(1288,1094504467595583658),(1289,3383631),(1290,2892111),(1291,3416411),(1292,2744607),(1293,136355885326525),(1294,9187528005075795230806),(1295,1139543210836205744),(1296,1085494517078237350),(1297,1085494517078286505),(1298,990912328639307915),(1299,1044962120432017583),(1300,1134992872366907451),(1301,11806479192865622065184),(1302,19647110820264355939139598),(1303,95667310641286),(1304,66196252509633430609363084),(1305,132505111175335),(1306,16174882992),(1307,8855446075509857976462),(1308,3481969),(1309,133605831188693),(1310,9298167939323382202461),(1311,129206173802669),(1312,3383659),(1313,1040445877024571527),(1314,113812742193233),(1315,1445688469694595098),(1316,19647258443769736931311642),(1317,851278747542053002),(1318,2028404384168011861222355525255174),(1319,132506990542897),(1320,936862532081139847),(1321,1711502556964683836),(1322,1116976274834137143),(1323,127008761258150),(1324,1085484072456282316),(1325,1711498158918238268),(1326,1058466322848465038),(1327,1139543212648317098),(1328,1139544862318485724),(1329,1139531116342493384),(1330,990912328639144083),(1331,139102985756733),(1332,1085497268072218825),(1333,2028463814962558657141726528421898),(1334,133605831123122),(1335,1058466323049865370),(1336,34155069322960886986653713),(1337,14020088508102268911676),(1338,1094495120404332698),(1339,13577366650333239574576),(1340,1040449725315760270),(1341,114363102093451),(1342,136905573728361),(1344,7084252354570109820987),(1345,118211594215559),(1346,14832730312),(1347,1810641),(1348,936862535503962271),(1349,968388282987135177),(1350,126457663250566),(1351,120410617782426),(1352,16443343048),(1353,15101255884),(1354,968389382498336903),(1355,1013430876397363357),(1356,986403780806901914),(1357,16711950540),(1358,132505110683697),(1359,121510196510920),(1360,23879015370781403396653070),(1361,7084401006900636123292),(1362,123709823721632),(1363,139104060407869),(1364,1585362732856344601),(1365,120960977641674),(1366,76473745650166570851934412),(1367,117661570228358),(1368,3023201),(1369,1139539913039519898),(1370,14362722419),(1371,1094498968963555482),(1372,1058466322915647686),(1373,118211594494102),(1374,76473561196239931173388491),(1375,157786428899360),(1376,3579082699059637731350),(1377,601705055714328446696587255830),(1379,10551929440923711389721),(1382,27808651491856696322809878),(1383,309504657042854804172140847118),(1384,127007620407462),(1385,1099011915513651410),(1386,1139544860908822701),(1387,8634067138824709456076),(1388,11806479192865420607517),(1389,9298244509318241820880),(1390,34155991687204313848217632),(1391,4169401060405050687502),(1392,13356005721448725102666),(1393,1121528813870252208),(1394,15101165721),(1395,104576031414278396255133725),(1397,157786428801056),(1398,3579028655864109285390),(1399,10552321323360592281614),(1400,10551803340134145040406),(1401,5756068777307792465944),(1402,1040449725517127830),(1403,12765709902292852490266),(1404,190771777732640),(1405,3579082731498653351962),(1406,1094475326778884154),(1407,792339660002100402860151234592),(1408,1094492921112412250),(1409,1099011914909311159),(1410,3579028681705518579744),(1411,3579028655864109285398),(1412,13577312604388730871887),(1413,240188176272815098181674483743),(1415,95664021446673),(1416,228704928890912),(1417,76473265854643675301404699),(1418,76473265796096880548749403),(1419,240188175867049786649616834577),(1420,15436464249),(1421,626471413208890032881827225804),(1422,1562802403186180128),(1423,12215238759),(1424,14161641672),(1425,12765709898993713274909),(1426,176478126571552),(1427,134156726722611),(1428,100616991907901),(1430,14362722407),(1431,15436464215),(1432,8966176068551625236614),(1433,936862535235461255),(1434,1589788262728417302),(1436,1139545411738632373),(1437,37782510945674364966928413),(1438,114363102478471),(1439,968389382498762887),(1440,95665900724278),(1441,1053962173263995023),(1443,4169450606599229636688),(1444,1085494518957662409),(1445,123709823778849),(1446,12215238777),(1447,8634058125577939419334),(1448,16644489390),(1449,7637735751472508313633),(1451,3514715),(1452,8486466158589753508040),(1453,29319808793396580555415574),(1454,12765561280205473407007),(1455,968389378673074311),(1456,12282347584),(1457,783713203091152929),(1458,783713206245531681),(1459,6752292010645347065938),(1460,12215238743),(1461,1121523315976364201),(1463,70126220951341723301773511),(1464,8560329705974331457736),(1465,7785350253501261512795),(1466,1040455772629418119),(1467,3579082717203525992480),(1469,8707921672962785788108),(1470,614085967264501865862003212471),(1471,95667176087585),(1472,1058466873409683661),(1473,134156726853715),(1474,9298276039463033012434),(1475,309519165813032273038830600224),(1476,1139544312227045589),(1477,95664021446681),(1479,1139544861982859464),(1480,55314776151206132804354122),(1481,9298244509318241714380),(1482,1085495067505336465),(1483,1062978719844114637),(1484,4612172457219889520669),(1485,8523328116589763641482),(1486,104576695564619044209549341),(1487,15680295474736128606282),(1489,16711868620),(1490,1630433372470599754),(1491,1040449725315334227),(1492,981902380739747991),(1493,15680754848495592890442),(1494,626471413245769999232159981660),(1496,123708816728209),(1498,235851754471504),(1499,11806780993964106776608),(1501,7018315433057865028918591479316571),(1502,76473265854643675704074271),(1503,2744641),(1504,73450951463264434129682638),(1505,118210788769875),(1506,76171477315286115515269330),(1507,8966203116541158547657),(1509,73451135939714570174259374),(1512,29319845686869884500394006),(1513,139104396075209),(1514,12550783040),(1515,968369587665166474),(1516,8929215044004330766538),(1517,1085491220020101280),(1518,777500098112323837167787278395),(1519,7343088963674035323827095184318523),(1520,65894353330339971014951115),(1521,1085491220020125856),(1522,9298244509318174605513),(1523,76473708765689470978261197),(1524,136354542985390),(1525,13761721467540317995042),(1526,1121523315976511686),(1527,1414224295265525810),(1528,1044962122311319758),(1529,136904768422005),(1530,5050916748228279694518374927663136),(1531,262473513392650549699564290058),(1532,127008761233513),(1533,15436464243),(1534,8560329705972183711912),(1535,1139544862318362829),(1538,1139540462862180509),(1541,7932883665451578638470),(1542,16711778457),(1543,1139539913106604205),(1544,136905574121529),(1546,1139541013624946888),(1547,990912328638898323),(1549,9335174032306101125288),(1550,7084346957107501006992),(1551,1139547610493149365),(1554,1139514621251879069),(1556,76473265854643679798190107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223c28c864515c1 0x274452085c1071e 0x15f434287691116 0x223444a88911716) (w 0xf94447450f910a 0x1fcc287845b08e6 0x644408ba309f6 0x20c44685b5112a)) (q (w 0xf92287c891156a 0x17044ef888f08b6 0x2e8c20686851116 0x2ad42da80191102) (w 0x221c041888d0a1e 0x2fea041c891112a 0xf965d1840f13be 0xdf443d837715fd))) (q (q (w 0x6bc397868910f2 0x15ec44787d10eea 0xf9422d847308ea 0x22045d184fb0fe6) (w 0xf964488ab50032 0x2fec287c3d10b55 0x165400c8881156a 0xf96448889507ca)) (q (w 0xf92020c04114d5 0x262a041c8870106 0x10cc35943e58992 0x1a1444589df0862) (w 0x168454389ee8b43 0x224404180191102 0x303a2d1c69b1746 0x7c44ef86d3150e)))) (q (q (q (w 0x307c2ca85b1081e 0x222c43c850f07a2 0x2e8c44886850d12 0x6444085a30bef) (w 0x20e4488ab50106 0x168e02d807915dd 0xed2320c40d17b1 0x9341194645881e)) (q (w 0x1bfe605882a8d3f 0x1c1e038806b145d 0x1ad2399c6730769 0x13344c547378c16) (w 0x2ab41da44cd89aa 0x19061d986408ebb 0x168a3bec17f1055 0x5fc37f4781823e))) (q (q (w 0x13a437fc0d1003a 0x1bdc4e88519092e 0x2e2c2be87750ed2 0x107402d897d0fe6) (w 0x277c22b83fd081e 0x1e7e00c888107a2 0x16c06881890ef9 0xed430486768313)) (q (w 0x11e02384548cef 0xf923bec41d0be2 0xf1c22943e5899e 0x224404181828f47) (w 0xcf6207833c8107 0x262c29584ad0f01 0x2ec29247b98832 0x10644c5852b0a4b))))) (q (q (q (q (w 0x128407d8af48f77 0x7c1da8a2f03f6 0x115c1fc840d0836 0x21be10883d113be) (w 0x7c5a98b6103f5 0x16cc2d584570422 0x256e1fb898c92b3 0x12428c83231785)) (q (w 0xc8e229845707fa 0x26461b483650da5 0x26c613982770d95 0x203c2ad836b0d6d) (w 0x136c3df8bba93af 0x27be15981d293d7 0x2c2c1c88277014e 0xd1c381827312de))) (q (q (w 0x2d9c43d887d1056 0x21e41be8377070a 0x22244f5888b0d1a 0x1dd437b872f0c7a) (w 0x7f24f5c76913a2 0x2212504c4ab09ee 0x22544438a0913d6 0x13ec3f949eb8106)) (q (w 0x221c4f58a099716 0x1e9432c49eb911e 0x221428c849703fa 0x71c1fe8419083a) (w 0x1a3c44588790b22 0x22044f588830d16 0x1da44e880830032 0x8de11b8bd48f4b)))) (q (q (q (w 0x22024f5c3fd08a9 0x116c2be8019018e 0x1e942bd846d0fa2 0x7f2063c88f110e) (w 0x2d9c4ac8497078e 0x71c20c88850b22 0x1a2c347888b10f2 0x29ae25483b492b3)) (q (w 0xddc1c28b6310f9 0x31c4ac888294ff 0x1e942bd845b0afa 0x644408083110e) (w 0x1e9600f81fa818f 0x25665708b830a31 0x1b2c3c287ab0755 0x18843128207047e))) (q (q (w 0x10344424207857a 0x277c1fe8ba312b2 0x22242cf820708b6 0x2744449863d1092) (w 0x1dbc51c87691482 0x27f4352865b0d56 0x2d02103c5f50ed6 0x1aac10388830d1e)) (q (w 0x22542fa876b13fa 0x21ec4c0851a840f 0x125c25582a7110a 0x1944329888310f2) (w 0x222c2c9868b0d1a 0x1a94355865b040e 0x1da43b589d113fa 0x22342fa80191102)))))) (q (q (q (q (q (w 0x1ea43324207912a 0x29fc58f42bd8e72 0x29fc5b443ab9116 0x15f450488830e73) (w 0x221c06382070f0b 0x31e449888f0106 0x1efc1da840f08bd 0x81e2c884db0976)) (q (w 0x2d9c52b835f1109 0x194c347887905be 0x199c56984970b22 0x7f216fc2071106) (w 0x4cc24b81771576 0xdf443d8a7f16ce 0x1a3443c83851056 0xb7c44580f3110a))) (q (q (w 0x222c59680191102 0x22043ba86f705be 0x1a3c44142df8032 0xb7e16f878486bf) (w 0xe3c0c48ba70a31 0x27443ba86f708ae 0x263a3c2c3d10ed2 0xf4457a84ed0312)) (q (w 0x212621c8b128f53 0x1e41fa84951056 0x146c1fe84590e0e 0x1da44e887850a32) (w 0x125c2578b0107a2 0x28243ba86f70f52 0x2d9c43c4495910e 0x125c25588850d1a)))) (q (q (q (w 0x125444585930ca2 0x223433380191102 0x20c44980c705be 0x28242be42df910e) (w 0xb7e443889305be 0x21ec5b384dd12dd 0x21e41c2882b06fa 0x2af429344958d1e)) (q (w 0xb6c35085c713f6 0x1a823c2c6670caa 0x171c1e385b105ba 0x256621c852485bb) (w 0x27ec1da834b13ce 0x22143c284a505ba 0x199c3478879092a 0x6444087750dee))) (q (q (w 0x2a1224acb2f0e72 0x1ce42be49818862 0x275c1c44495892a 0x220a39cc175032a) (w 0x224c06382df092a 0xe3a063c083110e 0x1a545ef8b4708b6 0x29044fe86a50d56)) (q (w 0x17d43b4876b13a2 0x1d845d5898c85bf 0x1fcc1c7832309f2 0x15f42bd8b8b08b6) (w 0x6444083d105be 0x1e7a16fc693111e 0xf442c8897b12b6 0x2d32191c0191102))))) (q (q (q (q (w 0x223416f887b06fa 0x31c44a86930646 0x2b0a16fc8870106 0x1fcc20d882b1716) (w 0x220407b839f01fe 0xc8e5a680d10032 0x125644284ab15ea 0x31c041888705be)) (q (w 0x71a16fc0191102 0xb7c4cf41c78832 0x15d216fc0c70d26 0xebc1d881190a16) (w 0x7f44c58b3f0a5e 0x2c6208cc4ab0832 0x263216fc0c705be 0x16444bd850b87f2))) (q (q (w 0xe7c5d3479f87a2 0x115c1c780490a32 0x19521c7c3d113be 0x19b45c5896f15fa) (w 0x3fc5be87f31056 0x2bd41fa80d101ee 0x2dcc07bc3d1110e 0x1da437b89d1071e)) (q (w 0x20c34988870eea 0x1a0c43c80191102 0xe3c53f857c871f 0x1254443868310f2) (w 0x1a4c443879f111a 0x220404182df018e 0xfdc22942df8032 0xa3c22e83c712f6)))) (q (q (q (w 0x305a1c7c5910832 0x20ac0ca880f0ab6 0xe7e38380750962 0x31c34982df133d) (w 0x1992063c0c71632 0x19a432842df97d6 0x18c224ac4a308bb 0x17044ef895b8866)) (q (w 0x293c38149d788e6 0xddc355887d0be6 0x222c34688791652 0x15f43b589fd13ae) (w 0x2e8c3f984731716 0x2ab600c888109f6 0x29fc1bb8bf510f9 0x1a3c44588791652))) (q (q (w 0x221c55688830d16 0x114a556c895018e 0x11cc52c4ac3881e 0x11e42e68b9294b3) (w 0x11e45454ac5876a 0x1d261d787489517 0x21f2556caad1125 0x9bc19f83990e06)) (q (w 0x183c5c586370d6a 0x13ec5d187f308e6 0x26ac2c9849c8733 0xebc1d98bad0e92) (w 0x2f4c3d883b49593 0x25cc3ba4acb8c06 0x2e2c554887d12e7 0x9bc3f982e7073a))))))) (q (q (q (q (q (q (w 0x173451a85090d42 0x2aa61098638873b 0x164c36985c10d42 0x195432886110586) (w 0x133c26487b10d6e 0xe645648acb076a 0xe5c5db43998cce 0xcfc39786a105ce)) (q (w 0x1adc3ba8b0f0c52 0x2a1c2bd87d10696 0xe741cc845b0902 0x2ab400c88810cce) (w 0x31c04188871126 0x277c5a18456872f 0x67c2be439987a2 0x285c41587d10ed6))) (q (q (w 0x12bc28c80790e0e 0x2f5c4428af5092e 0x263c1fe8411081a 0x2c641d983d113be) (w 0x221c1d783b30a22 0x1a4c00c88810106 0x2eec442439d872e 0x46608c8bcb178e)) (q (w 0xe6425586ff15e9 0x115c02d80490232 0x7f208cc3d113be 0x2c620fec3b50946) (w 0x1da437b89d10232 0x1fcc5c5857d0eea 0x20c443839d12fa 0xe5c00c8881018e)))) (q (q (q (w 0x20ac07f8b4c8233 0x3fe57a80d112de 0x22121cec2a71699 0xe7443d80ff0646) (w 0x194432a859315ea 0x128c26886f71716 0xed40fe87750fe6 0x11cc23c857b12fa)) (q (w 0x20c443811908b6 0xe5c00c8881018e 0x3fe1cb8693133e 0x2e4a08cc2c30559) (w 0x183c614439d92b6 0xed444280790b46 0x13a425184ab095e 0x15f43ba86f70312))) (q (q (w 0x1bfe00c888108ae 0x183c2c984bb0769 0x1bfc1e885d30f7e 0x1bfe34980191102) (w 0x19542c982e115e9 0x7f433684a30976 0x220437f8473076a 0x7f6349899f0032)) (q (w 0x1c1c25780eb09d1 0x29fc5a642e188ae 0x2d3a0fec1fd0dff 0x62455d8acb0956) (w 0x115c2be87750dee 0x7f423c83af078a 0x19520fec0191102 0x1b4c517866f054a))))) (q (q (q (q (w 0x16c43088a33003e 0x267a43dc5c30c62 0x3fc37f869303fa 0x20c44380c7072e) (w 0x31e2188a9e8107 0x164432884c90939 0x267c34586671116 0x2ac42c040ff9106)) (q (w 0x21bc22d81fd8c42 0xf4428785b30b6a 0x222c2e0850e872f 0x1bfe33e86851126) (w 0x1dd422c86f70f71 0x116c39f858107a6 0x203c29887bb0832 0x20c29b88850a92))) (q (q (w 0x1cfe00c8881110e 0x1a142fa83971115 0x220439f888d0b2a 0x20c29b88850032) (w 0x22544478891110e 0x2ad21cbc891156a 0x11cc23c83b50942 0x221429887bb1316)) (q (w 0x224444380830a6e 0x220a39fc0191102 0x1a1c00c88810dfe 0x22441cb873f0b2a) (w 0x29145834397912a 0x2a5400e80d10dff 0x5044158a2f07a6 0x2894294811f027e)))) (q (q (q (w 0x152440785310956 0x22141cb80191102 0x221c04188950a6e 0x22040e38b2e8e7f) (w 0x14dc44283970032 0x220c4438083112a 0x7241da41c78e7e 0x2adc20d840d0962)) (q (w 0x2dd20e4c52b0a52 0x50c0a08a2f03f2 0x7e42d841c98392 0xed451785c70792) (w 0x106c20684a50962 0x16021e4c52b0a52 0x1bdc4e485a3148a 0x64440878f0f1a))) (q (q (w 0x116c57585a292b7 0x2b841fe8b3d08b2 0x50451783d512b6 0x16341e4811f0286) (w 0x1a3c44588790392 0x203c298899f0d16 0x225429b88850a92 0x6444088870106)) (q (w 0x223c39f8883072e 0x305a0e3c1c7111a 0xf542d841c98962 0x50c51781f9111b) (w 0x71c2e088790792 0x1cfc441899f0d1e 0x22142a4880f0392 0x14c444388950a6e)))))) (q (q (q (q (q (w 0xe5c00c88810106 0x170c59985b0838f 0x28bc1da83d508f2 0x14a420d840d094a) (w 0x71c59743978a56 0x16820e3c73f1106 0x172461286bb0872 0x222c2fb8ba30d36)) (q (w 0x224433e86851126 0x17de10585b08b43 0x1cfe05d80b315e9 0x179c2f4841d0465) (w 0x5863018161162a 0x22042d0c5a11105 0x203c0e385310032 0x221c04188850a72))) (q (q (w 0x142e28585aa92b7 0x256a522c3b317cd 0x1ee24adc8910d0e 0x106422d845915d6) (w 0x20c29888870f76 0x1ee600c888107a2 0x2a0c08f817703f5 0x11623ddc52915ea)) (q (w 0xed420689e70f02 0xf443dd84a1095a 0x84422d83f715d6 0x165428785b310de) (w 0x14c444383d10f72 0x22040e3895b0106 0xfde4488ab50032 0x7ea3c0c3c717d9)))) (q (q (q (w 0x10e41da47b98416 0x22441fb8bfa8f77 0x3fc103879e87ef 0x64440859102c2) (w 0xfdc44388850106 0x13dc3df4161838e 0x3fc33f88930696 0xfdc0b0888b0a62)) (q (w 0x2d4207fc083038e 0x58657a87a902ee 0x115c3a9809d0e0d 0x15c422d846b0fa2) (w 0x5844b287690b02 0x21fc44484970a2a 0x14cc29a83f70c7a 0xf4426c88870106))) (q (q (w 0x2af20b0c0191102 0x62422c898f0cda 0x30a20bbc3d115ea 0xebc21985a300f2) (w 0x22141cc89df08ae 0x13dc449418987a2 0x2e441da88790d06 0x128c44283fd085e)) (q (w 0x21241da420788b6 0x168c03c83f51056 0x12bc0c4820708b2 0xf4444281770946) (w 0x10cc1a5851082ef 0x277c17083af0766 0x15c422d87d10732 0x5dc4b287690b02))))) (q (q (q (q (w 0x6444083d102c2 0x22140418531110e 0x223c0e383f701fe 0x172418486a082c3) (w 0x1a3c3338879021a 0x3da086c883133e 0x128c3ba88790dee 0x224c28885810d06)) (q (w 0x25f45d1845b08f2 0x4340b082310732 0x20c44380191102 0x3fc44281c707ee) (w 0x10e4219845281ef 0x194427b83b509c6 0x224c25d86670696 0x14c4345867f1106))) (q (q (w 0x220407b888b0b26 0x20c0e383f70032 0x1bfc41540f781fe 0x34451780fd003a) (w 0x47c1e88af50e7e 0xf1419184e881ff 0x3fc2c984bb0a22 0x262c449840d12fa)) (q (w 0x3cc2938a250a52 0x20c29888870956 0x220407b81c707ee 0x25643ae40ff8032) (w 0x21e41e482dd0f0a 0x267c34786670696 0x149a0b0c38f1106 0x5de20689e70a4a)))) (q (q (q (w 0x3fc041853102c1 0x220407b83f7038e 0x7e451041618032 0x28bc15686d307aa) (w 0x195419980b90586 0x14920c4ca250a52 0x12c41da839708f2 0x18443078189094a)) (q (w 0x21ea0c4c6b30d6e 0x115c2d5841b0c92 0xed41e385c308a6 0x19b452c866d02ee) (w 0x20c29881610312 0x6444080f7038e 0x3fc59640f787ee 0x189a07bc0f71116))) (q (q (w 0x11b42b880ff9562 0xed42538c1682c3 0x3dc53f83a08313 0x2e6a0e3c891110e) (w 0x7e622a84570836 0x7e423a897d06bd 0x1f4453f870710f2 0x3dc5c587f3161e)) (q (w 0x14c42a4880f0392 0x221c0418537110a 0x225400c8881038e 0x1c1c03c8b64840f) (w 0x28bc1e98b2c80f3 0x1e422a84570836 0x152440781c70392 0x14c444a8537110a)))))))) (q (q (q (q (q (q (q (w 0x220444380f70106 0x1e6103888b0032 0x11d4345897d1105 0x3dc5c587f30fa2) (w 0x1e444380191102 0x222c44380f7161e 0x1a1c2d04079840e 0x14e440785311122)) (q (w 0x221c03c8083110a 0x2d420e3c0191102 0xeac0868a7f1412 0x1efc1b78616821b) (w 0xed433686b30d6e 0x20a103c47508f6 0x1e444380f7021a 0x7e2086c885038e))) (q (q (w 0x62622b83c70312 0x20c298817717f6 0x1e408680191102 0x133412b8616838f) (w 0xdac5de873902e6 0x33453f818d1386 0x8c65c587f3076a 0x14ac073841b145d)) (q (w 0x68409f818b0af2 0x11ec118887d0712 0x29fc0c681c708ea 0x22045c587f3046e) (w 0x14c403c810d0032 0x71e44380f70106 0x21f40a080c902d9 0x71c0b6cb530e0e)))) (q (q (q (w 0x1e40c680830a62 0x43407b8b8b0fe6 0x71e00c8881110e 0xe7c10381f90755) (w 0x22040e388910392 0x4341d6880f0032 0x20c29880f700f2 0x6340b641c7910e)) (q (w 0xeb44078b8b0fe6 0x5b40c483aa82db 0x22040e3848102ee 0x4341d6880f0032) (w 0x20c29880f700f2 0x3dc4438b7f110e 0x220c27981828033 0x2fa203cc0190d0e))) (q (q (w 0x1e444880150a06 0x275419540198032 0x20e4f1867680f3 0xebc1f78bd3169d) (w 0x264421e86b481ef 0xfe42e7869b076a 0x183c399410d899e 0x173c4c886b90d6e)) (q (w 0x35c566416d8b9a 0x60e54386b282ef 0x162c0c4c50313c5 0x7e634d86b2838f) (w 0x81e1da843d0c61 0x7e630781f90c61 0x5b2118c4711535 0x134433c410d821a))))) (q (q (q (q (w 0x8de094851a82db 0xef216ec5911319 0xf444a242e18a6e 0x4ec4274323934a) (w 0xd7e2a48b3a8667 0xe3e1aa85490e05 0xe4a1cbc2fb115d 0x2734515439f868a)) (q (w 0x16442f843a18a6e 0x116423a84248757 0xf4c264898e875b 0x4f419943bd952a) (w 0xf263668a768667 0x1aa21fbc2fb16ed 0x11ee1a883910572 0x129e1a389b51455))) (q (q (w 0x133609681310d8d 0x14562b1855f0769 0xe42292c5391311 0x287a2bcc34105e6) (w 0x3442745a1890e 0x97c2d845a3801e 0x7c13087b88cef 0x168e00485a284c3)) (q (w 0x194233cc58d17f1 0x20b2366c4d10992 0xde444c46ff870e 0x1cce1c388788e0f) (w 0x21e239cc5910d99 0x12ca3a9c84f00fe 0x1ccc41647858992 0x1aac54e83928f3f)))) (q (q (q (w 0x14ac05d85268f53 0x1efe1b686b68f73 0x22643e8c37b1059 0x203e0f785ac8fe7) (w 0x2ea2424c08108ad 0x10bc212486f8992 0x15f44e9851890f7 0x25c10a83f29103)) (q (w 0xd8c2d142158126 0x2bc0b9436786ce 0x94435c40af82de 0x8440ff4887849e) (w 0x117c2c887509113 0x222e1fc83b48ea3 0x223e42789a9056d 0xa8e151866b0ca5))) (q (q (w 0x224e18683130b45 0x279c44ac3c70769 0x93c0ff826c92b3 0x12424adc37103ca) (w 0x2d40ed498d885e 0x14ac26581849323 0xb1c15641858a5e 0x115a4cfc6590ca2)) (q (w 0x26e422b487b90f6 0x26e654684e89353 0x19624e1c4ab0cb1 0x279e2558651058e) (w 0x12ac4f382ad0cb1 0x287e5478a989413 0xf2613c83c91455 0x16ac2d9821103f5)))))) (q (q (q (q (q (w 0x28be2648a949443 0x1a7e2f8869f0bcd 0x287a53fc3f90b61 0xf442d94a8d9576) (w 0x11541f681849533 0xf2c1da43ed88b2 0x2a7e1e88a20953b 0x160e53b8ab10b05)) (q (w 0x1adc35a843d0ad9 0x29e44d48af4955b 0x138c4c749a987a2 0xf442d84ab18992) (w 0x7c01085b2956b 0x13a41e58a1e803f 0x27ae22d89ea8043 0xc9a50fc5c10b59))) (q (q (w 0x71a14cc2990692 0x173431841c78462 0x14845d1849c8693 0xce419785f10d6e) (w 0x2aee33386510ca6 0x222e425888b0d41 0x194c32880bd1576 0xcd41564abb8cce)) (q (w 0x1ad421882c30bde 0x2aea2f7c6090d66 0x194405e85ef0d9a 0x186a2f7c6670ca6) (w 0xc640f282130c72 0xed44b083f90d42 0xdd42f485f1181a 0x17bc44583390546)))) (q (q (q (w 0x1b343298651017a 0x17a421985f09117 0x254c0318ace9577 0x1f9c462884111b6) (w 0x2e1c4234abd9202 0x2b2623382790f92 0x2ba6564868f0fb9 0x1f6c4838279094d)) (q (w 0x119c3e44ae995d2 0x2bbe45b87d5105e 0x2ba444e8ac90fa5 0x63455e8aef13e6) (w 0x2542c5811f157b 0x1e541f9850d0a56 0xe1c2d983b707ae 0x8cc59e801f03ee))) (q (q (w 0x79c10e829703b2 0x2f419c82ad03d2 0x288427183d887e7 0x2b26002822f0efa) (w 0xa5c1f98abd0239 0xedc162884b043a 0x25459e83d7004a 0x47c00f825b0036)) (q (w 0x7dc2d987950a56 0x7a4119838703b2 0xde405e8339055a 0x18142e88ac90466) (w 0x10f421c84330882 0xab40f481e7075e 0x16d405e8abb0672 0x18dc2d985d0803f))))) (q (q (q (q (w 0x8cc271825b04ca 0x104c20b842f093a 0x7a4350801f0bce 0xce4156884b03ce) (w 0x17bc44583af1576 0x1b343298651017a 0xb162338626803f 0x1f5a0fec46303f9)) (q (w 0xfce4698831033e 0x17a22e8c5490af9 0x1a3c48446278c0e 0xdfc00c488b9142) (w 0x186c1d9849c957b 0x12c39885e70a56 0x18dc4554ac9809e 0x1c8a574c45b08ce))) (q (q (w 0x2bbe0078009001a 0x24006800f10a9 0x186621c861890ab 0xf6257ec6330c72) (w 0x16442d94aff94ae 0x2c2e2c885ac9603 0x2402586c4cb0965 0x209a587c46508da)) (q (w 0x18e2589c5370a72 0x1dfc0f54b158912 0xffc2254b198d96 0x2ca61ff844c963f) (w 0x24a24dcc4af1371 0x2c4e589881b0a92 0x185a595c6670d69 0x196c4b54617887a)))) (q (q (q (w 0xebc1d8857292d7 0x28f65898a3c965b 0x1ada589c5f5107d 0xed230bc6b50c2e) (w 0x2bba242c4850916 0x9ec577448b849a 0x27ec2b64b2f84fa 0x13542b3843713c6)) (q (w 0x2cde1d984909667 0x2f9259dc4630afd 0x298259fc3b10912 0x1ae259cc6031672) (w 0x18ca599c6b51666 0x1340a84b418b82 0x19d41ad86b49687 0x144c267856c86b7))) (q (q (w 0x20ea289c1550aee 0x20e4406851313c6 0x18e42e689fb0ace 0x144e1ad829d087a) (w 0x20c40d889730af9 0x3034173830f0fe2 0x25ce29886750d42 0x18ac4b981891075)) (q (w 0x10f4543851304de 0x2aa20c4c29d06b6 0x1a8214eca870b9e 0x173c543829d0236) (w 0x272401485808237 0x1fc40d883910e5a 0xc5c109833f1062 0x1a8435b82e7062a))))))) (q (q (q (q (q (q (w 0xdf441640298b9e 0xa433388430d12 0x120c0fc40298236 0x46c014883b1536) (w 0x210c344882c8053 0x6240148aee853b 0x6264148a9a8053 0x183c5d1868b106d)) (q (w 0x170441e869b0d66 0x20c4527852486b7 0xed430786b506ca 0x2a1c2678839101a) (w 0x20ec1ad89fb0ace 0x173434d8aef0312 0xa6014882f0b9e 0x20ec31c826f12e5))) (q (q (w 0x18c4543860f1536 0x46c5774189950e 0x20aa08dc0290312 0xd6e31c8189965e) (w 0x1dd43978c110721 0x1a82289c1b10b02 0xcfc2898831062a 0x1fc441d86730d6e)) (q (w 0x183c6068a9b076a 0xfd422d81890c66 0x46c0148aef06b6 0x1adc16486a08313) (w 0xa408d81890cea 0x46e1ff88388053 0xed20c4c3ff0a39 0x170441e435b891a)))) (q (q (q (w 0x2f45d187848a27 0x14962f184330ca6 0x20e2339c3831055 0xfbc4bd47858a6e) (w 0x2c34f482987f2 0x7c60f881ef055a 0x19643358b3115de 0x1c8a4b9c5910ca2)) (q (w 0x293e05e864d1592 0x2bbc554c1ef1055 0x293c329866b1593 0x18342c88abb12e6) (w 0xed4207845f0c12 0x293c3294b2f8e72 0x2cbc2d64a4f8ca2 0x117c3048a4f0d36))) (q (q (w 0x1ce41da833d081e 0xf1c1ea83d10b22 0x1c8c2078a6a949f 0x293c126822b08be) (w 0x1c8a527c3c707aa 0x2aec20e83b50952 0xf542c88a4f0be2 0x17242d64a4f878e)) (q (w 0x18344b98aef14d7 0xed455d840f08be 0x293c32886690cd6 0x18361e383d50b22) (w 0x17c4527c22f1055 0x17140f885ac965f 0x1d441268b3115de 0x7c62c8845f0be2))))) (q (q (q (q (w 0x95c12a81711019 0x211c2f9861b1732 0x89c2ea8bfc84af 0x18345004b4583ca) (w 0xaa4503460d87a2 0x18dc1278aee968f 0x8ca5a6c5c50d72 0x17545a8c1e50706)) (q (w 0x127433782ad169a 0xecc2178795170a 0x2dc42f28bc10842 0x2d1c39183cf07ae) (w 0x1e562c8860d009e 0x2d3657782271055 0x194433882ad16a2 0x1e5420983b5094a))) (q (q (w 0x16445a38723079e 0x12ca19cc339009e 0x1c8a3cac3d9000e 0x1e525a3c3d7095e) (w 0x1c8a5a8c3b50826 0xebc1e78b7b0962 0x19645368b4716a2 0x16442f2804f0672)) (q (w 0x107c39143398c1a 0x2b225a9cbe10962 0x19645c282c70c16 0xf3c52b8b530ca2) (w 0x17a430683b10796 0x2b262c883391576 0x2e405a802107b1 0x189c2ea4021800e)))) (q (q (q (w 0xf5c0f98b7103ca 0x19c433680210e46 0x183420f84a50ca2 0x2b241da8a6d0bd2) (w 0x862c883391576 0x20bc1bf82a717f9 0x2bbc31385d504ae 0xed45368a3b0bd2)) (q (w 0x16b20f9c5911576 0x79430d85c51552 0x194433884d703e6 0x1341ec84a30976) (w 0x8441c8421000a 0x17a455d8ac9076a 0x18342c883fd0672 0x194433881f08043))) (q (q (w 0xecc53684a30976 0x8459741f18b22 0x30545c241f38b22 0x16441eb8b4703e2) (w 0x7cc500802108be 0x841e58a008043 0x117c2e4848a8043 0xed45a88b711576)) (q (w 0x18342c88b4707de 0x7c6010866b0cd2 0x17242d6802712e5 0x164422f824d15de) (w 0x2cc411941f38042 0x17242d6802703de 0x95e010859115de 0x257440687ad0e9d)))))) (q (q (q (q (q (w 0x2e4058883b02e2 0xedc1ec872309e6 0xab219cc297106a 0x20bc19c80070ce6) (w 0x210412b824b0452 0x10cc21a88390e32 0xff4209842f0862 0x18341da8abb03e6)) (q (w 0x1964010866b0cd2 0x1a3c41641f38b22 0xf3c41b87230552 0x7c432c81f30796) (w 0x7a0f8c8470b22 0x16440f9c6530542 0x1a7c39c8b508453 0x194c05e82ad0706))) (q (q (w 0x7a12bc5910ca2 0xf3c1148257054e 0x194c5a380bd0e46 0x18342c881f10ca2) (w 0x26cc50841f18042 0xa845b58aef0c16 0x164433385ef0ca6 0x107c29286508453)) (q (w 0x7c411585e90be2 0x95e2c880210452 0xed452b81f51055 0x8ac55d82570cd2) (w 0x7c41508b6b15de 0x95e2c880210452 0x2cc455d83ef0769 0x1644334866b055a)))) (q (q (q (w 0x8a40f8800b000a 0x95c00f82570042 0x2d4a12bc0210b22 0x17c455d83b50796) (w 0x8a40f880050c1a 0x95c53686590042 0x8a40f88a4f0b22 0x170c1da40218042)) (q (w 0xebc3a841f18c0a 0x19ac33781f10baa 0x2bbc150865314da 0x8bc115845f1442) (w 0x16cc1088005009e 0x8ae010897b0b22 0x8cc05e81f70e45 0x19ac15186510ca6))) (q (q (w 0x7d41be823284af 0x16cc0f48257140e 0x2d3411580210b22 0x25ec2c885b30422) (w 0xa84503422b8042 0x2bbc337865304af 0x16cc10882290c16 0x8ac2f4802112f6)) (q (w 0xdfc15642298b22 0xa8641581e903ea 0x17541d8867b0ca6 0x844bd85b30422) (w 0x8a455d861b03d2 0xa8e2c8822b0bd2 0x171c1da82a114d9 0x16cc4bd861b0546))))) (q (q (q (q (w 0x8ac55d85e90042 0x29b2114c2290b22 0x189c0f88aef04ae 0x16cc10882290b82) (w 0x8ac2f4802112f6 0xa9453642298b22 0x84431381f115de 0x17a4010897b0b66)) (q (w 0x7c611485910456 0x95e1d8866905b9 0x95c5c285c70769 0xa943288aef0c16) (w 0x25ec2d98211017a 0x8ac55d85e90042 0x8a60f882290b22 0x95e577860b0cf5))) (q (q (w 0x95c0f4866f0c35 0x194c53683b50b8e 0x17a455d81f10452 0x25ec2d982110456) (w 0x1152010c5910042 0x1aea0f8c47f00ee 0xaba108c56706de 0x8a6163864d017a)) (q (w 0x8ae24b8b57046d 0x144a12bc3af15c9 0xa864168a070d1a 0x2bf2151c0211085) (w 0x63c28b42a78b9e 0xdf41c2882e855f 0x1f3c0d9883a8673 0xa142d143cf934e)))) (q (q (q (w 0x182435c43d98516 0x22ac231889c8917 0xa0c14485a289af 0xa262a889ba8507) (w 0x144e2c584eb08ed 0x2a4228bc37910f1 0x2a1c59986b70872 0x13c42a5452587ea)) (q (w 0x39c076884e8c1b 0xebc1d9850c81db 0x19c6272886e8c4f 0x224a339c3770a2d) (w 0xf3c1f943038606 0x3b607780ec879f 0xd22077c00f0f5d 0xfd407b434988f2))) (q (q (w 0xaf62ce82bc81ef 0xa9a1c7c1ab071d 0xebc4d542a783ca 0xfde0d883f687e7) (w 0x54223cc01d16bd 0x2c5235dc005000e 0x16445b747238502 0x10641f647ad92f6)) (q (w 0x9c2d388888f5f 0x20ae1ff8b98804f 0x29ca210c42f0841 0x22263b5886f93fa) (w 0x17562d68a570ba9 0x17a42f3804f0465 0x21604285be9127 0x23e24b9c2cf0d41))))))))) (q (q (q (q (q (q (q (q (w 0x186a4bdc7e108ce 0x424d3c5e91576 0x26ae004800d001e 0x147a4d9caff0b65) (w 0xffc2f04a4f87fe 0x18c42208b929553 0x2b2605981028883 0x772577c5631525)) (q (w 0x2bfe004800d001e 0x1942597c00f03ad 0x222459d4b318956 0x2d1e06a86c89113) (w 0x1e76539879d14ed 0x2a1627483ef1509 0x25ae28d896b0d51 0x20fa5a6c41916b1))) (q (q (w 0x2bfa5a8c8430042 0x1ada5a9c3010612 0x240ec4ad595aa 0x1abc3194b55801e) (w 0x149431c4b578d42 0x2d7e14585cf16b3 0x4361bc810d16b1 0x1ad635a862b0d41)) (q (w 0x4325acc1211035 0x2d7c1bc8c1b0d6a 0x1b4a086c10d050a 0xd941b486b586f2) (w 0x199c35046d3821a 0x23e41ff891a96bf 0x2d660998b5896c3 0x1b4c14585cf16ad)))) (q (q (q (w 0xffc566410d821a 0xc3c30886b48517 0x1ad2369c10d062a 0x1ad60868315061e) (w 0x434319869d0609 0x1b4c35a8369050a 0xc163468942821b 0x1a7607180d70ff9)) (q (w 0x34007800910c1 0x4a4099880c8d6b 0x1fd406c889e8da7 0x2ca444e49438d3a) (w 0x66c3f04b579152 0x243b34b63832e 0x18e25b2c00d001e 0x12ac5464b678902))) (q (q (w 0x29d41fc898096d3 0x29ea5b5c4ab0a52 0x4841574b6d88ee 0xbb40cc839096df) (w 0x199438987aa96e7 0x2452389c2b5053e 0xa4a5bcc6890d1e 0x158c57242938426)) (q (w 0x2dfe27a881916fb 0x292c5c1c00b0559 0x278c33786b9066a 0x147219acb850cb2) (w 0x259436d4b8780f2 0x2e36298816e9717 0xaf2234c4690bf5 0xe442a385450572))))) (q (q (q (q (w 0x17ee2fa8a730d4e 0x2e462a385450e75 0x2c625cdc41f0be1 0x2dd232ec65d0cc6) (w 0x26c43bf466383ee 0x18fc23584989633 0x1a9c53b85470a8a 0x1cac4fe8a3914e6)) (q (w 0x160224cc3930e4e 0x17d424c446b88d6 0x18fe02981688933 0x1a345bc8591121d) (w 0x29962588a6496eb 0x2062038c0711485 0x14dc2a489090392 0x10643dc4ba18a62))) (q (q (w 0x2ea659e89c4974f 0x2dda5d5c4191679 0x1af25d6c7870d2e 0x17043504baf825e) (w 0x227c5ba86529767 0x7bc5354bb79222 0x243a5dcc59114d7 0x21645dc8bbb8d1a)) (q (w 0x227c5db89a50cd6 0x227c5bc8911044e 0x2d041268afc844f 0x28762cf8913143a) (w 0x1324286831110b1 0x2ecc13e827b0bfa 0x115a5dbc913143a 0x2ef623e86390b4a)))) (q (q (q (w 0x27243de846b0bf5 0x1e3c3c68a410e5e 0x2edc2fdc5f50bba 0x1a8c47285770342) (w 0x28725dbc5d7043a 0x6fc4dd4bc384b6 0x48429889091032 0x29cc3fe811f0266)) (q (w 0x1b443de8b730656 0x17743c78a410e5e 0x2edc4858bc30bea 0x16342c989a50d06) (w 0x1a8c44f86530caa 0x87441b88cf068e 0x18f445c82270bae 0x9f413d88589377))) (q (q (w 0x26b250ec913143a 0x177416981eb1632 0x1b4452083270532 0x1a9c3e387bd0e5e) (w 0x19ac4878a1d0bea 0x26ec32d89a50d1a 0x1a8c44f8857121a 0x175c10e88cf068e)) (q (w 0x2de431e88b9044e 0x50c5d44227913e 0x24242988ba10a56 0x103c2f642998a6e) (w 0xed24ddc6050bbb 0x2aec5368a1d9052 0x227c3468b75121e 0x2de444f4b199222)))))) (q (q (q (q (q (w 0x115258ccb191753 0x21625dbc43304c6 0x1c6431c861304fa 0x2f1e13c87dc9787) (w 0x20645e4cbb115c9 0x2eec44f4bcb8fba 0x1c642198b929777 0x20642e086a30532)) (q (w 0x116c4bf42998a92 0x6845fa82991727 0x151429b8040979b 0x2b842fd846b0a8e) (w 0x11145e6891314e6 0x18f42eb890d11ca 0x11944bf40418342 0x170431c82810fba))) (q (q (w 0x118c4bf45fb9726 0x194a2fdc5fb1226 0x244c2c685f514a6 0x17ec47a8bcd0082) (w 0x1cb452089fd1392 0x269434187250e4e 0x227c48581a10722 0x2db44e24a538bae)) (q (w 0xff4298852b167a 0x29044fe8ae114e6 0x2db623b87250e4e 0x2db45b985070ff9) (w 0x19542c684a50962 0x2edc3184b6d8ca6 0x13f423e83b5162a 0x25ba5c9cb3f0b82)))) (q (q (q (w 0x146c16b85311696 0x25944c189d10652 0x6343d94b4b8266 0x1c943de839114e6) (w 0xf223d9c3471696 0x116c23f87dd033a 0x125c3d9890888ff 0x11fc1a3865516da)) (q (w 0x2dcc50287fc88ff 0x196c35387c70e5e 0x244c2fa847f1697 0xd1c351889f1726) (w 0x250a23fc9a50bae 0x18c4b2817f0a0e 0x26b43ee8725033a 0x13f458a826f0502))) (q (q (w 0x250c0bd4b6d8b82 0x14c4295811f0a0e 0x27f45708a7307fa 0x1c9439389651482) (w 0x2dfc3fe4b938722 0x6340cc81930b16 0x227c3d989091726 0x12123d9c9a5068e)) (q (w 0x116c1e487dd09fa 0x64c5e587fc96ff 0x1ecc5bf8199033a 0x19542c68497134a) (w 0x244c2fa8b4b0ca6 0x269423f88f516da 0x20dc1a3889f14a6 0xa6652c829888ff))))) (q (q (q (q (w 0x14b23d9c5c11785 0x116c4b08b07023e 0xa645f886490f66 0x19a43358c0d1212) (w 0x2fd45d985310a6e 0x26fa14cc1a10b82 0x263c02d8077178e 0x169428081fd11ea)) (q (w 0x68432986a10b6a 0x7ac2038ae08a5b 0x1dfc3a38b0908d2 0x9cc4d88039010a) (w 0x25bc0bf817b08d6 0x290451c89c90726 0x1f0c3e2872f0dee 0x196c35387c70f7a))) (q (q (w 0xa6448985f50a5a 0x243448581a105aa 0x18f42eb834710ae 0xbac17782e70b3e) (w 0x141c17687fd05d2 0x11fc4fb82ed0ffa 0x20dc467889f1776 0x227c1138b791632)) (q (w 0x2f2c48542279172 0x1ff40d0819d0326 0x9e416242998332 0x196453684b2858b) (w 0x1aac2ec851c880f 0x89e1c3822688d3 0x1222235c537157d 0x285c4b5447f89fa)))) (q (q (q (w 0xde4113452d93fa 0x29bc0b1898a844f 0x58e20c85f10c9e 0xbac17482711499) (w 0x5ec1c8839301ba 0x17c02e86cf0e4a 0xca4567871f1306 0xa24484464f868e)) (q (w 0x1f74327811f0266 0x215c48688e51792 0x1a342fd890e8f67 0x10424c891292d7) (w 0x23d40b18911179a 0x2694346890f12d6 0x2434472890b0d06 0x27f43928a41113e))) (q (q (w 0xe4c39689c90e4e 0xa52020c18d04de 0x243c0f381e91766 0x1a34156884b0452) (w 0x7040e48529134a 0x242440c80410aa2 0x47c0998121043a 0x1c944c18329064e)) (q (w 0xa5c44f826f0726 0x20dc4678347044e 0x2eca020c18d1172 0x2e84294884b0452) (w 0x58e45c85bd0a62 0x15fc1148ba1133d 0x24444e48b75003e 0x11b41c983c90e5a))))))) (q (q (q (q (q (q (w 0x243c0b1891304f2 0x4cc48489a50d1a 0x242c3ee864f023e 0x243447281bf037a) (w 0x89c14b889f10ae 0xa560c688b9068e 0x16c0f6821d04d9 0x260c0bf82d9064e)) (q (w 0x2dcc39289650e2a 0x227c3fe894305da 0x242a16cc34703db 0xe444fb85d10a0e) (w 0x1c7c4c189c90e4a 0xa5440c81210652 0xa5c0c6804105b2 0x20dc4678347044e))) (q (q (w 0x126457040419172 0xfb41fe84191222 0x23d40b182631226 0x2694346896b121e) (w 0x290444f890d11ca 0x242408f872d1392 0x1c944c183290266 0xa5c1a3826f0726)) (q (w 0x242a0b1c8b9044e 0x242440c81630512 0xca408f81330242 0x9bc1c987251306) (w 0x22e41a38227052e 0x1cb44e485fa82c7 0xe42144c3470726 0xa564b7872505aa)))) (q (q (q (w 0x4cc194846b1306 0x10e4606446b868e 0x12662e08b410c72 0x2dd400f822914dd) (w 0xa241e488f51222 0x243c4d2827908da 0xa5c23589090d1a 0x8a645c889f044e)) (q (w 0x5bc0b582cd0559 0x30342aa80570392 0x269411487dd0a12 0xa5c41b846b1212) (w 0x8a645c889f044e 0xb460680570121 0x193c4e287dd00de 0x239408f80b90286))) (q (q (w 0x227c45c8857121a 0xa2641b8227052e 0xa2411484991225 0x1a34487846b1212) (w 0x89c14b889f134a 0x20dc45c804102c6 0x1ecc41b4229919e 0x260c36782948513)) (q (w 0x242409983290e3e 0x27242e84295906e 0xb3609083290e3e 0x89c14b82291032) (w 0x22e441b88cf068e 0xe4428389f68453 0x48419489830e4a 0x8a448582891032))))) (q (q (q (q (w 0xd1c1138297113e 0x10445c8837119e 0x8a641b88cf0532 0x1ff40cc816305b1) (w 0xa5c45c80410452 0x2de441b88cf044e 0x9bc1c94041913e 0x1061c3804082c7)) (q (w 0x2f42113c34d0599 0x102114c1330a6e 0xdbc42c404186f2 0x1a0c48b428986da) (w 0x85c1098b5f059b 0x269216cc9190512 0x199c4d2446b8696 0x26922fdc6b70933))) (q (q (w 0x199c166464f9656 0x156c16c86b7059b 0x1c944b2896f1212 0x9bc1768919072a) (w 0x1c56018809885b3 0xff42f185db1221 0x24223d9c5f30b1a 0x212e08f81330a56)) (q (w 0x21664c182d70651 0x29043d9884b02f6 0xcfc1c8872512ca 0x227c24c86530d66) (w 0x164a487c837119e 0x172460689178c12 0x27dc5078b5f0696 0x243e144890f05ce)))) (q (q (q (w 0x4cc4b5c49715f5 0x159448486551216 0x243c298855b0d62 0xb5c4b746b1906e) (w 0x1952487c7650dee 0x243c28d84970932 0x2424099889f052a 0x195214ac8cf106e)) (q (w 0x1ab4327496b92d6 0x2424485813312d6 0x17ec298855b0aca 0x246441b88b90d62) (w 0xb6441b464f8082 0x1ecc35942d9913e 0x5ec42582cd0ca6 0xb3639289651482))) (q (q (w 0xb345b9833f0bf5 0x246444f87fd1286 0xb3645c8041106e 0x24244858abf12dd) (w 0x1ab6298855b0aca 0x22e43278943059a 0x10448c8837119e 0x259442c8af0859b)) (q (w 0xd1444f83930e4a 0x22e440c8121119e 0x1ac629c82368c9f 0x29842c98bb31349) (w 0x10cc4b888f48f67 0x1f742da8c0d03fa 0x244c4d2827916be 0xdc432782c90f66)))))) (q (q (q (q (q (w 0x194c35985f304aa 0x246446785fb1216 0x1abc235464f8082 0x10448c85fb0c9e) (w 0x11ae41b82cd1406 0xe44284c50913ed 0x242c14a89fb164a 0xa5629888cf068a)) (q (w 0x1d94368890f0651 0xa542a78909046e 0xd1444f8655092e 0x14c441b8121119e) (w 0x10448c846b0932 0xa5645c82cd1032 0xaba235c5250b15 0x2dca24cc12112ca))) (q (q (w 0x1ff41a284990e4a 0xa5446788371032 0xa5644f88b9059a 0xb1c35b42cd9752) (w 0x172448b44998586 0x2f45af8c0d0ca2 0xdb414482ad062e 0x2694333834b0d6e)) (q (w 0x10416689191752 0x1adc12a8aa28513 0x2ea44d186670696 0x10416689190512) (w 0xa6c14a89148513 0xa5644f88b9052e 0x20dc4a182d916f1 0x20dc0f6889f0ffa)))) (q (q (q (w 0x4843cc8b6e83db 0x20dc0f688190537 0x24620f6c89f0ffa 0x233c0f6833f0bf6) (w 0x22e402082950512 0xa260fb826c83db 0x7b644f81ed16f1 0x159448489851215)) (q (w 0xb3629888370ab6 0x1af216cc121148d 0x5f406e80e1006e 0x904362812115e2) (w 0x1c7c37486cf02be 0xe4417582e90652 0x215c48688e50726 0x48429888cf113e))) (q (q (w 0x20dc166881905b2 0xcb44ea8b5c806f 0x38435e803b007a 0x4cc0bd817d01ba) (w 0x6f424687148077 0x9d413b87dd1226 0x5f401d805b0d8a 0x4cc42b890d11ca)) (q (w 0x14241ca8abf04de 0x1594484890b164a 0xd0440c855b0ace 0x227c01b8343068a) (w 0xde2988837119e 0x1ab440c83450535 0x7b401b87fd1286 0x246444f88b9052a))))) (q (q (q (q (w 0xa6441b88cf0082 0x2f6a01bc8cf106e 0x13fc242403b89fa 0x199c35b403d8b16) (w 0xe4416983288083 0xde41c3803683db 0x28d421e83b4806f 0x4ac5d742418c6e)) (q (w 0xa6e2b18a9a852b 0xdc44142cd8b16 0xb662c885ee806f 0x16fa05ec0bd0559) (w 0x914312862307ce 0x180c31b4245847e 0x6e4247858a87cf 0x153e4a188368a13))) (q (q (w 0x18e2120c4cf0481 0x4cc29645bf88fa 0xe0c01b452d8a6e 0x27b429645ef9106) (w 0xffc5ae452d8266 0x92412885ec8bf7 0x18e430984b48c4b 0x121c1ad44b58c6e)) (q (w 0x27ba243c4b506b7 0x2a619583270152 0x2d7c02083f90acd 0x18063cb86008c27) (w 0x12362e1848d0c71 0xf215bc2a9056d 0xe1c441403d838a 0x249a0e2c299106e)))) (q (q (q (w 0x168a14cc9570a6e 0x2cd21aec35906ba 0x193e57d857d09ba 0x2d02356c5370d51) (w 0x22aa374c255049e 0x1f9a38ac8a70b82 0x1e5e58787db08c6 0x16c23ccc1231581)) (q (w 0x1a2c45347b38b92 0xfe428647db8d1e 0x1fd23eec6a1099e 0x1fe21cbca55072e) (w 0x1fc2178ca5505e2 0x36e26c894301b6 0x17723fec00d16a9 0x14e43cc45dd8c12))) (q (q (w 0x118c07f8b3a8f33 0x20661ff8af681ff 0x20de3f685370fbd 0x248a3c2c785108d) (w 0x193a425c8210246 0x4a440b464f8266 0x1a0c412485791ee 0x14dc43b48599022)) (q (w 0xb1e16380ee90ef 0x5aa441c133112d 0xb3c1b8489f80ae 0x171431c48b98d66) (w 0x1c6c39281ec91eb 0x24ba0f6c6ef12ca 0x1b8c09c490d96c2 0x2402055c0ab0d86)))))))) (q (q (q (q (q (q (w 0x5aa09cc8ff0bea 0x27e448c46c3950e 0x243e3ed8bba8dc7 0x245618b85c90d41) (w 0x34004800f0ef1 0x24660d58816922f 0x1a824b5c98d0e31 0x65440a49718cd6)) (q (w 0x268e29c8814930b 0x2b9a4e2c60f0e31 0x9243fe49d58a72 0x1a243bb4249842e) (w 0x168c004800d001e 0x1a2434288a68eef 0x27b418288ac93db 0x3bc0078406860b))) (q (q (w 0x249c34188a093df 0x7a41b2861693ef 0x280e077840693f3 0x294e458868312ad) (w 0x231a52ac19515e1 0x236a537c8970d06 0x1fe2551c8050362 0x1fc255fc1a10336)) (q (w 0x2542560c1a10362 0x200a587c8ab0d06 0x215258cc7f50d1a 0x2bfc501485586da) (w 0x2442e4a03801e 0x1fc2592c00f001a 0x1f2a0d7c19f035e 0x6be0d787cf0336)))) (q (q (q (w 0x2426484868b123d 0x2cd6489868112a1 0x4e648381390d55 0x2d2e46481331251) (w 0xe644ef84330c6d 0x2db621b856a96ab 0x2dbe460867f118d 0x7725bac3b30a21)) (q (w 0x1fa25bfc0fb0202 0x25025c9c90308ca 0x2459746858d0a 0xda439b4b2f801a) (w 0x13a41f785108e6f 0x2ea61e8898e9743 0x2aba5a7c433169d 0x17c25d7c02509ce))) (q (q (w 0x29cc4914bb783b2 0x250434589129777 0x247c33f89269787 0x36e16880da978f) (w 0x2122aec55d1635 0x75432e40858b32 0x16662cd860083ab 0x912113c195044d)) (q (w 0xcd432841df83be 0xcd6336855c848b 0x121a0eac59d03a9 0x6543cc4487850e) (w 0xd7e0d5835e8abb 0x1ff22cdc3b1166d 0x3645784601849a 0x1e6609488268cbb))))) (q (q (q (q (w 0x1fc258dc1970f99 0x63c4104af395e6 0x63c5784b379082 0x2bcc0c78b1a9797) (w 0x13fe27f8bda9637 0x3400781d71365 0x197441040098012 0x244c46288051082)) (q (w 0x3e59b8804801b 0xcaa32ec46d106d 0x97422a4837843a 0x2c9c11b425d8bda) (w 0x26ce4c189d10652 0x2cde25587711525 0x2e125e6c4ab0a4d 0x68c3e74bcf9476))) (q (q (w 0x68e58d8af3101a 0x15c2579c1290311 0x7644d34b1b833e 0x2afc5608830934f) (w 0x22cc0d887f69583 0x2f5e1c1801897ab 0x2c7a5efc67f128d 0x6f431f4be188c6)) (q (w 0x26164c288308c7f 0x19525cdc22f1735 0x6f40b44be78946 0x268e4d188d082d3) (w 0x26140d581a11019 0x23340d08834930b 0x2fae2ad852897d3 0x2fb646b81a11079)))) (q (q (q (w 0x2eb2023c04f008d 0x2fe629b8bf1868e 0x19fc46b8bf1128d 0x29642294bf196de) (w 0x30061c3801897f7 0x300e05c80bb0cb1 0x14b2603ca3b0ad5 0x2da2604c71b068e)) (q (w 0xdc435b4c0b81f6 0x103454d4c1195aa 0x30560cc87fa9827 0x305e2f686250465) (w 0x1c51784b71529 0xebc3048b8e896f 0x19b63368be6945f 0x19625c7c04908ad))) (q (q (w 0x149a5f3c2a9095e 0x6220acad7082a 0x8742f64c1986f2 0x307e2068a929837) (w 0x2bd206dc0db0a9d 0x1484398454f81a2 0x277c21883988a43 0x2e1406387309843)) (q (w 0x11c1194c239476 0x49409386bc984b 0xecc2528ad6824b 0x7740f189a6984f) (w 0x269e13c87d483c7 0x225a614c47115c9 0x179a615c7d30792 0x6944094c2d8872)))))) (q (q (q (q (q (w 0x1a0c4544c2f8fee 0xbc617888989863 0x253448381891251 0x1e663cc89289867) (w 0xcac4c187250721 0x2eee5dd8920986b 0x16743aa82030df9 0x127c515847b0472)) (q (w 0x30de1c886a9097e 0x233447085f51055 0x236c40a88d111b2 0x27f451487a89057) (w 0x1ea64b287250dde 0x1f360ce81930f99 0x23f261cc1330a35 0x2dba61dc9050cfe))) (q (q (w 0x122459f8adb0b9a 0x235a61ec5150abe 0x2db261fc8990d1a 0x5dc41d4b6d8b36) (w 0x228c497880116c2 0x2284346891e82ef 0x20045b1883a9883 0x2fa447c41af835e)) (q (w 0x24bc0d088d896c7 0xb5405281d297d3 0xca410182730566 0x1b44515839112de) (w 0x4e43e3872f0dee 0x23dc4668133068e 0x1f1e41a88fb1202 0xd1c5ae89d914e5)))) (q (q (q (w 0x246c4978b611076 0x20fa47dc8d31262 0x27f42344be997d2 0xea4392872713a2) (w 0x145417d8857186a 0x13c41a389050ff6 0x23dc46684f309ea 0x14c447c88ff120e)) (q (w 0x215e4e8818888d3 0x1d8c00c82810fad 0x1b4c1378a2b1062 0x209c1cf88e091ff) (w 0x1d9439786f711fe 0x23fe13786d30312 0x1d8c00c82810fbd 0x24a44688b590f52))) (q (q (w 0xa043f24c359072 0x23643d487630032 0x1b4c47f883f129a 0x13c41208515186a) (w 0x205a3d4c5310b0a 0x13c428a87fb034a 0x1f9647c88cd09ea 0x27443de8a73161d)) (q (w 0x1fe40c7883091ff 0xa0400c4c35902a 0x90428a81a31887 0x68e2c284f509e2) (w 0xf3c21b8c430481 0x68e26781a30ad6 0x2e1a2c2c1990fdd 0x30fa3f7c129069a))))) (q (q (q (q (w 0x202a5c3cb190362 0xbdc4ab8c4589f6 0xc942ef859905f2 0x274452083951866) (w 0x1da41a183410e5e 0x25342be87030eea 0x118c2c142f990ea 0xb7a192c2e111b6)) (q (w 0x21a449d84bf0bf2 0x29cc35686ab0406 0xb7e1a3847b0752 0x236c53985f510c9) (w 0xffc28c832505be 0x27443ba872f0312 0x1dac4fe87691482 0xd1c5dd42df8afa))) (q (q (w 0x2ed43e2432591a2 0x248c1928463097f 0x23345b182e08b07 0x16662bb890711ee) (w 0x234446c85fb1061 0x1da439789d11456 0x1f1a2fcc57d0eea 0x20c2356c90716c6)) (q (w 0xffc16f8b5d17f2 0xb7e2be876913a2 0xd1c19580a7186d 0x2364099896f1872) (w 0x27f416f883f10ce 0x1cbc37b86d113a2 0x15f43ba87690ed6 0x118c25f8a7285bf)))) (q (q (q (w 0x12fe1a381a11082 0x118c5ae89d30af5 0xffc25f88db1062 0x15dc2c182df17d2) (w 0x12fe618894a85bf 0x164421e8a3b0ae5 0x306447045839782 0x2dcc06b89688f8b)) (q (w 0xebc1d8856a8f8f 0x23e45d6890490cb 0x1bbc3b187ea90cf 0x219c5068c09175a) (w 0x282c4fb8133068e 0x2d72433c3cf140e 0xa844e88c09121a 0x30fc51587250e4e))) (q (q (w 0x18dc1378c41079e 0x164c51d856b087a 0x14c456d88670182 0x10f460342a196da) (w 0x1d8a433cbc10b22 0x2262486c465138e 0x235c346896997ae 0x274e1c188a0938f)) (q (w 0x30e23e0c4370f81 0x2f3a5b6c13300f2 0x18943e04bbb8b1a 0x2f5c4584bcf8862) (w 0x219c5f4c9470d1a 0x17f3 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,69823804974949733592563880),(6,5801363422547628973613459480379424),(7,8855148809893817745441),(8,1116972981198831736),(10,133605763907758),(12,174),(15,9187577560622870315190),(16,1094503917570736158),(19,128106460790951),(20,9335174030106943537182),(25,900811744359817350),(27,117660227911766),(29,1121528813467697312),(30,123709823328401),(32,1139547611231649980),(35,114363102224523),(56,1040445877024596103),(60,1562782060006162458),(65,76473708765686172778922184),(66,297137347494716228791800496162),(67,1878069771875614780),(84,52174511276858908223245567086349860904),(85,1683603422718953213516427619811334),(87,8117414157133615882380),(94,950361788171845811),(96,76171514199766513923891408),(99,121510196502728),(109,7896026205551489114135),(118,716156463526002742),(119,98968060395688),(121,1139547611231641815),(123,1139543211507310793),(127,34155991763780352463994912),(134,139104932995265),(140,851282596369686674),(141,8043492043707663343646),(146,117570471193471488559898630),(156,940910601039015841510602686524),(176,4169432588349140631569),(177,1441249191900184608),(180,56825306493165181198278796),(182,138554908754100),(187,2609492117454485580598184480279985158177120288),(192,1950094376806318112),(193,139104597410001),(194,986403230916870298),(196,12765628834750780792858),(209,623994625734906223465709420577),(215,1008893188151312417),(221,120960977158219),(226,117653516066849),(227,1139547610023583904),(228,1094495670428213395),(233,282280554095039643588122443794),(234,37783396502000237560561704),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(239,111234457600773039487164461),(240,14905419600110310195234),(241,9298240006262598221958),(245,194621209362531),(246,86742825904327642453377050),(248,1013423729169260689),(249,9187577560622870315189),(252,9335174030110165172429),(253,819750800968704134),(254,4169450606599229530144),(255,1035927981128999046),(259,8892375600151817486536),(263,111225787599529900205940815),(264,9335151509361906786461),(266,62871485144761566481203340),(273,1342104577746755594),(274,1342130966025822218),(275,4612122900030191558685),(276,309514329630138465305336471574),(277,15828256725347812728861),(278,1062978718233223343),(280,136904298864847),(281,837765199746654346),(282,1053944578930204810),(283,12765561280206010277917),(286,7383693401798483610300883088785451),(288,132505983910064),(290,337600488073151205944757994323604841808043),(292,128105185681579),(299,15101141145),(302,71335294263840300300902575),(304,100067437764751),(321,7121262966551994310710),(324,8523188491806907154567),(325,264946977058585753522872246294),(327,1139539913509396685),(329,8855301948225745174700),(330,117570471193471488694116358),(332,9298276025712023183453),(333,136904298963101),(334,133053122068510),(335,11289920813158069854226),(336,188590986498657719147627371580813702338841358048927803),(337,1058472916629209118),(339,9298280541963685331113),(342,837769598330101906),(343,10551785325185745502233),(347,1094498968963309715),(350,297140974714950986839901093940),(354,13577312602188029632529),(355,134702188298408),(358,1121520016233332893),(364,9335174031210683621558),(366,74962367014719950362837190),(367,2676407964344470274395782121038172363422294075),(368,37782510941170765541015584),(369,8892371093253520957623),(376,9150449851754151936057),(380,1544930624696338729197707901610894539554600141220462592032),(385,869296444452053046),(386,16242229430),(397,1116998273120780461),(398,1116998273120780440),(399,267427390867211971266286649376),(401,136353335009462),(402,7707909931336695836263705259753531),(409,6715331001493094449206),(410,76473524289237686672859340),(411,9335115471767922434203),(412,12281397278),(414,1085496717980852429),(420,1121528814205788361),(421,1139547611231781084),(423,9335174031210750632136),(427,309519165923766794971811274812),(429,132505379938449),(430,6973711533059362496566),(431,563003284097794077),(435,7121294492848293650486),(455,563003284097728541),(459,1116992773347090489),(460,70730683825120790760251596),(462,9298244509318241714379),(463,11806208973588706623517),(464,309514329630138468605683433504),(468,11806479192865622130720),(469,1094503917571096746),(470,579421832554398342737652990090),(478,968387729405624455),(479,16617114724944771795730637837180223498),(481,827042477460455760500823244872),(484,309519165923712737481087778833),(487,1008911880251637793),(492,8892199938323725557814),(498,129207314849999),(499,1139543212648169648),(501,15200585535083281694728),(502,986402131404865678),(505,8486488679886492393677),(507,4464548965583463874585),(512,76473745663681218024734920),(513,76473745663681217957617864),(514,24181431311140196295327758),(515,8966135553199758000274),(516,12175328513094859710474),(517,827043686533867342118183862342),(522,8634067138824709456011),(528,981899631557959818),(544,9298244509318241714317),(547,132505111232621),(558,1121529913046376658),(559,1094504467595583690),(564,343043510258135009211875357728530833563680),(565,1139534415548350624),(567,1292568831210225696),(571,123709286916303),(572,118211594018951),(573,114859759342597481028821024),(575,136905372737745),(578,123709286916241),(579,1121528812594897041),(580,132506252378321),(581,1139539913106628796),(582,1085494517279621265),(586,1121529913046393045),(588,139102986346675),(590,9003105606939157643476),(591,12470512451469814947858),(595,37781330205425513064038426),(602,9187564032779745624237),(603,8929206034605582499975),(605,1139544311555875029),(607,136355146809450),(614,122407096840658888262115334),(619,8855364996965891448886),(621,9187573052624927908041),(639,1085491220019675289),(644,1085491220019667089),(645,1117024664487215302),(647,1044962122311327951),(649,1013430876867518624),(650,123709890822301),(651,12953501750),(656,76171182131347190670123219),(658,16980254908),(662,8458542304514273450104985848602655),(677,123709890977992),(679,1040449725517127703),(682,121510733349021),(686,436899193714614294),(688,12802603372845937917984),(691,139103053611165),(695,1135030266232520860),(696,1585329197751205905),(700,11806208973589042167833),(705,623995230714383414939600142492),(706,5756068733877083168796),(711,26296350451642499535708185),(713,15705358563),(714,16242262243),(715,436892596644823057),(716,5111707024244113344134342980886576),(717,1008923428546789520),(720,1139543210634641553),(721,819754099772031030),(724,209463475404832),(732,11806353092076122865689),(733,13577348635934797078569),(734,5050916748228279694518374927654944),(735,1085495068646301872),(741,1085496717980950733),(744,1585335794820972573),(745,9150670557827942711496),(746,9150666051479267508390),(750,1139539912234213546),(757,8670987641972487217325),(759,14362820694),(763,1044962120431968425),(764,318540520795497411495301108545329805262880),(765,104576031414278396255363103),(766,1135039612953878729),(767,13429788191944845393964),(768,130304208887976),(774,123709890978007),(777,9335174031207529119901),(779,9335151511563211866284),(780,1135037413930442924),(786,129206173704365),(787,123159665287320),(799,56825306493165181198278795),(800,8929215044004330725581),(802,1058462474557808840),(807,29319845736439718850330655),(814,76170370064718250629636177),(816,1044962121573015718),(817,1040455772629491847),(818,13724918087124272185396),(822,1139544310817661106),(824,14631461015),(825,1581110),(827,1044962120431968431),(828,127006881423459),(834,131956831314032),(840,15053083658781287170102),(846,963853886832238615),(847,8670987639222433071242),(854,2810220604971565293022556490985457727170003003),(856,12765583798204147130397),(858,1008905284121591904),(861,837756402579759239),(862,14351864145614343323654),(863,8486466158039661658246),(864,14499438098204019736582),(865,7711459685072970612876),(866,14315123789751604543522),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,16309305557),(871,3514655),(872,3547451),(873,711654509138894875),(874,3318029),(875,130306826453197),(878,3449113),(879,3514649),(880,3547417),(881,138552827887740),(883,3416349),(884,1121528813870096557),(885,3547421),(886,24181431311140196295327761),(890,136354475982944),(891,3547423),(892,14499591230488700059682),(893,14647165183078376472610),(894,14794739135668052885538),(895,100067302621214),(896,14757935753601934344246),(897,3579082717203525926944),(898,1139544860908806301),(899,100067302703158),(901,3350827),(902,3186995),(903,3219763),(905,36272091640008663909163026),(906,9187527987483609186358),(908,1121528814205984976),(909,3416379),(912,3121467),(913,8892375602350840471697),(919,3547457),(920,9298240006267967611082),(921,12215115830),(922,14462787848422581518390),(923,1139544861915488429),(924,133606435250389),(925,15052993570294320398402),(927,1040449725315375251),(928,3219811),(929,3285347),(930,3187019),(932,8671005660219488985293),(934,3481935),(936,76171292834334579537576138),(937,7637771781921882325046),(940,2892119),(941,3449175),(942,76473745650166570851860680),(943,1292583126337929242),(945,10551893412126692425745),(947,1035908187906162790),(952,1058469622188753101),(953,3285357),(955,1089971177462792360),(956,1080944184179867760),(957,76171182131347190535807180),(958,1058470171206344843),(960,1121523315976560841),(962,9298140884736309698590),(963,4612208489316651335712),(964,3416427),(965,3481963),(970,65894353330339971014918343),(971,1080977169931051089),(972,9298140883638609731611),(974,37783101309053563100954672),(975,12214255646),(976,139104060407989),(977,1040445877025063113),(978,819750800968704143),(980,2810221966101053266617281858028810904766210080),(982,73450914556265487358607560),(983,1058466322848104590),(984,16980476117),(985,1121523314097201318),(986,3449209),(987,11806208973589243494429),(988,120960977551507),(989,130306356682952),(991,1139544860908757149),(992,132505983885488),(994,16912449600),(995,19647258425742143007178777),(996,24181431293125797785845777),(998,702640711069343775),(1000,106115086336030),(1005,15436529751),(1006,75264635291046463315312792),(1010,66801084561507039807389729),(1015,37782326473734976247775261),(1017,100059853537310),(1022,98967590625448),(1031,1044962122311000233),(1036,104576695564622343550132250),(1044,133606435250377),(1045,5111761502069282085085689812615227),(1051,1414224295265525786),(1060,936862535235526815),(1061,8855419025868774957083),(1063,819735405792378934),(1066,76471642491624498616574016),(1067,15237492540627860709402),(1068,136351656935452),(1070,981864992377716826),(1072,1008886590141939808),(1074,1135030266232520905),(1075,623995230714383416589069009102),(1077,34156139261156903793066016),(1079,15385147569556775731260),(1081,11584848044704326213661),(1083,76167713706561583562072155),(1085,70730204160228680669446282),(1088,3579082731498653696032),(1089,6863008500583537827867),(1091,139102986313901),(1092,309519165923789313519502458912),(1093,119861130215514),(1094,1044962121035858055),(1095,601707171482019217629267410998),(1097,8707921672960638042284),(1098,1040448076048335047),(1103,66498483964537087903039633),(1116,626468994619191869697254850716),(1146,1085494517749383337),(1149,326709956706777189055988631770224998973499),(1151,859205349520126897028248338492),(1156,126458468679770),(1158,29319845682366284873023505),(1159,15436791990),(1162,1121530463137374361),(1163,1080962878159519856),(1164,7600761173241754034209),(1170,1058470721632542810),(1185,963870386016215063),(1186,16644882614),(1196,76473081472792229632860314),(1197,313091682872998208164800610350533086134406),(1198,12322934001327489499206),(1199,827018908498896205596313862214),(1200,14228791499),(1201,113813011112078),(1202,3383583),(1203,2629919),(1204,12885426230),(1205,5050916749743348250800121921994896),(1206,1292568831210160160),(1207,10551947470165694996502),(1208,1121529913448792245),(1209,1121523863249158325),(1210,1292568830941724704),(1211,76473450479738995181469900),(1212,8264979067335235330075),(1213,8265069165717538734161),(1214,14430077081),(1215,1585320400517603359),(1216,14832722120),(1217,3383611),(1218,864778000343506977),(1219,8855148803293056737310),(1220,3579082717203458818077),(1221,1058466873409683663),(1222,8265082710607321956496),(1223,116562125701262),(1224,98416425255046),(1225,116562259992721),(1226,8855139778499468304443),(1227,1585329197751148561),(1228,16644882646),(1229,10551947470165694996494),(1230,86441775180659589822799886),(1231,8966135548799832473746),(1232,16644489303),(1233,8043645193034236928064),(1234,16644751542),(1235,6862837375893064073265),(1236,1040449725315334286),(1237,1116991675178483832),(1238,11806479192865622130736),(1239,10551974489564368805902),(1240,123616834470152191827386402),(1241,8377239354492949303023205873852442),(1242,1445688469694529562),(1243,1139543212648366288),(1244,73450730012249808406995078),(1245,1085496716705767594),(1246,1139547611231568050),(1247,19647258394216945615552526),(1248,37782916796570231252451357),(1249,1094498968963571890),(1250,9335174030110903369933),(1251,15436611648),(1252,3514721),(1253,2892097),(1254,1445708812874547232),(1255,3121473),(1256,3383643),(1257,119858512216118),(1258,104576031436796394391986205),(1259,9187564043225576104141),(1260,3121499),(1261,9335151511563212128460),(1262,1013431426891784399),(1263,1040449725382910154),(1264,1139534414675706009),(1265,139103322218696),(1266,990912328437964954),(1267,1094498968963571893),(1268,2028448957264014187361744988487686),(1269,113808983597131),(1270,15436529779),(1271,73450582451812417672675496),(1272,136353267761230),(1273,117660630564928),(1274,117659959279646),(1275,136354073067610),(1276,9335151511563211907253),(1277,139103053766856),(1278,3416445),(1279,14315123807345938333762),(1280,136353804435486),(1281,8966099522201434030248),(1282,15100985497),(1283,136351656951838),(1284,73450582456316567458594962),(1285,136352328237120),(1286,136354475720800),(1287,1139547611231699122),(1288,1094504467595583658),(1289,3383631),(1290,2892111),(1291,3416411),(1292,2744607),(1293,136355885326525),(1294,1094503917571178700),(1295,1121528813870399654),(1296,8523413684433464967302),(1297,1085494517078286505),(1298,990912328639307915),(1299,1044962120432017583),(1300,1134992872366907451),(1301,11806479192865622065184),(1302,19647110820264355939139598),(1303,1139544861915750605),(1304,66196252509633430609363084),(1305,132505111175335),(1306,16174882992),(1307,8855446075509857976462),(1308,3481969),(1309,133605831188693),(1310,1135030266030686301),(1311,129206173802669),(1312,3383659),(1313,1040445877024571527),(1314,9335169527061703000269),(1315,1445688469694595098),(1316,19647258443769736931311642),(1317,851278747542053002),(1318,2028404384168011861222355525255174),(1319,12765628834200420999194),(1320,936862532081139847),(1321,138555109589116),(1322,10551974491763392094230),(1323,127008761258150),(1324,132505379938511),(1325,1711498158918238268),(1326,1058466322848465038),(1327,1139543212648317098),(1328,1139544862318485724),(1329,1139531116342493384),(1330,1094495670428459155),(1331,139102985756733),(1332,1085497268072218825),(1333,1121523315976298665),(1334,133605831123122),(1335,136351925583930),(1336,34155069322960886986653713),(1337,14020088508102268911676),(1338,1094495120404332698),(1339,13577366650333239574576),(1340,1040449725315760270),(1341,114363102093451),(1342,136905573728361),(1343,127007083511974),(1344,7084252354570109820987),(1345,118211594215559),(1346,995413729243398294),(1347,1810641),(1348,936862535503962271),(1349,1085485721589465289),(1350,986406529988247702),(1351,120410617782426),(1352,16443343048),(1353,15101255884),(1354,968389382498336903),(1355,1013430876397363357),(1356,1040455773166624934),(1357,16711950540),(1358,1040449725651321031),(1359,69823804979453883109982342),(1360,23879015370781403396653070),(1361,8855301930079440609313),(1362,123709823721632),(1363,139104060407869),(1364,13355924648408021327914),(1365,120960977641674),(1366,76473561110659443088392348),(1367,117661570228358),(1368,118211661652110),(1369,1139539913039519898),(1370,1044962121573064870),(1371,1094498968963555482),(1372,1058466322915647686),(1373,129207784546474),(1374,187),(1375,864774697848676383),(1376,864778000075071521),(1377,1058460275534569670),(1378,76171514199766512648708300),(1379,10551929440923711389721),(1380,6715326496793754263686),(1381,139104396075212),(1382,27808651491856696322809878),(1383,309504657042854804172140847118),(1384,127007620407462),(1385,1099011915513651410),(1386,139104597278893),(1387,8634067138824709456076),(1388,11806479192865420607517),(1389,9298244509318241820880),(1390,34155991687204313848217632),(1391,4169401060405050687502),(1392,13356005721448725102666),(1393,1121528813870252208),(1394,15101165721),(1395,104576031414278396255133725),(1396,71333338764784021524627473),(1397,157786428801056),(1398,3579028655864109285390),(1399,123709890945181),(1400,10551803340134145040406),(1401,104576031414278396255363101),(1402,1040449725517127830),(1403,12765709902292852490266),(1404,190771777732640),(1405,3579082731498653351962),(1406,9298244509318241452204),(1407,124806650757288),(1408,1094503917571063974),(1409,1099011914909311159),(1410,3579028681705518579744),(1411,3579028655864109285398),(1412,13577312604388730871887),(1413,1094503917638443174),(1414,995415378779332754),(1415,136355549462640),(1416,228704928890912),(1417,8633787863964255625246),(1418,1085495068646342832),(1419,240188175867049786649616834577),(1420,126456052252696),(1421,1585329197751197713),(1422,1562802403186180128),(1423,12322906976431257542726),(1424,14161641672),(1425,12765709898993713274909),(1426,981883686357368922),(1427,134156726722611),(1428,12322906976431257542670),(1429,1139547611231781052),(1430,1135028616763613340),(1431,98967590600871),(1432,1099011914909573335),(1433,1139540462124204220),(1434,136355549724784),(1435,1094503917168582871),(1436,1139543212648267957),(1437,12987016787981905813536),(1438,114363102478471),(1439,9298244509318174744777),(1440,1121528814205984944),(1441,7490215850328657715346),(1442,5030631863957386563715866889134251),(1443,1012654900665982928595003260938),(1444,1085494518957662409),(1445,9298140900131283918875),(1446,71032878391039350506381512),(1447,71637488870292356540752070),(1448,1040418382992457758),(1449,1121521114201645228),(1450,596757829619378413292138127536),(1451,827014676003959742973000204302),(1452,981870484633411611),(1453,29319808793396580555415574),(1454,12765561280205473407007),(1455,1139547611231748280),(1456,8265123242997524987979),(1457,8265069192108837552161),(1458,1035926881885814886),(1459,1085495067438088337),(1460,1094495120403939478),(1461,1094502817254269082),(1462,27808651527886044909617183),(1463,136354878406714),(1464,8560329705974331457736),(1465,11806208974138932191257),(1466,1117015866649149592),(1467,3579082717203525992480),(1468,16242098231),(1469,8707921672962785788108),(1470,123709890470041),(1471,1022435325195247754),(1472,1058466873409683661),(1473,837769598330101899),(1474,9298276039463033012434),(1475,8486367065100608348193),(1476,1139544312227045589),(1477,2351385),(1478,6936696433977169379421),(1479,936862535571259531),(1480,123315045737123898500644930),(1481,8929151952371149709393),(1482,1085495067505336465),(1483,1062978719844114637),(1484,4612172457219889520669),(1485,1058470171944280203),(1486,104576695564619044209549341),(1487,15680295474736128606282),(1488,74961665925842512922214550),(1489,16711868620),(1490,1630433372470599754),(1491,1058466873409659027),(1492,1040449725651345550),(1493,1058466322915647623),(1494,37783396411922745173442592),(1495,13826056343),(1496,123708816728209),(1497,1121530463808970936),(1498,235851754471504),(1499,8670987639219748421766),(1500,9187573052624927580329),(1501,9298276039462697451619),(1502,72846304049984285953097870),(1503,2744641),(1504,73450951463264434129682638),(1505,131956832125040),(1506,76171477315286115515269330),(1507,136354878668890),(1508,123705595469969),(1509,10551803339584254976022),(1510,1094495670428688586),(1511,1085496717645291693),(1512,29319845686869884500394006),(1513,139104396075209),(1514,7084387477404552478753),(1515,183),(1516,8929215044004330766538),(1517,1085491220020101280),(1518,777500098112323837167787278395),(1519,138553901154425),(1520,100949475383920686996774982),(1521,1085491220020125856),(1522,9298244509318174605513),(1523,1094498968694874259),(1524,16913318012),(1525,1139531116342124698),(1526,8486367051903113371681),(1527,1414224295265525810),(1528,5111781307900025510752596957823008),(1529,136904768422005),(1530,5050916748228279694518374927663136),(1531,262473513392650549699564290058),(1532,623995230714351889742208548988),(1533,1085484072322023622),(1534,8560329705972183711912),(1535,1139544862318362829),(1536,159),(1537,133605830647955),(1538,1139540462862180509),(1540,1032515439619671655611617468447),(1541,8966104026351018393747),(1542,16711778457),(1543,1139539913106604205),(1544,76473561092630749182853276),(1545,1121520016971915467),(1546,7600743148397011410975),(1547,71335294236807155986841738),(1548,193),(1549,129758144315435),(1550,7084346957107501006992),(1551,1013430327111704779),(1552,70730683838633239379574991),(1553,623996742166846378499186073800),(1554,7674777882052298899627),(1555,8966171583096624423118),(1556,123709085573273),(1557,30908242657111673064529238687224348704),(1558,1058470171273437386),(1559,6862891440529069260833),(1561,856730678146176996341057290266),(1562,7084261378817700397089),(1564,12765561280206010277919),(1565,136354878570574),(1566,623994626214553097877681578042),(1568,126458468417626),(1569,16174686353),(1570,1135044009724444696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb4194823b0449 0x23341a38138844b 0x1a0c1c2889c8477 0x1ab631e86ad120a) (w 0x281c25f88ff0bf5 0x23fe3b58b3a8bf7 0x62603c4af0559 0x247c6118a5703ea)) (q (w 0x249c49289f70cfe 0x83c1db867883eb 0x290451c8b1f0bb6 0x118c3de87c31426) (w 0x19e61ff8a730bea 0x1f0e47e868d1139 0x249649f868d1151 0x276653989d90311))) (q (q (w 0x1bbc296c71b0a59 0x2c4e5898840963f 0x22aa611c1c30599 0x1f4a618c9410d1a) (w 0x2f5c4504c378d1a 0x311e48f868d187f 0x312634683771141 0x312e0d08b1d16b9)) (q (w 0x11a2626c68d1161 0x68c3d444698fca 0x17ea0d1c57708d2 0x68c415834717ae) (w 0x11a427985311802 0x68a234c5770b06 0x1c9c4fe8325070a 0xbec0d28ad913ee)))) (q (q (q (w 0x249c3ff88d11036 0x13cc298858308d2 0x16120d1caef09ea 0x2f5c4a243258326) (w 0x30640d184f308d3 0x9bc60085988347 0x14c447c86ad0482 0x219c267856b086e)) (q (w 0xa041c445858346 0x30045eb83210542 0x15ac21b824110ce 0x23ea150c4cf0346) (w 0x166660082df85be 0x14c426c85850542 0xa860d188670c7a 0x211460481a11621))) (q (q (w 0x16a22c2c8df126a 0x23343fd823b0362 0x13ec060859911f2 0x14c426c88670542) (w 0x133c2b584370c7a 0x19fc496423b8346 0x166633f89408543 0x19fc49f45a986ae)) (q (w 0x19fc1a388d68bf7 0xd5a2d4c5fb0b52 0x254446f894b068e 0x30ec5e385d30b52) (w 0x16a62c98b85092e 0x20d45b18c091621 0x1ab61c289448bf7 0x2fb23d4c32117e1))))) (q (q (q (q (w 0x161415087a90cfe 0x7d2150c5310d5a 0x14c42d482a10ba6 0x15ac21e843710ca) (w 0x7d611d81a3099e 0x23e447b85fb1199 0x641c181768543 0x234c41d88010332)) (q (w 0x17e413782408b0b 0x14c415085851582 0x300415082df188e 0x10dc31e853109b2) (w 0x8ec0d184cf0ad6 0x2a2150c1f509f6 0x90c60d832705a6 0x27f41d486ab0406))) (q (q (w 0x1dac2ce872f0da2 0x15f438187870eea 0x2f5c45140a9868e 0x4cc0cc87c705a7) (w 0x234c41d8801068e 0x2a216fc4fb1236 0x271c2988431087a 0xa8460082df1582)) (q (w 0x18f411d81f509f6 0x306426781a30ad6 0x23dc23189228153 0x7d61ff8ae08347) (w 0x2744619858317bd 0xbec0d283910e4a 0x1e6441385311452 0x2bbc4ab880b0f8a)))) (q (q (q (w 0x8ee05484f309ea 0x2d72150c38514a5 0x211a16fc1a115f2 0x25341ff82df0542) (w 0x24a449b88e1120e 0xa844338bde8543 0x8ec054853112ae 0x194434d863a8543)) (q (w 0x30417c859304de 0xffc28c84970c3a 0x27444948907129a 0x202c0d8857d0ed2) (w 0x127a17cc53109f6 0x1d5c176810f0982 0x13a436488b101a2 0x25741db8017070a))) (q (q (w 0x125c17c895315be 0x4cc09a8519108e 0x253461983ff026e 0x23cc43a863d09b2) (w 0x1dd43708929120e 0x15f43b489d11426 0x14c427d880b0362 0x10f447082a117f2)) (q (w 0x24dc267856b084e 0x3064054823b150e 0x216457984be8153 0x216211dc9d113ee) (w 0x2162150ca0b073e 0xbe65068a0b0356 0x28321c2cbd713e1 0x64c41d439f97ae)))))) (q (q (q (q (q (w 0x13064c288d3103a 0x12322c2cbd713ed 0x2e94534448d8502 0x116c3c585671692) (w 0xffc0c48c4b0ec2 0x4cc2988a0b097e 0x16662cc89508b53 0x164421e84bb0ad9)) (q (w 0x17ee23485f99782 0x228a17ac2f50d89 0x1b4c194463b8d1a 0x1e6627889e28d5b) (w 0x15f43ba872f0541 0x90413784c1141a 0x2a1c29883870706 0x1ea648c88cc8543))) (q (q (w 0x27c42be823b0ed1 0xa8400c423b85f2 0xe7a150c0a90f32 0x2a415082f98aca) (w 0x27c42d48a068f8b 0x641c38383128a 0x161415080a90f8a 0x2a415085691596)) (q (w 0x2a43cc839e8543 0x8ee1c1823a873f 0x622d4c99511b5 0x1e64298839f0476) (w 0x2a43cc85fb0152 0xe7e51380188477 0xbe605482f90475 0x1b040f581d10bc1)))) (q (q (q (w 0x1cf409b81350e82 0xf0c0c483a3002e 0x284c4e88a4112ba 0x118c56f857b0ed2) (w 0x27c4587859f07fe 0xf7c5eb8945097e 0x18f429884d90a22 0x1594150897d099e)) (q (w 0xbe4054823b0ad2 0x14444148468802f 0x159400b897d099e 0x5e054823b0ad2) (w 0x247c00c8a2713ed 0x159c1fc83ef0cfe 0x2a411d8017124e 0x4d61cb8394802f))) (q (q (w 0x5da00bcc19002d 0xe0c1c383790982 0x4de27d84f30032 0xb0c1b8824f0481) (w 0xc8438c8593141e 0x10dc0548667155a 0x13cc267856d087a 0x118c5514177802e)) (q (w 0x8ee2be857b0f52 0x1b4c3568b270a35 0x1da44e887750da2 0x8ec00c83870543) (w 0x4dc27d817705f3 0x199c2678aad067e 0x14c4054801709e6 0x5de09489b2826f))))) (q (q (q (q (w 0x15b209bcc19026d 0x69c381826f0f82 0xcfc48d85311036 0x2a433384cf155a) (w 0x5c27d87ff09e6 0xbb461f43c391a2 0xfe63ba872f0b72 0xcfc29888d10afa)) (q (w 0x2a433384cf155a 0x13ec3ff881b034e 0x5c27981371236 0x1724624891e8a37) (w 0xda4592831516be 0x4dc28d810d13f2 0x199c27984cf155a 0x2a42b380a9002e))) (q (q (w 0x1c7a09bc01709ee 0xb0c19586550456 0x17b451f86b5043a 0xcfc33389b70b9e) (w 0x16dc1f5422b8252 0x42c39d84610776 0x24c41c983911362 0x57406180c50456)) (q (w 0x6944d987250dca 0x207449688d30252 0x23a442f88f91002 0x13ec33384f31256) (w 0x1e411b40c5867e 0x63438188150252 0x8cc034804b0316 0x2db4014825b0522)))) (q (q (q (w 0xb0c32a84970ce2 0x28fc1378aff043a 0xf9c2e785e70bda 0xcfc3338321136e) (w 0x13ec33380c505f2 0x8ea014cc19067e 0xcfc46883c307f2 0xa448d84fb0ffe)) (q (w 0x109c21b843d0862 0x199c2678aad0ada 0x14c405481370bf2 0x57203cc01709e6) (w 0x102c06183c1024a 0x1e443c987450df6 0x2c2407f82430bfe 0x1bac5098a390b6a))) (q (q (w 0x1dd43b4876f16be 0x118c59d8201062a 0x1cdc1b28923164a 0x247c0d38079021a) (w 0x23dc48d87ff1036 0xa4473891d10b6 0x10dc21e8431067e 0x17e42b68aad084e)) (q (w 0x13cc26786a30a62 0x5c27d80a90cce 0x13dc2b381370bae 0xce200bc0a9002e) (w 0x1c9444b89d115ce 0xbec2988ad90d06 0x1e61bf80148053 0x22cc3fb8c2f0051))))))) (q (q (q (q (q (q (w 0x230c4648813118e 0x5c27a8079116e 0x2032014c56f165a 0x30d419287f1034a) (w 0x1e659680788153 0xa42c1801716dd 0x30c11680148187 0x13ac2b9843d0862)) (q (w 0x56596856f0052 0x5c45d80790add 0x15bc2798c19002a 0xa62328b16802b) (w 0xed203cc37f1175 0x30e2af8563167e 0x62401c80610155 0x284c4e8844d0a32))) (q (q (w 0xffc232857f0ed2 0x231c3e08ba28073 0xa041c188970d06 0xe1c41780290faa) (w 0xffc06188bd0a62 0xe1c41740619186 0x22cc45e80610342 0x5c00a80c3116e)) (q (w 0x6400b807906fe 0x6cc014803880c3 0x22f43e082810faa 0x22cc1ff8c3d0ad6) (w 0x214445b88c3116a 0x540aa80170a62 0xdfc03085931476 0xdfc44240398032)))) (q (q (q (w 0x5c01c80619176 0x18ec49640399832 0x1a942dd81d480f3 0x28e43c587bd03ea) (w 0x14641a9876113a2 0x2ae2fa83ff06ae 0x3162318bb50f19 0x22f40628bbb03e9)) (q (w 0x231c055849715de 0x230c46488b3118a 0xdfc2cf8531116e 0x5c00a80390032) (w 0x2cec1c68a76802b 0x1e3452089c90f36 0x215c3cd40ab88c6 0x26c41118a77007e))) (q (q (w 0x177c0f5877f0e16 0xd4c1a880ab15c2 0xffc33c85f508c6 0x232445988c5117a) (w 0x214445b88c3117e 0x7bc3d940ab8b3e 0xf5c0fb85b2818b 0x14c41bf80aa81ff)) (q (w 0x13cc01c80170c7a 0x5c0308019002a 0x3d428840159832 0xa60cf80288073) (w 0xe0c030c68d112d 0x5c55e88c10032 0xe0c5374015802a 0x42e00c80170157))))) (q (q (q (q (w 0x49621e84310459 0x42e00c837f0215 0x5c030c0611181 0x5560ce8762826f) (w 0x4da085c4f30215 0x4de085801510ce 0x15ac09b81250031 0x2f5c0858015099e)) (q (w 0x20bc57c89d4802b 0x1a344604125870e 0x6ac0928018826f 0x22f445d85311026) (w 0x15a45d141259166 0x22dc00a8a6f024a 0x306400b88c30216 0x49600b8a6e8217))) (q (q (w 0x42c09282d9026d 0x2af400a8017112e 0x5e13c8a2c802b 0xdfc43c410b80c6) (w 0x20340d487ce824b 0x24d40d08844826f 0x228c0d0882c8367 0x46e08d883e83ab)) (q (w 0x7f200acbd70029 0x1f3409b41f58b6a 0x1a0c3448954826f 0x22b433e88ae8403) (w 0x18440b642238402 0x22420b6cb411766 0x20b2115c8dd06f2 0x1fba06dc94301b6)))) (q (q (q (w 0xa1425a422d8a86 0x127433589ee846f 0x181c31286368477 0xbe613d8018850b) (w 0xc5640f834d1181 0x5fa192c377006d 0x10344ef433980c6 0x115c2178ba286a3)) (q (w 0x2de41e884b7003a 0xd4e10082d1060a 0x8041a9840d1745 0x35c00b435396f2) (w 0x212403b829d0fd2 0xbb44a785951442 0x275c207805b0362 0x24cc5d48961100e))) (q (q (w 0x13cc27684fb1746 0xc145bc83d10402 0x28821abc35305a2 0x2e8c207859506f2) (w 0xd4c1ab88dd07a2 0xb441828b790402 0x210c040889086a7 0x265c3ba86f7135e)) (q (w 0x201c23a894f0fd2 0x13ec5d1893317f6 0xf4410084f309da 0xd4c53c805b13be) (w 0xd4e5bc82d1060a 0x29221abc3550d51 0x26fa1b2c2d705aa 0x2de21b4c06304f2)))))) (q (q (q (q (q (w 0x8021c6c20109f6 0x2e8a1ddcb7909e6 0xa045a086390872 0x645bc82010b82) (w 0x208a1e0c2d1060a 0xcfc05f815702e2 0x1cbc3708b73021e 0x160421d811f0eea)) (q (w 0x8045d18a87160e 0x66417680d716f2 0x25fa05fc38d100e 0x118c0abc72d1392) (w 0xaec04f8a4c82e3 0x26bc087806500ce 0x16043ba86f70dc2 0x5c45b980d7160e))) (q (q (w 0x23bc49e827304ee 0x201c0cc82ed10da 0xeec4998463071a 0xe520b8c3531206) (w 0x664176817102ae 0x24cc231838d100e 0x253c1a989030776 0x5c6168829d0782)) (q (w 0x9bc2e080bf0c71 0x18c0858a2d129e 0x24cc0b887e91726 0x80417681990776) (w 0x35c1a98903060a 0xe3440382d1053a 0x271205fcc010456 0x259c1d441718906)))) (q (q (q (w 0x2f5c45642019336 0x16d40b040bf817e 0x131404f89e882c3 0x1c641288ae28457) (w 0x216104808484a3 0x34c087809f02f5 0x826543809a813f 0x11aa046c08d02e5)) (q (w 0x4f40b5429d8aca 0x1bdc0bf435380a6 0xeee1fd8034871b 0x113a1e0c2ed0721) (w 0xfbc55c43c3942a 0x65c3fc43e787ea 0xfe61fe851e87d7 0xfee12782530135))) (q (q (w 0x29641da87190e91 0x98c00c43498692 0x1ba41618a028817 0x165410680410caa) (w 0x2ecc2e085ab0b62 0x109e1728388841b 0x110a178c39705e1 0x162a021c043009e)) (q (w 0x18c20dcc1b9090a 0x17045b8444f8912 0x11ae2e6863888c3 0x266a23ac6111809) (w 0x2dea25ac1330ebe 0x1ae225bc5e7085e 0x184452f8bcf0496 0x14460cc87c6898b))))) (q (q (q (q (w 0x5ea28dc193102d 0x48c15744dd89ba 0x15a624086368abf 0x71446783750649) (w 0xc962b1889e838b 0x95e12b851509fd 0xa21bac5370af9 0x22c36144ff87fe)) (q (w 0x244434788a88117 0x15b616489728ad7 0x25c201bcabd006d 0x103444a430f861e) (w 0x15be4c9845508ae 0x15ce01e850513c5 0x185a2c1c4630b01 0x95a2dbc1e90cea))) (q (q (w 0x98422b4257837e 0x193419d852884c3 0x16ee0bf882c8677 0x28c0bd8b8b021d) (w 0x2932051c49f014e 0x814009823f0576 0x4441ca809f021e 0x9d417a409f82fe)) (q (w 0x29e1c9839104e2 0x115422b83ef1301 0x149c5a18528840b 0xaee0c987b6847f) (w 0xbd617f8307122d 0x1de204fc09f0721 0x22ca080c0fb0202 0x2092177c8c705de)))) (q (q (q (w 0x2312183c8df0326 0x234a2e6c9230266 0x179411a45df957e 0x8d61368047049a) (w 0x17a21a4c6050691 0x8d22f0c6b90496 0x15a422a8457004e 0xe0c140807716ce)) (q (w 0x8bc2f840278902 0x3440bd4235883a 0x6fc55245698dee 0x17e620c89628bd3) (w 0x17ee17680d71459 0x17fe2b281bf0b15 0x232303c45b1485 0x25b43b1408d811e))) (q (q (w 0x2a1c120408f84f2 0xda60ce83688483 0x20f4496819b1005 0x20ec0cc85de8c2f) (w 0x2fa2efcac11002 0x2ec454d46258d0e 0x19363c2883a8c77 0x19c63cb897b1261)) (q (w 0x2c8a27fc53709fd 0x27444b2812309ba 0x13740108b1289bb 0x1c9439389fd0d56) (w 0x113a010c5430c4a 0x170441d85f309fa 0xd540108bf50d56 0x27f44228831107a)))))))) (q (q (q (q (q (q (q (w 0x1a2c392872709ba 0x27d2010c5430d02 0x2132227c4d917ae 0x19943d386fd17ae) (w 0x1aac12384c70b3a 0x57c0ae835708f6 0x48c26e86e50f7a 0x1a04343868f089e)) (q (w 0xd541c982030a86 0x8b4459435795b2 0x164410e83fd1606 0x442116ca1108be) (w 0xc2c3fc80d90056 0x17d446d8bb305ce 0x1e9c37e822d11b2 0x17cc32d8665057a))) (q (q (w 0x91c21684c7057e 0x57c0ae86ab0d52 0x232c42988df0a86 0x22ca015c12311aa) (w 0x1ef4015834d06fa 0x235c26e86db0dca 0x841ab88991062 0x1a2c34386250d1e)) (q (w 0x14dc32740218d02 0x2ecc28083188057 0x7940f484870cd2 0x8b623f825082bf) (w 0x2af43478bd7112d 0xc043358bb2848f 0x13641bb890e857b 0x13841dc8408857f)))) (q (q (q (w 0x199439d86a70bb2 0x30e428f853b0a7e 0x1d1c3d580010936 0x80c11c86cb03a6) (w 0x1c941d48a2b0af2 0x259450b89fd0eb6 0x36456386ef0de2 0x4cc34086870d1e)) (q (w 0x141c4014001868e 0x266419580010633 0x24e4475886309b2 0xd1c015892d0266) (w 0x634582bf11ae 0xbf414f870f0e2d 0x28ac06f82030566 0x1c944b78ac70752))) (q (q (w 0x438f89830d9e 0x4cc34086870d1e 0x634582bf11ae 0x1c7c3678ac70631) (w 0x24b409980010652 0xd1c26c89990056 0x20f434582bf11ae 0x122428640018d16)) (q (w 0x2ecc57184d1146a 0xf841f18620857f 0x242400089468633 0x10bc22b40018d16) (w 0x3ec274435788b2 0x20d21dcc3d1095e 0x155c32043e1982a 0x10b60fb8a568813))))) (q (q (q (q (w 0x1fc1e9840d08b1 0x11fe2e78638889f 0x205441881910fad 0x199c3284137826e) (w 0xcd61d98334890f 0xd4a24dc5571489 0x70419241b5836a 0xd4e5128414864b)) (q (w 0x3220ac1990bf5 0x67c486400d801e 0x13760e88bf6898f 0x5b2085c19d0215) (w 0x2984106416d83d2 0x2b8c0af8618841b 0x27242c1415f9682 0x1adc21e8b2a8a03))) (q (q (w 0x258c3dd84548a1b 0x14fe00a86b28a77 0x147c28c811f1719 0x16762fa89c08a33) (w 0x246c5b081330dd9 0x23022fdc7e1088a 0x22f2000c68b0002 0x4240ae461997aa)) (q (w 0x188624c80ee8213 0x18961a38b1f1339 0x12dc31b82490c61 0x2282124cabb0c0a) (w 0x20c2320c7ff01ae 0x20e441788470742 0x19960998a4e8743 0x8ca33acc370fc5)))) (q (q (q (w 0xaac32c46799706 0x17ec45e468b895e 0x17ee41d88f9125e 0x251a352cb571141) (w 0x6cc46f46ad989a 0xbbe17788968367 0x19ea35ac24912ed 0x9541a546db89a2)) (q (w 0xb541d446e58082 0x12fc1ff85da8df7 0x144237ec9f713e2 0x35c1144703868e) (w 0x1c3e29c82de8e17 0x20c442082790f9d 0x241a1d0c3a10e6f 0x1c0c469473b8a6e))) (q (q (w 0x19ac33789568e7b 0x1d1613f80188e83 0x28a440983551191 0x1d2633787be8e8f) (w 0x17c239dc73b11ed 0x81a2f3c5e70c02 0x3092103c4cf150e 0x148432845f184ba)) (q (w 0x236c23188cc8a43 0x1d6e23188c48c03 0x11fa3bfc26f1311 0x19ac0f9447f84fa) (w 0x26f23c2c5e703e7 0x19523c8c0bb0172 0x1e4e33784991642 0x3bc57f8a6d0769)))))) (q (q (q (q (q (w 0x90c36240ef8f26 0xe4410186ab08f6 0x2dfc4a242438726 0x2e8c54984d11742) (w 0x270c2c9841312fa 0x13408f8329052e 0x12ac5e6852917ba 0x1e5e5d189448f27)) (q (w 0x2da4547841f16fe 0xa5c194811f14ea 0x196c32886550b26 0x12ac3c985310d52) (w 0x137220fc9fd0e36 0xca4193803f0472 0x29645c78a8a807f 0x14144c043c5878a))) (q (q (w 0x2a4a3c9c1f1007a 0x2a94548479b9762 0x1e4c05447a78aca 0x1ea62e082068f27) (w 0x22ec09186d31025 0x1844534412396b2 0x237c5b988088c23 0x23e0ce808e8da7)) (q (w 0x1eae44c819d0fa5 0x23323d9c8831141 0x29d400a43e187c2 0x1efe00389b88f77) (w 0x2b8a2f0c60b0bc1 0xd22305cb410872 0x296423543498766 0xf9452c446b876a)))) (q (q (q (w 0x1f162c88c028f83 0x1f1e1a289b50575 0x52028c42b00a1 0x1ae42ab843113be) (w 0xe6400a442b8c1e 0x2a0c17181fa8f9b 0x19bc35b87cd0956 0x16c4519825f15fe)) (q (w 0x170c5a48a350c22 0x10ac1da8acb0796 0x172c12442e38a4a 0xe544d686188857) (w 0xf941f383b48b63 0x8ae1f4822a87cb 0x2a5a1f3c2690031 0x12ac23c43e98a2a))) (q (q (w 0x172e03d80188b87 0x62308c5050a95 0x1f363eb861980ee 0x1f863018b9712ed) (w 0x199c6068a9b0fb9 0x1f9c0ce88408fbb 0x1eac41647e391b6 0x1f5c12b83ea8f57)) (q (w 0x67412b87ca87d7 0x28721f5c3eb0332 0x10dc29347398e72 0xfd42558491131a) (w 0x1aec2aa898a8923 0x1aee1d887af094a 0x14323d7c1330a3d 0x10c459e450d8cce))))) (q (q (q (q (w 0xfee1fd83728fcb 0x1f9234fc40f0d3d 0x259c4b747e5886e 0x7452847e98752) (w 0x600085ee8fdf 0x234c3eb857111b5 0x8d611a80188ae3 0x11e20e80470bd9)) (q (w 0xea220ec27915b9 0x30a42c54803948e 0x19f406a82fc900f 0x1be40e986c70e2e) (w 0x203605282b303c2 0x3942f98b410fb5 0xae42bc88af0d4e 0x1b0436280a70db2))) (q (q (w 0x213445283470d7a 0x9c413a826f1136 0x7fc1538944814f 0x37c2f783bd1352) (w 0x227439287bd014e 0x18c02f898304da 0x2034567832900b6 0x175c190821d0442)) (q (w 0x22941a380190d46 0x9bc068889b109a 0x2512138c27104ea 0x17bc3fa89a909f6) (w 0x17c05380df01a6 0x5f444e805b00ba 0x1b3c39287bd0ec6 0x9c4195871f1306)))) (q (q (q (w 0x29e06883470642 0x1b6414f868701c9 0x1b1c36082f70e22 0x17c05282b3101a) (w 0x25944c1817d0652 0x129c3928221043e 0x22941a380a70726 0x168a053c89b109a)) (q (w 0x17cc319827b04fa 0x170415882b50d4e 0x1a1c4d087db053e 0x31041fc845481cb) (w 0x19644e18a59092e 0x26a42c983050d9a 0x39614b80e50bde 0x9e431186950e25))) (q (q (w 0x29cc35386430986 0x1c4407288ab0bea 0x17402f80a50d8e 0x5f4194889d00b6) (w 0x27444fe8a390ec6 0x1c9c39589651306 0x642eb83210e4a 0x34444d884d068e)) (q (w 0x9e405388aa80bb 0xd1c02e8a2b0722 0x17040b68afc80bb 0x17e31e89ed0446) (w 0x167c15f84d90e69 0x176435340a58d26 0x3104329851f0cb6 0x2942c9890f1412))))))) (q (q (q (q (q (q (w 0x1c5c34982fd020e 0x1a8c173805f017e 0x11e413640a58bae 0x12ac1a9884f03ee) (w 0x1764298851f1142 0x251434b86a70d52 0x2b405288af134a 0x17c05f829f013a)) (q (w 0x1b1437c88ab0e1a 0x9bc13a827905ce 0x87410f82970566 0xcac1948a2b0722) (w 0x1c6c50b89fd0e4a 0x1740bd86ef12ca 0x175c19088a5109a 0x1761a380190d46))) (q (q (w 0x1740f6836502f5 0x286c32a405d868e 0x3004422405f8232 0x182c5d140a58d06) (w 0x2cbc57f8a1e814f 0x3962718676815b 0x19ac5d982c10caa 0x6413e827b015a)) (q (w 0x1a3c01b85c1014e 0x29e34480bf05a2 0x2a4c298857d1419 0x27244fb8a8f0a52) (w 0x174396811f0266 0xb4434780371456 0x133c1714107833a 0x195415281190932)))) (q (q (q (w 0x237c0838a530e82 0x9ec13f87eb1356 0x1a3c01b828104fa 0xc8434480bf05a2) (w 0x300434180a7108a 0x18ac29f410784de 0x294c13180e51562 0x6744fb813300ba)) (q (w 0x1fac46f84ab0c92 0x64140827f020e 0x2114168868f006e 0x2fc2c8894b1802) (w 0x39634180a70d12 0x2ffc31586610769 0x26ac336866f0f42 0x221c13e825f0c42))) (q (q (w 0x67c5f18a0c820f 0xb443478037031a 0x2a64317826082db 0x294a0cfc3d10a1e) (w 0x1d8c08381ed068e 0x4cc0cf8905002a 0x237c4f3819d13ee 0x9ec13f87eb1356)) (q (w 0x39400c828104fa 0x2fc168868f006e 0x1a0c05388450d12 0xd1c0f640e59802) (w 0x67e10e832c820f 0x25bc16b82d51005 0x237c130c347020e 0x21144fb813306f2))))) (q (q (q (q (w 0xb445298c010d06 0xde40d94271814e 0x1a3c01b818d17c6 0x1d8a13ac68305a2) (w 0x1ae43f5833f03da 0xed446f860f0b42 0x9d413884bb06f2 0x2d240728689017e)) (q (w 0x27dc099868f006e 0x1a0c053884505a2 0x29c48280191802 0x8c1de41ed8d06) (w 0x9c654c8a9f0f4a 0x11f406882291419 0x211422b89a908b6 0xf4434180a71802))) (q (q (w 0x9ac168868f006e 0x29c13a82d113ee 0xd5c1da427b9802 0x294c25d826b053f) (w 0x2a642e2827104f6 0x2fc0f683d10a1e 0xdc5a480a70d12 0x14a20f6c2d10d1e)) (q (w 0x7b42558a091806 0x2fc168868f006e 0x18d20f6c3210d12 0x2b5c2d289610dae) (w 0x2cc39f84e9184e 0x12ac29385290b22 0x258436b863684e3 0x9ee2938c2715ae)))) (q (q (q (w 0x120450681af160d 0x9ec3f78bbd08b6 0xf5c27480d101ea 0x47c138801108f2) (w 0xdc255852906a6 0x1a0c42282d10d1e 0x9c634480bf0b22 0x6bc3d8829917a1)) (q (w 0x1204314897d141a 0x116c2398a5908fa 0x2114168868f006e 0x2fc2c88b550d06) (w 0x9c44fb81330d12 0x29c42280e503da 0x1a3c01b8c010d06 0x2d3c31a427b85a2))) (q (q (w 0x25f40d7429988a6 0x116c2398481160e 0x9ec2df8a0d0532 0xdc1e88af501a2) (w 0x1a2405f85910d1e 0x7b413889f70266 0x29c42282d101ca 0x1bb20d7cc010d06)) (q (w 0x35c583416d82da 0x13bc404819b04f7 0xb4434780370d06 0x1fac1ad848f141a) (w 0x2114099845b02da 0x252c0d7890507fe 0x1a0c34480bf0b22 0x3940f6827113ee)))))) (q (q (q (q (q (w 0x5b616880a71802 0x6214cc0e50c71 0x27dc4b7827584ea 0xb4407281ed04e2) (w 0x300434180a7108a 0x1e2422386fc854f 0x13a406882a70dde 0x6bc0b682990b4a)) (q (w 0x16442c6868f006e 0x7b41388689017e 0xb440538c0101ca 0x29c600827482db) (w 0x1bf41ad8446835f 0x1d84031878b0fd6 0x11141ff8665096a 0x16444a5858d108a))) (q (q (w 0x7b413889f70d06 0x125c0538c0101ca 0x1a3c01b816d0946 0x6bc34480bf05a2) (w 0xff402d84b484eb 0xf4452c8bfb08ae 0x128c0d78275120a 0x9c44fb816d092e)) (q (w 0xb44347803703da 0x30044228689017e 0x29e0728683014e 0x114c61088291301) (w 0x2a1c0b6c01507a2 0x29c0728240835f 0x69c27d8b18814f 0xb444a2868f006e)))) (q (q (q (w 0x7b627b855481cb 0x394138c4f31259 0x251434780370d1a 0x107c3b5427585a2) (w 0x15f4153c3150533 0x13cc079892d128e 0xc840f6881f04ea 0x14c405389450d1a)) (q (w 0x2fc168868f006e 0x172c0ed42758d12 0x195c17c8b65054a 0x90454382050b26) (w 0x1a6c2e78ba30fca 0x2fc13a8015040e 0xdc27b868d0d12 0xb4405389450d1e))) (q (q (w 0x26ec5e785f083b7 0x2604120843d03b6 0xc8454384f71746 0x9d400a80a7128a) (w 0x2fc168868f006e 0x1f945d141db8d12 0xad62e584548563 0xac43b383c5018e)) (q (w 0x76c25784a314b2 0x1a3c01b8275002a 0x25143468689017e 0xad2063c2d1014e) (w 0xdc5d184730822 0xb4405389450d1e 0x18dc12e823283b7 0x26ec2078605050a))))) (q (q (q (q (w 0x102c31c427588e6 0x1d9c25786510d36 0x164c2398b3d08aa 0x76c3468ba304ea) (w 0x2fc34780370642 0xb4405389450d12 0x1d9c03e86168563 0x2ac424b84af1102)) (q (w 0x2d94335865109f6 0x173c31b853705f2 0x10341ce84331882 0x10044a382b107fa) (w 0x13cc49683af0766 0x9d42c980c708e6 0x25140ed868d1746 0xb4434780370642))) (q (q (w 0x1f60538689017e 0x267c32c80b50f7d 0x185c1bd8b8683b7 0x1a3415ac92d0563) (w 0x1d1446b42b985a2 0x10044a3892d05c2 0x31c34480bf09da 0x2514347803709ee)) (q (w 0x9bc053868d05a2 0xafc5c08c40857f 0x76c2c986050c6e 0xc8434480bf0572) (w 0x13cc5d184fb00fa 0x2514063868f006e 0x8ca15cc0a705a2 0x18142f683870086)))) (q (q (q (w 0xffc0998925107a 0xc844408afb07fa 0x125c5d1807d11fa 0xae42558c410a6e) (w 0x2fc2768401128e 0x13cc49684f70d12 0x2514063868f006e 0xac434680a705a2)) (q (w 0xdc279892d09f6 0x29c16889450d1e 0x8dc5c340438d1a 0x13cc49684fb09da) (w 0xb444a2868f006e 0x8de021868d014e 0x251434784fb006d 0x2dda158c0a705a2))) (q (q (w 0x13cc496834705da 0x1b944a3868f006e 0x2fc4a280c70086 0x2c6411b868d0d12) (w 0xafe16880a70562 0x14dc15f837b11ad 0x1a3c01b84f3125a 0x31c02186e5128e)) (q (w 0x1a3434480bf128a 0xae215fc2d1014e 0x2fc34780370956 0x310215cc2d10d12) (w 0x29c16882b9057e 0x24941fe8284857f 0x20f406b828b159a 0xae46208537057e))))))))) (q (q (q (q (q (q (q (q (w 0x251c11b82b11632 0x13cc49680430dca 0x1a2405f868f006e 0x23f406382d1128a) (w 0x10e34680a700fa 0x24b447e81330b2d 0x13b41ad867509e6 0x1a3c01b894500fa)) (q (w 0x29c168868d0086 0x31c600883c818f 0xf02063c0a70d1a 0x12446204237868e) (w 0x13cc276835b018e 0x29c4a2807d0086 0x2fc168868f006e 0xa9c2bd40438d12))) (q (q (w 0x251c5e685310ab2 0x118c5d180f30826 0x10c618868d11fa 0x251425581db0b26) (w 0xdc34480bf0642 0x1a3449682d10d1e 0x39414c85d080fb 0x2f342aa881f062a)) (q (w 0x2e8c079840d128e 0x2514190807d09ee 0x2fc168868f006e 0x13cc346892d0d12) (w 0xb444a2868f006e 0x29e1bd883c80fb 0x2c6411b88d70e16 0x15ec3ba872f09f6)))) (q (q (q (w 0x118c03e8c410a6e 0x24b447e80431862 0x1a3c01b894509e6 0xad2063c68d05a2) (w 0x251427d868d09e6 0x396168868f006e 0x121c329856d180d 0x18240fe85930b6a)) (q (w 0xd2c02086670be6 0x24b407280c70d5a 0x23f400a84f31746 0x1a2405f868f006e) (w 0x25140218c310642 0x31e03e868d05a2 0x121c32984af0231 0x20411941db8cce))) (q (q (w 0x15f402382050542 0xd2c29884370ace 0x103c3048a3f0bda 0xc8419f81db0b26) (w 0x199c063807d1882 0x2e8c27b8689017e 0xb444a2868f006e 0x1042b38aac8103)) (q (w 0xdc27b84ed0102 0x2fc333807d0d1e 0x15dc16889450d12 0x1a3c01b827101ca) (w 0x206168868d128a 0x29c063c0d712dd 0x1cbc37b823711ae 0x3942be8b190eea))))) (q (q (q (q (w 0x13cc496853709f6 0x31044a2868f006e 0x2044a382d100fa 0x76c020407d8d1a) (w 0x29e1e8829e8103 0x19542d280b509d1 0x76e34d80e58ca2 0x8de01d854d1535)) (q (w 0x2b0a138c2170bed 0x15942f4428588e2 0xddc1c1887c8533 0xa860cb8338853f) (w 0x1fd2153ca191651 0x13cc4048bd70d06 0x18dc39781628563 0x4a428e85f30eca))) (q (q (w 0xad61a385431732 0xae626a84cb0ca9 0xafe13f8a890395 0x2fa16bc28116cd) (w 0x14d44ff42e19602 0x143405f42e38a66 0xbf64e180be85f3 0x2272182c52d017d)) (q (w 0x241218ac7d300c6 0x2f8a190c7eb00c6 0x35c158432d8f32 0xd9632c80be8563) (w 0x2fa14ec36b0539 0x26f405f43bd9782 0xf1600a834a8783 0x2fa158c2b10d39)))) (q (q (q (w 0x141c05443f98f7e 0x1a04183441f8982 0x107c27a8a01038a 0x2332183c4c10152) (w 0x11fc00c441f8a36 0xa8403182a6888f 0x16402a84928543 0x1f3c0cc87ca80b3)) (q (w 0x6b40ce87f0854f 0x16440f942a7854e 0x114e25580be83e7 0x2fa152c2a5017d) (w 0x194405f44798cd6 0x124632a80be8903 0x1652253c591017d 0x192c05f44ab8c7a))) (q (q (w 0x130e33380be8977 0x2fa251c4a3017d 0x12a405f44a5894a 0x12e631e84b88953) (w 0x2fa258c4b1017d 0x19a405f44af895e 0xaae15580be8a1b 0x2fa154c2a9017d)) (q (w 0x2adc05f451b94ea 0x14b65c280be8a3b 0x2fa1a5c34b017d 0xcd405f45359712) (w 0x14fe5e280be866b 0x2fa2b3ca3b017d 0x136c05f4495892a 0x117e22f80be89b7)))))) (q (q (q (q (q (w 0x2fa079c0f3017d 0x18f45ec457b97ba 0x100e20180be8b23 0x20a24ec49d017d) (w 0xb7405f40838c7a 0x165636680be85bb 0x2fa0e4c1c9017d 0x279c05f45cf9412)) (q (w 0x7e00f80be8bb3 0x2fa2f4c751017d 0x283c05f45f1911e 0x185e3d680be8bef) (w 0x2fa310cb31017d 0x2d7c05f46239656 0x91612280be8c53 0x2fa315c99f017d))) (q (q (w 0x2dac05f434f869e 0x18ce5b480be8c5f 0x2fa020c041017d 0x101c05f46138c26) (w 0xb6616c80be880f 0x2fa1d5c3ab017d 0x2ee405f463594ca 0x192631e87768c73)) (q (w 0x2fa325cad3017d 0x2f9c05f4651966e 0xade15b80be8ca7 0x2fa24dc63d0935) (w 0x300c05f46559816 0x88e31e82228caf 0x2fa00ac015017d 0x2f3405f4659984e)))) (q (q (q (w 0x5de0bb80be8cc3 0x2fa333ca03017d 0x121c05f423b8476 0x100620080be890f) (w 0x2fa334cb0b017d 0xcec05f430f861e 0xaf615e80be8677 0x10220afc15f017d)) (q (w 0xee405f44098c7a 0x117622e80be8773 0x2fa31ec6e5017d 0x1eec05f466b8f22) (w 0x19be3a480be8cdb 0x2fa33ac68b017d 0x3bc05f45218a42 0x189631280be81df))) (q (q (w 0x2fa33bc785017d 0x20405f41af835e 0x1a2e3ee80be8103 0x2fa0b6c16d017d) (w 0x39405f46958f8a 0x1a5e39c80be81cb 0x2fa02fc05f017d 0x76c05f469d8d76)) (q (w 0x170e2e180be83b7 0x2fa15cc2b9017d 0x7cc05f43c5878a 0xf6308803c817f) (w 0x28c20f9c5a91189 0x92c2d141bd837a 0x1c84353424b86da 0x184624b86648b53))))) (q (q (q (q (w 0x5ba351c9fd0d55 0x842057c0af02a6 0x118c58241538c2a 0x22ac5f0889c8423) (w 0x67c2f646a99152 0x1ac40c486471152 0x14c42ab88a10252 0x17b2094c431087a)) (q (w 0x1e1c454864317de 0x4a4458834d0b3a 0x2744455889d08c6 0x1da438c89df0da2) (w 0x69c2be89ed0eea 0x1fd421e84311146 0x88c27d8ba309e6 0x20445438531112e))) (q (q (w 0x15245fa89ec8253 0x182c455419f86aa 0xebc2798082834f 0x2af409440838766) (w 0x2284387882c8253 0x303c1fe8413070e 0x4a43d086b906e2 0x18241c58abd112e)) (q (w 0x20e40880831146 0x183c35c86e91171 0x2442cb87d28253 0x16b4287826b113a) (w 0x168c12782530d36 0x29ac3d086b90d66 0x16aa129c387105a 0x277c271889d03ea)))) (q (q (q (w 0x17cc21c84330dae 0x48409488ab04a6 0x29ac41681cd006a 0x22844f6838701fe) (w 0xe2c44b85310a72 0x15dc04184ab075e 0x88c27d88110356 0x42452a4035957a)) (q (w 0x1bac1c886ff0242 0x15f43ba872f0dee 0x88c27d87f5006a 0x225c40883450356) (w 0x13cc1114035957a 0x6401a80839146 0x2e8c11140359162 0x29cc09384dc8213))) (q (q (w 0x27f4193832904e6 0x197c32188ab0da2 0x80c0cf87750ed6 0xe3c11185d10f0e) (w 0x22940d5854906be 0x2af444b8811068a 0xd60418109006a 0xd4041c5171131)) (q (w 0x4261d78b74806b 0x225a093caab0b21 0x15cc3e94129957a 0x7d63438036833f) (w 0x13cc0fa4035806a 0x85427442538446 0x16c18a80d1092e 0x277c4cd896f1872))))))) (q (q (q (q (q (q (w 0x1564218843f1142 0x1bdc4e884fb1746 0x1a1c3ba87690bde 0x94c45180350afa) (w 0x14c455e8897105a 0x6840414215950e 0xd5410a89ec86ab 0x88c41682531146)) (q (w 0x9bc13981a6842b 0xd560ea8082834f 0xd7e0cd81b10fe5 0x20440d2818f0fe5) (w 0xd7c4518565031f 0x67c45141a58fea 0x6a60d581a9033f 0x1f440ca8191033d))) (q (q (w 0x6460d281a91132 0x62c049805301d9 0x67e33f88a6832b 0x20442b2873306a9) (w 0x15cc1aa41918322 0x1ce0398878834b 0x1fd20d2c7330349 0x67a0c7c1a5031e)) (q (w 0x22bc26483350c96 0x6e428487a704a6 0x6c44518bb10c76 0x6440c6837b1132) (w 0x6460c781a50fea 0x664451829d1131 0x63c0c8882d0336 0x63e0c681a50fea)))) (q (q (q (w 0x1ccc0c786730f55 0x22640c9879e831f 0xd520c8c8110ce6 0x67e0c6811d01da) (w 0xa0c0ca81d51131 0x2b940cf80cb02ca 0x24c04c805700a6 0x22ba04cc191031a)) (q (w 0x25f460680370d02 0xd8c14141658876 0x7540da80ec832b 0x2a1c04681951132) (w 0x6560c8818d023a 0x67e127838106e5 0x6440c68a8702dd 0x22a421c8c16834b))) (q (q (w 0x14dc1fa879d076a 0x4fc4508421070e 0x225c1a381a5027a 0x22640ea819f0702) (w 0x264c1ad82831156 0x228c0ca80cd0196 0x594048826f1792 0x22c40c6809908b6)) (q (w 0x213a04cc191031e 0xd54036c06900da 0x6445e480990192 0x2cc00e884e819b) (w 0x334361811d008a 0x2640c8818d02ca 0x4f61928ae4819b 0x3b442780b306aa))))) (q (q (q (q (w 0x63408e801d0322 0x85433641658132 0x124022810502d6 0x2c034805300d6) (w 0x63408e801d02ca 0x752022c0990322 0xa0c44c80499792 0x32c06680530136)) (q (w 0x64402280c900da 0x21e2034c18d0132 0x324034884f00de 0x1160c88099008a) (w 0xa0c1b3820902e5 0x6440c6830d0626 0xd6c1494069822e 0xfe2035c0910126))) (q (q (w 0x6f40b5816d00ea 0x1ac036813b0116 0x226418d81d5070e 0x22bc02b867d00d2) (w 0x13d427784fb12fa 0x45c08a8191031a 0xb241fd406f808a 0x4ec0c581690116)) (q (w 0x12408b81150702 0x1140c8818f031a 0xb242d140499132 0xc6c04d81730426) (w 0x63431d84850ac6 0x23203ac3b30322 0x24c0358a87049e 0x7541c3806d0122)))) (q (q (q (w 0x6341d9804900ea 0x226402281170322 0x12460689a48093 0x1ccc0ea404980de) (w 0x2264024805715ca 0x15403440498322 0x1140c880490606 0x226403981d4808b)) (q (w 0x1260c88bc90a2e 0x25a02acbc90321 0x168c1da824f086e 0x124402f82cf0a1a) (w 0x155458686870232 0x39c01b81b500a6 0x62c08980f101da 0xd7444c81d50666))) (q (q (w 0xc40c8818d06ce 0x124022802f005a 0x18fc076402f80aa 0x634199818b0226) (w 0x124022802d0322 0xb602a8355005e 0x145c01687330f55 0xbe14b8490805b)) (q (w 0xc63cd863b1349 0x6b43f940458322 0x1fd402287d3032e 0xd7c4514045805a) (w 0xb601687f5008a 0xb444c82f10751 0x2bbc0e18512808b 0x14e25787528093)))))) (q (q (q (q (q (w 0x9bc13c8b551155 0x14c27480d1145a 0x277c4168c1f0822 0x11c4561805b07d2) (w 0x2a4c27884eb1752 0xc8c024889905e2 0xb44d289450446 0x1a92024c0310fa6)) (q (w 0x10cc30280890cc2 0x1d3424186370222 0x1bcc455826f0dba 0xce40858a2d0de2) (w 0xbc4399882d062a 0xc43e9802d1132 0x94c024889d0fea 0x3444d28aef1526))) (q (q (w 0x228415087d080a7 0x258416e86611152 0x70c2c58be308b6 0x1f4c27480d100a6) (w 0x12444e87f50062 0x13c4577894504a6 0x33a029c9a509d6 0x225c28c816b06b2)) (q (w 0x101425a8a17023e 0x22a45ab83ff0e96 0x120c2c4843b05ba 0x94c44e802d08b6) (w 0x13c45778a93128a 0x4d202ac9a509d6 0x119c13c8b57177e 0x227401688ab05ba)))) (q (q (q (w 0xffc25a812880bf 0x1a644e802d1152 0x28cc31b825b1839 0x129c17086051576) (w 0x70c44c805f00d2 0x1f4c18a80550b16 0x2a4c4a280490062 0x12bc24b84f115de)) (q (w 0x94c02984531142 0xe42029c79f134a 0x5bc44c82f1067e 0xfa4199843b06f6) (w 0x4a202ac02d036e 0x1bdc02a882d1336 0xb4228874f0e5e 0xedc2788aef1526))) (q (q (w 0x2694029894507ae 0x156024889d07fe 0x20b40db83330315 0x213a02fc05b00c6) (w 0x15445081c906a6 0x138c57782531152 0x14c1eb84e700be 0x12444e89a5128a)) (q (w 0x107202ac0310fa6 0x22641788ae90b6a 0xdac12d880f1156 0x1ae412582450492) (w 0x14fc55d866f0c12 0x138c02a84a70ee2 0x2bbc27884eb00a6 0xb44d289451526))))) (q (q (q (q (w 0x12444e80310fa6 0x88c00a404984a6 0x203c2f34053934a 0x1a6c3be869f081e) (w 0x7c2868477076a 0x15628180bf094e 0x47c09989e51141 0x10419f839280bf)) (q (w 0x1744b288b10e4a 0x226413c805f02f6 0x2a6c11880db1846 0x20b4016850709e6) (w 0xc43e982530e66 0x145402a88a91156 0x15612988970a06 0x308a034c4f3121d))) (q (q (w 0x154034406b8462 0xcfc06d836880ab 0x159402085ff09e6 0x11342a881ba80db) (w 0x47c0998a131142 0xd1c515808f0e4a 0x119c399882d005a 0x10e454d406f84f2)) (q (w 0x22c42b2834b00da 0x94c399882d00de 0xc5404180310fa6 0x2274399882d0062) (w 0x15644b88ab00aa 0xd1c305872502c5 0xce4458890f12ca 0x13f406d85150802)))) (q (q (q (w 0xb428385031536 0x227441680310fa6 0x225c44c873304a6 0xc3c1ec406d80aa) (w 0x427e85c1162a 0x1b40e1810d046e 0x1ccc02a8253005a 0x1b62a880148003)) (q (w 0xd22000c4f30001 0x22c402e88a909e6 0x13f42c3840100be 0x226416685031536) (w 0x154000806b08fa 0x20b401680310fa6 0x644b82530e66 0x122018cb7d100d))) (q (q (w 0x44d2800109ea 0x17fc21c86b88003 0x494000404986c2 0x17e034894480ab) (w 0x1ae54d8a931349 0x126435b832f0559 0x1ce0218a6e80df 0x218203acc01079d)) (q (w 0x2a74510408381ea 0xfbc53f4089800a 0x195c05a86328117 0x1e5a048c5cf05fa) (w 0x2a3a04bc453151e 0x14b42a686d7066e 0xbf422984f31526 0xcec31040998b2a)))))))) (q (q (q (q (q (q (w 0x2e8a04dc09105fa 0x32e22980b5951e 0x24c04a82830399 0x13a454a801b062a) (w 0x5ec0be80d100b6 0x52c4b2882d005a 0x10fc27d857d0ed2 0x53c2ba85f1086e)) (q (w 0x14b4065811f028a 0x2442ec8453005a 0x6e2b385310aee 0x155c3ba85691509) (w 0x264451801b0afa 0x114c016814b105a 0x25a00dc5310122 0x18bc54180250b5e))) (q (q (w 0x25a049c4530c66 0x24c427837f0112 0xbf41558453151e 0x6a044c5670122) (w 0x6e04d8089023e 0x2b5c521845b160d 0x226294811f094e 0x116c23185d31155)) (q (w 0x178c4518ba3160a 0x22742c986510826 0x2a541db83cd07ae 0x6c229802d09d2) (w 0x1e5a049c66107fa 0x2a0c33082e10826 0x25e2298093004a 0x227438c85831155)))) (q (q (q (w 0x22452186d70212 0x2c1c22d80970b26 0x1544b288a30ed2 0x3f4416823f02f6) (w 0x49404980d101ea 0x6c01680070b86 0x2262298529023e 0x24e26c86930e01)) (q (w 0x112c2ed861f0d31 0x1ca45098a410f6a 0x13d417887b70e4a 0x24c45782111146) (w 0xde431888991156 0x19403388790006 0x22a4550859f0b4a 0x1034209889d07b6))) (q (q (w 0x13444b083b50dae 0x12441db83ef0cb6 0x225c41684e91022 0x51c05981c90172) (w 0x224427809d0c6a 0x14a41fe811f009a 0xb444d884d0cc2 0xe00d858d08a6)) (q (w 0x1e1c194865b005d 0x22c40168897069a 0x19b408f8125005f 0x15544fd89811022) (w 0x1dd4368853108a6 0xc30688a30b06 0x22a2026c02d113a 0x22c45708945094e))))) (q (q (q (q (w 0x1e7a044c8ab0b1a 0x2242ad88111796 0x29043ba86f70036 0x183445185830ed2) (w 0x1fd427b802d113a 0xebc54280d109f2 0x225c2298003009a 0x20b2044c8ab024a)) (q (w 0x19b408f8bd1030e 0x2a14068808907fa 0x22ac231804d075e 0x228c2988453005a) (w 0x13644e80030c1a 0x2044120877f1131 0x228c298813f06f6 0x2042044c0030c1a))) (q (q (w 0x2a142ac8557005e 0x224416817b01a2 0x1b4437b8453023e 0x1834451857d0eea) (w 0x225c0018531005a 0x2e5402288b0805f 0xa440887d30ab6 0xa6298802d15e2)) (q (w 0x90444c826f0269 0x25f4014882d06f6 0x2a3c06883fd1746 0xbc31786330a36) (w 0x1cbc5438453112e 0x228c2be87750dee 0xc298802d0c1a 0xa6092804d113a)))) (q (q (q (w 0x77406880f90b75 0x6c291841b0c66 0x228c2be87750dee 0xc298802d0c1a) (w 0xbe2e1805b0052 0x5f40ee81471059 0xbc28d811f14f6 0x6c102805b0b86)) (q (w 0x15f43ba86f7150e 0x14c4016860d1146 0xd3a001c0290006 0xda00dc60317a6) (w 0xa634382231746 0x182a017c1f90935 0x22ac3e980458502 0x13644e846308ca))) (q (q (w 0x191c18c8a670651 0x1dd4368851f0422 0x1dbc51c876913a2 0xcfc41b40898b06) (w 0x22a430486b90bda 0x22c404483fd07fe 0x2294298853705c6 0x1dd436888971136)) (q (w 0x892044c02d0b06 0x22461c81890c8e 0x274435e86c70e12 0x1dd43b480d30da2) (w 0x22ac2318583160e 0xc540338065008a 0x213402d8ba9113a 0x4cc1d9802d1136)))))) (q (q (q (q (w 0x7d427d87f513da 0xa44168abd112e 0x22643c82531146 0x22743e980771751) (w 0x2714455846308da 0x116c3b483751162 0x2244cd8aed12ca 0x228c016813313da)) (q (w 0x21e401483b304a6 0x7d455e8897105a 0x116c1a8804c8113 0x9fc5158898809b) (w 0xbc30588b104de 0xa401a8559005a 0x28ac383402f90f2 0x2fcc3534093805a))) (q (q (w 0x28e410785f50b6a 0x25e3b589fd0ede 0x104c3218a5b0885 0x25c45288a9007e) (w 0x9e417387d300ae 0x15e41a383a904ee 0x22c404985171132 0xd42ac84fb0fea)) (q (w 0x22743b589fd0da2 0x1cbc01788ab06a2 0x7d402685810eea 0x228c016802910f2) (w 0x22445089ed04a6 0xa5201fcabd112e 0x16c576817f01aa 0x1f4c3628057012a)))) (q (q (w 0xbdc1378279034e 0x213445285b90726 0x1cbc2bc86f71136 0x15e01685810eea) (w 0x1ae42db86150c91 0x29ac1dd8057067e 0x1fd441684ab01fe 0x22ac01a855909f6)) (q (w 0x16043ba872f005e 0x228c0168029009a 0x226455e889704a6 0x22840fa803f06f2) (w 0xbe43c89ed0112 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1013412182954844214),(1,986406528108871734),(4,69823804974949733592563880),(6,708174245916458614943049252976),(7,8855148809893817745441),(8,1116972981198831736),(10,995415378846400626),(11,279794095989244148338743451662),(12,174),(13,9335174030111171895410),(15,9187577556224219463794),(16,58034269075629479643316253),(19,1085481322133446801),(20,13691699315),(21,37782510941182860168790047),(22,12214255649),(23,75264266284085950850949174),(24,1013423726350540953),(25,900811744359817350),(26,100066028052534),(27,14362787926),(28,74961665925842512251117703),(29,1121528813467697312),(30,123709756219537),(31,76171514051119134018527286),(32,1139547609687883890),(33,16173719607),(34,9187564043224904753297),(35,1062978718636040331),(36,76472860116363095112392857),(38,41376907147706674613784594857104908342),(40,9887873682463994781706),(41,1117014218254172342),(42,123707273224246),(44,72543260843752047087165581),(46,3691708065215589379378009461702673),(47,15436882102),(48,126456320933946),(52,136904634540214),(53,15101165750),(54,8302030246898272804978),(55,9335151500564605853842),(56,1040445877024596103),(57,1117025211222769719),(58,123158188392481),(60,126458871070816),(62,15435522103),(64,626472923849592661209804882034),(65,67707778687504694805348448),(66,297137347494716231541116469282),(67,1878069771875614780),(68,9187298290708674994230),(69,15503794342),(70,66498631664601462463430801),(71,34155069282443883503108113),(72,8338914727845095194738),(75,7160307139843803676287237167374396),(79,29233222134314315883381309761762851770956257607690),(81,56162195229558589182323228187994308633),(82,16643448862),(83,8523364152535823220878),(84,864778000343957537),(85,136351925526586),(86,9187564043223227007144),(87,4462669911486872350414054800588938),(90,1121516718168621210),(94,950361788171845811),(95,1121525515335147634),(96,76171514199766513923891408),(97,76171219020334487509377181),(98,1121523314097250473),(99,86441553675610017862246425),(109,963870386419859479),(114,73753072219680453824766066),(119,76472675576862014193336434),(121,1139547609620996210),(123,1139543211507310793),(127,1040455773166362759),(128,8855405529915917942896),(131,86745039536134485736423450),(132,136354475909272),(141,8634058098081557733406),(145,8043618172539943247899),(147,990912328907702387),(155,864778000343892001),(156,940910601039015841510602686524),(158,8301741982983459602577),(169,9335151492319476555933),(170,10551893430268634284049),(171,1445708812069117983),(175,41875732783973988881666786822137716850),(176,8596691698436079353873),(184,9335174030110903509197),(187,1022612221130992629449635618845),(192,1950094376806318112),(193,139104597410001),(194,986403230916870298),(196,12765628834750780792858),(209,8855419053355559501905),(215,1040453024588947570),(217,9150593972440189042721),(226,14362001441),(227,1139547610023583904),(228,990912325082046578),(233,282280554095039643588122443794),(235,91819019944070),(236,94018043199622),(237,75264229494198740293148786),(238,124804368777350),(239,111234457600773039487164461),(240,14905419600110310195234),(241,9298240006262598221958),(245,194621209362531),(246,1121517817948725405),(248,1013423729169260689),(249,8855301948774091194429),(250,14362787955),(253,819750800968704134),(254,4169450606599229530144),(255,1035927981128999046),(256,309512515282083774287235506190),(258,121509995208846),(259,132506722214088),(262,42041886290876859221802490538449584326),(264,4169401053257889529888),(273,16644489331),(275,4612122900030191558685),(276,309514329630138465305336471574),(277,136128400686889749762659555718424179056646),(278,1121528813870391469),(281,837765199746654346),(282,129207784562827),(285,616562451916671906465533198450),(286,7383693401798483610300883088785451),(289,64475265903537215234865257122017591328),(291,712762),(296,1121528813870252205),(297,15100985459),(299,132506251927705),(302,71335294263840300300902575),(304,309512515282083773737479692314),(312,127006882013353),(314,8892389103253648261258),(317,29319402852422124786892825),(322,1058469621383405766),(324,8523188491806907154567),(325,264946977058585753522872246294),(327,1139539913509396685),(330,117570471193471488694116358),(332,1139534414273028249),(333,136904298963101),(335,1499200),(337,1058472916629209118),(338,99517816004722),(339,711652313672458273),(340,100617327632498),(342,837769598330101906),(343,10551785325185745502233),(344,1013393482733314071),(346,4888575735318684794046332956573725),(347,1017933924591100018),(348,121510330515570),(349,11806208973589243486237),(350,9187564043223428407410),(351,40047212626786383767648961849900335248),(354,13577312602188029632529),(355,134702188298408),(358,1121520016233332893),(361,15033172022),(363,1085495067438080145),(364,9335174026812368273522),(367,29319845736432572427624479),(368,1058472919313989746),(375,9150449853955188408377),(376,1116998272919207993),(378,8855270421928506237040),(380,1139547608681250930),(386,1032479775902164654429017956383),(387,105563720744993),(394,7600878292668978028559),(398,1116998273120780440),(399,267427390867211971266286649376),(400,9150512881256066441231),(401,136353335009462),(406,1139543211977138336),(412,10551893412126692392977),(414,1085496717980852429),(421,1139547610761887858),(423,9335174027361318928498),(424,8523382168583667310797),(425,1053963273782313099),(427,113813212414094),(429,132505379938449),(434,124258908258418),(442,1585335794821455904),(450,16644685902),(454,1950076232918024206),(459,1116992773347090489),(460,70730683825120790760251596),(462,9298244509318241714379),(463,127558852591799),(464,343044507118220237439298888728319677956126),(468,11806479192865622130720),(469,1058472919582457970),(470,579421832554398342737652990090),(476,8523364149785433104498),(478,71335294367430789385797746),(479,16617114724944771795730637837180223498),(480,1139547609016713330),(481,1589814654229069838),(482,76473745632143375913828466),(484,309519165923712737481087778833),(487,1008911880251637793),(496,7600923336368410181665),(498,129207314800844),(499,1400975),(501,72846082531392026856136735),(502,986402131404865678),(505,8486488679886492393677),(507,4464548965583463874585),(508,8486470661086043594866),(513,76473745654661923538010226),(514,24181431311140196295327758),(515,8338910223695174844530),(516,9335038907277064642675),(517,1450127),(522,2398324453952106733582),(527,7600923335263932129311),(531,475425196925401661345327464598),(533,8892389113699075989684),(534,1040455772226838663),(544,9298244509318241714317),(547,136905372598441),(551,8080642292017880490119),(553,120410953375858),(558,1121520566325100658),(559,1062978720179503218),(560,75264524642109967228846280),(564,2031846),(565,9187564032779678744752),(567,1292568831210225696),(570,1139543211641249949),(571,123709286916303),(572,136905640812658),(573,114859759342597481028821024),(575,1121528812326477993),(576,134155586912370),(579,1139547610090717298),(580,132506252378321),(581,1139539913106628796),(582,1085494517279613073),(584,134154512908402),(586,1121520566459342962),(588,139102986346675),(590,9003029041347177382002),(591,12470512451469814947858),(593,118211795902578),(594,120410819158130),(595,129208120270962),(596,117112149532786),(597,15705333875),(599,118211661160562),(600,120410684416114),(602,27506087995559712257204238),(603,8707921672962785812686),(604,981902380672106611),(605,134705409581170),(607,136355146809450),(608,1008911880251736097),(609,139104933027954),(610,9335137998015013953709),(611,3579082724898160984081),(614,122407096840658888262115334),(619,8855364996965891448886),(621,9187537021627811831922),(639,37782879903088132489469969),(640,1932106369059119136),(645,1117024664487215302),(646,136905641074802),(648,2398346975798534291481),(654,1017933926604423282),(656,623995533130323776481479319666),(658,16980254908),(666,1139540463198052466),(669,1067469673812541582),(671,76171477279255118197964914),(677,123709890977992),(679,1040449725517127703),(682,121510733349021),(686,436899193714614294),(687,10551947467966604615705),(688,12802603372845937917984),(693,128657223237738),(694,136904768463029),(695,8523382166934332252302),(696,106394327572154627270377504),(697,139103321661585),(701,777500097263769101223275757627),(705,1585329197751590944),(706,16644784218),(711,26296350451642499535708185),(713,15705358563),(714,15168348274),(715,436892596644823057),(716,136355549855856),(717,1008923428546789520),(718,309519165923789306921090285597),(720,1139543210634641553),(721,819754099772031030),(724,1418702609883955260),(728,6490925728341436600939762757861424),(731,9335174029561348718773),(734,5050916748228279694518374927654944),(735,1085495068646301872),(737,986406525491798130),(741,13892706443),(742,8855419042361449373723),(746,9150666051479267508390),(750,1139539912234213546),(751,1008911880251703329),(752,1139539913509404845),(755,1058470170803470504),(756,76171182131349938308202610),(757,8670987641972487217325),(759,14362820694),(763,1139547610090455154),(764,1058466322848489614),(765,38884462676264130927647717288361721888),(766,1135039612953878729),(767,1139534414742790297),(768,8855365002463449587776),(771,1040445322906624081),(773,1121528813870227632),(774,123709890978007),(776,104579868404599722252656671),(777,9335174000970690699378),(779,71032952232058840738758770),(780,13892722831),(785,1139547610761625714),(786,309519467786282299260091490318),(787,123159665287320),(788,1139547610493157490),(789,8338874179505261527154),(796,9187537021625127215218),(797,136904298438801),(798,1139547609687761010),(800,8043600154838469697559),(802,1058462474557808840),(805,1099007517198532722),(806,9298167939323516395550),(807,29319845736439718850330655),(809,1017931725567844466),(810,8080642278820318175346),(812,8634067138824910782578),(814,76170370064718250629636177),(816,990912328974811250),(817,1040455772629491847),(818,104576031409769848825667615),(819,8043744285425212391538),(820,1058473471284396146),(821,1139547605325471858),(823,1139531664151781490),(824,1080987069696835665),(826,1017931725836279922),(827,9187537018878160076914),(828,56221766037669437796352171),(834,131956831314032),(837,76473745564587181741637746),(840,15053083658781287170102),(842,1058472916428152946),(843,129208120082546),(846,4766908538978287230469930816168050),(849,1878069771338743868),(852,6774919089568276229852973167591478),(854,138553901629564),(858,76473450479738995181469876),(862,14351864145614343323654),(863,8486466158039661658246),(866,14315123789751604543522),(868,15089733908562725388294),(869,15089887040847405711394),(871,3514655),(872,3547451),(873,792356585627693820366824071199),(874,3318029),(875,130306826453197),(877,138555110105268),(878,3449113),(879,3514649),(880,3547417),(881,138552827887740),(883,3416349),(890,136354475982944),(891,3547423),(893,96718677547955176427749399),(897,37781330205429360616488985),(898,1139544860908806301),(906,9187527987483609186358),(908,1121528814205984976),(909,3416379),(913,8892375602350840471697),(919,3547457),(920,9298240006267967611082),(923,8855301933380122583070),(925,9298140911124588765262),(926,4543735157975533664551676160458777),(929,3285347),(931,1135009371148263485),(934,3481935),(940,2892119),(941,8855274878243026100282),(942,76473745650166570851860680),(943,1292583126337929242),(953,3285357),(956,1080944184179867760),(957,76171182131347190535807180),(960,1121523315976560841),(969,557135586673924121875543367713),(970,65894353330339971014918343),(973,123709487816849),(975,12214255646),(976,139104060407989),(977,1040445877025063113),(980,1121528813870358728),(983,12765556771658043711519),(984,16980476117),(985,8043618185727237677083),(986,3449209),(988,120960977551507),(992,1085496717511106767),(993,126457663111246),(995,19647221536763092773609498),(996,24181431293125797785845777),(998,932350685579051024),(1008,76473450479738995382894798),(1009,8855301933380123099169),(1012,309512515282083774287235506198),(1015,114363102060679),(1022,98967590625448),(1031,1044962122311000233),(1036,104576695564622343550132250),(1061,8855419025868774957083),(1063,819735405792378934),(1066,76471642491624498616574016),(1068,136351656935452),(1070,981864992377716826),(1077,34156139261156903793066016),(1079,15385147569556775731260),(1081,11584848044704326213661),(1083,76167713706561583562072155),(1085,70730204160228680669446282),(1092,309519165923789313519502458912),(1093,119861130215514),(1094,1044962121035858055),(1097,8707921672960638042284),(1146,1085494517749383337),(1151,15348200029416728420384),(1159,15436791990),(1162,1121530463137374361),(1170,128658296979562),(1185,963870386016215063),(1196,76473081472792229632860314),(1197,313091682872998208164800610350533086134406),(1198,12322934001327489499206),(1199,827018908498896205596313862214),(1201,113813011112078),(1202,3383583),(1204,12885426230),(1205,5050916749743348250800121921994896),(1207,10551947470165694996502),(1210,1292568830941724704),(1212,8264979067335235330075),(1214,14430077081),(1215,1585320400517603359),(1219,8855148803293056737310),(1223,116562125701262),(1224,98416425255046),(1225,116562259992721),(1227,1585329197751148561),(1229,10551947470165694996494),(1230,86441775180659589822799886),(1232,16644489303),(1233,8043645193034236928064),(1234,16644751542),(1235,6862837375893064073265),(1236,1040449725315334286),(1239,10551974489564368805902),(1243,1139543212648366288),(1250,9335174030110903369933),(1252,3514721),(1253,2892097),(1254,1445708812874547232),(1255,3121473),(1256,3383643),(1257,119858512216118),(1259,9187564043225576104141),(1260,309519165923766794971609792538),(1261,9335151511563212128460),(1262,1013431426891784399),(1263,1040449725382910154),(1264,1139534414675706009),(1265,139103322218696),(1269,113808983597131),(1270,15436529779),(1272,136353267761230),(1273,117660630564928),(1274,117659959279646),(1275,136354073067610),(1277,139103053766856),(1278,3416445),(1282,15100985497),(1285,136352328237120),(1286,136354475720800),(1289,3383631),(1291,3416411),(1295,1121528813870399654),(1296,8523413684433464967302),(1297,1085494517078286505),(1301,11806479192865622065184),(1303,1139544861915750605),(1305,132505111175335),(1307,8855446075509857976462),(1308,3481969),(1310,1135030266030686301),(1317,851278747542053002),(1321,138555109589116),(1323,127008761258150),(1324,132505379938511),(1326,1058466322848465038),(1329,1139531116342493384),(1333,1121523315976298665),(1335,136351925583930),(1336,34155069322960886986653713),(1340,1040449725315760270),(1342,136905573728361),(1344,7084252354570109820987),(1347,1810641),(1350,986406529988247702),(1351,120410617782426),(1353,15101255884),(1356,1040455773166624934),(1357,16711950540),(1362,123709823721632),(1363,139104060407869),(1364,13355924648408021327914),(1367,117661570228358),(1369,1139539913039519898),(1370,1044962121573064870),(1373,129207784546474),(1374,187),(1378,76171514199766512648708300),(1380,6715326496793754263686),(1381,139104396075212),(1382,27808651491856696322809878),(1384,127007620407462),(1386,139104597278893),(1387,8634067138824709456076),(1389,9298244509318241820880),(1392,13356005721448725102666),(1393,1121528813870252208),(1395,104576031414278396255133725),(1397,157786428801056),(1398,3579028655864109285390),(1399,123709890945181),(1400,10551803340134145040406),(1402,1040449725517127830),(1403,12765709902292852490266),(1410,3579028681705518579744),(1411,3579028655864109285398),(1412,13577312604388730871887),(1415,136355549462640),(1418,1085495068646342832),(1421,1585329197751197713),(1422,1562802403186180128),(1428,12322906976431257542670),(1433,1139540462124204220),(1434,136355549724784),(1436,1139543212648267957),(1437,12987016787981905813536),(1442,5030631863957386563715866889134251),(1443,1012654900665982928595003260938),(1445,9298140900131283918875),(1446,71032878391039350506381512),(1448,1040418382992457758),(1449,1121521114201645228),(1450,596757829619378413292138127536),(1453,29319808793396580555415574),(1454,12765561280205473407007),(1457,8265069192108837552161),(1464,8560329705974331457736),(1465,11806208974138932191257),(1469,8707921672962785788108),(1480,123315045737123898500644930),(1484,4612172457219889520669),(1485,1058470171944280203),(1486,104576695564619044209549341),(1487,15680295474736128606282),(1489,16711868620),(1491,1058466873409659027),(1492,1040449725651345550),(1493,1058466322915647623),(1494,37783396411922745173442592),(1495,13826056343),(1497,1121530463808970936),(1499,8670987639219748421766),(1505,131956832125040),(1508,123705595469969),(1512,29319845686869884500394006),(1515,183),(1517,1085491220020101280),(1522,9298244509318174605513),(1524,16913318012),(1525,1139531116342124698),(1534,8560329705972183711912),(1535,1139544862318362829),(1536,159),(1542,16711778457),(1544,76473561092630749182853276),(1545,1121520016971915467),(1548,193),(1551,1013430327111704779),(1552,70730683838633239379574991),(1557,30908242657111673064529238687224348704),(1558,1058470171273437386),(1560,131956831862896),(1568,126458468417626),(1569,16174686353),(1570,1135044009724444696),(1573,240188176272882659873069162527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182424581670885 0xfc0178ab30826 0x228401480350ab2 0x3142d1402f8112) (w 0x298c59984e306de 0x874144403f8f42 0xcac427826f00b6 0x50c515834715da)) (q (w 0x6143dc8899023e 0x1dd4368872f06f2 0xfc458802d0b02 0x1340178439085e) (w 0xebc12988a313da 0x2af444b882d10f2 0x228401480350ab2 0xe1c11181f50112))) (q (q (w 0x2d4c004402990f2 0x2382004c3090602 0x1d7a017c7471502 0xed201ac96f0266) (w 0xd5c2558ad1094a 0x742d98a5d0fde 0x1365eb89a4807f 0xbe01787471165)) (q (w 0x8c01f8bd7121d 0x2f5c05b8105004a 0x1094170890e807f 0x12cc1d9801d08b2) (w 0xfc25c8023000a 0x2f5c05b8105004a 0x8e03e8060803b 0x238200ec4e50039)))) (q (q (q (w 0x236446d88b30b3a 0x1382012c81511a6 0x7201fc5810eb2 0x13bc4c7401d9802) (w 0x8a4458405789ce 0xb445188a1112e 0xcf42154089905a 0x26621b8ada8127)) (q (w 0x228a04dc4970781 0xed41f7868f073e 0x10f45d184cf1216 0x228a059c0410c46) (w 0xf0416d80b78d1e 0xed4485868b0996 0x10f405985c71746 0x442059c0410c46))) (q (q (w 0x2e6214810f0456 0x32e41887370725 0x641bf80431169 0x33e4eb8ba2819b) (w 0x39e253833d0d2d 0x3b61d383a50f5d 0x23a2078c50d0769 0x6740d087d90c76)) (q (w 0x3d64658833060e 0x3e603f83d3131d 0x238a07ec2851525 0x3443a689a912ba) (w 0x12d401a876100b6 0x22d441980f501da 0xe8c1bf8379070e 0x33447683a7074a))))) (q (q (q (q (w 0x23c434688eb10fe 0x3b634788e50d06 0x13ec2278ac9151d 0x238a082caf51746) (w 0xe1c07a81050422 0xb441d283a306f2 0x23ac43f80cd11da 0x114c34188f10d1a)) (q (w 0x1a3c47280ed11ce 0xdfc04840cd8d12 0x13cc47440ed894e 0x1a3c47888e5019a) (w 0xe0c44d40cd8d06 0x1d72066c87f019a 0x129422e40f58aa6 0x130c5ff8ba2820b))) (q (q (w 0xf44275898e8217 0x162c12b8492821b 0x2a942b989e10092 0x129c2ca40498aca) (w 0x4560fb80188227 0x2aec34b411785c2 0x288417082650233 0x117208bc117094e)) (q (w 0x2f5c08b41258952 0x4662538118822f 0x12da094c6090d2d 0x138c3ca413588ee) (w 0x14d45bd83af0277 0x4fe25381170252 0xc820a2c3c70c89 0x1b4a0a5c17f0d06)))) (q (q (q (w 0x25943da87250d32 0xa8c158814b0de2 0x17fc0e082f10b6a 0xe0c40783870002) (w 0xe6c525818d06e2 0x196c163833f0662 0x17843d0858b06ca 0x4fc51786b90696)) (q (w 0x4d40a28b7b077a 0x4a429a845f009e 0x608c8117094e 0x14fc279869b0c2d) (w 0x45c253813b0902 0x2dec1d7804f8002 0x117c08b84a7028a 0x13a094c4a70b2a))) (q (q (w 0x2c119404f8226 0xb1c5fe840706fa 0x2c5424e820b04b2 0x295c1f883cb0bd2) (w 0x408b84a7075e 0x464094824d0bca 0x99c00c41358226 0x179409a804f0a76)) (q (w 0x4ee08981190252 0x4fe0f385c90cf5 0x16b409f823b0ba9 0xcf41e8813b093a) (w 0x44c09a83b5009e 0x4640008129049a 0x5f2000c4a7022e 0x2d1a027c0650262)))))) (q (q (q (q (q (w 0x42a089c0cd01a6 0x11bc0bd410b802a 0x4664ba817c822f 0x1dec20c8c2d1755) (w 0x14ac3dc81508253 0x1f5c0cb8830826b 0xe8209dc2a70ff2 0x1a3c01b413f930e)) (q (w 0x129c1478696828b 0x129c07f80188297 0x224c0f787fc81ff 0x5462d389b7168a) (w 0xc9c4af82ef0d31 0x1db43688a130f6a 0x28320b1c7750ed2 0x19c419f81630b02))) (q (q (w 0x2aec10e80950916 0xebc2628b44812b 0x634134809482c7 0x86c10b8219023a) (w 0x224c3fe83790b8a 0x54433485b502c6 0xa9405883b70cb6 0xd94274864b052e)) (q (w 0x42425786750ca6 0x105c21883c503b2 0xff4217840f086a 0xebc55d860908be) (w 0x129c0a586970002 0x165429f409581fe 0x62058c4a7095e 0x2c40ec814b845e)))) (q (q (q (w 0x129c34b8abb01fe 0x1a5c0a58aba8163 0x79433c414b894e 0x19a4152826503f6) (w 0x19d432981db06ca 0x2c40a581d9095e 0x129c34b8abb01fe 0x184c4a94095812a)) (q (w 0x1abc53e8b088163 0x1f8459c414b8be6 0x3341df41518d6a 0x59643d8a7882c7) (w 0x2c3a0b3cbd71155 0x7cc288416997ae 0x13ec489416b91b6 0x5ac402868f161e))) (q (q (w 0x306400c83831156 0x504420814d023e 0x171c1cf4141828e 0x108c26a83b5078e) (w 0x14a42488b35094e 0x195415b8a8f0a5e 0x50400584b10552 0x12b40808a8c828f)) (q (w 0x22ac0a386871226 0x2d20a3c1410016 0x1a2458789130962 0x5040a382d10d1e) (w 0x30c43428654816b 0x2d605a81411786 0x5064808b291291 0x51e29b89cd0751))))) (q (q (q (q (w 0x1a3c58784f31225 0x244a0b6c2d1029b 0x1344248416f89ea 0xaa42c584770952) (w 0x45a0bec16d1156 0x244c1a382fb01b2 0xa6c577895312a2 0x236c0cc817d0aca)) (q (w 0xdf42e688c506ee 0x3004420816d1156 0x18ec59a417d816a 0x116c0a041858f36) (w 0x2f0c16681418002 0x162a0c3c923166a 0x40403683f90282 0x554379874d030e))) (q (q (w 0x17340c287e700c6 0x2c0be890106fa 0x300442080b51246 0x5b4455837711b6) (w 0xc4480406d900a 0x23143f3820100c6 0x2d4491837d1792 0xddc46d8c011082)) (q (w 0x254c036816d1156 0x2f2428280328063 0xaa4003811d05ca 0x4f2019c0e90192) (w 0x30043f184910176 0xdbc35b40638192 0xddc03180310aca 0xcc17a82e70552)))) (q (q (q (w 0xc6036816d1156 0xa641b78059015d 0x1242ff89e10aca 0x12660080b50016) (w 0x12401882ff0db5 0x5b4455803305ea 0x1b4019830b00da 0x1442018c16d1156)) (q (w 0x1c1435b85cd067e 0x6fc40285650986 0x1c0a019c1c311b6 0xdfc024c8c50b9a) (w 0x22ac00c803312a6 0x300442080b517ae 0x70c46d81bf100a 0x2f5c18e40338062))) (q (q (w 0xc40e181bf0066 0xcfc1a380b08067 0x23142e68511161e 0xcc5eb88ab157a) (w 0x6fc0e1880511b6 0x300442080b50062 0x2f5c34488aa8063 0x2cd2018c0310067)) (q (w 0x1660b784d90a0e 0x18e1bb814d1155 0x1b61ff823d1551 0x1bdc0bd804f0225) (w 0x1dcc0f5806d0f1e 0x1b63aa87570e86 0x2cd445582a90781 0x1b424f84d90d1e))))))) (q (q (q (q (q (q (w 0x254c29e8541092e 0x2745ce8ae70a3e 0x2104425882110d2 0x3004018800f100a) (w 0x44a483ff0b3e 0x240405a89230066 0x1bdc2af816680db 0x2084491806d0eca)) (q (w 0xc440280b51082 0x2be5e1806d9802 0x2c64558abd02d5 0x1b405783f901f6) (w 0xcc02c8063100a 0x300442080311096 0x13cc5e1406d816a 0x212c05840af8b32))) (q (q (w 0xbcc0e988728163 0x45c10f871b05ee 0x3406c858f0dde 0xee446281f31226) (w 0x252405882d106fa 0x236c03680af0002 0x164402800f00c6 0x212c410893b013a)) (q (w 0x2d460088410062 0x1a3c489400d8066 0xc65eb88ab001f 0xcfc1b5851111b5) (w 0xdd429889530082 0x259441087690afa 0x66c06b817b0aba 0xcc27d88048067)))) (q (q (q (w 0x22ac01881690067 0x210405a892317ae 0x3600689311802 0x1af2018c0cd0d91) (w 0x3342664059819a 0x1b60668b9080c7 0x27a04ec0cd0529 0x33405c409f819a)) (q (w 0x43c0ac857c815f 0x1bc44b286dd0ed2 0xbb406b8511055e 0x3e400c40b18342) (w 0x2e603d8778816b 0x9a011c2d10045 0x5d4091402786fe 0x1ce16880728177))) (q (q (w 0x3261e783eb026d 0x14ec3d0895b0d71 0x258c53189fb0942 0x12c1bc814306fe) (w 0x1420d8a7917ae 0x1e4c09b40cd80f6 0x2f5c4f640d98982 0x1ec20d8a7901d3)) (q (w 0x186c316826c81f3 0xab40f381e903fe 0x164c2ba85ed0572 0x1984048854b086e) (w 0x12c0a180cd01f2 0x11544b1800b000a 0x1ec20d8a7906fe 0x1ec20d83ed17ae))))) (q (q (q (q (w 0x12945438352819b 0x3ee01b868701f3 0x22aa080c3c90fa5 0x27cc2b586e31856) (w 0x22c2087c0370d1e 0x22a444c88970202 0x264c08741019156 0x2f5c22a845b01f6)) (q (w 0x36420d807b019a 0xde40a781430292 0x3e43d4812681b3 0x11544b180d914b2) (w 0x1403d80cd0d7e 0x49c20140d98836 0x10e4204834e81f3 0x298c4fd80f90eba))) (q (q (w 0x1ec22a896301b2 0xdc4d080cd0836 0xeaa06ccbd7019a 0x1afc01b80d90d0e) (w 0x14025841b00f6 0x1ec1f680cd17ae 0x2eda025c0190836 0x12c0ee804b174e)) (q (w 0x114c294407b8f72 0x18140238274819b 0x4c4057404788e6 0x26bc2be85810026) (w 0x1b3c4e4811102f6 0x4e06b819b0dbe 0x20ba057c4a70c55 0xb206cc8b30342)))) (q (q (q (w 0x4cc45940f997ae 0x3ac04140fb91a2 0x15e02b89a88107 0x4ea06cc0d91179) (w 0x300460c80a90f36 0x64c41740a989ea 0x1a0c0d9410f9026 0x2a460c85df09f6)) (q (w 0xb65eb802d1802 0x282a054c68301f1 0x9c00c411197ae 0x2a605481b2804f) (w 0xed2089c6090695 0xf541d6411d8c1e 0x62002c00500e2 0x1b8404f4071818a))) (q (q (w 0x1dd4097872f0dee 0x54204fc581160e 0xac12340c5894e 0x3c620780f08247) (w 0xb5a093c9791235 0x14e4327412f8b82 0x228c44b88110263 0x4de2f7868f1116)) (q (w 0x231c49381311049 0x4c62f786810dea 0x4ee2328aeb0671 0x1f4a09ec3c30b01) (w 0x4f209dc68f0276 0xc54232813d89be 0x88a0a0c0e30fa6 0x13bc1da414397ae)))))) (q (q (q (q (q (w 0x1f4c140848d0b42 0xd141fb84c70fea 0x216453788af0a72 0x1cc1c18a0d1416) (w 0x22c45d688ae8293 0xbc1c18a0d1416 0x1cc0ba84c1147a 0x5340a489d2829b)) (q (w 0x5d426081310176 0x2c1205dc01900e6 0x23d4511845b076e 0x19bc23a85a304fa) (w 0x12fc506805307fe 0x14e22280c50706 0xd1c50685371759 0xe0c50588af14a6))) (q (q (w 0x50c05d80530156 0x2064461405380e6 0x14c00c40ab917a 0x14e2c281750152) (w 0x1682054cbd714dd 0x13d454981cb0502 0xe0c4d28055065a 0x216424782b48177)) (q (w 0x17402a83ff0fa6 0xe0c5058a53097e 0x4cc00081750176 0x50c03980a90032) (w 0x159406140a980a6 0x324183848f0b16 0x50c00080a9031a 0x27da029c05302ea)))) (q (q (q (w 0x14e00c80530706 0x34407180950bdd 0x2ee02983848153 0x149407782550f61) (w 0x2a62061c47314b2 0x98c5aa40c583ae 0x39c51180c308ae 0x26941e881af01ee)) (q (w 0x2ec5eb81750712 0x21dc5ae40c38286 0x2bd450b80eb0106 0x12d44cd84970dde) (w 0x10441fe805b00fe 0xe644ef84570212 0x1fa449b408387a2 0xbc457a80d1160e))) (q (q (w 0x11cc52c897d0946 0x4cc073808308b6 0xbc413781188107 0x43427a8b5500b6) (w 0x4cc073808308fa 0x30c0a18a6f1416 0x640268bd70176 0x95c20f404d8b0a)) (q (w 0x9c0ba83e116c6 0x1340ba80c900a6 0xb141f18084809b 0x4641a183411472) (w 0x119c3e4808f0de6 0xc843f5899b04f2 0x2bb2029c8710266 0x1fac51b846d00b6))))) (q (q (q (q (w 0xf4407e4083926a 0x2ee0268168810b 0x29bc0998b071419 0x27443b485828187) (w 0xc43ab849f0cca 0x312c202853300ca 0x38406e894b07fe 0x21c445780c30152)) (q (w 0x27c450684631342 0x13a2061ca6f0266 0x1da41db89d10c22 0x22a41ff85830422) (w 0x1a0c5ad80d1012a 0x269453784630186 0x16145eb8a0d13e2 0x2092061c0bb0286))) (q (q (w 0x15cc3cd82f10576 0x2594083872514a6 0x2022064c8af134a 0x14c06480c7140a) (w 0x14e09989f1115e 0x150c1cb857314a5 0xd14099828b022e 0x2d7425e80a2818f)) (q (w 0xc44e887570cca 0x34c06a87250442 0xbc43fa82bb0f8e 0x213409983ff0ae6) (w 0x2e62051c0551022 0x31c05188b10bea 0x1a0c02a87d31022 0xffc0998a7100a6)))) (q (q (q (w 0x27dc4f889a114de 0x30c0008bd7097e 0x14e0a1859f0176 0x15c0b2800b0205) (w 0x1603b80051352 0x16c3e9846d15d9 0x2c3c0418a370d06 0x62005ca0d0646)) (q (w 0x5d40058005800a 0x27dc09989a50646 0x1c9455383908017 0x30844b28a530866) (w 0x11dc4cd820113be 0x13ac549805b05e2 0x129c005810d140a 0x269453783230a16))) (q (q (w 0x14c0a1804d13ee 0x1fc05c400b97ae 0x2e0058110809b 0x2f5c029c02d1349) (w 0x3b44d2400b8016 0x50c00580190706 0x1fe34785ee80af 0x14742528695015d)) (q (w 0x27743d14083894e 0x116c1a840a38a96 0x1cc45740af92fa 0xb540c040b997ae) (w 0xd142c18b070eea 0x22bc46388250242 0xe427440bb88c6 0xd4c00883af07ae)))))))) (q (q (q (q (q (q (q (w 0x114c32c81c915ae 0x1dac1a3886e8073 0x14c42ad8b3b12ae 0x231c4d280bb0072) (w 0x2544482894b126a 0x6cc0a1800b0172 0xe65eb805702ea 0x2c458380af1011)) (q (w 0x1cbc36940af8242 0x15542be84f90eea 0x153c05740b18a62 0x2be45789a508a6) (w 0x4458385c30c0d 0x156c5f581c9023e 0x114c57a80d10096 0x2e6083817a8023))) (q (q (w 0xd1c05880cd023e 0x2bd4068801112ae 0x209445789a508a6 0x24d45eb8039015e) (w 0x50c0ba81b3118e 0x27ec56b40118016 0x2be34180028073 0x2692058c0e102fd)) (q (w 0x50c5eb80af815e 0x2692008c0110016 0xa7a039c0730006 0x168401c40bb8022) (w 0xe61c48281091a 0x4600880bb1415 0x2c0a18bd700e5 0x5ec50282b080e7)))) (q (q (q (w 0x47c53887eb0192 0x183433080cd07fa 0x29bc0578b0f0006 0x2f5c00889f1134a) (w 0x282c039800b0286 0x1dc2b7407397ae 0x183460f866080ef 0x440058143134a)) (q (w 0x2f5c029807317ae 0x27448e86c48017 0xb9c1c840118266 0x2e005846880a7) (w 0x14dc11489eb1599 0x2763028ba280e7 0x241c3f68b4b0b2d 0x2f5c01440af926e))) (q (q (w 0x310c57140bb8d12 0x28cc12f82908187 0x1a5a063c25115c6 0x2fc25380938126) (w 0x22c10380ee8193 0x2b8c4e280c70426 0x22e2e0862904a2 0x166c0c183f50239)) (q (w 0x1a8a063c4c30116 0x5cc3938a3d005e 0x1a8417382cb0b62 0x2b2017c4790ada) (w 0x9440e7802f088e 0x2b8c13784410182 0x31c06487190be6 0xc44350402f8b82))))) (q (q (q (q (w 0x12ec21340d388f2 0x82c5d98baf08c2 0x2b418b847f04e2 0x2bc01784fb01a6) (w 0x5d41288be515c6 0x2c06380c90b82 0x22dc27f88c2805f 0x9bc51587d51176)) (q (w 0xed43ba860b0e5e 0x17ec2fe80af12fe 0x31c017845b0b36 0x2c05d80c902ea) (w 0xbc061800a805f 0x1bc0038aae815f 0x2b541e0820d0012 0x232003c5c10d42))) (q (q (w 0x2405681370ada 0x262e08287051a 0x1c0048bd702bd 0x133c26984c90d42) (w 0x2bc1ad850d09da 0x170405d80c9005e 0x9dc1ca40078016 0x4617480108013)) (q (w 0x3a017c75b116d 0x14443fd400f8066 0x5402084fb067e 0x4cc007846300fe) (w 0x3e26b81a3005e 0x144440084fb00fd 0x49c45180b3067e 0xbb4009878c8067)))) (q (q (q (w 0x17cc3fb858d0bb6 0x541e284fb0102 0xffc44b8851117e 0x230c03f88bb116e) (w 0x1b2c3484013912e 0x74411c82b3114a 0xcac194820305aa 0x1cbc36883930722)) (q (w 0xcfc4bf8b070eea 0x1a4c26c80150082 0x137c50986a880df 0x25fc583868f0ed2) (w 0x4c099806f0bde 0xcfc0ab8b728027 0x5427d80410ffe 0x3c00988a11116))) (q (q (w 0x167c5eb82d90066 0xb542b08af6801f 0x41c4ce896f0892 0x4e099846312a6) (w 0xb5409c89cf0751 0x4cc083896f0152 0x4c39d8907068e 0x4e26b81a3005e)) (q (w 0x90a004c2eb0011 0x1643c181e103be 0xce096847b00c6 0x2f4202cc0670161) (w 0x16401980ab0152 0x28e44fe804f0012 0x1dac39786f713a2 0x15fc3ba87690ede)))))) (q (q (q (q (q (w 0x22dc46288970a6e 0x167c45f88511192 0x17bc04a88a88013 0xd1c015853713b2) (w 0x22c444e88ab01a2 0xae09981750112 0xce0a382d50451 0xcc5ad80d71889)) (q (w 0x2401580330dc6 0x2600780130d26 0x21744c884af06c9 0x12541da8abb045e) (w 0x129c26d809501fe 0xea402c80108057 0x25fc3ba872f0dee 0x21ac13b82730172))) (q (q (w 0x6401589210bea 0xd1c491885b0016 0x13ec32040119176 0x222c450800b0022) (w 0x4c00488f71252 0x2c00380bb001e 0x984451400997ae 0x22f448d8127126e)) (q (w 0x2ec0078bd70012 0x18da003c00b000e 0x44c5d14009813a 0x261ad8008801f) (w 0x465eb800713d9 0x1892004c2810011 0x310403e86ad062a 0x243c276810b0012)))) (q (q (q (w 0x1c0ba838900c2 0x26008800b17ae 0xd1c29b830511fd 0x3c3e18c310d5a) (w 0x3104030890f002a 0x1c00580110012 0x14dc16f400997ae 0x24943e18be907fe)) (q (w 0x164c00a808100c2 0x240088c41121e 0x1e45eb80070016 0x5fa004c00717ae) (w 0xca2008c13d15d6 0xa5c32d811f0b52 0x4e1b284810a52 0x4ac0bc8163007d))) (q (q (w 0x1144b5402b80ca 0x2641c486d70cc2 0x3cc22985c11746 0xce04884a709ee) (w 0x2a3c06b811f160d 0x13ec5d187f7007f 0xbe0018453005e 0x116547811f0a21)) (q (w 0xd1c27d8ba3100a 0x13e079845312a6 0x13ec5d1803f1015 0x2c1a01fc0f308a6) (w 0x1dd408f872f0df6 0xfc5d18583151e 0xfe229804f08c6 0x13ec5d180450ff5))))) (q (q (q (q (w 0xbc01f8907068e 0x114c00180f30066 0x2ec5eb800902ea 0x1234201402f8016) (w 0xe2400d80c70072 0xce0a0813a8037 0xa04246861702bd 0xcc44e40398b82)) (q (w 0xe2400d80390d1e 0x2ec0048bd702ea 0x6e01785ef0016 0x1a2c40882e70575) (w 0x52a019c55b0aae 0x1041a5833f00a6 0x1dbc3978a390066 0x1daa019c5830eea))) (q (q (w 0x148459d865b010e 0x1a54294403f8a62 0x104c33b40458c56 0x12c40f1842d076a) (w 0x2e6c041803f008a 0x225c45883471156 0xf7c5b8403f94d6 0xc40fe806d0b6a)) (q (w 0x125c0158b0701be 0x14c42a285470026 0xfc2b585f51112 0x22c41a3884d114a) (w 0x19c44b88ab0066 0x17bc008801900ca 0x25a008c89d09ae 0x1dd439783a905ce)))) (q (q (q (w 0x44253856b0b06 0x22ac01988b1068e 0x6c3478897113a 0x2f5c004802f0bde) (w 0x243a008c00b0176 0x77406240138006 0xae27680a68037 0x7600e899106c9)) (q (w 0x4cc3ba86410719 0xf72017caed0b02 0x17e452e83b50d3a 0x103421b86608063) (w 0x14043c6403386a2 0x17dc05e8486807f 0x10640258134808b 0x62027c4190146))) (q (q (w 0x17ac00c405384d6 0x18e0f8801880b3 0x62032c6390031 0x1c8c00c406784ba) (w 0x1be15f801880db 0x6203cc6630031 0x4bc00c407f81da 0x13602680188103)) (q (w 0x6201cc0390031 0xb40e2401980ee 0x2c740c440778d1e 0x21e600882e8107) (w 0x1064094873100f5 0x67431d87d480f7 0x3064459882f021e 0x103c03386368113))))))) (q (q (q (q (q (q (w 0x11aa033c60508e6 0xc45a6840b0762 0xc660080470f82 0x11e312805b00e5) (w 0x306401180570149 0x23660080d880af 0x25e60c813f1075 0x23204cc5370b79)) (q (w 0x11b43e6408d9832 0x236c468822900e6 0x19da039c8d311c2 0xed200fc01f01e2) (w 0x254092823b00b2 0x1e411a81e3003a 0x129c3c0807b00ca 0xb4402b801d85b2))) (q (q (w 0x22f202cc0230d12 0x1e660c88b30022 0x8a4468807f13e5 0x1ee46988e10c02) (w 0x8c344807f0289 0x306403d800705a2 0x2a4168805705b2 0x175c5a8805900f2)) (q (w 0x1e60080230d12 0x1c02cc4f30289 0x1e03b82d100ae 0x129c00380bf0125) (w 0x1e01180570d12 0x15c202bc3b101e9 0x2a015c02b0c32 0x3064046882f0112)))) (q (q (q (w 0x11416185b680f7 0x1a2400382d10bee 0x18644d3841480ff 0x13b44c787f700b6) (w 0x22cc03c83d109f6 0xdc53788c51832 0x18616880610d1e 0x1e61e883571745)) (q (w 0xdc2798061010d 0x186168868f14de 0x1860308c0100f5 0x1ee60c800b0149) (w 0xbe40a9807110a9 0x130c5d183d1075e 0x21e13d87f880e3 0x1da2044c60109f6))) (q (q (w 0x268c015833f02ee 0x1c41d782f9102a 0x234407d80891746 0x306446989f301e6) (w 0x1a2416884c300c2 0x1ec003807f0b26 0x1cb44e48b1a8057 0x30640084071872a)) (q (w 0x2ad425780e48113 0xd5c2e580530036 0x245d183d1016a 0x1a3c01b84ed01e6) (w 0xb442618c190056 0x1c03f85930d12 0x272c065401b80f6 0x1fc419f87cf132e))))) (q (q (q (q (w 0xf4427d82f9000a 0xae600883b1746 0x17cc176833f063d 0xf1408d87f10082) (w 0xac41a84fb002a 0x20c441f89f501e6 0x16341688c190036 0x1c03f85931802)) (q (w 0x13200ac07b0d12 0x3cc5d485cd001a 0x514600884109da 0x236c49888410112) (w 0x30041688c19002a 0x1a24003807f0b26 0x1ca006c07700f6 0x13ec01987f901ae))) (q (q (w 0x47c04340159746 0x30640f680cd09f6 0x3ec29b80828037 0x1804012801b11a2) (w 0x27cc4188015119a 0x1a2416880231802 0x1c46c807b00c2 0x3064469800d11c2)) (q (w 0x5401689f2802b 0x1fb200acc1905a2 0xbb406b805b002e 0x202c0198357000a) (w 0x4427d8ba307a2 0xb440038c19108e 0x1f7c1fe82de802f 0x116c236865d13be)))) (q (q (q (w 0xd5c002805b005e 0x13ec5d183d10066 0x1a240038c190022 0xdc0118015001a) (w 0x300403d82d10d1e 0x1404b401b80c2 0x1c5d183d10066 0xdc011800d0d12)) (q (w 0x300403d82d10d1e 0xff401f8ae0800b 0x193404886610b1a 0x1441a88890a62) (w 0x5c1a3801b16a2 0x5403d800d0d12 0xdc0308c010046 0x122002c2d10d1e))) (q (q (w 0x13ec5d188050066 0x144a988410022 0x8c600868f006e 0x3434482d11832) (w 0x1cf2002c01500f6 0x2e8c4008033024e 0x1843448c1909f6 0x1e006893700f6)) (q (w 0x2004547811f0e79 0x2422984fb1746 0x300403e883b000e 0x1449b80b7006e) (w 0x18434482d11832 0x1dc00a807b001a 0xb4402c807a800b 0x512002c005000f)))))) (q (q (q (q (q (w 0xb444178011019e 0x3064459807b000a 0x1a2a006cc01117a 0xb0c24c82f91746) (w 0x562fb80450582 0x14021800d0045 0x8c0b88a9a801b 0x1dc03d8005001a)) (q (w 0xebc1038bfe802f 0x29641f98ac48037 0x1d40408038804b 0x3064344800d005a) (w 0x14011801705a2 0x2232002c00700f6 0x75c50f4007822a 0x17f42aa81c903ba))) (q (q (w 0x1e2e080070096 0x14006cbd71059 0x300400bcc190016 0x3c54382048047) (w 0x3a400a8593121e 0xf94017400f8046 0x1f4c2ee846d181a 0x3c02d861907ce)) (q (w 0x8c07480150b26 0x20b445188ab112e 0x1dac1ba400f800a 0x243c00188a1060a) (w 0xd1c41688a301d2 0x226444b800f1162 0x30045eb80051832 0xae0028028801f)))) (q (q (q (w 0xecc02b402d97ae 0x2564335884e805f 0x12c017898f07aa 0x199c48a8626805f) (w 0x18f44ed881106da 0x193c29885390082 0x1e42f7802f1142 0x130c00288a3112e)) (q (w 0xb9c0b08628805f 0x18643e9827900e2 0x22ac60c8899005e 0x3c016801d1146) (w 0x1c72017c0050046 0x149c2bd83fd173e 0xa5c11388110aaa 0x129408284910b1a))) (q (q (w 0x402019c3b10a1a 0x22ac60c87d308da 0xcc00c4037800a 0x1e42f781231142) (w 0x22c41a380370c32 0x225c60c8899005e 0x7445488a31156 0x14011800f005a)) (q (w 0x3e5eb80050f3e 0x3a00cc00501f1 0x17c007c00501f2 0x7d4000401d97ae) (w 0x740428055009e 0x766008005001e 0x141c21980630395 0x71c4f1834b0eba))))) (q (q (q (q (w 0x304c031402f8a06 0x17401087d31142 0x17bc015802f1162 0x20b4005812109e6) (w 0x226400780551022 0x7445488971832 0x3e45eb8c01000a 0x36c023400f800a)) (q (w 0x2e8c01888a1181a 0x225c44c88a30056 0x2c0338acb1162 0x140078c19105a) (w 0x20b400580671536 0x3004002800f1832 0x1943c0801e803b 0x740028029094e))) (q (q (w 0x74005879e803b 0x9200ec0051832 0x47c3d9851d0006 0x27b400a88b100ba) (w 0x3c00580270fa6 0x22a444b8c191132 0x1e7c00e80050b26 0x36c04f4015800a)) (q (w 0x303422d82e70fea 0x130c04586290036 0x229442688971132 0x167c30e87150056) (w 0x20b400580cf0102 0x540078c19000a 0x152400388108037 0x22c404c85bd1142)))) (q (q (q (w 0x225c44c800f0036 0x2c0158015003a 0x1e60c8005105a 0xe745ed850700dd) (w 0x13f42df808b0182 0x1c451847d00aa 0x20b400587150102 0x14007861d1832)) (q (w 0xac00a859f003a 0x1407c8bd71802 0x240088012800f 0x306444c882d1146) (w 0x2ec5eb8007000a 0x1a400540099802 0x240028c19105a 0x3e600800b97ae))) (q (q (w 0x2fc2f384131535 0x625380650002 0x2840ad805102b9 0x78419486d503a6) (w 0xbdc17986e70e36 0x45c10f82210dde 0x250c3fa858f15e2 0x2134001803d0bde)) (q (w 0x306444c8345114a 0x225c02a88110242 0x26a001c0050fa6 0xbe401a8c110586) (w 0x140c035894313c6 0x8445884c30ae6 0x22841ff84f30bde 0xac00088a90006))))))))) (q (q (q (w 0xd14090808f0fa6 0x15444e882d1022 0x1460c8899112e 0x3c0048023000e) (w 0x140b3400197ae 0x600c8c010002 0xe0028c1912d1 0x1460c801105a5)) (q (w 0xe0058003000e 0x72c05682bd00a9 0x1460c806d088e 0xec283822d0b82) (w 0x122454d8719087a 0xb400b800109fa 0x14006800b0006 0x55e8c010032))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h95 h97 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3931,(R u1 Z12 1),(R u1 Z12 1)⟩,Z970,Z1867,Z2779⟩,⟨⟨Z346,(R Z4022 u23 23),Z346,Z346⟩,Z1218,Z2047,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z558,Z4110,Z558,Z558⟩,Z1424,(R u108 Z2265 108),Z3495⟩,⟨Z751,(R u127 (R u95 Z1595 95) 127),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3957,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1043,(R Z1900 u97 97),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4040,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1265,Z2091,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z621,Z4128,Z621,Z621⟩,Z1447,Z2307,Z3596⟩,⟨Z787,Z1644,(R u59 Z2596 59),Z3830⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3977,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1088 18),(R u98 Z1950 98),(R u59 Z2915 59)⟩,⟨⟨Z460,Z4059,Z460,Z460⟩,(R u82 Z1316 82),(R u34 Z2126 34),Z3319⟩,⟨⟨Z651,Z4154,Z651,Z651⟩,Z1501,Z2338,Z3652⟩,⟨Z818,Z1765,Z2678,Z3875⟩⟩,⟨⟨⟨Z307,Z4000,Z307,Z307⟩,Z1161,Z2017,Z2977⟩,⟨⟨Z529,Z4078,Z529,Z529⟩,(R u95 Z1379 95),(R (R Z2192 u44 44) u47 47),Z3439⟩,⟨Z700,Z1536,Z2369,Z3738⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),(R (R Z2726 u55 55) u61 61),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z985 18),Z1875,Z2787⟩,⟨⟨Z372,(R Z4026 u23 23),Z372,Z372⟩,Z1225,Z2054,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z568,Z4114,Z568,Z568⟩,Z1429,(R u108 Z2269 108),Z3524⟩,⟨(R u95 Z767 95),(R u95 Z1600 95),(R u108 Z2479 108),Z3803⟩⟩,⟨⟨⟨Z150,Z3962,Z150,Z150⟩,Z1058,(R u34 Z1916 34),Z2897⟩,⟨⟨(R u1 Z423 1),Z4045,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1277,Z2100,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z628,Z4132,Z628,Z628⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3616⟩,⟨Z791,(R u34 (R u1 Z1669 1) 34),Z2636,Z3848⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3981 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1103 82),Z1962,Z2946⟩,⟨⟨Z486,Z4064,Z486,Z486⟩,(R u82 Z1325 82),(R u108 (R u98 Z2145 98) 108),Z3327⟩,⟨⟨Z659,Z4158,Z659,Z659⟩,Z1507,Z2345,Z3680⟩,⟨Z823,Z1779,Z2682,Z3881⟩⟩,⟨⟨⟨Z328,Z4009,Z328,Z328⟩,(R u95 Z1169 95),Z2025,Z2994⟩,⟨⟨Z541,Z4085,Z541,Z541⟩,Z1395,(R (R Z2222 u111 111) u123 123),Z3456⟩,⟨Z718,Z1541,Z2375,Z3758⟩,⟨(R u82 Z910 82),(R u34 Z1812 34),(R (R Z2748 u119 119) u125 125),Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3944,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1000 82),Z1882,Z2794⟩,⟨⟨Z400,(R Z4031 u23 23),Z400,Z400⟩,Z1229,Z2059,(R u59 Z3042 59)⟩,⟨⟨(R Z590 u44 44),Z4119,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1436,(R u108 Z2275 108),Z3560⟩,⟨Z779,(R (R Z1629 u31 31) u64 64),Z2525,Z3810⟩⟩,⟨⟨⟨Z185,Z3966,Z185,Z185⟩,Z1069,(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4049,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,Z2109,Z3222⟩,⟨⟨Z633,Z4137,Z633,Z633⟩,(R u95 Z1475 95),Z2329,Z3620⟩,⟨Z796,(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),Z3855⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3985,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1115 82),(R (R Z1984 u47 47) u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z512,Z4069,Z512,Z512⟩,Z1341,(R u108 (R u98 Z2157 98) 108),Z3339⟩,⟨⟨Z665,Z4163,Z665,Z665⟩,Z1513,Z2359,Z3694⟩,⟨(R u18 (R u1 Z836 1) 18),Z1789,(R Z2696 u114 114),(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z333,Z4013,Z333,Z333⟩,Z1196,Z2039,Z3001⟩,⟨⟨Z545,Z4099,Z545,Z545⟩,Z1404,(R u108 Z2254 108),Z3463⟩,⟨Z722,Z1547,Z2379,Z3762⟩,⟨Z952,(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3950,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1011 82),Z1892,(R Z2804 u114 114)⟩,⟨⟨Z404,Z4035,Z404,Z404⟩,Z1236,Z2070,(R (R Z3097 u44 44) u64 64)⟩,⟨⟨(R u108 Z610 108),Z4123,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1441,(R (R Z2297 u47 47) u61 61),Z3589⟩,⟨Z783,(R u95 Z1634 95),(R u34 (R u18 Z2557 18) 34),Z3823⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3971,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4054,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1303 18),(R Z2116 u97 97),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z639,Z4141,Z639,Z639⟩,(R u95 Z1484 95),Z2333,Z3639⟩,⟨Z812,Z1751,Z2664,Z3866⟩⟩,⟨⟨⟨Z293,Z3996,Z293,Z293⟩,Z1156,(R (R Z2010 u111 111) u119 119),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z519,Z4074,Z519,Z519⟩,(R Z1362 u31 31),Z2170,Z3424⟩,⟨Z690,Z1532,Z2364,Z3716⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1794 u97 97),Z2710,Z3904⟩⟩,⟨⟨⟨Z341,(R Z4017 u23 23),Z341,Z341⟩,Z1202,Z2043,(R Z3016 u114 114)⟩,⟨⟨Z551,Z4105,Z551,Z551⟩,Z1412,(R u108 Z2258 108),Z3488⟩,⟨Z735,(R u127 (R u95 Z1588 95) 127),Z2450,Z3767⟩,⟨Z963,(R u108 (R u98 Z1839 98) 108),Z2762,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3934,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z981 18),Z1868,Z2781⟩,⟨⟨Z347,(R Z4023 u23 23),Z347,Z347⟩,Z1222,Z2051,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z559,Z4111,Z559,Z559⟩,Z1426,(R u108 Z2266 108),Z3496⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1597 95) 127),(R (R Z2461 u44 44) u64 64),Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3958,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1044 u23 23),(R Z1901 u97 97),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4041,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1268,Z2093,Z3177⟩,⟨⟨Z622,Z4129,Z622,Z622⟩,Z1453,Z2311,Z3613⟩,⟨Z788,(R u34 (R u1 Z1663 1) 34),(R u59 Z2608 59),Z3831⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3978,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1089 18),Z1955,(R u59 Z2916 59)⟩,⟨⟨Z471,Z4060,Z471,Z471⟩,(R u82 Z1319 82),(R u34 Z2134 34),Z3321⟩,⟨⟨Z653,Z4155,Z653,Z653⟩,Z1502,Z2339,Z3654⟩,⟨Z819,Z1770,Z2679,Z3877⟩⟩,⟨⟨⟨Z309,Z4005,Z309,Z309⟩,(R u95 Z1163 95),Z2019,Z2978⟩,⟨⟨Z531,Z4079,Z531,Z531⟩,(R u95 Z1384 95),(R u108 Z2198 108),Z3445⟩,⟨Z701,Z1538,Z2370,Z3739⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),Z2732,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3939,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z997 82),Z1877,Z2788⟩,⟨⟨Z383,(R Z4028 u23 23),Z383,Z383⟩,Z1226,Z2055,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z579,Z4115,Z579,Z579⟩,Z1430,(R u108 Z2270 108),Z3525⟩,⟨(R Z772 u111 111),Z1606,(R (R Z2485 u111 111) u128 128),Z3806⟩⟩,⟨⟨⟨Z161,(R Z3963 u23 23),Z161,Z161⟩,Z1059,(R u34 Z1923 34),Z2898⟩,⟨⟨(R u1 Z424 1),Z4046,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1280,Z2102,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z630,Z4133,Z630,Z630⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3617⟩,⟨Z793,(R u34 Z1720 34),(R (R Z2641 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3982 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1107 82),(R (R Z1979 u47 47) u55 55),Z2947⟩,⟨⟨Z497,Z4065,Z497,Z497⟩,(R u82 Z1328 82),(R u98 Z2148 98),Z3328⟩,⟨⟨Z660,Z4160,Z660,Z660⟩,Z1509,Z2356,Z3682⟩,⟨Z824,Z1780,Z2683,Z3895⟩⟩,⟨⟨⟨Z330,Z4010,Z330,Z330⟩,(R u95 Z1172 95),Z2028,Z2995⟩,⟨⟨Z542,Z4091,Z542,Z542⟩,Z1399,(R u108 Z2250 108),Z3458⟩,⟨Z719,Z1542,Z2376,Z3759⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1824 u44 44),(R Z2749 u119 119),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3945,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1007 82),Z1886,Z2795⟩,⟨⟨Z401,(R Z4032 u23 23),Z401,Z401⟩,Z1230,Z2060,Z3071⟩,⟨⟨Z593,Z4120,Z593,Z593⟩,Z1437,Z2276,Z3561⟩,⟨Z780,(R (R Z1630 u31 31) u64 64),(R (R Z2537 u97 97) u114 114),Z3813⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3967,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1070,(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4050,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1290 18),(R Z2112 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z634,Z4138,Z634,Z634⟩,(R u95 Z1476 95),Z2330,Z3632⟩,⟨Z797,(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3857⟩⟩,⟨⟨⟨Z275,Z3987,Z275,Z275⟩,(R u82 Z1119 82),(R (R Z2005 u111 111) u119 119),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z513,Z4070,Z513,Z513⟩,(R u59 Z1345 59),(R u108 (R u98 Z2158 98) 108),Z3341⟩,⟨⟨Z670,Z4164,Z670,Z670⟩,Z1515,Z2361,Z3697⟩,⟨(R u18 (R u1 Z838 1) 18),Z1790,(R Z2697 u114 114),Z3901⟩⟩,⟨⟨⟨Z334,Z4014,Z334,Z334⟩,Z1197,Z2040,Z3003⟩,⟨⟨Z546,Z4101,Z546,Z546⟩,Z1406,(R u108 Z2255 108),Z3464⟩,⟨Z723,Z1548,Z2380,Z3763⟩,⟨Z953,(R u98 Z1829 98),Z2753,(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3951,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1012 82),Z1893,(R Z2805 u114 114)⟩,⟨⟨Z405,Z4036,Z405,Z405⟩,Z1248,Z2077,(R u108 Z3111 108)⟩,⟨⟨(R u108 Z611 108),Z4124,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1442,(R (R Z2299 u47 47) u61 61),Z3591⟩,⟨Z784,(R u95 Z1635 95),(R u34 (R u18 Z2560 18) 34),Z3826⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3972,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),(R u98 Z1944 98),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4055,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1305 18),Z2117,(R Z3229 u128 128)⟩,⟨⟨Z645,Z4145,Z645,Z645⟩,(R u95 Z1485 95),Z2335,Z3641⟩,⟨Z813,Z1752,Z2665,Z3868⟩⟩,⟨⟨⟨Z300,Z3997,Z300,Z300⟩,(R u95 Z1157 95),Z2011,Z2965⟩,⟨⟨Z522,Z4075,Z522,Z522⟩,(R u95 Z1368 95),(R u59 Z2184 59),Z3432⟩,⟨Z692,Z1533,Z2365,Z3719⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1795 u97 97),(R (R Z2721 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨Z342,(R Z4018 u23 23),Z342,Z342⟩,Z1212,Z2044,(R Z3017 u114 114)⟩,⟨⟨Z554,Z4106,Z554,Z554⟩,Z1413,(R u108 Z2259 108),Z3489⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 (R u95 Z1589 95) 127),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3771⟩,⟨Z964,(R u108 (R u98 Z1840 98) 108),Z2767,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3936,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z982 18),Z1872,Z2782⟩,⟨⟨Z352,(R Z4024 u23 23),Z352,Z352⟩,Z1223,Z2052,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z564,Z4112,Z564,Z564⟩,Z1427,(R u108 Z2267 108),Z3517⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1598 95) 127),(R u108 Z2472 108),Z3800⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3959,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1046 u23 23),(R Z1903 u97 97),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4042,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1271,Z2096,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z624,Z4130,Z624,Z624⟩,Z1455,Z2320,Z3614⟩,⟨Z789,(R u34 (R u1 Z1666 1) 34),Z2623,Z3832⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3979,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1094 18),Z1958,(R u59 Z2926 59)⟩,⟨⟨Z472,Z4061,Z472,Z472⟩,(R u82 Z1322 82),(R u34 Z2135 34),Z3323⟩,⟨⟨Z654,Z4156,Z654,Z654⟩,Z1503,Z2341,Z3661⟩,⟨Z821,Z1777,Z2680,Z3878⟩⟩,⟨⟨⟨Z315,Z4006,Z315,Z315⟩,(R u95 Z1166 95),Z2020,Z2989⟩,⟨⟨Z536,Z4081,Z536,Z536⟩,(R Z1391 u123 123),(R u108 Z2200 108),Z3451⟩,⟨Z702,Z1539,Z2371,Z3741⟩,⟨(R u82 Z906 82),(R u34 Z1803 34),Z2736,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3940,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z998 82),Z1880,Z2789⟩,⟨⟨Z395,(R Z4029 u23 23),Z395,Z395⟩,Z1227,Z2056,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R Z587 u44 44),Z4116,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1432,(R u108 Z2271 108),Z3553⟩,⟨Z777,Z1620,Z2488,Z3808⟩⟩,⟨⟨⟨Z172,Z3964,Z172,Z172⟩,Z1064,(R u34 Z1924 34),Z2901⟩,⟨⟨(R u1 Z426 1),Z4047,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1282,Z2103,Z3220⟩,⟨⟨Z631,Z4135,Z631,Z631⟩,(R (R Z1473 u31 31) u61 61),(R Z2327 u125 125),Z3618⟩,⟨Z794,(R u34 (R Z1729 u2 2) 34),(R (R Z2642 u119 119) u123 123),Z3852⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3983,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),(R (R Z1982 u47 47) u55 55),Z2948⟩,⟨⟨Z498,Z4067,Z498,Z498⟩,(R u82 Z1331 82),(R u98 Z2151 98),Z3335⟩,⟨⟨Z663,Z4161,Z663,Z663⟩,Z1510,Z2357,Z3684⟩,⟨Z826,Z1781,Z2690,Z3896⟩⟩,⟨⟨⟨Z331,Z4011,Z331,Z331⟩,(R Z1178 u119 119),Z2031,Z2997⟩,⟨⟨Z543,Z4095,Z543,Z543⟩,Z1400,(R u108 Z2252 108),Z3460⟩,⟨Z720,Z1545,Z2377,Z3760⟩,⟨Z917,(R u98 Z1826 98),(R (R Z2750 u119 119) u125 125),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3946,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1008 82),Z1887,Z2799⟩,⟨⟨Z402,(R Z4033 u23 23),Z402,Z402⟩,Z1234,Z2063,(R u59 Z3073 59)⟩,⟨⟨(R u108 Z601 108),Z4121,(R u108 Z601 108),(R u108 Z601 108)⟩,Z1438,Z2283,Z3572⟩,⟨Z781,(R (R Z1631 u31 31) u64 64),(R (R Z2539 u97 97) u114 114),Z3814⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3969,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1074,(R u98 Z1938 98),(R Z2908 u119 119)⟩,⟨⟨(R u65 Z446 65),Z4051,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1297 18),(R Z2114 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z637,Z4139,Z637,Z637⟩,Z1478,Z2331,Z3633⟩,⟨Z805,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2647,Z3860⟩⟩,⟨⟨⟨Z287,Z3988,Z287,Z287⟩,(R u82 Z1120 82),(R (R Z2008 u111 111) u119 119),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z517,Z4071,Z517,Z517⟩,(R u59 Z1351 59),(R u98 Z2160 98),Z3378⟩,⟨⟨Z671,Z4165,Z671,Z671⟩,Z1516,Z2362,Z3703⟩,⟨(R u18 (R u1 Z840 1) 18),Z1791,(R Z2699 u114 114),Z3902⟩⟩,⟨⟨⟨Z335,Z4015,Z335,Z335⟩,Z1199,Z2041,Z3004⟩,⟨⟨Z547,Z4103,Z547,Z547⟩,Z1407,(R u108 Z2256 108),Z3465⟩,⟨Z724,(R u127 (R u95 Z1583 95) 127),Z2381,Z3764⟩,⟨Z961,(R u108 (R u98 Z1836 98) 108),Z2755,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3952,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,Z1894,Z2859⟩,⟨⟨Z406,Z4038,Z406,Z406⟩,Z1254,Z2083,Z3112⟩,⟨⟨Z612,Z4125,Z612,Z612⟩,Z1443,(R (R Z2300 u47 47) u61 61),Z3594⟩,⟨Z785,(R u95 Z1637 95),(R u34 (R u18 Z2561 18) 34),Z3827⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3975,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1083 18),(R u98 Z1948 98),Z2912⟩,⟨⟨(R u65 Z452 65),Z4056,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1306 18),(R u34 Z2122 34),Z3317⟩,⟨⟨Z646,Z4147,Z646,Z646⟩,(R u95 Z1487 95),Z2336,Z3644⟩,⟨Z814,Z1753,Z2666,Z3873⟩⟩,⟨⟨⟨Z302,Z3998,Z302,Z302⟩,Z1158,Z2013,Z2966⟩,⟨⟨Z524,Z4076,Z524,Z524⟩,(R u95 Z1372 95),(R u59 Z2186 59),Z3434⟩,⟨Z694,Z1534,Z2367,Z3733⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1796 u97 97),(R (R Z2722 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨Z344,(R Z4019 u23 23),Z344,Z344⟩,Z1215,Z2045,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z556,Z4108,Z556,Z556⟩,Z1418,(R u108 Z2261 108),Z3491⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 (R u95 Z1592 95) 127),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3773⟩,⟨Z966,Z1852,Z2768,Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z983 18),Z1874,Z2783⟩,⟨⟨Z353,(R Z4025 u23 23),Z353,Z353⟩,Z1224,Z2053,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z565,Z4113,Z565,Z565⟩,Z1428,(R u108 Z2268 108),Z3521⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1599 95) 127),(R u108 Z2474 108),Z3801⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3960,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,Z1905,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4044,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1274,Z2097,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z626,Z4131,Z626,Z626⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2323 u111 111) u125 125),Z3615⟩,⟨Z790,(R u34 (R u1 Z1668 1) 34),Z2630,Z3847⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3980,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1095 18),Z1959,(R u59 Z2928 59)⟩,⟨⟨(R Z484 u2 2),Z4063,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1323 82),(R u34 Z2137 34),Z3325⟩,⟨⟨Z657,Z4157,Z657,Z657⟩,Z1504,Z2343,Z3670⟩,⟨Z822,Z1778,Z2681,Z3879⟩⟩,⟨⟨⟨Z318,Z4007,Z318,Z318⟩,Z1167,Z2021,Z2992⟩,⟨⟨Z539,Z4083,Z539,Z539⟩,Z1394,(R u108 Z2205 108),Z3452⟩,⟨Z705,Z1540,Z2374,Z3756⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3943 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z999 82),Z1881,Z2793⟩,⟨⟨Z399,(R Z4030 u23 23),Z399,Z399⟩,Z1228,Z2057,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R Z588 u44 44),Z4118,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1433,(R u108 Z2273 108),Z3555⟩,⟨Z778,(R (R Z1628 u31 31) u64 64),Z2512,Z3809⟩⟩,⟨⟨⟨Z184,Z3965,Z184,Z184⟩,Z1065,(R u98 Z1932 98),Z2904⟩,⟨⟨(R u65 Z437 65),Z4048,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1286,Z2106,Z3221⟩,⟨⟨Z632,Z4136,Z632,Z632⟩,(R u95 Z1474 95),(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨Z795,(R u98 Z1735 98),(R Z2644 u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3984,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1113 82),(R (R Z1983 u47 47) u55 55),Z2958⟩,⟨⟨(R Z509 u66 66),Z4068,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1332 82),(R u108 (R u98 Z2154 98) 108),Z3337⟩,⟨⟨Z664,Z4162,Z664,Z664⟩,Z1512,Z2358,Z3688⟩,⟨Z828,Z1782,Z2691,Z3897⟩⟩,⟨⟨⟨Z332,Z4012,Z332,Z332⟩,Z1182,Z2033,Z2998⟩,⟨⟨Z544,Z4097,Z544,Z544⟩,Z1401,(R u108 Z2253 108),Z3462⟩,⟨Z721,Z1546,Z2378,Z3761⟩,⟨Z950,(R u108 (R u98 Z1827 98) 108),(R Z2751 u125 125),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3949,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1009 82),Z1888,(R Z2802 u114 114)⟩,⟨⟨Z403,Z4034,Z403,Z403⟩,Z1235,Z2064,(R u59 Z3075 59)⟩,⟨⟨(R u108 Z607 108),Z4122,(R u108 Z607 108),(R u108 Z607 108)⟩,Z1440,Z2294,Z3582⟩,⟨Z782,(R u95 Z1633 95),(R u34 (R u18 Z2551 18) 34),Z3817⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3970,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1076,(R u98 Z1942 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4053,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1299 18),(R Z2115 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z638,Z4140,Z638,Z638⟩,Z1479,Z2332,Z3635⟩,⟨Z807,Z1746,Z2653,Z3861⟩⟩,⟨⟨⟨Z288,Z3995,Z288,Z288⟩,(R u82 Z1121 82),(R (R Z2009 u111 111) u119 119),(R Z2962 u123 123)⟩,⟨⟨Z518,Z4073,Z518,Z518⟩,(R u59 Z1357 59),(R u98 Z2163 98),Z3417⟩,⟨⟨Z677,Z4167,Z677,Z677⟩,Z1530,Z2363,Z3706⟩,⟨(R u82 (R u65 Z859 65) 82),Z1792,Z2700,Z3903⟩⟩,⟨⟨⟨Z336,Z4016,Z336,Z336⟩,Z1200,Z2042,(R Z3015 u114 114)⟩,⟨⟨Z548,Z4104,Z548,Z548⟩,Z1411,(R u108 Z2257 108),Z3467⟩,⟨Z726,(R u127 (R u95 Z1586 95) 127),Z2435,Z3765⟩,⟨Z962,(R u98 Z1837 98),Z2757,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3955,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1032,Z1898,Z2871⟩,⟨⟨(R u1 Z411 1),Z4039,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1259,Z2088,(R u108 Z3113 108)⟩,⟨⟨Z618,Z4127,Z618,Z618⟩,Z1445,(R (R Z2302 u47 47) u61 61),Z3595⟩,⟨Z786,(R u95 Z1640 95),Z2594,Z3829⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3976,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1087 18),(R u98 Z1949 98),(R u59 Z2914 59)⟩,⟨⟨Z459,Z4057,Z459,Z459⟩,(R u18 Z1308 18),(R u34 Z2125 34),Z3318⟩,⟨⟨Z648,Z4153,Z648,Z648⟩,Z1500,Z2337,Z3651⟩,⟨Z816,Z1764,Z2671,Z3874⟩⟩,⟨⟨⟨Z305,Z3999,Z305,Z305⟩,(R u95 Z1160 95),Z2016,Z2972⟩,⟨⟨Z525,Z4077,Z525,Z525⟩,(R u95 Z1378 95),(R u59 Z2190 59),Z3437⟩,⟨Z695,Z1535,Z2368,Z3735⟩,⟨(R u18 Z890 18),Z1799,(R (R Z2724 u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨Z345,(R Z4020 u23 23),Z345,Z345⟩,Z1217,Z2046,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z557,Z4109,Z557,Z557⟩,Z1423,(R u108 Z2262 108),Z3493⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 (R u95 Z1594 95) 127),(R (R Z2459 u47 47) u64 64),Z3774⟩,⟨Z967,Z1866,Z2778,Z3930⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
