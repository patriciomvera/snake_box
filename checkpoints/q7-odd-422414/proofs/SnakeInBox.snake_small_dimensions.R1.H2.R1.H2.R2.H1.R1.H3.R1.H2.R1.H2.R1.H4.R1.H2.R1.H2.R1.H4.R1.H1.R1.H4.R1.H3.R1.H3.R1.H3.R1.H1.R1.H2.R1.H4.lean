import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2518939 : Store4 := (node (node (node (node (node (lf 90119) (lf 97318524493969) (lf 123709890961569) (lf 15704752156)) (node (lf 10537345173) (lf 846779546229620890) (lf 958547) (lf 14362820694)) (node (lf 87971601760398) (lf 15638077641) (lf 3309861) (lf 136354475212896)) (node (lf 126456052383911) (lf 16443449557) (lf 3441009) (lf 126456052383911))) (node (node (lf 2885902347) (lf 12685058227) (lf 57731273252903) (lf 131951999451166)) (node (lf 118208171548823) (lf 139100905971869) (lf 1693419988130267192) (lf 15369502784)) (node (lf 53328528777233) (lf 7315628109) (lf 3522871) (lf 16644915320)) (node (lf 8560118009301034123400) (lf 66526963769431) (lf 83572547584016) (lf 8560118009301034123400))) (node (node (lf 43432789794823) (lf 101167352135830) (lf 108807456308923179341512744) (lf 100067235512366)) (node (lf 10671595675) (lf 614467) (lf 2040049) (lf 117661569302606)) (node (lf 106113677893785) (lf 1712209) (lf 3342667) (lf 106113677893785)) (node (lf 15906218155) (lf 123709622395033) (lf 136349106503696) (lf 15906218155))) (node (node (lf 6493974569610265067656) (lf 106115288719529) (lf 132507057873069) (lf 105565330604086)) (node (lf 121508719763613) (lf 98531217821732469624815622) (lf 3547567) (lf 131955757547606)) (node (lf 1876141) (lf 132505178579089) (lf 3440993) (lf 1876141)) (node (lf 96768768655502) (lf 123709890977949) (lf 131951596797976) (lf 96768768655502)))) (node (node (node (lf 4764852231) (lf 106114751733905) (lf 13060754226330580041762) (lf 95668115193886)) (node (lf 117108525703317) (lf 35738221912093) (lf 811059) (lf 1876154)) (node (lf 35736342749213) (lf 1663051) (lf 3162411) (lf 1917029)) (node (lf 7046832169) (lf 1540279456911474758) (lf 3539313) (lf 7046832169))) (node (node (lf 95118293082253) (lf 16443220149) (lf 1612345298024710182) (lf 12214255651)) (node (lf 14429905047) (lf 35738222010417) (lf 1121530463204868280) (lf 136352327729216)) (node (lf 53330676293657) (lf 14832771277) (lf 3408193) (lf 16913465464)) (node (lf 129204361732267) (lf 66526963769429) (lf 100065222246416) (lf 129204361732267))) (node (node (lf 113810124972175) (lf 35737953558581) (lf 132506789159081) (lf 113261375242286)) (node (lf 14698127515) (lf 1679561) (lf 1974465) (lf 15369617486)) (node (lf 123705863905425) (lf 62127843434569) (lf 3457359) (lf 123705863905425)) (node (lf 8707709976289488486540) (lf 121510733439179) (lf 95667712540696) (lf 8707709976289488486540))) (node (node (lf 7674638256168252850312) (lf 136901614297241) (lf 9298240007367613317292) (lf 14631223350)) (node (lf 6936696433977169445004) (lf 127008023109831) (lf 3522841) (lf 1785957)) (node (lf 30239724216359) (lf 1728595) (lf 3539297) (lf 30239724216359)) (node (lf 62125695688749) (lf 121510733389981) (lf 95667980976156) (lf 62125695688749)))) (node (node (node (lf 110511187435657) (lf 3691421747) (lf 827491) (lf 10603749406)) (node (lf 47832447000599) (lf 106115557187741) (lf 8121131093) (lf 16644522104)) (node (lf 53328528793625) (lf 129206509478091) (lf 3440943) (lf 16644874360)) (node (lf 11342766217) (lf 118211661586583) (lf 3424633) (lf 11342766217))) (node (node (lf 1171471) (lf 30239992635415) (lf 127558852821158) (lf 14362001443)) (node (lf 119309428072601) (lf 1441187618644951072) (lf 16980353213) (lf 1785923)) (node (lf 106113677910173) (lf 1504246261309063182) (lf 3522881) (lf 106113677910173)) (node (lf 128654538801323) (lf 136903762043093) (lf 113259361976336) (lf 128654538801323))) (node (node (lf 113260302041231) (lf 66524279136297) (lf 129758144512202) (lf 11677769774)) (node (lf 120409073901723) (lf 1876173) (lf 3187075) (lf 136353267253326)) (node (lf 352291) (lf 62128917192781) (lf 3424599) (lf 352291)) (node (lf 1360113478899417126) (lf 120960977551514) (lf 10201096216) (lf 1360113478899417126))) (node (node (lf 1269911) (lf 9150449853405433495704) (lf 1657386792527921232) (lf 126456051843126)) (node (lf 1302559) (lf 1646665) (lf 3440927) (lf 16107913328)) (node (lf 56628003266567) (lf 14698602707) (lf 3457383) (lf 56628003266567)) (node (lf 62126769446959) (lf 139103322218701) (lf 10469531676) (lf 62126769446959)))) (node (node (node (lf 2885787659) (lf 1482805) (lf 1908965) (lf 123155906297886)) (node (lf 10671562903) (lf 103916399599773) (lf 1135041811574325428) (lf 117660629778496)) (node (lf 18143888220177) (lf 128656686547147) (lf 3359031) (lf 131956831289446)) (node (lf 15637815465) (lf 118761685827734) (lf 3187075) (lf 15637815465))) (node (node (lf 25840603750411) (lf 1396146124410372118) (lf 1908841) (lf 1916963)) (node (lf 7969822186296669536392) (lf 12953526433) (lf 2072825) (lf 1916995)) (node (lf 123705863954585) (lf 114363102478534) (lf 3293509) (lf 123705863954585)) (node (lf 7315267629) (lf 136903762043081) (lf 15369109520) (lf 7315267629))) (node (node (lf 82209907429036952849072140) (lf 66524816023577) (lf 1941613) (lf 131953073193006)) (node (lf 51129237069845) (lf 47834058006599) (lf 3350935) (lf 14362124374)) (node (lf 1417385) (lf 114912858316945) (lf 3244381) (lf 1417385)) (node (lf 97318524477583) (lf 53332555702301) (lf 123155503644696) (lf 97318524477583))) (node (node (lf 1728667) (lf 846779546229620890) (lf 16175177905) (lf 16912924726)) (node (lf 88521357615247) (lf 14564270279) (lf 3178789) (lf 15369764960)) (node (lf 127005875314855) (lf 14832804051) (lf 3244397) (lf 127005875314855)) (node (lf 62126769446929) (lf 1585320401323098192) (lf 123155772080156) (lf 62126769446929))))) (node (node (node (node (lf 1161964990027087878) (lf 132503030849705) (lf 15101304993) (lf 131951865233436)) (node (lf 12147957909) (lf 102816283967642) (lf 958515) (lf 1786042)) (node (lf 87421510402190) (lf 15638143177) (lf 3326245) (lf 16913268832)) (node (lf 1384489) (lf 16443482325) (lf 3457393) (lf 1384489))) (node (node (lf 5033517067) (lf 16443154611) (lf 1612345848116297798) (lf 136350046027806)) (node (lf 118209782161559) (lf 139100905906333) (lf 1693419988130136120) (lf 126456722931776)) (node (lf 53330676293661) (lf 100344827939109294114947084) (lf 3277117) (lf 2064618)) (node (lf 1400875) (lf 53332287348761) (lf 85771570872336) (lf 1400875))) (node (node (lf 43433863536647) (lf 101167352037526) (lf 108807751456828358694338600) (lf 12483674158)) (node (lf 102815008792731) (lf 680003) (lf 2040033) (lf 14631419982)) (node (lf 123705863938201) (lf 53331750412365) (lf 3391821) (lf 123705863938201)) (node (lf 12685025453) (lf 136903761928345) (lf 16912613392) (lf 12685025453))) (node (node (lf 7674566190327676371080) (lf 106115288719513) (lf 139104127639757) (lf 12214362166)) (node (lf 103914386137229) (lf 118211393167559) (lf 3522833) (lf 136353804124246)) (node (lf 1876149) (lf 123709085524113) (lf 3473761) (lf 1876149)) (node (lf 96218677297294) (lf 139103053766869) (lf 136349643374616) (lf 96218677297294)))) (node (node (node (lf 2617434119) (lf 132503030800529) (lf 15436906723) (lf 100066161770526)) (node (lf 1237015) (lf 1423171020843745308) (lf 679987) (lf 15436562534)) (node (lf 53328528793629) (lf 43435877294091) (lf 3244331) (lf 1917157)) (node (lf 7046897705) (lf 1540279456911474710) (lf 3359091) (lf 7046897705))) (node (node (lf 112710479126669) (lf 16443154581) (lf 128108608643239) (lf 1523747)) (node (lf 118209782210711) (lf 1441187618913452080) (lf 16980549869) (lf 16913006656)) (node (lf 53330676293649) (lf 15906513101) (lf 3440961) (lf 53330676293649)) (node (lf 129205167038635) (lf 66526963769417) (lf 12483428368) (lf 129205167038635))) (node (node (lf 113811198713999) (lf 66524279136309) (lf 9150666052578913616040) (lf 117659421818926)) (node (lf 120409073885339) (lf 1745097) (lf 1843393) (lf 126457662455886)) (node (lf 8265006124671624773784) (lf 62128917192783) (lf 3490127) (lf 8265006124671624773784)) (node (lf 1433647) (lf 121510733373595) (lf 100065759117336) (lf 1433647))) (node (node (lf 7674638256168252833928) (lf 106115288604825) (lf 1974385) (lf 123157516910646)) (node (lf 8117288054694580748428) (lf 117661570236615) (lf 3244315) (lf 1876186)) (node (lf 56628003282983) (lf 120410953392339) (lf 3342691) (lf 56628003282983)) (node (lf 35737416622121) (lf 139103053766813) (lf 100066027552796) (lf 35737416622121)))) (node (node (node (lf 110512261177481) (lf 102816619602099) (lf 860261) (lf 113260301500446)) (node (lf 30238650327047) (lf 139101174472891) (lf 8121131061) (lf 2064570)) (node (lf 35736342749201) (lf 129207314784459) (lf 3457327) (lf 2064485)) (node (lf 15637749927) (lf 118761685926086) (lf 3449251) (lf 15637749927))) (node (node (lf 25840603766799) (lf 1396146674501828646) (lf 1044962122311188646) (lf 1785891)) (node (lf 6789122479188201341064) (lf 12953559225) (lf 139104664395965) (lf 15033172035)) (node (lf 123705863954589) (lf 1504246261309030414) (lf 3547567) (lf 123705863954589)) (node (lf 4094009387) (lf 119311441764505) (lf 117657408552976) (lf 4094009387))) (node (node (lf 113261375783055) (lf 66524279136281) (lf 129758144512170) (lf 15369355310)) (node (lf 14698373275) (lf 1876181) (lf 3227907) (lf 16913121358)) (node (lf 417827) (lf 62128917192777) (lf 3473751) (lf 417827)) (node (lf 1360113478899417102) (lf 120410617757850) (lf 113259898847256) (lf 1360113478899417102))) (node (node (lf 1466519) (lf 9150449853405299277976) (lf 1657386792527921200) (lf 15704965174)) (node (lf 1288047087694594070) (lf 7047094345) (lf 3473695) (lf 16644784248)) (node (lf 88859811120682653817520134) (lf 1744981) (lf 3539303) (lf 88859811120682653817520134)) (node (lf 62125695688721) (lf 123709890863261) (lf 113260167282716) (lf 62125695688721)))) (node (node (node (lf 5033271307) (lf 4094107701) (lf 1941733) (lf 15369224222)) (node (lf 12282175639) (lf 139100906021037) (lf 2039929) (lf 14631305280)) (node (lf 35736342732825) (lf 6241755211) (lf 3424567) (lf 136354877866086)) (node (lf 12416524425) (lf 118211594469526) (lf 3219847) (lf 12416524425))) (node (node (lf 43432789794827) (lf 101717107957927) (lf 66528037642343) (lf 16107044899)) (node (lf 1269787) (lf 12953460897) (lf 2072817) (lf 16107044931)) (node (lf 106113677910161) (lf 114363102478478) (lf 3342661) (lf 106113677910161)) (node (lf 7315365933) (lf 119311441666201) (lf 126453501706256) (lf 7315365933))) (node (node (lf 82209907429036952849072136) (lf 106115288719541) (lf 1639370194458083372) (lf 136351119769646)) (node (lf 51131384569883) (lf 56630151028807) (lf 3449251) (lf 15369683030)) (node (lf 1482921) (lf 132505178595529) (lf 3318163) (lf 1482921)) (node (lf 96218744414351) (lf 1567303803253391388) (lf 15369175064) (lf 96218744414351))) (node (node (lf 1728691) (lf 103366643826858) (lf 16175145137) (lf 12886425664)) (node (lf 87421577519247) (lf 15638012103) (lf 3195173) (lf 126458870415456)) (node (lf 127005875364007) (lf 16443416787) (lf 3309933) (lf 127005875364007)) (node (lf 97318524526737) (lf 1585320401323098144) (lf 10469810204) (lf 97318524526737))))) (node (node (node (node (lf 2617319431) (lf 132503030849681) (lf 1013430876934635680) (lf 136349911810076)) (node (lf 14295441557) (lf 1548349) (lf 7852417075) (lf 15033909344)) (node (lf 1318945) (lf 14564270217) (lf 3162407) (lf 15435874405)) (node (lf 3825541159) (lf 9003002018649834406036) (lf 3482023) (lf 3825541159))) (node (node (lf 24740957888523) (lf 12685090997) (lf 1612345848116297766) (lf 16912728094)) (node (lf 12282224791) (lf 9298023808193998979228) (lf 1693419987324829752) (lf 15705047104)) (node (lf 35736342700049) (lf 14832738507) (lf 3350935) (lf 136355548954736)) (node (lf 1342096881098178570) (lf 66526426882121) (lf 86871082516496) (lf 1342096881098178570))) (node (node (lf 43433863667727) (lf 100617260679318) (lf 132506789404873) (lf 105564793733166)) (node (lf 120407194837147) (lf 811075) (lf 2040001) (lf 123159127523406)) (node (lf 106113677893777) (lf 62127843434573) (lf 3359055) (lf 106113677893777)) (node (lf 15906250925) (lf 9150593986187843240136) (lf 85772107743256) (lf 15906250925))) (node (node (lf 7674638247921714299016) (lf 101717107875993) (lf 139104127639725) (lf 113261912113206)) (node (lf 121508719730837) (lf 127007486189767) (lf 3326229) (lf 16913186902)) (node (lf 125356406571176) (lf 132505178546321) (lf 3490145) (lf 125356406571176)) (node (lf 1450033) (lf 121510733455517) (lf 16912678936) (lf 1450033)))) (node (node (node (lf 4765048839) (lf 8855301943827497320616) (lf 15705342179) (lf 12483543070)) (node (lf 30238650343447) (lf 106115557187765) (lf 1666395640378834994) (lf 1917114)) (node (lf 18144022437905) (lf 1486229663507824650) (lf 3326251) (lf 16107044965)) (node (lf 11879653543) (lf 1540279456911376406) (lf 3252619) (lf 11879653543))) (node (node (lf 112161729937549) (lf 1499191) (lf 127008828350631) (lf 12885426211)) (node (lf 1253401) (lf 1441187618913452064) (lf 16980484317) (lf 13825065027)) (node (lf 88521357631641) (lf 15906611405) (lf 3473729) (lf 88521357631641)) (node (lf 129205167055019) (lf 66526963769369) (lf 105562780467216) (lf 129205167055019))) (node (node (lf 113811198828687) (lf 35737953558553) (lf 130307900137643) (lf 14631157806)) (node (lf 12550660251) (lf 1876169) (lf 1135043461647171776) (lf 15705161806)) (node (lf 8265006124671490523280) (lf 53331750412305) (lf 3539279) (lf 8265006124671490523280)) (node (lf 26941189316623) (lf 120960977617098) (lf 12483493912) (lf 26941189316623))) (node (node (lf 1466517) (lf 9150449853405433594024) (lf 62129722695729) (lf 12214640694)) (node (lf 8117414157133615939732) (lf 126457663258823) (lf 3391773) (lf 15436824678)) (node (lf 30239724199943) (lf 14430150867) (lf 3359079) (lf 30239724199943)) (node (lf 62125695688745) (lf 139103322218709) (lf 12483526684) (lf 62125695688745)))) (node (node (node (lf 109962438246537) (lf 12550840499) (lf 893029) (lf 117658348077086)) (node (lf 47830836371463) (lf 103916399665309) (lf 1135043461982748852) (lf 12885450816)) (node (lf 53328528793617) (lf 129207314800843) (lf 3506479) (lf 2064613)) (node (lf 12416589993) (lf 118761685926038) (lf 3506553) (lf 12416589993))) (node (node (lf 43432789811215) (lf 1396146674501828630) (lf 127558852591782) (lf 15033172003)) (node (lf 7969714099905612644488) (lf 12953559201) (lf 139104127525053) (lf 1876035)) (node (lf 88521357598865) (lf 1504245711217672206) (lf 3178821) (lf 88521357598865)) (node (lf 7315234859) (lf 123709622509769) (lf 14630912016) (lf 7315234859))) (node (node (lf 113261375897743) (lf 66524816023605) (lf 129758144315562) (lf 126455514972206)) (node (lf 1286173) (lf 125358554317000) (lf 3293443) (lf 14631485526)) (node (lf 811043) (lf 62128917192721) (lf 3490135) (lf 811043)) (node (lf 1360113478899384334) (lf 1810525) (lf 117657945423896) (lf 1360113478899384334))) (node (node (lf 1728663) (lf 103916399583387) (lf 1657386792527724592) (lf 131953610063926)) (node (lf 1288047087694594062) (lf 7047159881) (lf 3490079) (lf 2064602)) (node (lf 100617059377319) (lf 6241853525) (lf 3211625) (lf 100617059377319)) (node (lf 62126769446957) (lf 9298167940976408625308) (lf 117658213859356) (lf 62126769446957)))) (node (node (node (lf 2885804043) (lf 7852236853) (lf 2007269) (lf 126454441230366)) (node (lf 14429659287) (lf 139100906021021) (lf 66527500640313) (lf 123158187999296)) (node (lf 53328528777241) (lf 6241787981) (lf 3473719) (lf 16913317990)) (node (lf 15637881001) (lf 1777753) (lf 3416479) (lf 15637881001))) (node (node (lf 43433863536651) (lf 828762948696850582) (lf 66528037642313) (lf 16643981347)) (node (lf 17044376608779) (lf 869298094524989600) (lf 2072801) (lf 16643981379)) (node (lf 123705863954577) (lf 114363102445710) (lf 3162439) (lf 123705863954577)) (node (lf 11879686315) (lf 123709622493337) (lf 15704653840) (lf 11879686315))) (node (node (lf 88520417992841) (lf 101717107974297) (lf 139104396091627) (lf 16912859182)) (node (lf 85835946946058649289785356) (lf 56630687948871) (lf 3482023) (lf 126458199326806)) (node (lf 1876137) (lf 114912858284177) (lf 3375457) (lf 1876137)) (node (lf 96768768688294) (lf 123709890977997) (lf 126454038577176) (lf 96768768688294))) (node (node (lf 945853788618670228) (lf 103366643826842) (lf 1085497268139327664) (lf 1523779)) (node (lf 87971601793174) (lf 13490512009) (lf 3227941) (lf 15705309280)) (node (lf 100067236446375) (lf 14295916693) (lf 3285391) (lf 100067236446375)) (node (lf 132503030849709) (lf 1585320401323032608) (lf 15369207836) (lf 132503030849709))))) (node (node (node (node (lf 2617368583) (lf 132503030833297) (lf 1859683) (lf 16912711708)) (node (lf 99516339658901) (lf 35738221977629) (lf 811091) (lf 1523813)) (node (lf 18144022470673) (lf 15638012041) (lf 3326247) (lf 15436914790)) (node (lf 3825606697) (lf 1761367) (lf 3506545) (lf 3825606697))) (node (node (lf 42333143932939) (lf 16443187381) (lf 1612345848116068390) (lf 11677319203)) (node (lf 14429708439) (lf 1581121) (lf 16712016057) (lf 131954281152576)) (node (lf 53328528744465) (lf 15906480331) (lf 3375425) (lf 16913399920)) (node (lf 102816082665643) (lf 66526426882073) (lf 95667175669776) (lf 102816082665643))) (node (node (lf 96217938927759) (lf 1515577) (lf 132506789404841) (lf 11677491246)) (node (lf 12550643867) (lf 11953940565911115726914) (lf 1974497) (lf 13825253454)) (node (lf 106113677861009) (lf 53331750412361) (lf 3440975) (lf 106113677861009)) (node (lf 15906349229) (lf 9150593986187708924056) (lf 86871619387416) (lf 15906349229))) (node (node (lf 7674638256168252850316) (lf 136901614297257) (lf 8855504637150434525356) (lf 117659958689846)) (node (lf 121508719730829) (lf 127008023060679) (lf 3424537) (lf 15034171488)) (node (lf 1368103) (lf 8855446076609906966728) (lf 3514795) (lf 1368103)) (node (lf 35737416622125) (lf 139103053766861) (lf 86871887822876) (lf 35737416622125)))) (node (node (node (lf 92919001391241) (lf 1466419) (lf 1876069) (lf 105563719991326)) (node (lf 47830836387863) (lf 106115557187757) (lf 2007157) (lf 16107651184)) (node (lf 35736342749209) (lf 120410416455883) (lf 3359023) (lf 16108003440)) (node (lf 12416524455) (lf 1540278906820018198) (lf 3375481) (lf 12416524455))) (node (node (lf 112161730035853) (lf 31339772698647) (lf 127558852821190) (lf 13825064995)) (node (lf 84628054252200188107210772) (lf 1441187618913386528) (lf 16980484285) (lf 14362001475)) (node (lf 88521357631633) (lf 1504246261309063238) (lf 3506497) (lf 88521357631633)) (node (lf 102266259734699) (lf 123709622509781) (lf 9664225296) (lf 102266259734699))) (node (node (lf 95668115996815) (lf 66524816023607) (lf 129207851638955) (lf 123156980039726)) (node (lf 14698143899) (lf 1745101) (lf 3162371) (lf 131955220676686)) (node (lf 319523) (lf 62127843434513) (lf 3359063) (lf 319523)) (node (lf 25841409253391) (lf 120960977617050) (lf 105563317338136) (lf 25841409253391))) (node (node (lf 1728661) (lf 9150449853405433594008) (lf 62129454063665) (lf 15369420854)) (node (lf 8117414155484147122316) (lf 126458200129735) (lf 3359007) (lf 1917146)) (node (lf 56628540203047) (lf 14698586323) (lf 3424615) (lf 56628540203047)) (node (lf 35737416622097) (lf 123709890928797) (lf 105563585773596) (lf 35737416622097)))) (node (node (node (lf 109962438312073) (lf 12550856883) (lf 1876195) (lf 14631026718)) (node (lf 47832447049751) (lf 139100906021045) (lf 1117027413064843444) (lf 113262583201856)) (node (lf 53330676293663) (lf 119860593524939) (lf 3522863) (lf 15705358438)) (node (lf 11879653513) (lf 972895731106496662) (lf 3539321) (lf 11879653513))) (node (node (lf 43433863553039) (lf 1396146674501730326) (lf 127008761233574) (lf 1876003)) (node (lf 7969822190145161576596) (lf 12953526449) (lf 1139544861982818492) (lf 15435874371)) (node (lf 106113677910169) (lf 113813078204559) (lf 3227973) (lf 106113677910169)) (node (lf 4094042157) (lf 123709622509721) (lf 123154966773776) (lf 4094042157))) (node (node (lf 1187857) (lf 66524816023593) (lf 129207784521898) (lf 15704899630)) (node (lf 33537051025429) (lf 1630279) (lf 3326211) (lf 123159664394326)) (node (lf 10773348927599370633250) (lf 132505178595533) (lf 3539287) (lf 10773348927599370633250)) (node (lf 1360112928808026126) (lf 53332555767837) (lf 14630977560) (lf 1360112928808026126))) (node (node (lf 1466523) (lf 102816351084699) (lf 1657386792259289136) (lf 136351656640566)) (node (lf 1288047087694561294) (lf 14027399367) (lf 3522847) (lf 15033213024)) (node (lf 127005338443943) (lf 14564368595) (lf 3342697) (lf 127005338443943)) (node (lf 62126769446953) (lf 1843297) (lf 14631010332) (lf 62126769446953)))) (node (node (node (lf 5033287691) (lf 12416622771) (lf 1892455) (lf 15704768542)) (node (lf 100615985504407) (lf 139101174472861) (lf 1693419988130267224) (lf 12885729344)) (node (lf 35736342732817) (lf 7315529805) (lf 3506487) (lf 16108044400)) (node (lf 15637749897) (lf 53332287348809) (lf 3383707) (lf 15637749897))) (node (node (lf 25840603750407) (lf 101167352135846) (lf 66528037642281) (lf 2064419)) (node (lf 155033018785802) (lf 581699) (lf 2072769) (lf 2064451)) (node (lf 88521223381137) (lf 113813011087502) (lf 3162443) (lf 88521223381137)) (node (lf 12684992683) (lf 136903762026649) (lf 131951059927056) (lf 12684992683))) (node (node (lf 114908697043081) (lf 136901614297269) (lf 132507057873101) (lf 12483739702)) (node (lf 103914654638221) (lf 47834057990151) (lf 3514795) (lf 15705227350)) (node (lf 1482925) (lf 123709085556881) (lf 3408225) (lf 1482925)) (node (lf 96768768688270) (lf 139103322218715) (lf 15704719384) (lf 96768768688270))) (node (node (lf 1243039680132481045) (lf 103366643761306) (lf 958563) (lf 13825949774)) (node (lf 87971601793166) (lf 14564335817) (lf 3260709) (lf 131956428636256)) (node (lf 126455515512999) (lf 14832836821) (lf 3375473) (lf 126455515512999)) (node (lf 106114751783081) (lf 1585320401054597152) (lf 126454307012636) (lf 106114751783081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1912395c41508b5 0x16b2396c1f303f2 0x1cb639685a703e2 0xb52397c34b065d) (w 0xbdc19d473185fe 0x167c2b64733867e 0x13be2cf84ee8e6b 0x1ce607987378a4e)) (q (w 0x149a39dc5930a21 0x1384298473d8b3e 0x14ba39fc2b10a63 0x1d0627a82b109be) (w 0x14ac3a1c5930b21 0xf1e17f83c68e8b 0x143a3a3c3bb05a9 0x13bc2c747498b3e))) (q (q (w 0x1d362c985608e97 0x1d3e1ff85918b22 0x45c1ff47518946 0x1d5621d849e8ea7) (w 0x3dc3abc4ef0ab9 0x1d6e2cf858e8eb3 0x16ea3aec59f0ab9 0x15c22ddc71906aa)) (q (w 0x1cf4287475f89ba 0x1cf63ad85188a1f 0x112a3adc3150799 0x167c2bf47618326) (w 0xd641ae82d48ec7 0x13de27084f686b3 0x13f43b2c58d0af1 0x1d9429b476788b6)))) (q (q (q (w 0x78a22dc2c708b6 0x5bc0e84765835a 0x1dae3a4857e8ed3 0x13ca3b6c1f10561) (w 0x3fa3b7c5130b0a 0xf3a3b8c10100e2 0x67411f4773819e 0x16da3bac179086a)) (q (w 0x1b523bbc1170226 0x1de608283ff0742 0xffc24ec49d08ed 0x149c2ae857f0562) (w 0x1b5417486ec8ef7 0x1dfe05581028efb 0xe623c0c24f0465 0x15b23c1c2f705fe))) (q (q (w 0x1dbc07a456d8ec6 0x1a741ef86aa8f0b 0xc5430047878d36 0x10c23c4c5f70be6) (w 0x12ec381478b82f6 0x1e3e25e85e48f1b 0x1e46157873701ed 0x1e4e35582910d25)) (q (w 0x1e4c14f829d0cf5 0x192c05080fc8f27 0x13433247958c12 0x159c2b247978c82) (w 0x15223cdc52f0f33 0x159c2a545498b0a 0x136c28d45158a2a 0x16163ab83fc8a97))))) (q (q (q (q (w 0x31c3cec0c90d05 0xb1c26c853a8f3f 0xba419c47a18a06 0x1e9625e86248f47) (w 0xfb61f883ed05a9 0xfc61f3830f07a1 0x1b0a3a3c3b30e8d 0x144a3d3c64d009a)) (q (w 0x14b40ea851389ba 0x1eae2cf85188f53 0x149a3d6c7450945 0x1ec611b87af8f56) (w 0x8dc26fc4df0a3d 0x164c2a844f589ea 0xe343dac4f10f67 0x153e2cf854e8f6f))) (q (q (w 0x152c27847b98b1e 0x138627085168f77 0x1ecc2a3451783aa 0x199c12786e28f7b) (w 0x5ec12247bf8d32 0x1f0e1f382d48f83 0x19ac33383a10ced 0x1f1e2a7855c8f8b)) (q (w 0x19ac34e824f0e01 0x1f2e25e86788f93 0xb1a3e6c6db02c9 0x1c540b245358a6a) (w 0x55c26c85028f9f 0x140e04c80fc89b3 0xa4c13e47d1819a 0x1f56149827e8fa7)))) (q (q (q (w 0x40a3ebc79b055d 0xdc41ca47d981a2 0x1f760d681dc8fb7 0x40a3efc1ad08a9) (w 0x1d9c0ab47e1809a 0x1f8e3d482ae8ecf 0x2943f2c0cf01f9 0x1fa62cf85448fcf)) (q (w 0x1fb619987eb8aba 0x13ca3f7c56f084d 0x136c3f747f18a92 0x146e39d851a89b7) (w 0x10d239dc7b701ed 0x5ec0f147b782f6 0x1fce21d84268fdf 0x3da3fac74101ed))) (q (q (w 0xe523fbc1d50ede 0x9021d9c3b306da 0x1fee04d87f9842e 0x196a3fec4dd0b05) (w 0x11523ffc64b0742 0x9ba400c1bf038e 0x162a137c27102b6 0x4b407e42718b3e)) (q (w 0xc622cfc0a10b17 0x200e1e783d3064a 0x9f2402c0c101f9 0x75a403c21f044a) (w 0x1664267451b8a36 0x20260ab800309f2 0x128a405c4390941 0xeb4251480d8922)))))) (q (q (q (q (q (w 0x74c28782ae901f 0x134426780029023 0x134617b82ee899f 0x1cf611b873d0949) (w 0x134619f84d10675 0x204e126824f0bc5 0x2056320824f0c89 0xb5240bc0d1079d)) (q (w 0xc54228481986b6 0x203e129880e9037 0x102a214c16f0851 0x137428e440b882e) (w 0x68c22c84528a3b 0x207e3d78780903b 0x117422948218562 0x15163b185449047))) (q (q (w 0x77a26ec4dd0a59 0x13742c14763835a 0x183a2c1c2b109bb 0x12d42284825849e) (w 0x1f0e1f187c2904f 0x20a6069837107a5 0x125a415c07501f9 0x1ebc11a43818702)) (q (w 0x34c1e7482d855a 0x6fc0e181de905f 0x20ce0c681de9063 0x15c2111c223092d) (w 0x1dac0e9451d8a3a 0x10ce0c884328ae3 0xf4a29fc5990a7d 0x10e4252476b862a)))) (q (q (q (w 0x19640f785be906b 0x1aa241bc1cb03e2 0xbe4176483984a6 0xe5241dc39b072a) (w 0x164c2b744018802 0x5fc0c782408adf 0x20fe1ee83d0907b 0xb52420c3dd0799)) (q (w 0x10041e7484386fe 0x211617c83948803 0x40a192c325079d 0xed416a4847819e) (w 0x56413943af875e 0x212e1d384a29093 0x8da426c40301fd 0x11d2213c4270a3a))) (q (q (w 0x63c0bf451d8ae2 0x15c641e824482ff 0x20f605280fd00ee 0xb523d0c7a102ad) (w 0xbaa009c15d0026 0x1f5c1fd484f85f2 0x21461aa83fe8faf 0xf422c3c5670b0d)) (q (w 0x1f42429c3e70626 0xc5419c48558272 0x21661d183fa90af 0xe2a422c8450735) (w 0xc941e9485b8f6a 0x217604780f2864b 0x10d242fc42d0815 0x3da430c30105ee))))) (q (q (q (q (w 0xab23ddc2350f76 0x34413e47ad8f5a 0xf4c227828290c7 0x1fac1fc486581a2) (w 0xffa433c34b0662 0xb52434c38d0f8e 0xffa1dec3c1077a 0x21ae07a83c18eae)) (q (w 0x10ec1d6874f0949 0x1c0c25c87008e9f 0x21be097877090db 0xe6a00bc01700d5) (w 0x20cc0f1487185d2 0x132c25e82a49067 0x21d6231845090e7 0x4d408048778622))) (q (q (w 0x15962c3856490f3 0xcba2c3c0c501fd 0x155243dc3ff0fd6 0xa1413f44df89be) (w 0x15443a683fa90fb 0x1d361e080f28aa3 0x10c243fc34b08e1 0xffa440c179088e)) (q (w 0x4fc0174883868e 0xb1a442c06500d2 0x28c2e4453b8a76 0x14663ae8518910f) (w 0x1d76048812910d1 0x108a444c10501f9 0x10ec1a584710ada 0x15562b385548adb)))) (q (q (q (w 0xce2290c5330a41 0x15941fc45678682 0x1514238488b88e2 0x1822446c34b0e5e) (w 0xce2447c5a70092 0xd2c23a42ef85de 0x224e04b80f29123 0xe2a44ac43b0845)) (q (w 0xb1a44bc5610f66 0xbac21745378a6e 0x10bc3b084369133 0xbbe18882ee8ec3) (w 0xfe2420c3131081 0xb1a44dc38d0f8e 0x6e422d42c78a72 0x14e62c8849e8373))) (q (q (w 0x223e08b812b111d 0xeb41ca809d0b91 0x3042f4489d873a 0x45c09187950c12) (w 0xffa3cac387020a 0x25c11a47ed8fda 0xe160448384913f 0x228632a88950cb1)) (q (w 0x191440a8259110d 0x12943a282ac910f 0x2296148827c9147 0xe4a453c2dd0e5d) (w 0x1ee41c448a985d2 0x22b612682b09157 0x126224bc41d092d 0x107424a4499883a))))))) (q (q (q (q (q (q (w 0x119e20d8466892b 0x11a2225c4190895 0x10741c044698836 0x88e20e82228703) (w 0xb8220ec4130881 0xb0418642e1857e 0x6960a881a4861b 0x5ca220c4130885)) (q (w 0x5542044173829e 0xece04e83b282ab 0xa204c3a30eb9 0x135c001444389aa) (w 0xe269800289ab 0x55a269c4f902ad 0x13f40ab44d789f6 0x13ee27f815689f3))) (q (q (w 0xc8a0abc50102ad 0x167427643238a86 0xc8e2ce832289db 0x138a273c59309cd) (w 0x14cc27444e38a66 0x13f62cc853c89d3 0x142227fc5990a09 0x166c26b45018b32)) (q (w 0xe2c6800289af 0x14da27cc58d09f1 0x15f427d45058b1a 0x110e2ad844289f7) (w 0x1392163c55b058d 0x149428344e58a4a 0x1426292850c8a0f 0x55226ac52509a9)))) (q (q (q (w 0x10320aac411058a 0xdec111440d882e 0x104645587548447 0x6c2286c0750ae1) (w 0x1496141827d037e 0x1ee41c5453380f2 0x1fc407a45378946 0x9f22a1c3350a7b)) (q (w 0x25426a455b8186 0x1d14252457d81ee 0x59c21a458d8562 0x14f629e83308b27) (w 0x14da2ccc035069e 0x2ac30445378122 0x167622c84508b37 0x115c3a2c1c108d1))) (q (q (w 0x94c29b475d88a2 0x135c2ba841c8a6f 0x135e06883d0883b 0x1c41ca45758c12) (w 0x22ae00a80b88f73 0x22be15884dd08ed 0x592286c07b0a19 0x2417048b18ca6)) (q (w 0xd2c198872f0013 0x10e40b384309167 0x22de0508394916b 0xab245cc5310a99) (w 0x1e542e448bb8252 0xe6403a83928f2b 0x22fe25d865c917b 0xcba3cac1290f29))))) (q (q (q (q (w 0x1912004c3310012 0xcba3cac4bf0f2a 0xc62460c31d0636 0x15641ed4319864e) (w 0xc4c22843db8a0a 0x7c186450588be 0x6e200fc333065e 0x10ec23884770642)) (q (w 0x156616b83988373 0xfea2bbc4d90aed 0x231615688c38f36 0x1fea463c3d5105d) (w 0x85c13e48c9848e 0xf4a1e5c3cb1197 0x12c41e588cd81a6 0x1e021e5c6430cba))) (q (q (w 0x129424184390b26 0x164e32088150946 0x12fc322882f0796 0x1d0c2b485210cba) (w 0x190c46383f90ac2 0xf2e45f86590696 0xb5c39783091199 0xfe42ae87e90796)) (q (w 0x19641a58643118e 0x34407e43cb917e 0x1d4c04581050c12 0x23363cc838b07fe) (w 0x16562c785950a9e 0x1dd411281bf1161 0x1ec3fd827d0506 0x1554466477580f2)))) (q (q (q (w 0x164e2c986448aab 0x190c25f865b0eea 0xf542ba47758cba 0x1cbc1fc87530612) (w 0x154c3d985490ac2 0x147c3ba82d70712 0xf2c1b485950aaa 0x1ffc45f86590696)) (q (w 0x12fc322865b0c96 0xc8a1e5c65d0c86 0x133c1ec830b004e 0x148c16382df0516) (w 0x134c27d81570712 0x7dc2368481087a 0x1294406821d036e 0x1d0c15682b10946))) (q (q (w 0x157c2b085310a9e 0x9641ff85690aba 0x19141e585c90252 0x22fc32c834b097e) (w 0x196c31386470ca2 0x9e32e87ff0c96 0x1d0c1c484810ea9 0x6de2ae85610a9e)) (q (w 0x154c23f875f1141 0x231c1b483890822 0x19641a581b707f2 0x9c32a82dd117e) (w 0x190c3ff864b0cb6 0x68600781a0804f 0x6de21b82fb0861 0xbee141829b0361)))))) (q (q (q (q (q (w 0x9f2191c89707f5 0x9c32643cb8196 0x10461b8882e804f 0x3ca236c0270c86) (w 0x120c11a451f8b0a 0x1d342cd85928aab 0x2bc3a780d70caa 0x22c44385c9055a)) (q (w 0xe4c1cd86450776 0xd2c32e84bf0f2a 0x11fc3aa40d78cb2 0xb5c17388a10caa) (w 0x148439a874301ae 0x15742b0853109d2 0x19641a583f90ad2 0x17a445f8371113a))) (q (q (w 0x194c32e87c307d6 0x196c013846d07aa 0x1e41e840278c9a 0xf74189884101af) (w 0xf7603b82408727 0x11a2236c07b0a65 0x13a622b84510356 0x14ce14781ab04fd)) (q (w 0x19722afc2e71179 0x9c3278575897a 0xfa41f282d4804f 0x115c196874487d3) (w 0x14fc29a432d88a2 0x151423a401f803e 0x5f60be84308a8b 0x19722c9c2470561)))) (q (q (q (w 0xec416a45958972 0xefc16a43b18772 0x150418643b98786 0xdfc1948730877f) (w 0x150606b83cc8787 0x9fa2cdc31310e9 0x9a313c27b00ee 0xc242ce40278b2a)) (q (w 0x194610b82448b3b 0x8a424c46558152 0xca619482d48453 0x10ba398c32d0a81) (w 0xddc3ad474585d2 0xc3e18785408eab 0x169a3afc1c1035d 0x4ac2f4860910de))) (q (q (w 0x169e4478123022e 0x15f607a80bd0af9 0x11d2304c3150e61 0xfa41e847758aca) (w 0xba403a83988f2b 0xdfc3aa48419152 0x21be11184b68eab 0x22a243ac3710eb5)) (q (w 0x1f0c1e1878300ea 0xc543d1865310ea 0x193432e80270c92 0x70441481ae8f07) (w 0x102c18a845108ae 0x9c324864d0f06 0xc5406b875a835f 0x35c3e1865c81af))))) (q (q (q (q (w 0x193418a833905ca 0x70601386490ca6 0x96432187fb0b91 0x1cb41588247102a) (w 0x169c06b87c306ba 0x194c32e84bf0c8a 0xfe432685690a62 0x169e01386490682)) (q (w 0x7042d388bf0cb1 0x12b445f86088383 0x193418a845101ae 0x6bc3ff81c10816) (w 0x196c32780270c92 0x21403e41af8b2a 0x7062c883fa810b 0x13620d7c1af0cad))) (q (q (w 0x8d22c8c1f503ee 0x25c07b4485890a 0xd5e1ab88188b2b 0x15a2177c2c905dd) (w 0xb3c1e245a78e7e 0x15941ff42cf8592 0xffa2e4c471078b 0xf5406b46438742)) (q (w 0x9c32481af0ca7 0x10bc1818760804f 0xc0e29c83fe835f 0x9e32b80270c99) (w 0x11da195c32b05a9 0x14e61aa88510aca 0x9a324c0a501f9 0x2343dd40278aea)))) (q (q (q (w 0xd543ba88508aeb 0x182c04c85ca8c9b 0x19a232bc1170252 0x1fa4198830907a6) (w 0x19e232cc3ff0aba 0xd2c33a87758976 0x199c2e583a30cb2 0x199403a80a70132)) (q (w 0x195c01880fb0092 0xa1413f865e81f7 0x9642d383fe8cb3 0x182c32b88048f07) (w 0x41409181170bd6 0x1ffe1db83988caf 0x7bc33a84c90cc1 0x1f2c335480583e6))) (q (q (w 0xf4c201882a902b 0x68c32c481987a2 0x14c432cc1d3055e 0x21443bd85690e92) (w 0x19dc3e2867506aa 0xc433c84b90976 0x19ac32b8805070e 0x33c33448058f96)) (q (w 0x1962402c80510eb 0xffc2b4853109c2 0x3f409a85cb0746 0x7c432b80fb0696) (w 0x199443a87750cea 0x20142d480310092 0x6c40440fb902a 0xb7c12a82570376)))))))) (q (q (q (q (q (q (q (w 0xcc415882af00b2 0x1fa429884e30666 0xffc326877b0ad2 0x19ac1aa81f90cae) (w 0x12ec25e86770cea 0x18a433186790972 0x12f43e2401b8cda 0x6c33c82df8972)) (q (w 0x16a43cb83870062 0x6e07d8641008e 0x198407dc4bf0cf1 0x3042f5401b8036) (w 0x1966082812101fa 0xdc41cd833707a5 0x201612c8676866f 0x6ec12b821b02ad))) (q (q (w 0xabc15884750886 0x14c43fe8023001a 0x74c0ea83330662 0x1d243f485690ac6) (w 0x19941a5877b07fe 0x7c433686290cc6 0x640028808801b 0x16402d82570436)) (q (w 0x138c0da82af0562 0x15a40e981d50a62 0x1dec32688510e92 0x1242d4835503e2) (w 0x19d43308657001a 0x12e425d84bf0cee 0x19b431486630cf2 0xdc433440058062)))) (q (q (q (w 0x141ce8395001b 0x205400d8667014e 0x6605085ca800b 0xe6c1ce82d70fd9) (w 0x6b41414059872a 0x1964006805880b7 0x16a43cb8031069a 0x1432080a7008e)) (q (w 0x1640a801b0cce 0x19dc3e283ad0031 0x12e433b400d87ee 0x6e18a86688033) (w 0x286002833b0ce6 0x29c2e583a30ccd 0x6c20644438132 0x10e4338833f085e))) (q (q (w 0x21a4252874f05ae 0x172c333874304b2 0xffc04c80a70ac2 0x12ec33b800d0cea) (w 0x2841a086790972 0x3fc08281030116 0x3ec330800510ea 0x128a006c7cb0cd6)) (q (w 0x153c3a1838b0902 0xd2c1ff855d0ac2 0x12ec33b867504b2 0x3fc082808b0972) (w 0x3433280fb0cc2 0x172c3e5866b0886 0x40c05386670132 0x1633c800510ea))))) (q (q (q (q (w 0x361d682591189 0xb5200dc50f03a5 0x55a050c3f307de 0xf4a07dc1e703d6) (w 0x884141415781a2 0x19bc0b241eb84fe 0x110e065827e87e7 0x19d2271c1ad04fd)) (q (w 0x26408145a98976 0x182a32bc0cf0c9b 0x23c39d4659800a 0x81610281e08e77) (w 0xc5a3cbc1770861 0x205622b8453064e 0x3b2428c7eb0661 0x78243ac29d018e))) (q (q (w 0x10ec2c648878096 0xc1c00b458d83e2 0x77200bc06b033e 0x103421b430782ee) (w 0x225e3e183ce911f 0x227616a837f079d 0x211a1adc35b0671 0x8841524847814e)) (q (w 0xac2454c1c31143 0xde419447b18f62 0xbde17b83d307a2 0x2022194c0a70fc9) (w 0xc9444e47e58366 0x22c60bd8242913b 0x175a3d8c24d0f61 0x1d7c22848bd8252)))) (q (q (q (w 0x29c07e475f88ae 0xcfc17b833a917f 0xcfe18a845685ef 0x5ae0b8816b1011) (w 0x1c1a404c50109a5 0x1d1620b84190e8a 0x742456c1f11159 0xba421a450f8a1e)) (q (w 0x149c3d58232918f 0x233e25d86d2919b 0xf42114c4b30451 0x71c234432d865a) (w 0xe54173889c8967 0x23461b8889d8736 0x234e1b6837f0729 0x235606780750205))) (q (q (w 0x1bea17dc2fb04f9 0xc408148d782de 0x236e0d1862691b3 0x2376229832708ad) (w 0x19aa2e4c34b0b91 0x21441ff48d791ae 0xe2a46fc34b10a3 0x4542d648e1812e)) (q (w 0x20fa471c69d0c1e 0x1184229483f8626 0x239e04b87ba91cb 0x1a5a474c34b0661) (w 0x12cc13f48eb83e2 0x151a259c8dd08a6 0x136e16e88a709b6 0x23b634b80450c1d)))))) (q (q (q (q (q (w 0xc2422c85450e5d 0x15161a5845708a6 0x1cd41c484870845 0xa0a211c2dd0a9e) (w 0x33c28148ef81a2 0x23ce0d3862691e3 0x59247ac61b02c9 0x33408148f78d42)) (q (w 0x128a47dc09911f3 0x6dc17541c18382 0x1a8c16e869891fb 0x2406112827a91ff) (w 0x240e0ca818f03b9 0x114a482c29b0c4d 0x9fa483c1a908ca 0x2402484c1a71062))) (q (q (w 0xd543674901843e 0x334342490b869a 0x18141d685c4921b 0x244625e8692921f) (w 0x22fa489c7e90661 0x34413f48bf819a 0x245e0298102922b 0x199248cc07304f9)) (q (w 0x1cc13c491b85ba 0x20560d6881484f3 0x115a48ec4bd0d39 0x106444c491f835a) (w 0x248620b8899859a 0x9f2491c4590fbd 0x249606983d300f6 0xd7e1af836305a9)))) (q (q (q (w 0xff21b1c1a911c9 0x10ec23949278696 0x2d2495c1f11253 0x1ef4197492d8022) (w 0xa7422147bd8712 0x24be1b282d48887 0x752498c0cb079d 0xe9c29b49338a2a)) (q (w 0x24d618a833a8a6f 0x24de1d083a70bb1 0x24dc2f183a30e01 0x1b5c1d685d4926f) (w 0x8fa49cc9370dc6 0x24f6121893b80e6 0x64e0cc819303c1 0x1bd249fc2dd10d1))) (q (q (w 0x18624a0c3d5079e 0x1dde3bb85a50256 0x250e33a834b0cc9 0x8a24a2c0450cc9) (w 0x1ddc47142298706 0x1dde06788188707 0x320b5c14f02d5 0x42c303400d8252)) (q (w 0x1a240b248198e06 0x251e1ea83ce91c7 0x170a4a4c31505ed 0x17ca4a5c6d3069a) (w 0x5924a6c5a3069a 0x6da12dc26104b6 0x223e44782eb081a 0x1c724a7c1a90819))))) (q (q (q (q (w 0x9024a8c6d305ba 0x30432449538442 0x255e08e85ee92ab 0x112e21881b70895) (w 0x256638e843b0e51 0xf7605283dd0c91 0x24f24adc09f01f9 0x15dc220495d82f2)) (q (w 0x16dc1a786c48883 0x114c46e84688aef 0x2586388816492bf 0x24fa47ec8fd086d) (w 0x6b4313493f869a 0xdee1bd839492c7 0x9f20d4c1a903b9 0x28c120496580e2))) (q (q (w 0x96e20b825a92cf 0x5924b4c41702c9 0x13ec291496b8426 0x148e21d84a089f7) (w 0xf424b6c0bd09a9 0xa644b5496f8196 0xa0a4b8c28304fe 0x164429d497380e2)) (q (w 0xe6c17c884292eb 0x7142294977872a 0x12f430c41c592be 0x25ee054824092f3) (w 0x251a4bec17b047d 0x5e44b5494786d2 0xc1a4bfc2410486 0xb7430941ff83fe)))) (q (q (q (w 0x260e14986249303 0x1cf24c2c1ad03fd 0x1cf612983a70122 0x2406480890312d1) (w 0x9f24c3c93b12fd 0x1c2c0b24989852e 0x1b2c0b786649317 0x25c04685d4931b)) (q (w 0x109e0b78426931f 0x263c2e5808f0ccd 0x264637c8164931f 0xcc2383c70702c9) (w 0x1c6a28ac1d30a2a 0x1d624c9c67702de 0xcd24cac927008a 0x266616e8997808a))) (q (q (w 0x24aa4cdc097046d 0xaaa2c1c1f10b06 0x193c0f8816f0a1e 0x1bf422981a3035a) (w 0x107c14284af0816 0x12ec37f869d0d0a 0x12e425f87c90cd6 0x128423f8424933b)) (q (w 0x26863a1856f133f 0x16040e8881d08e5 0x102c37e89a10a22 0x7c4436843b083e) (w 0x12ec37f84bf0d3a 0x12fc3e4866b02de 0x258c37e481d8972 0x1a144ce881d0c9e))))))) (q (q (q (q (q (q (w 0x9040c78990903b 0x1c414b829b048a 0x1bf40d6805b0c4e 0x43c2c64991842e) (w 0x1fec2ec499d9272 0x18624d1c24704b2 0x24e4052858d021e 0x1fec4bd82410bb2)) (q (w 0x1bfc4c8864f0972 0x20744d182170976 0x1a1443684bf0d3a 0x2a44ce861892f7) (w 0x194404d85d9014a 0x193c4d1897b02fe 0x1a7437f881d1322 0x12fc25c84bb10da))) (q (q (w 0xaba327c685083e 0x193c381481d83e2 0x93408782ac8c9f 0x114c23c81c490db) (w 0x25ee02286c488f3 0x1a9a4c8c0450fed 0x832396c8370e5a 0x65c1064837832a)) (q (w 0x772031c06700c6 0xcca033c27b0476 0x57c424420d85ba 0x212645986c08477) (w 0x1b5c37189390f05 0x24ac34c47838baa 0x22ce25d84bf0dc2 0x1b924cec3150d81)))) (q (q (q (w 0x22ea4d1c6e10976 0x11fc25048bb84b2 0x11fe155852b0e86 0x116422981ad0d01) (w 0x14b43fe8473134b 0x18524d3c6df080e 0xabc082811707ba 0x11fc12387bf134e)) (q (w 0x1b9425e86d7054e 0x269e4d186e30876 0x16cc4d4c0470ee1 0x41408b812b0c2a) (w 0x26b60d684429357 0x1a024d7c7fb0d01 0x1b7c4d3828512c6 0x45c41e8614934f))) (q (q (w 0x246648c80fc907b 0xc5436a49b18186 0xd2c22c86c108a2 0x1b7c20384771256) (w 0x41441e492b8876 0x14b43fe892a907b 0x12f436b89a30dc6 0x26842c0492b8dca)) (q (w 0x1243b8458182de 0x160423b834b0d82 0x18542d9883d0cce 0xac408281170256) (w 0x1b9425e86d71256 0x1b8c4d1843b083e 0x17522c0c9a70c96 0x1efc3b8c259135e))))) (q (q (q (q (w 0xa9c3718581048e 0x114c25786268b03 0x1b94340883d835a 0x101c2c081f10c96) (w 0x1b922c0c9a30dbe 0x268634c892b897e 0x71c31345818b02 0x71e0d6845312be)) (q (w 0x48c30a89b10be9 0xac41428105022e 0x11cc26e89a78556 0x26be3e8861489bb) (w 0xab42ea8105022e 0x740d249b19176 0x26ce25c86e4803b 0x740ea45818b02))) (q (q (w 0xeac441401d83a2 0x26d64aa86669107 0x4a408b89af0ba9 0x26d42fa49af820a) (w 0x1c0b949b58c2a 0x9f24dbc1d103a6 0x26724dcc0c7042a 0x7440d184570a8a)) (q (w 0x10c4217816705ae 0x1b5c2c086dd080e 0x10be25d86e1097a 0x20f22a2c1b50e55) (w 0x1b524cec6e5080e 0x1b8c23f8439085e 0x267432587490972 0x10be37286810dbe)))) (q (q (q (w 0x13640b381830895 0x142425c84bb003a 0x874405843088ff 0x142400e847f02ce) (w 0x137445a81d0803b 0x10bc00e81bb0366 0x1b64158852b0e86 0x1b8c36e84070c62)) (q (w 0x12f436b89af0972 0x192c2c081550ad6 0x1b8434086df133a 0x763a486e50976) (w 0x55612c87fb0ba9 0x7410ec2470f7e 0x1a0425c86e3054e 0x8744d3401d8dca))) (q (q (w 0xa9c00e8527043b 0x1b5c34084b90dc6 0x192a00ec6e5097a 0x1b7c00e81f1107a) (w 0x1b9425d86e1080e 0x48c4da401d8d02 0x112a203c105022e 0x13620c9c4310326)) (q (w 0x2682125c2510496 0x67449e401d803a 0x22c2128c4310896 0x112c0ce842f9276) (w 0x24f223fc78b02f6 0xac4212824702ce 0x16242bf85310e6a 0x10ec00e89a508e6)))))) (q (q (q (q (q (w 0x12f436b89ab0dc6 0x26cc23f86dd0dca 0x142634c86df08d6 0x1b522b5c9a50dbd) (w 0x1b042d9804b126a 0x11d41a0834b06aa 0x14b43fe86df0ad6 0x12f436b89ab0562)) (q (w 0x14244d987bf0dca 0x91c0aa45098d32 0x30c099891882ab 0x11dc21086dc8ad7) (w 0x59c1a5872f04a2 0xc2418a81d10d82 0x11ac22984510346 0x12e436a87e90e92))) (q (q (w 0x108632584bd0dae 0x1b540ea80311269 0xd2c12886c102ce 0x22cc23a86dd0682) (w 0x14b43fe842108b2 0x11ac1168407055e 0x1b8c25e86d70c96 0x16ca128c7490972)) (q (w 0xd041aa8877110a 0x129423b86c11272 0x67c16b84390e5e 0x112c21b84310332) (w 0x59c0b780310dba 0x6ac18481d103a6 0x11ac22984510346 0x12e437184bd0dae)))) (q (q (q (w 0x7420cfc7e90e92 0x10e4218816711b6 0x22cc239844b8dba 0x1a040cf8459095e) (w 0x14ac29687430ffa 0x94433387bf0556 0x1d2425c86e30d32 0x94637285090c96)) (q (w 0x16242988155134d 0x12f436b842102ab 0x1b02210c4b90dc6 0x11d41a5858181ae) (w 0x1b540aa84bd0dae 0x1a042108459095a 0x12e437184bd0dae 0x13742c1844a82ab))) (q (q (w 0x1d0c3fe819f08b2 0x26bc4d3852b0a5a 0x55433387bf0d02 0x1a643a48251050a) (w 0x12f436b85090c96 0x55637284b90dc6 0x101c15882470ee1 0x1b8c25e86d7045a)) (q (w 0x140a0cfc5270972 0x17d42ea82518182 0x45c09181290c2a 0x67c3df876d020a) (w 0x192c34c81550a4e 0x12f436b84b90a12 0x16a0aac6df0dca 0x67e10b865100e2))))) (q (q (q (q (w 0xd041a588570d81 0x67e0bd819e8843 0x192c36f86810816 0x16cc02589348897) (w 0xd041a583550d82 0xc2418a884889bb 0x116429a87df09fa 0xff41ec83d7087a)) (q (w 0x13742fa847708ea 0x102c20f86d5135a 0x1b8c34086d90d5e 0x1e6425e86d70972) (w 0xac4296852f0ffa 0x12e436b87bf1356 0x192c22586e5097a 0x1b7c3f481550d32))) (q (q (w 0x1d43e1875a8897 0x1b04172885f0ca2 0x102c36d834b0842 0x15ec2a289b689bb) (w 0xc8429d82c70a0e 0xff421f843d0752 0x1e6423b847507fe 0x140e296852f0ffa)) (q (w 0x1e0c28188c90561 0x107c34086d509ba 0x1b7c36c86af0816 0x8b420384b90dc6) (w 0x101e3a484bd0dae 0x1c170801f0b01 0x6ec0da881103a2 0x14d42bd84fd0e56)))) (q (q (q (w 0xea41ea8321058e 0x11d41ff83fd087a 0x1d2436c86af08ee 0x1b5420f86df0fd2) (w 0x1f0c2a04007935e 0x1084360831505ca 0x1ff43cc80070696 0x1b544d3852d0a5e)) (q (w 0x1b7c36d840b0d02 0x12e437184bd0dae 0x1b9425c84070f7e 0x1e0aa86990896) (w 0x1b5c371821d0d01 0x1a6437284bd0972 0x3fa003c0070a4e 0x221c3604155808e))) (q (q (w 0x225421282db02ce 0x116a00ec43b003a 0xff41d4821d8642 0x1e6400e84a508e2) (w 0x14bc39a87430ffa 0x1abc293852b0a5a 0x1efc4d8843b0db2 0x5dc0ba834b0dba)) (q (w 0xa5c02587cd0d82 0x7740ef82850536 0x26ac34081ad0c4e 0x1b8c37284bd0dae) (w 0x192c0fa81e51366 0x1c0fc85b303e2 0x268c49586df0d32 0x30c0988918800f))))))))) (q (q (q (q (q (q (q (q (w 0xc4c22a401d8522 0x8e216dc45f0263 0xc40f0432182ce 0x108604984ce880f) (w 0x1d3a212c35112e9 0x263c30a444b8696 0x117e3b781d288b7 0x10ba1b0c361125d)) (q (w 0x89411f442f82f6 0x93c2f542218442 0x140e3ac83fe89bb 0xa92283c2d70869) (w 0x142613e8283037e 0xe00184eb017d 0x2fe07b876f03ad 0x13ae15f82c3071d))) (q (q (w 0x7342a2c1e1004d 0x7360f2803102ce 0xa145c4fb0515 0x21a227dc03b0082) (w 0xe7e16c839f068e 0xc86278854b0641 0x242c2d8834b0b7d 0x146628c82348af7)) (q (w 0x160612680911059 0x160e0d381fb03bd 0x172a2d8c9450c15 0x173a2d9c813100a) (w 0x141a2eac8131072 0x18cc001450782ce 0x263c04885c68beb 0x11407b4631870e)))) (q (q (q (w 0x782333c08f0c97 0xc62360c20102ea 0x7c44484319889a 0x249c2b2887e8daf) (w 0x1b660f888ec8acb 0x1b6e493879b0ed9 0x86c0d981850515 0xf641eb853a8dbb)) (q (w 0x5bc499820c8e9f 0x1dbe24184a28eb3 0x90a3b8c3410ea5 0xac40b38783848e) (w 0x25c33447bf83aa 0x1ebc4cd48058daa 0x202e08b82b10f5f 0x72211cc51b0471))) (q (q (w 0x72601481ab08c2 0x146e091812b0b45 0x1b4226ec4dd0c09 0x258241cc665049e) (w 0x238a41ec3f3049e 0x1e82150c2a30542 0x1e8631d870d0d76 0x592424c10b0bdd)) (q (w 0x206431241bd837a 0x19fc022860c9033 0x68c22c851c90bf 0x45c08885ce8a3b) (w 0x45c09485c690ef 0x221e3878164910b 0xf06333834b0781 0x1a42448c6eb02c9))))) (q (q (q (q (w 0x16e40b248b3875a 0x22d621d86a28b73 0x23262f283ad0e51 0x1892459c8b30b99) (w 0x1b92333c5e50cce 0x1b4a46dc5e50746 0x9fa333c6e50cce 0x132439340c38186)) (q (w 0xf0608886d30782 0xbda485c0d70e45 0x3dc18a80bb0062 0x15a427b872310ba) (w 0xf0448583d507f6 0x1c543128111011e 0x1cea17bc3a30d06 0x12fc17b471585ba))) (q (q (w 0x1c56022871485ef 0x25921e0c3a30781 0x25a44b5897f051a 0xa3c492473b882e) (w 0x249239dc3150e76 0x1824205873b0566 0xf042648723062a 0xbde25f86f505ee)) (q (w 0x1a3239dc95d0815 0x1cec1e084c90c12 0x12fc34182f704c2 0x102c0bc89868e77) (w 0x1c8c0ae81590c12 0xf0437a82610992 0x98625f873b05ee 0x1e8a17bc1af0731)))) (q (q (q (w 0x11446f43c18682 0xba43a282f68e77 0x6bc2af876085ef 0x6be20f82e90e8a) (w 0x140a17bc41f05ed 0x232a281c0450696 0x15a427b80f50176 0x114393834b07fe)) (q (w 0x2a43fc82b30da6 0x98434984c9000e 0x2a4003455f8222 0xce422786268e8b) (w 0xddc3fc83c70566 0xbdc4388399081a 0x157c3a2800705d2 0x98405683f7098a))) (q (q (w 0x15c2174c4c90d26 0xf1e05482f7842e 0x9840e582e9000e 0x51415e42618d26) (w 0x11436942e98522 0x15741a689128abf 0x2b426288c88ae3 0xd2c36140ad84c2)) (q (w 0xdec24b42618de2 0x12fc056437b8702 0x108c2ae40ad8c4a 0x2b21c0c34b07fe) (w 0xc543af40ad897e 0x1d1625f86928847 0x179229cc1f30a71 0x1fec3a240ad815a)))))) (q (q (q (q (q (w 0x74a056c0ad04c6 0x17f40b242638f0a 0x1cc618987308ebf 0x50614881410579) (w 0x1cb2056c4bf0159 0xa544dc472d8396 0x4b609682508ec3 0xa82318c22d0c61)) (q (w 0x1cc4b242a1853a 0x72610381c88f0b 0x110242ec22512a5 0x105410e44418826) (w 0x105635885f4843b 0x1cc20e4c2990391 0xd3419845f58a0a 0x1a4c15a88ca8e63))) (q (q (w 0x232406886f49193 0x1922464c0ad0d26 0x1a4c46486f501a2 0x1872056c4bf015a) (w 0x152410648c99302 0x13ae27586ae9217 0x244e36f83a70bbd 0x1a123eec1750fb9)) (q (w 0x257a340c6810742 0x1b92495c28f035a 0x1c0a497c7030742 0x1bfa056c65d015a) (w 0x197639286e10742 0x21a2340c6810d21 0x132c05648698696 0x1e1412040ad897e)))) (q (q (q (w 0xae615a82b9042e 0x24ac0d681c50579 0x2b420582b90e46 0x1c8a0e2c4bf0992) (w 0x12fc0e282b312c6 0x69c03341c5815a 0x10bc15b82b304b6 0x2b426481c508fe)) (q (w 0x2a43ed40678e8a 0x71612c858c815b 0x96e43b88850c1d 0x192093c1270b59) (w 0x199a032c06901be 0x37e1fd856909ee 0xace0e886d903ad 0x129215bc0cd0c91))) (q (q (w 0x14c43a1876d116a 0xae61ff85690ac2 0xade08282b704b5 0x199e33d81290b99) (w 0x133236cc12f0c91 0x19423edc06707ee 0x5fe04d87fb02fe 0x1f42495c1350fa1)) (q (w 0x11c43c4933820a 0x24ee03d824490f3 0xada4a2c0470299 0x209c2a042b79266) (w 0x34c17d827d062a 0x1a641c086970d36 0x10ec2058217078e 0xe062e783ad0d46))))) (q (q (q (q (w 0x1a66066829d1231 0x41408e825b0bde 0x232a1c0c5cf0702 0x5fc1c04827853a) (w 0x16821c0c7db00ce 0x10ec2c6853904b2 0x16ec12c82b88a73 0x12da15cc5390bba)) (q (w 0xbbc130453988b2 0x52c4178063005e 0xf541fb80a500ea 0x66c03442618682) (w 0x8f40a5883704e6 0x59c1a082610206 0x1d243cc81d107fe 0x2044293852f0062))) (q (q (w 0xa7415c82af0fae 0x9f40d581a3050a 0xf1c17d82831312 0x1f6c1fb8067042e) (w 0x52e013838103e2 0x175c12c858d0dd9 0xe04013814b01a6 0xb8c1f882d48297)) (q (w 0x52c1e3893884c3 0x1a642e2414b87ee 0x414091812904b6 0xe043ed80670296) (w 0x68c14288108297 0xae6141827d04e7 0xf3a0a5c17f0295 0xf5437882ef8a1a)))) (q (q (q (w 0x143c1574381801a 0xe040bf85e087e3 0x19c35388cb050a 0x34c37843818296) (w 0xc8a0a5c14b0702 0xf4c1e8836907aa 0xe061e284768647 0x19ea093c1270b9d)) (q (w 0x2ca1e2c14b00ce 0x1a32287c081027e 0x1a0c33f840b0846 0x10ec0f883810696) (w 0x2b434145bb804e 0x16ec1ce83a1000e 0x16ee1e2814b0d16 0x45c2eec6490c19))) (q (q (w 0x52c1e285bb020a 0xe841ca8006878b 0x21243074837873a 0x24ce06786829093) (w 0x19ec2dd81170c1a 0xf160a58067078a 0x52e1e2814b0d1d 0x6b41e2c2170505)) (q (w 0xf5400685de8b77 0x254e04d8075105e 0x254c11e82471145 0x5d435283a1042e) (w 0x1bbc36f870b02ca 0x232c4c482850536 0x222a451c2170b76 0x12c22c85ab06aa))))))) (q (q (q (q (q (q (w 0x1504268845107aa 0x21ea445c40b062a 0xd2c16e85c90b3a 0x1676205888b0cfe) (w 0x1c1d086830d1a 0x262a445c43b1146 0x19444c4829b02ea 0x2a410b85bb1196)) (q (w 0xf4c18a883a9147 0x228c34183710d1a 0x16ec38b49538152 0x19c4a9888b0d16) (w 0x8f2445c14b0fb6 0x106c0b281751206 0x189c22982970536 0x34c20586ef035a))) (q (q (w 0x1a11ec07100ee 0x167634686830b3a 0xc543ad84ad08a1 0x1a0c346859d1076) (w 0x1a2c41b843b0816 0x222c0388079047a 0x179a2cec14b0fb6 0x1d6e4248123022e)) (q (w 0x1d6a424c3eb079d 0x24cc324488b818e 0x183215bc105056e 0x254e33d8933822e) (w 0x209c2ee81170cf5 0x1e722eec75b020a 0xadc3ad85dd1116 0xade3ed80670b3a)))) (q (q (q (w 0x52c34785bb0e3d 0x8f4347459d856e 0xadc0a587db0b3a 0x8f618a84d08297) (w 0x229c26a88c1077d 0x1b4401e82dd124e 0x14bc3f48799047a 0xabc01881710a4e)) (q (w 0x6c40f882b907e2 0x1c6c35e863d0cb6 0x5c614181a30dc6 0x6fc0b885bb0e41) (w 0x232c10b82850506 0x1c9403386a90de6 0x5c60a586910296 0xf1c2dd88a30e45))) (q (q (w 0x5c60a581710d22 0x5c4069814b0de5 0x188a0b8c14b0d22 0x48c08b860512aa) (w 0x52c3548171020a 0x12ec38e414b80ce 0x80c0ba81dc82e3 0x8f625d86f48363)) (q (w 0xbf405c42b78296 0x23fc34b43bf85f2 0x217407282a487e3 0x85c14181bf00fa) (w 0x26c05280de81cb 0xc54072809b1272 0x1c8c1e988cb078e 0xbbc1ea80270d26))))) (q (q (q (q (w 0x37e03383f7056e 0xe2416b835b12a1 0xf1c37283a10aa2 0x11441fa841b0f2a) (w 0x37c1b483c906f2 0x1a4c1fb82ef07aa 0xadc0a587230a0a 0x1a4c39185bb0816)) (q (w 0xce206fc14b0976 0x34c37a40e586ae 0x52c25d869301be 0x4ac09485a081bf) (w 0x185c08b869a85df 0xd6e082864886af 0x96a268c1050fcd 0x19ec0bfc4d102fe))) (q (q (w 0x24cc03380df056e 0x37c15b84d102fe 0x209c391417f80ce 0x254a15bc75b0b76) (w 0x5fc1ad82b700ce 0x16b215bc06701be 0x48628d85ef0242 0x1c40608101008e)) (q (w 0x19c15b8357020a 0x1a820bfc17f01be 0xada282c61b022e 0x5fc268875b0192) (w 0x1ca206fc06701be 0x3443bf417f8976 0x34c10b82fa856f 0x1db40f887a885f7)))) (q (q (q (w 0x116e318845a89a3 0x168228dc0d11231 0x4942d14551823e 0x15442e2459d8236) (w 0x105c20d84508aa3 0x15462ce85508bbb 0x168a2cec5d50cc1 0x170a318c1130212)) (q (w 0x45c352463d806a 0x22f434d465b8dfa 0x21b404687388d43 0xdc2b883fc8e73) (w 0x4942db4571869a 0x5f2177c2ef0bb2 0x5f620b815d0832 0x1a742fc81090c31))) (q (q (w 0x27405a475b8eb6 0xd2c310477f8102 0x49c34e479d8c26 0x225430e412785de) (w 0xed61da83ec85df 0x1aaa1f6c5b30561 0x22b23d4c6070212 0x19942e981291186)) (q (w 0x1f6e36286970d9e 0x189a0a0c26b0281 0x209e15687e7850a 0x21b638c816f0ce9) (w 0x14aa27ac4f50c95 0x47c2d244e789ce 0x48c37f48a38bce 0x45c30548a78c06)))))) (q (q (q (q (q (w 0x251408148bd8cd6 0x1fd430948c181fa 0x1cdc40e48c38d2e 0x18c631888a291ff) (w 0x116e4c7845b0c15 0xe3a3dac7b5071d 0x5bc4c8438f85ba 0x24ce01a80f69147)) (q (w 0x9a4a2c79b07fd 0x20741568247085e 0x7744a788fc92a7 0x11419941fb83f6) (w 0x25563f888e8929f 0x3da4aec06f01dd 0x139c057445f88be 0x6143f240af8eda))) (q (q (w 0x7540e980210016 0x13dc27080f701ea 0x9940d0400b8436 0xff20d0c179088e) (w 0x143441d44478fd6 0x11060c5844089cf 0x14c4158800b055d 0x14c427087be8017)) (q (w 0x2d41e1806a8f7f 0x1a4c49886f48fcb 0x1c8c1c986f48fd7 0x2596097802c92bf) (w 0x119425b84b9092d 0x2594076415f82be 0xd2c4a2496581de 0xac436e82ae92eb)))) (q (q (q (w 0x13bc289852703aa 0x11407a826309e6 0xa8c0af46dd83e2 0xa8e231845482bf) (w 0x14e23f6c34b0fd9 0x1ff415786d7050a 0xffc2b485630a62 0xa8a29cc34b03e2)) (q (w 0x152c4cd42a38622 0xbe442b431189e2 0x85c11f42f985fe 0x25ca4bfc175047f) (w 0x1d44014973842e 0x34c2dd898181a6 0x263e06f86a8930f 0x12ca4cec2670481))) (q (q (w 0x200a4d0c45308c2 0x25741e749a38fc2 0x24433040c98192 0x16cc2ce495d8b9e) (w 0x15ae14e856a8b3b 0x1ec24d2c3d507f9 0x1ce23d8c08d021e 0x7c44574739821e)) (q (w 0x209e0d68826934f 0xe2a4d5c8390d2d 0x20524d7c3a7011e 0x209c01348158816) (w 0xac423783fe9363 0x1d0c293855d094a 0x189a4d9c4f109de 0x189a147c1a7051e))))) (q (q (q (q (w 0x11400d49b58356 0x77200dc1f10eda 0xd541fe41818302 0x26e61a583fe936f) (w 0x208a4ddc9850815 0x62420e4823835a 0x3dc049896c8313 0x334028441d81ea)) (q (w 0xa540b249bd83be 0xd1429d49bf8532 0x1cc02d43458692 0x12f40a586fe8693) (w 0x2706393817b0972 0x1c7a033c4c500cd 0x270432849c3835a 0x19ea4e0c9c312e6))) (q (q (w 0x1a724e1c691049e 0xf3c373487790ee 0x1c0c03a80710962 0x1c4039868504fa) (w 0x271e0f881d0938b 0x1a0a4e4c203060d 0x200a4e5c69307be 0x25924e6c0d308da)) (q (w 0x24b2232c4b708ca 0x9643a8492d827e 0x214a4e7c5cd1166 0x21224e8c2d50f3e) (w 0x2744341879f06de 0x1a2634486830d1a 0x197a4e8c0b50b99 0x1ce44e849d38e72)))) (q (q (q (w 0x197c07182ff00ea 0xc4360806100ca 0x16ac29e80130402 0x1b742cc834b004e) (w 0x1a1408b84bb0d1e 0x18ac34380d5097a 0xa1434482cb0592 0xc2442482a10f26)) (q (w 0x1e7c1e883150cfe 0x4e341868d07d6 0xc42e686c113a5 0x9c2d5853d027e) (w 0x1a1436e85990696 0x35425d84bd0d1e 0x4c082862b0d0e 0xc241508793050a))) (q (q (w 0x1e7c1e883150cfe 0x4e341868d07d6 0x22cc45d879b0ea5 0x237a030c6910b9a) (w 0x45c1b884fb0d02 0x12f425c868f0d0a 0x19f406a80130976 0xc2442487930c56)) (q (w 0x1e7c1e883150cfe 0x4e341868d07d6 0xd2c33389451175 0x1a3c34286911166) (w 0x173425d84bd0972 0x19fc009860d025a 0x1e4c3cf83d1062a 0xfac3468285053e)))))))) (q (q (q (q (q (q (q (w 0x3144b240138d06 0x4fc1a589ce80cb 0x3b418a802d0cfe 0x1a4434683d101de) (w 0x1a0c032860d022e 0x38e4e7869080cb 0x125c115879f00c9 0x12e4342848f0cf6)) (q (w 0x12f425b868f097e 0x57c16480130976 0xfac34686890596 0xc5439940138d06) (w 0x3be255801280cb 0x324076813f0059 0xb241f5884900de 0x1a24165815f0f3e))) (q (q (w 0x12bc346868307d6 0xc741ed402d8026 0x22cc0068061101a 0x14ac3a1867d0d0e) (w 0x43c3488259055a 0x7d415840618b9a 0x124c2b4828b0a62 0x172407183ff087e)) (q (w 0x96431586870696 0x32645985cd0d22 0x18406480d70cfd 0x12fc342867b022e) (w 0x35401684b9097a 0x1a24178868307d6 0x4c22e868f08b2 0x1bc232402d8d1a)))) (q (q (q (w 0x3bc34482c907d6 0xb430680c51092 0x4c25786830d1a 0xb60d185148027) (w 0x7c4493800b0ad1 0x12d43134061808a 0x93404687f48193 0x11d4184892281c7)) (q (w 0x77c0c6876481df 0x93c410412d835a 0x30e14e80c2827f 0x44c08f86170bee) (w 0x8ae066815482bf 0xa7e1ab84bd0dcd 0xa9c0af85b50456 0x1a0c37781ad0dea))) (q (q (w 0x12fc34d415f820a 0x57e37a815f0457 0x80402583071029 0xcc2150c12d035a) (w 0x258a077c34f01de 0x23a418487df095e 0x1a6c1a5877b0fd2 0x1a0c377815f097e)) (q (w 0x12f437384bb0de2 0xc437a84b90de6 0x20143a3884085ff 0x114c481897f0816) (w 0xa6c25787911122 0x185c3138285052e 0xbfc36187a70546 0x6b40e586eb0062))))) (q (q (q (q (w 0x1bbc0af84bf0d36 0x224217fc6830dea 0x1bd434182970536 0x4fc10b8668863b) (w 0x59c18e827b041e 0x6b417f812d0eca 0x1bbc0af84bf0d36 0x1bd425c86f30d06)) (q (w 0x16d4150831c827f 0x1bc409f81f912c6 0x1a0c25f869b0976 0x1bc209fc6ef0dea) (w 0xa8425d85b503f2 0x258c149831d0d36 0x57e34186ef0dea 0x115c30b804d062d))) (q (q (w 0x19a420587b111ba 0x7743ee830702ce 0x57c09f85d7035a 0xbfe34186ef025a) (w 0x1ff429387e901dd 0x16ec33440ef8a5a 0x185c07a80e30176 0xc40af81cb0f4e)) (q (w 0xa842da8125025a 0x4fc2eb86830dde 0x57c29380ef09de 0xa842da812d0062) (w 0x80c37886830dde 0x1f9c15740ef85fe 0xa842da812501de 0x175c34186ef035a)))) (q (q (q (w 0x189a077c15f027e 0x1bbc0d680ef063a 0x3be37a822b0d06 0x15d209fc4bf0de9) (w 0x21c4376415f821e 0x13443dd816f100a 0x15414f822b8cd2 0x3bc01386f50c2e)) (q (w 0xa8609f869b0062 0x22dc3cc83550ef1 0x4d4058852f0b6a 0x1b9c379826f0562) (w 0x12f425c888901fa 0x12ec37881f10542 0x1bd403b807b00e6 0x83c09f869b004e))) (q (q (w 0x1bc2058c0ef048e 0x85c341426f8976 0x1f8a058c0b105ff 0x7c41158791045e) (w 0x2cc2eb422b8cd2 0x57a117c105021e 0xc14421415f849a 0x2da182c0b3016e)) (q (w 0xa8202ec0b900ba 0xee437886f3049e 0x154151805d0976 0x1ec039806d009e) (w 0x1bd430b815f0bae 0xc407786eb0dde 0x2c4107813f0d36 0x1de205cc2ff0cd2)))))) (q (q (q (q (q (w 0x14c378835510e2 0x1f4425d86e70b6a 0x1b9a150c8551256 0xe7436186f10a72) (w 0x21c425d84bd0962 0x160436a837b072a 0x5bc37682a10bae 0x14bc3d587990466)) (q (w 0x1bcc12782ad0a4e 0x83c34d80270dea 0x1ec10a82ff0cd2 0x4fc03b80731112) (w 0x2e4313828501de 0x1de37a84b90d06 0x93c05cc4b90de5 0x74c3a485270eda))) (q (q (w 0xc401386f503e2 0x68c17f86690d36 0x1dc13b80731112 0x9bc077813f0d06) (w 0x36c1fd42338dea 0x8ac00582630ad2 0x12ec37386f103e2 0x143c05985f70292)) (q (w 0x174007839d045e 0x1b40b2804f00aa 0x1bd410a807b00e6 0x18cc35886e90dd6) (w 0x68c05880ef004e 0x1bbc34180770356 0x8cc30b815f0bae 0x1a6c10782ff0cd2)))) (q (q (q (w 0x1bd202ec031027e 0x98a03bc13f053e 0xae413d80bb0346 0x17401886830163) (w 0x4fc34d81f10c2e 0x52603b80ef004e 0x13bc07a80bb0571 0x524142881d0a4e)) (q (w 0x9c34181f100ee 0x4fc34d803101de 0x1bd4137861700ba 0x52606380e880ef) (w 0x2ec14288ff01e9 0x2c60f882b90162 0x22242da81ef0571 0x26401380cd1256))) (q (q (w 0x4fc34d803101de 0x57e341807700ba 0x46c373856b0bed 0xa742ad422b8d42) (w 0x7c406682b8845f 0x175c115823d0de2 0x1a6c02e807702be 0x1bd43418031027e)) (q (w 0x1a0a02ec0ef004e 0x212c05c4077819a 0x19a42c0824d0906 0x40c05380a50daa) (w 0x7c4157852b0e86 0x19342eb822b04de 0x174077802700ee 0x1a0c149869b050a))))) (q (q (q (q (w 0x12041c540778dea 0x8ae039810282bf 0x8ce132825d1121 0x936241848b0a6d) (w 0x334150c7850205 0x1de03b868300ba 0x9ba151c4b90de9 0x3bc01386f50eda)) (q (w 0x149c14f813f0d36 0x1dc37a82370f56 0x93c077802702de 0xbfe334813f0d36) (w 0xe64378839d0b19 0x22c402829f0976 0xa8c379824f05fe 0x185c07780270dea))) (q (q (w 0x19a409f869b00ee 0x227c1d0876e8547 0xd2c19e86c285ff 0x12f4373805d0682) (w 0x59c4e3405d8dea 0x87421c81b5086a 0x11d423b83750756 0x1e6402e83fd0ea6)) (q (w 0x14b429787490ffa 0xd5c127876d0a4e 0x12f425c86e70de6 0x1dc30b86b10dea) (w 0x9c09f869b03e2 0xa8c376866901de 0x1cfa137c6f504de 0x93c3f98573053e)))) (q (q (q (w 0x7c413782d70dea 0x1dc077802702de 0x4fc34d823d0de2 0x1bd437680b90cd2) (w 0x1b0c1a5894e8173 0x1fa43a182ff0efa 0xac4293852b0f56 0x1b9c3798357049e)) (q (w 0x185c37a84bd0972 0x9bc16b866900ee 0x1a6c11e86f103e2 0x107c0778027027e) (w 0x5e432840b98172 0x1e6406c8858847b 0x14bc01c803f082a 0xac43fa80af01e6))) (q (q (w 0x7c408782591366 0x26d411940af8746 0x1bbc11e87fb063a 0x2e40a586830172) (w 0x12f437384b90976 0x2e404d80d98dea 0x175c04780ae8137 0x185c07780270136)) (q (w 0x1bc409f869b00ee 0x1bcc25e86e70976 0x1b0a04dc6f50972 0x1d4c1a5805d0efa) (w 0x714158852f0f32 0x1bcc30b8259075a 0x12ec37881f10972 0xd5c07780270d36))))))) (q (q (q (q (q (q (w 0x1dc37a84bd0dce 0x36202ec09b027e 0x1b5402e85d70146 0x90202ec0b90136) (w 0x151203bc25d0426 0xbfa04dc1e503e2 0x155c2a785210b1e 0xf3c1ea81c08147)) (q (w 0x28c47083690902 0xe844d988930176 0x15cc2cb899e8147 0x25c3da8594815f) (w 0x206447885e48173 0x1c0c3038105023a 0x3be0fe816481b3 0x4fe10981b103ba))) (q (q (w 0x176430c810f10ed 0x12e439141b184b6 0x18840f8860e838b 0x1c9c0f886aa8427) (w 0x96e47586ce8467 0x97632587f1132d 0x1be2137c0450c39 0x15dc37f429f8a0a)) (q (w 0x2ec43e42a38af6 0xc5e0d6845285ff 0x59218ec2f30881 0xe3219ec18f100e) (w 0x256c2ef43578122 0x414084811b0c3e 0xdee02280b086eb 0x1c5a1c6c8cd0ed9)))) (q (q (q (w 0xb7438b43b98ed2 0x10fe1d083fa882b 0x1bf222ec0450015 0x153c0af4465897a) (w 0x424068861e82bf 0xa4c35286ef06ea 0x1a34391829d0c02 0xb2c1b5889686eb)) (q (w 0xf7c00686fc8917 0xbec377400d87aa 0x1952247c68d0e46 0xa5c14d898b02ea) (w 0x125e24787230d1a 0xa6c4c582650ff5 0x12ae3468723052e 0x1f843c584150d99))) (q (q (w 0x22c30f843901a2 0xe241c589af094a 0x149c295854f0e86 0x9643d682ad0902) (w 0x1b7c25585df1226 0x1bbc2068375092e 0x1c8c14986a5050a 0x123c0e287210d1a)) (q (w 0x93425c872086eb 0xdd433986df0b02 0xa1414e86010236 0x1a3439182930d4a) (w 0x1c840068410882b 0xa143778415038a 0x1a3439182930d4a 0x7162188716801b))))) (q (q (q (q (w 0x71220ac46d102d 0x12940b3816f0872 0x14ac3d587430f02 0x1eb415684830a4e) (w 0x1804142840d0212 0xdd4339824f053a 0x1a3439182930d4a 0x1bf409188c4838b)) (q (w 0xa1437783d507be 0xa7430082930d4a 0x187a236c7230d1a 0x1bbc01381c5082a) (w 0xdd4339824f08da 0x1a3439182930d4a 0x1b3439886fc838b 0x1f8401885bd0272))) (q (q (w 0x22c081887901fa 0x120c293882d0fd2 0x177c14287ad055a 0xc2406881c5001a) (w 0x93c23686ef09ae 0xa4c35283750ce6 0x119209cc68d0e46 0x9406e41c58246)) (q (w 0x13644b684d500fe 0xfec179874f09ca 0x129425e86fd0ea6 0x13b43a187990126) (w 0x14ac297861f105a 0x120c24984910a52 0x7143d682ad0272 0x18e43848721049e)))) (q (q (q (w 0xa4c35282850d72 0x262c0c1829d0c02 0x1a3439182970536 0x12e400683750ce6) (w 0x1044003400d8e46 0x12c439086fd0742 0x1bbc00684b9097a 0xee2006c68d0e46)) (q (w 0x149c3668749035e 0x28c3b6801b000e 0x93c0d1861f0cb6 0x10343398627082a) (w 0x1c84006868d0dde 0x7c425e86fd0972 0x1c7c25f86a5004e 0x1bbc17d87230976))) (q (q (w 0x119a012c7230d1a 0x69c11184b7064e 0x9fc13e83cf07a2 0x37a03fc4b90976) (w 0x34c03f409388fe 0x3434686ef004a 0xdc44bb40258e46 0x1c2c05180070f0a)) (q (w 0x12ec38f800d0d1a 0xfac300812307ce 0x12f437e86ef004a 0x12e43908673049e) (w 0x1fe39184bf0d4a 0x9f403d87851345 0x1bbc03f861f01a2 0x1034049800d0d1a)))))) (q (q (q (q (q (w 0x1bf425c87210976 0x123c03fc723097a 0x59c0db87168127 0x149c3a481d10ed2) (w 0x189c12781a30eda 0x9c0f880930ce6 0xfac300812300fe 0x1bbc20680250f86)) (q (w 0x1a94006868d0e16 0x1c8425d871f097e 0x1c8c25e86fd0972 0x96424875a801b) (w 0x1fe104826b0579 0x16b2049c29d0795 0x18c42f7860f020e 0x3760d588e48147))) (q (q (w 0x1b6203fc14700fd 0x82c0d041078182 0x38e08780e28273 0x17d20a3c2d30915) (w 0x104c0c441a18b36 0x18608b80608313 0x139a06fc49b01bd 0x6b44d041af8152)) (q (w 0x716062858a836f 0x25a20e8c3a10381 0x3da111c29b052e 0x2094305426b92aa) (w 0xaf60f381888527 0x12c413e42d384aa 0xc9e3cd843e85f7 0xdd63078619055a)))) (q (q (q (w 0x18621c7c097071d 0x12f437c43b99372 0x7360e6899a8797 0xcea203c1e5080d) (w 0x1892195c7330656 0x199c342433b8c7a 0x173412c86908827 0x1e5c0cc8306882b)) (q (w 0x119e149862288cb 0x1c92236c9c30cbd 0x122e33a86a7049e 0x1dfa247c09d0a1d) (w 0x25ec30c44978e8e 0x112e129844a8957 0xe22077c20301dd 0x263c34e420385ba))) (q (q (w 0x135e25f86a2896f 0x139633880970c39 0x58c0ae816111c5 0x4e009869289cf) (w 0x16da276c4b90d25 0x4842fc869d023e 0x1a9c1a586968243 0x14161a5868e89f7)) (q (w 0x1392287c1110e29 0xe2c1c488e11236 0x145632786fa89cb 0x13961c484e51191) (w 0xd2c36589290da1 0x1f1c101452988ea 0x96431142039372 0x259c05585378b8e))))) (q (q (w 0x16a29cc2470482 0x12f43ad454580f6 0x12fc25e81b08ab7 0x21d41f586168ad7) (w 0x15ac25e875b0102 0x15ae31284bf020a 0x320a4c0810291 0x25c213457392c6)) (q (w 0x7cc3ac442785ba 0xb5c4a741f3806e 0x23241774575886a 0x17ac03385ee85df) (w 0x1c0212cc25304b2 0x577897a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2435123355511966220294),(2,12215115830),(3,1753174),(4,827042477460455760500823244872),(5,71946493676246668789299004826024402958),(6,234),(9,1523869),(11,70427603630808318149271692),(12,139100435710006),(13,279798327561762288056119066655),(14,106115422740637),(15,6774572421017909044438524787998786),(18,626465367804920604102992543777),(19,1425454),(22,51684530623402246461054990),(44,532377691032703401500782886926),(45,1058448728716075162),(46,218),(48,18777373921610477701906416211834716191),(49,4868293345967603203088656224075916),(50,1058466322848489614),(51,1581239),(59,842273747780182166),(63,869298093518168209),(66,7859258829188887683222),(73,1139531114798792861),(77,747675611052908593),(80,1026944424931295389),(81,864778000343892001),(86,120411020517559),(87,15938531872421481742374),(88,463043376060961994285355622414),(92,26297162157928485549760526),(95,14206428078128464511811598),(97,1139513521471742109),(100,1139541012685217962),(107,129207382008015),(108,1135030266097795105),(110,1085496717980688557),(111,126456119107681),(113,2398324453952106733582),(114,8892357580805170086086),(119,1085492866602901679),(125,122105197422654854925770786),(131,100615985537169),(144,1008911880117420065),(147,1008911879848984609),(150,1058448728514699406),(152,1062978719374221482),(156,8892371075658583056529),(159,596756014607177867081553363110),(160,7121285482350571135129),(163,1139531116678127770),(164,6936818032816577257612),(165,1117024664419754081),(170,788217906391629969),(171,986403780672577695),(175,1860050973440532502),(181,255045873673483133110347685898),(184,16175120486),(185,10847144912192706764806),(190,127008962429102),(191,16644972664),(192,8486322025807343861928),(196,277330306866150144393750085666),(201,74962256293718159898493070),(207,1058472918575931567),(208,129207784661197),(210,163830185680906),(212,1058442681200779430),(215,1035946125621125294),(216,1008911880251703329),(219,76170997623352613364146330),(220,61146942257473754413815136910865662018),(222,1026919682966642856),(224,36574286124867380446691360),(226,986375740105891990),(227,9298240006267967332527),(228,8892389092256384262289),(230,93694961005834405492809743),(232,36574286124867380379582496),(245,102816485294234),(249,279805581928444819058503049233),(253,69823362217046124644319377),(255,1040437628540108969),(257,279805582297415733729571758112),(258,1085463728604979342),(262,12322888959833724805134),(265,8855301933373747224606),(270,4021809089018348453932),(272,103916131229862),(273,1139535512979595432),(276,16443482301),(277,98416962257038),(279,1139513522008613021),(281,1135039060378001455),(284,16624574905800796888285198),(285,1116998273120706712),(286,1040434330542088342),(287,102816686727334),(293,123617129618052973334986786),(294,544983387359043609),(296,87971601817753),(300,702628066148712473),(301,8855365002462174257199),(302,23879015370789649801011222),(304,626466576730762747728709083290),(305,14508844018487257410519054),(309,279803768244540444497489870862),(311,8486213898727913283599),(312,3383667),(313,57128054056024804384047118),(316,846779545692618903),(325,30225396227354094496661532),(327,106115422871725),(329,7084369466306188484638),(335,1031447472856350753),(336,846779544954421390),(337,1080987069696835665),(345,747778050492341194612722188326),(347,8080642281021287686286),(348,463043377573595008880301309966),(350,2271889873847502041422045460684834),(355,14942313105852063088706),(359,1117015867454570701),(361,20106845326120700079711506580979965986),(365,1085496717511073962),(367,1139528365683449910),(368,12027736550504451858438),(372,7121285486749087408273),(375,7261672152790878712977948169396254),(379,1035930730914758806),(380,1058466323519627465),(381,1139532214310420634),(383,102815746203675),(385,36574286156395326617550880),(386,564567458592767445992035500180),(387,1040428282691272873),(390,181424519471114),(391,120960977592525),(392,10588822942266880737311),(395,1062978719843836079),(396,130305953980587),(398,297137347494756763937762803746),(400,1292624905967648790),(401,542278793642921171429886263318),(402,120410617782426),(403,11843354684208932642848),(404,120410952958111),(405,8744783628215493673102),(406,76171182131347190535766170),(411,8080642292014457733263),(413,1134993977180282895),(414,8412557572458243481754),(415,1058470171944542378),(418,123314603015258981840576578),(420,1058448728514576535),(427,12617969311017995788313),(428,1026937277300465809),(429,100615985512481),(431,1026944424327389329),(432,1085492868750647441),(433,1085496717980590253),(442,37222278495847171376844260680000602142),(445,463043376061025054576750100511),(448,34155991763778153507848224),(449,1008911880251637793),(450,73752592536779443454320793),(454,279794095989347741577211330592),(455,103366957998188231465033759),(457,129207717552333),(463,3579060206902842753046),(471,1026944424662982860),(472,1121521666105204940),(473,14430150809),(474,9335079445721964552407),(476,871577493332486215196691660830),(478,1026944424662892697),(479,7416487435122425118868),(480,1040449725315760209),(481,125359158403281),(482,102816619511962),(483,1035946124346056878),(485,16980418656),(493,30226576963107594317611036),(494,101167351988383),(500,1026942225773822109),(502,96723215973969593341706272),(504,8486466157489234174016),(505,819754099772031030),(512,68010157995616555272192150),(515,96218407903247),(516,29319661219450040407744537),(517,1884387),(518,1917155),(520,120960977658043),(521,1008911882130751521),(522,1116994972370346041),(526,8296213649545309759541139105619982),(528,117570471175457090184601610),(529,8670987648569691291822),(530,153824247165813226898073070772647151149090),(531,257522661221303457866307723295),(532,13208332681418425950255),(535,127005942538415),(537,8560329705973257412745),(543,12987052816778924843040),(544,297137347494716231541116469282),(545,1139531114798727325),(547,1508759207657734176),(549,299615645461932311582196629529),(557,963870386419859479),(558,71946493708433412669367604883407241247),(559,14508844018487257410486286),(562,1040455770481967273),(563,9150449851754554531870),(564,1135039063399170220),(566,1116998273187889209),(572,1135036313881682090),(575,9150666051479267631279),(578,11437508292489815449622),(581,9150666030035837517881),(583,7932928700348474990728),(586,138555110105268),(587,68916704736807853516595336),(588,138554908508340),(590,111225640025567413313937456),(597,8265069173412978876431),(601,76171182131347188388020378),(603,9150621011632421527616),(615,1751936541212622854),(616,34154552733070276633559054),(617,14315123789751604543522),(618,1842008533760032774),(619,139103656788032),(620,15089887040847405711394),(621,279805884750272098667825020966),(622,9150404801458388541468),(623,2810167),(624,3547439),(625,1058449279075868826),(626,846820507706706249576388157522),(627,1876154),(628,76171182131347189529133243),(629,188030850195478),(630,2039994),(631,3383583),(634,195611453197918226425913270294),(635,3547423),(636,14647165183078376472610),(637,8855365002463449587776),(638,3187015),(639,3186983),(640,3186987),(641,279803768576604364068803043350),(642,1080966171660525647),(643,127558851551271),(644,76169411027718040785748122),(646,126457998663854),(647,255044967790932804961032200217),(649,3481903),(650,15436873824),(651,1950085030084919310),(652,1589801458478759958),(653,986391685037818015),(654,71635164107590728847581198),(655,29319845686869884500394006),(656,3547447),(657,13872496542763753201720),(658,1053945129088696474),(660,911198830801286066893874798640),(664,3547457),(665,1058452027854921882),(666,14315123807345938333762),(667,9150296712868308394014),(668,74961333740315296645193758),(669,15052993570294320398402),(670,24181431311140196295327758),(671,3187019),(672,14765744330),(673,23879015370781403396653070),(674,1058461923459588250),(676,3481935),(677,3449143),(679,3383639),(680,702645114417717281),(682,1396180209673625622),(684,118761685434439),(685,1139516269445480481),(687,1135020358949396495),(690,34156139369260889183739936),(691,113813011087441),(693,102814940667934),(694,299615645646426784365235789894),(695,3449191),(696,29319845682389375690997777),(697,12617998511),(698,827014072463315075702471385119),(699,139104864895072),(702,8296213655892576140887563882962958),(705,842269349196734606),(706,1292586425543950368),(707,986376289995956366),(712,123616834470152191827386402),(713,1441253589946597408),(714,10551929453568162258958),(718,1116998272919207993),(719,968361341596418201),(723,1589806406348177440),(724,139100435644470),(728,7600878300365559554063),(729,1116992773347090489),(732,810742502202146832),(733,1058448729051619482),(740,34156139369260888915304480),(746,1116998270905163831),(750,15772459210),(772,9298240006267967594703),(787,12617998506),(801,12987052816778589241376),(804,100616052662426),(805,10551893420373096783894),(808,102816619479190),(809,129207314800733),(811,120407194804366),(812,12214255646),(814,9150666047630171045977),(832,1117015867253014617),(844,1139513520800653469),(875,111225344855148633803726895),(877,279803768724178326555694850080),(899,1035926881885814886),(917,200118431744044),(918,1080969473349263407),(919,12322934001327489499206),(922,3383655),(923,2629919),(925,279803768576604378913216659487),(926,4464580488031405129753),(928,1292568830941724704),(929,3449209),(930,1581242),(931,1026940026482163865),(932,3383599),(933,3088671),(934,29319698112917294823981078),(935,123314123386407213708361757),(936,36574286124865180886564896),(937,12986944725439260139551),(938,1058466323519676623),(939,2892063),(940,255041945181199821217651351566),(941,1008911880251736097),(942,9298240006267967471818),(943,810742502202245148),(944,12550840477),(945,1058448728581857422),(946,1058448728514674830),(947,32946918275615548856664098),(948,11142297321521979711530),(949,1058466323049865370),(950,11806425149669892284448),(952,12987449133545864831007),(953,120960977617055),(954,16174727222),(955,123709756620959),(959,7969961801733878521992),(960,11437526296992653131814),(961,100616455241785),(962,12617998487),(963,121508920557632),(964,111610899841052),(965,1044962122311065775),(966,16175071328),(967,15100739608),(968,19647258394216945615552526),(970,8412701696994047139994),(972,3514721),(974,8855364983771751915550),(975,1286299),(976,594245071879327059109264850984),(977,1040449725382910154),(978,15100788766),(980,1135012669682884639),(981,3383607),(982,36574286084320138514333728),(983,11843201539279130247199),(985,3449175),(987,1044962120432017583),(988,118761685926043),(989,16926990841650492131688462),(990,26599578134329822517215302),(991,1072111387911702669827462397966),(992,1040432131183337622),(993,1139536064883155144),(994,9150593984536427307062),(996,9150593972441799458873),(997,15100985398),(998,963869287847886934),(999,138550546104488),(1000,102815075917977),(1001,1139516821147631770),(1002,1139516821147566234),(1003,29319845722916825407553568),(1004,986391133402873998),(1005,39881383643388025501506792008601681967),(1007,1062978718233223343),(1008,932341340804694166),(1009,19647258394225192422604814),(1010,37887480728195765903539943364824760456),(1011,12550750269),(1012,3383631),(1013,138553230770333),(1014,34155733468823776454246414),(1015,1040432130981970062),(1017,13208413754460270542886),(1018,19647110820264355939139598),(1019,14508844000472858901004302),(1020,102816686727318),(1021,102816686727321),(1022,3481969),(1023,1013428126947156118),(1024,129206173802669),(1025,1053962723422486682),(1027,102816753819802),(1028,11031603344631304355874),(1029,240186664156269352916145717279),(1030,1693419986251063352),(1031,13872496542762679066649),(1032,19647258394225192691040270),(1033,1116976274834137143),(1035,990912328639144095),(1036,1135030262004154401),(1037,1062978719844098255),(1038,11806425149670160719904),(1039,11843354666614263267366),(1041,9335137998015013806255),(1043,96722736381154319414001696),(1044,120410953302203),(1045,116009215451290),(1047,120960977617083),(1048,103915594293390),(1049,96218677321870),(1050,1693481561116835896),(1051,945838393240854617),(1052,9150512902143969075257),(1053,1035946125889749142),(1054,74960116241692341310070841),(1055,1058469622188712090),(1056,127008090284239),(1058,118211594494102),(1059,120410952949902),(1060,1139531116342124698),(1062,1013431422864801934),(1063,119311374598343),(1064,29319698112943136232964110),(1065,1139539913039519898),(1066,123707608785049),(1067,1058466322915647686),(1068,12986944727638752886809),(1069,1292581477406097430),(1070,103916131229846),(1071,927843788423290895),(1072,127007620407462),(1073,986391685037965471),(1074,71032767710572707816292511),(1075,34155733486843123370377230),(1076,279803768576640410460558196758),(1077,29319698112917294823981070),(1078,8855473083357954695207),(1079,76473708738656327737770163),(1081,1013413832088191132),(1083,8265006119717513207839),(1084,788217356233130129),(1085,29319698112943136233275424),(1087,13577312604388730871887),(1088,1085494518957400233),(1089,12987052816778052313120),(1090,711652310518341665),(1091,1080962878159519856),(1092,87421510402081),(1093,7084391984306607366177),(1094,34156139369260888311283782),(1095,1053969320760688806),(1096,119858848432296),(1097,10551929453568162258970),(1098,13208413754460270772294),(1099,9335079442422691332250),(1100,1040457423172321486),(1101,29319845722928921377816598),(1102,69823878784448976383066262),(1104,9298023808193931870364),(1105,255039526407083772286255489046),(1106,869297544366366874),(1107,8855446047466539458593),(1108,9298023808193931911324),(1109,534850550051423518200377278608),(1110,96718234826095207838384153),(1111,34155991687204313848217632),(1112,1040432681274695830),(1114,8486367031562886520896),(1116,2744641),(1118,8264961087019841667105),(1119,118210050654367),(1120,554655172496268449266531500182),(1121,4178651795082777512440015679045646),(1123,1044962121573064870),(1124,8486430102296889712670),(1125,103366643867802),(1127,16174923854),(1128,8523422703179806228630),(1129,121510465020054),(1130,120410684514446),(1131,8486511180284925698087),(1132,87421510402063),(1133,1135024764042879065),(1134,129207784546474),(1139,26296202859679909463449614),(1140,12322934001327489499150),(1142,7600923336362504347663),(1143,986391134678106271),(1144,120407261962393),(1145,103366643802285),(1146,810742502202261534),(1147,864790096045736000),(1148,102815008735374),(1149,102815008759950),(1150,1040455773099507878),(1152,8375664084311025746090),(1153,101716571013289),(1154,139100771688618),(1155,1139539913509036205),(1156,842269349196808334),(1157,15680196381248863199246),(1158,123155973890144),(1159,9150287705671201398812),(1160,1843386),(1162,986391685037899935),(1163,7600842272125008134288),(1164,846779545021571226),(1166,139101106602048),(1167,1058470170803527855),(1168,127008962691278),(1170,120410080772283),(1171,12987016787981905813536),(1172,13577348635934797389872),(1173,102815008759953),(1174,65289410557456870878118033),(1175,1135030265761964121),(1176,990912328639144093),(1177,10551893412126692392977),(1178,1058466322915647630),(1179,1117015863091470423),(1180,1117015867252736089),(1181,116010759012502),(1182,12349530278),(1183,255044967790932804960025493521),(1184,138552559222877),(1185,8855364996965891448886),(1187,120406858768467),(1188,8670996655768945770638),(1189,1135020365459497041),(1190,7600761199081552486428),(1191,12322785372643577421855),(1192,1135033563759697991),(1193,96722588789153246367678496),(1195,7084252339176946802713),(1196,1135043460975173737),(1197,824246703410593945),(1198,7084369463005371957271),(1199,16913277133),(1200,1116991675178483832),(1201,129205234262191),(1204,124806650757288),(1205,8412557571359201657000),(1207,990912328102273181),(1208,68915671624569631903293594),(1209,102816619511959),(1210,11843318655411645177888),(1211,8412710711340798935190),(1212,139098824900638),(1214,1040432681274720431),(1216,1053962723153895575),(1217,869298644481982494),(1218,8671010152272834715817),(1219,8080601748624641482903),(1220,1139513522210095258),(1222,8486430115490425069607),(1224,23878056036510077672480790),(1225,9150620988537844391975),(1226,279803768724178316658479456278),(1227,12322780866295170981919),(1228,100949106358957323512569887),(1229,11437373169657520111647),(1230,1121496924475957398),(1234,1585388571379499040),(1235,34155991687204313848209440),(1236,96218006151313),(1237,9150512907648506642489),(1238,9335110967618539217053),(1240,96722736381093845670412320),(1241,710614156725252678529719926816),(1242,129205234262189),(1243,12987016787981905428497),(1244,12987016787981637378080),(1245,8670992137874325233833),(1246,62266579585166722964086928),(1247,1026924631440031901),(1248,1080966727188471920),(1250,15033622624),(1251,11142342363015744405542),(1252,1085494515534741673),(1253,15101305018),(1254,1053962723153895598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518939,get4 s2518939 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518939 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2a12cc2590b89 0x15ee2a787ab090a 0x17142ec81230b9d 0x162e08d85f88b03) (w 0xd3401a890b09e5 0xbe416a40359266 0x6ac19e458d8eaa 0x147422b45998506)) (q (w 0x304415451d88a2 0x16d63b1800c8b37 0xce0f780330015 0x8fa1bbc3770169) (w 0x126425444a7894e 0x9140ce896a8933 0xba0cec4190486 0xdda20cc16105a2))) (q (q (w 0x7c41c0437786fa 0x9d403a83d28703 0x3402e831512e6 0x34c1e242758f0a) (w 0x8f611e840a878b 0x22041f080df0e05 0x12d427482a50e52 0x267411e84510342)) (q (w 0x232c03d885d02ca 0x177403383d307a2 0xc5413a83c50356 0x174069800d00ba) (w 0x7e428b80268343 0x16ac3db81670ad2 0xd64180886107f2 0x39442b868f0682)))) (q (q (q (w 0xc442082e50d02 0x1a1403282f901be 0xf541f189cb0f86 0x1a4433d83150a82) (w 0x34349805d09ce 0x3960d084ed00ce 0x1daa0d0c4ad0a81 0x181a11ec07500e2)) (q (w 0x1f442c042758972 0x138a180c1050252 0x181a1e2c05b1142 0x12b62fc83f9897a) (w 0x1152274c4bf0c0d 0x12ec303451788c2 0xc405c45b78c06 0x11ec21840b985ae))) (q (q (w 0x41407e875a88f7 0xac40e685948b7b 0x73629884f70a42 0x27441b83710bed) (w 0x18141d0890f000e 0x2da256c4ad04ea 0x1e40378509100e 0x1f404185088a43)) (q (w 0xcf4328407d8a42 0x20e3fc823b019a 0x1d7c10b81a70505 0x1dc3fc8265019a) (w 0x1664292423b814a 0x33410b87fb0ca2 0x8ee05285fd0476 0x20a132c9750ed9))))) (q (q (q (q (w 0x29413a85fd0476 0x12ec34940838bda 0xbcc1a883da8477 0x203425283ff07f6) (w 0x14ac29787430f32 0x17b2179c1f10562 0x12ec30182f30602 0x17ec1fc85f90c0e)) (q (w 0x137425686050be2 0xc062f782750106 0x17a408289a90241 0x7e4301433d8602) (w 0x181c29884bb0562 0x168c4a683ff0ad2 0xd462568047009a 0x17b406883490205))) (q (q (w 0xcf41a8805d001a 0x9d404184dd0bf2 0xfe418085e90bde 0xd0449a85f28107) (w 0x17e43cc83ff1372 0x181c41384bd0a5e 0x12b42f6805d001a 0x17b2180c5ef0b6e)) (q (w 0x91c12c84dd0ff6 0x9d4302830104b3 0x96430243018bde 0x180a19ec5ef04ea) (w 0x17c42fd84bb05e6 0x17e425682750c0a 0xcf4179c60707f2 0xc062f783010bd2)))) (q (q (q (w 0x12c44dc878907a1 0x2ec29784e30f32 0x17400680f5104e 0x17e430185ed1366) (w 0x17a430384bd0976 0x12b413a860505e6 0xc404185e70bde 0x9d430282590602)) (q (w 0xfe43ad42598bde 0x20e274808304b2 0x1c0212cc13d02a9 0x9d633585d90e7a) (w 0xbce006876b00b9 0x25ba180c0cb1149 0x111c198433d87d6 0xf4c1e7830907aa))) (q (q (w 0x15744d283cc8693 0x3d429e84ef0612 0x1d9a1a8c3490176 0x94c11b43cd863e) (w 0xd5e1d38356846f 0x774107832101ed 0x16d40d6805b0062 0x138c3494321801a)) (q (w 0x87c3e043a7801a 0xf6e0bd8650843f 0xc321fcc17b01bd 0x14fc17080090002) (w 0x6e429a801f09fa 0xff444183a907b2 0x1fa43fe879907fe 0xd2c293852d0a5e)))))) (q (q (q (q (q (w 0x3403d876a8013 0x63421a401f80ba 0x70c480418d8332 0x5ec0ee897d04f6) (w 0x19140cf867a8373 0x67e03386a500ce 0x3f403a88490bc9 0x160408285d7018a)) (q (w 0x9ee2ec8885054e 0x1bec37f843b04e9 0x19d213ac70111ae 0x752170c5e10122) (w 0x152c0b4899b030e 0x5a6279851309e2 0x11f20c3c3df079d 0xc24016430d8892))) (q (q (w 0x7ca016c45108a6 0x111e36981f3869e 0xa0a224c0d30de5 0xc82224c449003e) (w 0x14437180970402 0x1044091812d0c46 0x25843548701102e 0x1f540c384b50c0a)) (q (w 0x1ca42298443120a 0x102c224805d001a 0x85c33b821500f6 0x2582190c2830c4e) (w 0x12b60f5827f0536 0x7ac096890912c1 0x12b439444b5835a 0xd2438044ad835a)))) (q (q (q (w 0x222402e8729030e 0xa0c028807300f6 0x1c941a784b50062 0xc1c10085c11392) (w 0x112436884ad0642 0x34c02e434f835a 0x12b6390834f0893 0x168213dc27b0b9d)) (q (w 0x171a25ac5a5021e 0x49625a81250226 0x5440a9814f0471 0x6a60fe81a882a7) (w 0x7ac14789bb12d1 0xfd211cc1ad019a 0xc9420088d30962 0x17403d841101c2))) (q (q (w 0x22fc006805b09c6 0x2342200c0cd014e 0xc7423944b5819e 0xd4c212431d88ea) (w 0x11ce1a5887a884b 0xec433c83e700b9 0x1b6c4d843b18cde 0x199425f86610b3a)) (q (w 0x12ec1dd82f90cea 0x17400685310f86 0xe741ea83fb0ad2 0xbe633783b50cd6) (w 0x19ac17c810b0cb1 0xec433c866f076a 0x118c09842f98bd6 0xbe420886688263))))) (q (q (q (q (w 0x163400642f98cbe 0x16a44dc8665061e 0x19a41ea839d0cde 0xa2421e821c861f) (w 0x876157847708ea 0x13643f682d90e9d 0x6b40ef82550062 0x7dc0fa8027104e)) (q (w 0xd2c10e81e503e2 0x12ec2c686750cca 0x18a43368677059e 0x1c1ce866f0cc6) (w 0x198433483d707ee 0x83433841f5897e 0x6b40ef83070062 0x77e0f281f1004e))) (q (q (w 0x197c00684b903e9 0x15a42b185310ffa 0x7d62f582f9061e 0x47430588f10b95) (w 0x19a40fa81050216 0x1f9c3eb411d8bd6 0xfca0fac1ad073a 0x7d40ef8963052e)) (q (w 0x18401381ad120a 0x19b425d86750696 0x15743f486630c52 0x48c006865f07f6) (w 0x19841ce82f9000e 0x4762f5811d097e 0x77e18983e70a81 0x77c2c6811d0cc9)))) (q (q (q (w 0x47632c866f001a 0x1720efc4bf0cc1 0x12f4335411d823a 0x47633c811d03eb) (w 0x1425e88bd03bd 0x89413642d98cf2 0x9b60f78758844b 0x19ec2f681230d09)) (q (w 0x5640d3818085f3 0xc3e25f875a8303 0x1a72094c1290b15 0x4a613d812912ae) (w 0x92187c4bd061d 0x216c07b4025830e 0x342c6805c8763 0x62c10d828a876b))) (q (q (w 0x1db440e83810376 0x15a4298834b0dae 0x77c4dc85630ffa 0x12ec4d686750c82) (w 0x1741da86790cca 0x19b41ce865f001a 0x35433782d90c52 0x3563e5866b023a)) (q (w 0x17406583130f29 0x474337865f001a 0x3b206ac0d50592 0x22c208ec27d00da) (w 0x97c0b2418b8b26 0x23f2145c92104ce 0xefa0c9c193009a 0x63446082eb1202))))))) (q (q (q (q (q (q (w 0x134039806d0446 0x16c27181dd0186 0x64c20681ad0eca 0x12f425d84bf019a) (w 0xc5a061c0270972 0x6b43138223095e 0x9c0618177001a 0x189c0ed82a08187)) (q (w 0x93c1564223819a 0x25a406681ea8543 0x6b43b1812d08f2 0x3fa1c0c04d001a) (w 0x78215dc2bb019a 0xa3444843b58446 0x23e40bb8981076a 0xaec3b1838103c2))) (q (q (w 0x10340c942bb8186 0x64e262898502ee 0x64c0b289691131 0x30c14684c90702) (w 0x8e611c840c8327 0x8e447e81db0c4d 0x30c1c082bb0326 0x8e60d6888e8327)) (q (w 0xbac26682cb0931 0x6640c68133109e 0x1cc4b480ef01fa 0x240402d81eb078a) (w 0x248447e840d019a 0x64c06181dd0702 0x63606183810472 0x26fc00689bd0789)))) (q (q (q (w 0x76c0ec89210ae6 0xe04023818d02ee 0xf120bbc1930186 0xa54006805d01a2) (w 0x1f3c096800c831b 0x88c3b2418d831a 0x64c0bb818d001a 0xf2a0bbc0270186)) (q (w 0x5743e7418d87ee 0xa820c9c16302c2 0x6d40d24199864e 0x88e1f0893083b3) (w 0x58c0ae818d0f9d 0x105c40d418d82c2 0x1a6420c42398836 0x176c30d813500c6))) (q (q (w 0x16e42048031008a 0x1c1c0f982dd0eb2 0x9c0f8822d02fa 0x23dc20d8417062e) (w 0xd2c16682d106ce 0x63437c82390d92 0x58c0b087cd0e1e 0xc41a4406382ba)) (q (w 0xc5c05282f683e7 0x253a15dc41b082e 0xa7c47a845d0a9a 0x23dc35a8637081e) (w 0x6340b0816302ba 0x9c38382dd0576 0x1b2420d8417062e 0x58c0b087cd0472))))) (q (q (q (q (w 0x18c337889902ba 0x105c18b802703e2 0x58c0ae88f70836 0x8e4364834b02c2) (w 0x1c3c0c9818d0df2 0x11415b861a80c7 0x9c0f8802d0062 0x23dc20d8417062e)) (q (w 0xd2c0b0816302ba 0x63437c82390d92 0x1da427080ae805b 0x20f40d1818d8876) (w 0x5bc25c84530e22 0xb4337817d0e0e 0xc5c01381f100c6 0x57447b841b082e))) (q (q (w 0x64c387816102c6 0xb6006805d09ce 0x5740b184bb0f9d 0x1f3c25f802d02c2) (w 0xb60b1816102ba 0x1892031c92f0e51 0x18c252415d8976 0x58e189854082c3)) (q (w 0x1d1a0bec02d05a9 0xb43e14193805a 0xa7e01683ae8473 0x59215bc02d0779) (w 0xb41e14165805a 0xb3601683e88577 0x2272168c02d112d 0xb41af42d5805a)))) (q (q (q (w 0xc9e016897085ef 0x9821afc02d12ed 0xb40504261805a 0xd8601683608143) (w 0x26fa1c0c02d0fc9 0xb40de43af805a 0xc160168304837b 0x4fa1acc02d06b1)) (q (w 0xb4195413f805a 0x3be01680ee8657 0x12d21dac02d1291 0xb424b43bb805a) (w 0x8de0488236805b 0x13aa1dec4bf0c49 0x1afa1dfc6af012e 0xafc21443c38976))) (q (q (w 0x12f435943cb858a 0x1ab21f9c11707d3 0x12e435f44099082 0xc41da86ac881f) (w 0x1d243f481d30e5e 0x68c08282b10a4e 0xafc48a851b01a2 0x1dc220bc1f10582)) (q (w 0xc5442087a3073a 0xefc1e586ad0d6e 0x153c39a8799132e 0xac4293852f0fd2) (w 0x1acc20b861107e6 0xb0415f805d097a 0x93c1e186bb03e2 0x10241df44178d7a)))))) (q (q (q (q (q (w 0x1fa416082bf132e 0x1cd41e586b70a9e 0xc442384ea8813 0x68c4e381d30462) (w 0xe74204861111de 0xb1424684a3041e 0xf0c35d81f10586 0x9c42a78749049e)) (q (w 0xae400f86ac8463 0x3f40188105066a 0xb0415f80d10206 0x20d4463427180ba) (w 0xefc20486ad073a 0x22c1388611132e 0x120c3c0823502ce 0x1d0c1e586b70462))) (q (q (w 0x1eac3f4854f0e6a 0xaac02e85270a56 0x93c35f8417050a 0x7c416082bf0d7a) (w 0x1a5420783c30d76 0x1afa118c6470d72 0x8c633e8231097e 0x3402e8315123d)) (q (w 0xaae25c81c684e3 0x102c33e82710461 0x3425e81c684e3 0xf2e11883c30816) (w 0x1af420582ab0019 0x1cbc2a3856f112a 0xb0415f83cb0d66 0x1aec35b8231058a)))) (q (q (q (w 0x19f413886ad0786 0xf2e20786bc84e3 0x154c2a4872f07d1 0xafc0618611077e) (w 0x72c1e186bb0582 0x30e118890504e2 0x93c39788b9104d 0x1a541f986bd0d66)) (q (w 0x12fc30884b9097a 0xb0415f80c30802 0x6b435f83c30d76 0x30e118867d001a) (w 0xc543ef80c901ad 0x1afc0d680c30d5a 0x8c4006805d0cfa 0x32625e86be8187))) (q (q (w 0x21ea118c4b90d79 0xafc1e5834d075a 0x4142cf85d10582 0x30407e812f0b5e) (w 0x9c606186630156 0x198c13880e50d59 0x39433142718186 0xc42c343bf8186)) (q (w 0x1524097833500ba 0xe241a685530b5e 0xb0c16082bf0f7a 0xefc35682710d5e) (w 0x27c0e2805c8587 0xb0c1d185d1038b 0x9c435780c30cc6 0x4be097815484e3))))) (q (q (q (q (w 0x1aea138c2710d65 0x1afc35684730976 0x48c16082bf01ca 0x30c33180670d2a) (w 0x9a43fd84ec8587 0xe841d186bd0ba2 0xb0e06186630586 0x30c33182170cf9)) (q (w 0x262414d81648713 0x19f435f80d110c6 0x904122818f00ba 0xb0c35780ab0712) (w 0x30c33182710be2 0x261c323418f8d66 0x174356867d04ba 0xb0415f808b01ca))) (q (q (w 0x1a540c78611022e 0x1acc061866300ce 0x1aec2b6823084e3 0xafc18b882308b2) (w 0x394356800d058a 0x1afc33e80c30cc6 0x1efc0f886ba8463 0x265c2a684bb0587)) (q (w 0x1afc1188647008a 0xb0415f80e50d5a 0x1a540c78611022e 0x1acc061866300ce) (w 0x8c613886b70816 0x9c642082bb0f45 0x13dc158840701ed 0x8142d742bb8a62)))) (q (q (q (w 0x1cbc1a680310d76 0xb0415f832f066a 0x150c17f82ae840b 0x153401881e50a62) (w 0x6b4102876503ba 0x45c16082bf02f6 0x19c34a818f0c22 0x3407286ad0d66)) (q (w 0x30c331867d0462 0x153404582c2840b 0x265c12e80450976 0x1ab435f82050c8e) (w 0x63c308811701ca 0x1a5416082bf0d66 0x324061866300ce 0x32606985ba8187))) (q (q (w 0x10ec10184810605 0x12fc34e418f8696 0x1d0407a42058e06 0xafe4e0868e8463) (w 0x7941188247047d 0x6b43b281dd0062 0x8fe0bd81cb033e 0xb0602e80c90019)) (q (w 0x13b425e814b0d09 0x1a4c25d82c38d26 0x26c0c542c18582 0x15a4018808b0a62) (w 0x67c4dc886b0e9a 0x26e1a5817b0396 0x26c1ce80ad0d01 0x12ec15f84bd0d0a)))))))) (q (q (q (q (q (q (q (w 0x8fc276867f0d26 0x394006805d0582 0x7c41eb821c8137 0x1a3c2f680610696) (w 0x12f425d80130d0a 0x18ac27686910d26 0x1ff429380c30d0e 0x217c07a84f309de)) (q (w 0x19c078867b0cfe 0x26e04d802701ca 0x129425184930311 0x152c2aa84a0815b) (w 0xf8420240f58e86 0x62e26486aa8313 0xb520cfc4490d25 0x6be0d783710152))) (q (q (w 0x72c0cf80e500ba 0x8742dd8026843b 0x67e349800d033e 0x1cc03d835f0821) (w 0x17418986930506 0x132c355421d801a 0x1a4c069821c847f 0x174349882900ba)) (q (w 0xfec2418518843b 0x94c04681110382 0xafe26587028383 0xb06349882900b9) (w 0x59c0b784370e39 0x43e087823e858b 0x2fc12e82d70589 0x43c381425d808a)))) (q (q (q (w 0x23412e82c58222 0x179404e835e84bb 0x19e4208837104ba 0x6b401381a3033e) (w 0x113c18983090d26 0xb0418a86d3043a 0x20ea0cfc00d00ba 0xc5410ec3710776)) (q (w 0x189402e800d0582 0x67c31280a7033e 0x236212ec4bb033f 0xd7a160c05d019e) (w 0x1742a083e706e2 0xf241af42ff833e 0x20dc16b84728607 0x1a4433f83710736))) (q (q (w 0x1a1412e868f09da 0x67c25f84bd0eb6 0xb0417f83090026 0x17417f831500ba) (w 0x9bc4c642c1801a 0xc4c181841084df 0x20a4160800d00ba 0x1e12160c05d0582)) (q (w 0x67c02e84110962 0xeb40e042ff8582 0x18342e683d50d0a 0x2741e781870cbe) (w 0xdc403880a9014e 0x67c02e84ed0d22 0x1720e0c2c105fe 0x592098c00d0262))))) (q (q (q (q (w 0x6b4096890903d6 0xb0625c8466825b 0x183a042c36d0109 0x4942e785ad021a) (w 0x49628c8858821b 0xbfe09585a7136d 0x2940608107122d 0xb1616286248607)) (q (w 0x30c021803d099d 0x124424987a0807b 0xc4e1d183fe8087 0x224c01880bb0259) (w 0xb84092432f8b2a 0x1bfa092c6750bc2 0xb861ea83df087e 0x1a3c4e080d3035d))) (q (q (w 0x2da0d7c0e500ba 0xedc0a1877f0336 0xa644da41438102 0xdb6069868e866b) (w 0x1cc192835f079d 0x15a21afc07b06da 0x122c37082e1039a 0x9425c88450e4a)) (q (w 0x1884353867505a2 0xb861b6801e839b 0x4921c4c4b109c5 0x12e407e81350916) (w 0x48c1ea820f039a 0x180c35381870dfe 0x15c42df87271092 0x1a9c0918389004e)))) (q (q (q (w 0x61c25f86030dfe 0xd7c37087271092 0xc2417086cf1006 0x20bc10b83d307aa) (w 0xdb4039807b0d1e 0x20bc17d87268247 0x912092c12306da 0x66433a80df02f2)) (q (w 0x1d409184b90e4a 0x66614283710dc2 0x197402182550f59 0x12e40f380fb0e4a) (w 0x14d4367803d0572 0xf5c1ec80d7058e 0x12f437f819907aa 0xa1430188870306))) (q (q (w 0x9f404989890356 0x9c386863b0506 0x12fc353812300b6 0xdbc0be82f106e2) (w 0x341b68853024a 0x1a9a01ec0c30e4e 0x1f4c04984bd114e 0x1c9c091836d007a)) (q (w 0xed405c8856807b 0xf601e868e8087 0xf3c0b1836f02f9 0xf437840b9859a) (w 0x48e0b7823681f7 0x49615087370b29 0x50c00a82fd0ffd 0xe5200ac09d0efe)))))) (q (q (q (q (q (w 0x30c26a4143813a 0x60e061853a82c7 0x5aa0ccc0c3099d 0x30c210416b8186) (w 0x8de061874e839b 0x15f2001c0c30005 0x30c00542458186 0xae6061841c8017)) (q (w 0xd12030c0c300c1 0x30c22e42c78186 0xb860618424859b 0x22019c0c30065) (w 0x33444540098186 0x33648381b68187 0x188a0dbc3a30a1d 0x1612178c46706ea))) (q (q (w 0x10e02185950682 0x8fa17dc08b01ed 0x1bc05a42fd8226 0x5f417e85c30022) (w 0x3aa1a2c2b7020a 0x44c2e1805f00f2 0x132c20286ab0f52 0xd141bc837706fa)) (q (w 0x17e15b8625020a 0xe1405b82270929 0x1ea4261808907de 0xadc2658625020a) (w 0xbf42e1405f80be 0x62437a40898c4a 0x22426582f70f52 0x17c15b8625020a)))) (q (q (q (w 0x17c08785e480bf 0xdc428405f8c4a 0x1b9446d893e8113 0x1b942f28091016f) (w 0x44e38e87d1021f 0x18a01bc03704d9 0x1fa42ae83ff09da 0x264080418987ee)) (q (w 0x44c0c4820d0062 0x43c372841f069a 0x43c32b86f48203 0x342a289408227) (w 0x1fa40c4855d07fa 0x44c01880f9041a 0x4dc3558037004e 0x43c372834d0202))) (q (q (w 0x189404b8034806f 0x18a01ac6e5006e 0x9c3a981c70982 0xcc2ae840b001a) (w 0x8342a687e90312 0x18fc38986250676 0x107c1a6805707ee 0x19e403386ab0dca)) (q (w 0x9a43fd4033806a 0xc4c1ff85e500c6 0xfdc37287e90aba 0xc43ec86f4806f) (w 0x1b941a68037041a 0xde01980350cf2 0x13b202bc08b0d26 0x24fc04f8063006e))))) (q (q (q (q (w 0x19e40198057016e 0xce1fb86e5006a 0xd612784850945 0x1e641c5894707f5) (w 0xde293852f0a9e 0x15e36882530ba5 0x1aaa05bc09910f1 0xd4207cc625022e)) (q (w 0x29c1dd41018696 0x86c17a8440821f 0x157415782b11372 0x87c45841138a4e) (w 0x4de3c785d8822f 0x67a0c4c2e702f9 0x4642f7420d897e 0x4a08cc5510b5a))) (q (q (w 0x12f4162421b8196 0x6540de421f8f1e 0x4a0dec1e103c6 0x3e438141e1853a) (w 0x78e082832881f3 0x89e2f681090c19 0x172129c1090105 0x4c17c41e383c6)) (q (w 0x4c113867a84db 0x78e10681e3044f 0x21e043829501d1 0x41401482990291) (w 0xe0c3ad81b103c6 0x6541c04029841a 0x3ac0b2800f091e 0x31c04e8081010e)))) (q (q (q (w 0x1d6c0d881e3020a 0x21e014820d0706 0x5f40b282150109 0x274040892d001e) (w 0xac0c9802d018e 0x1d6c1c18029010e 0x78c10681050362 0x1f400880a0801f)) (q (w 0x1ec0378405016a 0xecc1ca82f700f2 0x78c1068105013a 0x4600783b7097a) (w 0xedc00880150145 0x87c007820d020a 0x4140f188bf001e 0x460fe8026801f))) (q (q (w 0x9a00ac28f004d 0x24240134029834e 0xb632580268057 0x21640e8815f0ab9) (w 0x1f6096802680f3 0xe2a016c32f0059 0x1d0c2a587b3006a 0x21602280be806b)) (q (w 0x209a043c91f004d 0x662050c32f0e6e 0x7f40c04095812a 0x5440a781d68147) (w 0x31e27b80f6816b 0x1b42074c1bd1161 0x1652075c927087e 0x45c074412d8622))))))) (q (q (q (q (q (q (w 0xea40c140e982f6 0x52605480e8822f 0xc4054893b00b1 0x1a0202cc17b0292) (w 0x11da054c39d1082 0x10ba089c34b0226 0xaea0a4c2b1048e 0x7dc15484d3012a)) (q (w 0x5ec02c80070292 0x1842b480270a62 0xa2414380db124e 0x4c2f680bd0696) (w 0x1a1c315868f0136 0x243cc864280b3 0x1644a980098a5e 0x1a4434380130bda))) (q (q (w 0x1a3c33f86850696 0x261a5800880b3 0x6642b48041018d 0x36c05e8927039a) (w 0x1d341d582368083 0xeac08b40618a3e 0xec29e886b0616 0x134c0208061039a)) (q (w 0xa2414381f70b22 0x2401dc2a10562 0x197c23680130bda 0x1a44315868700b2) (w 0x1a3c33f86850696 0x15fc08940418476 0x18623f802680b3 0xd204ac0e50081)))) (q (q (q (w 0x158432f809b812e 0x9c400383a1087e 0xc542a0831507aa 0x10404a86910d0a) (w 0x106488867b00ba 0x10404ac0f1044d 0xb941ae83388083 0x10fc0758724818f)) (q (w 0x3ae020800c81b7 0xb0c32f846d0075 0xd2c00985ed0012 0x18ac34386910cfe) (w 0xee07584bb0d1e 0x12c2d581f905fd 0x11b41ea83e30656 0xc5422880e50a82))) (q (q (w 0x102c347803b0846 0x1a1407584bb00ba 0xcc2e1403b801a 0xee01d86928067) (w 0x24a423b81bb0799 0x10ec12a82570552 0x19ec488803a8097 0x3ae25e85148077)) (q (w 0xa84078c9430c85 0x155c2a785310aba 0x22ba089c3a109ca 0x1bea08bc35503f2) (w 0x4043804149897a 0x194c21f414f8e4a 0x60601883b482bf 0x3ce07980bb0645))))) (q (q (q (q (w 0x2a01dc0950075 0x19fa04ac4e1016a 0x13b401d40b58a0a 0xe641b58188832b) (w 0x1d5c0794189872a 0x3ce18a815f0742 0xc3a0ccc1930311 0x25c07941a787d6)) (q (w 0xda41ea80428377 0x33c11e80fc8087 0x50e1b88142839b 0x48e09184df06ad) (w 0x15c048857b101d 0x5d401340578ba6 0x6b60d6802682eb 0x13a029c1cb00a5))) (q (q (w 0x774013404f8396 0x5ee0bd802683a3 0x9a023c047004d 0x72c02a41db83b6) (w 0x136026802680ab 0x9a0eec201004d 0x20cc01341e39062 0x7f60e5850c83ef)) (q (w 0x9a100c307004d 0xd8c013420d9206 0x95e3f08026843f 0x9a138c7ef004d) (w 0x23cc01342878f16 0xa564808026851f 0xf1a154c583004d 0x230401342af8396)))) (q (q (q (w 0x5560aa8026856f 0x9a15dc4e3004d 0x334013405b80b6 0x7ee0fd8026819b) (w 0x9a161c317004d 0x72c4e642c59046 0xbde4e4802685cb 0x9a17ec97d004d)) (q (w 0x3bc013413f827e 0xbfe232802681df 0x9a0e3c1c7004d 0x9640134307878a) (w 0xc2e1ed802684b3 0x9a187c34f004d 0xc8401341b98372 0xc4e25680268623))) (q (q (w 0x9a18bc3a7004d 0xfe401341a98352 0x28e05180268643 0x9a191c401004d) (w 0x32401342ab8556 0x72e0e583028193 0x9a097c12f004d 0x7fc01341bd837a)) (q (w 0x286050802683ff 0x9a05bc0b7004d 0x3c003402781d2 0x1d1401d860c801f) (w 0xc540d084508077 0xb5c3f940e98816 0x3a6074805c8343 0x55216bc7450cf5)))))) (q (q (q (q (q (w 0x17342d58135019e 0x24225876d022e 0x17400985ed05f2 0x1a2c347867f0876) (w 0x93c3a286870d0a 0x1a44074803b05ae 0x482074c6930976 0x12f4074411784a2)) (q (w 0x1db429880ae81d3 0x3a434940af8876 0x16ac060812e81d3 0x1a1433d82f90256) (w 0x13b407440c18e8a 0xf44018804281d3 0x10e18a83b50ed6 0x13402e80cf0769))) (q (q (w 0x3a43a280410c1a 0x22c1ea80788257 0x24e42e68007079e 0x2dc08788d5056e) (w 0x7e42d58047019e 0x4c2f680090562 0x1a3c33f860d00ba 0x1a14348867b08da)) (q (w 0x4ac3a280410d0e 0x183203cc22d01d2 0x10607487450082 0x1e205bc10f00b9) (w 0x166c1e740799222 0x31609983e1018a 0x30603c80c10081 0x10406080c500b9)))) (q (q (q (w 0x4ae067805c821f 0x17b408f85ab04b2 0x1043a2867b021e 0x10611d80c100f2) (w 0xc541ff83c1000d 0x2433f80a902be 0x1e6434886870d0a 0x24401a40798a5e)) (q (w 0x17b425e80788153 0x1db4349805d0026 0x8b433d846d0d1e 0x1063a280e90082) (w 0x2444020874504d9 0x1832020c4ed0476 0xc7203cc745032a 0x45c09340c188b2))) (q (q (w 0x43e02380e9820a 0x2061f5808101d9 0x12020c0410d19 0x13b4020803b01ca) (w 0x3b6020865e8077 0x1d1420981c505f1 0x13a020c04105b2 0x150411c8065018e)) (q (w 0x141c199404f862a 0x2dc0a5406583aa 0x9c49d81f2816f 0x63c34580a5019e) (w 0x1a0433f8321016a 0x1c01d869100ba 0x1a3c03c80ed016e 0x26e2013c68509da))))) (q (q (q (q (w 0x15a42c4876d093a 0x2d42f687bf0012 0x4c33f81c10d0e 0x9c16b81f10d22) (w 0x3b403c80ab0076 0xec33f401389da 0x4d402986568157 0x17401d80cf0c92)) (q (w 0x2ac3408265082a 0x4c076802700f2 0x1a1434784ed05ae 0x1d1411380139222) (w 0x4e48880130082 0xf72013c17902c9 0x41c094403b84d2 0x173a01dc1050076))) (q (q (w 0x4a020c5510232 0xf4a009c6930976 0xcc38e407983fa 0x13dc0e082b88067) (w 0xeac2c483f1046e 0x172443f888d0aca 0x22d434b869f0c5a 0x1a74330875b0bde)) (q (w 0x12fc353860f0d52 0x11642218309062a 0x102c16181c708ae 0x1a72055c013035a) (w 0x2ae05580670296 0x11c4249849105c1 0x1d0c3fe85230a52 0x26c421d852b0a5a)))) (q (q (q (w 0x1b4431786c70d8a 0xb0c22c88390d9e 0x23a205ac0130816 0xb743f480070382) (w 0x10ec43f888d0afe 0x148c24882c6816f 0x1fa43a182b90662 0x149c29581c109de)) (q (w 0x1f2405089b1000e 0x186437b86350bf2 0xa9c3ad80b70cd6 0x34c18840a18026) (w 0xc5401e80b50142 0xb0c22c84570612 0x102c0e384430eb6 0x4c05582a7035a))) (q (q (w 0x93c00489b08143 0x1c1436586fb0bfe 0xf405086710e36 0x115c22183150eb6) (w 0xa9c0d6840b038e 0x3aa050c0130156 0x4c20581c70296 0x102c04340a18142)) (q (w 0xaaa043c013062a 0x28600980a10816 0xfac424831910dd 0x32c14e833d0126) (w 0x85400940938026 0x2d614680128157 0x4a05bc2970025 0x6b400940c78356))))))))) (q (q (q (q (q (q (q (q (w 0x33e06980128197 0x4a068c0d10025 0xa4400940d384ee 0x41e13f801281db) (w 0x4a08bc2810025 0xa0c009411984fa 0xa60148012823f 0x4a097c2170025)) (q (w 0xa6400941338536 0x5e63e880128297 0x4a0cac7fb0025 0x219400941ab90aa) (w 0x7162998012835b 0x4a0f9c82f0025 0x12cc00941f98c4e 0x8563ea801283fb))) (q (q (w 0x4a10bc6510025 0x23ec00942279232 0x8e613c8012846f 0x4a015c02b0025) (w 0x22fc009423b8886 0x966403801284a3 0x4a134c3270025 0x2494009426d8f0a)) (q (w 0x9e64c1801284ef 0x4a13ec9890025 0xa54009427f851e 0xa0e3b080128503) (w 0x4a146c2a90025 0xba400941c98392 0xa461578012851f 0x4a14ac92b0025)))) (q (q (q (w 0x142400942979196 0x5060a080128533 0x4a00ec01d0025 0x16c009429b8576) (w 0x336066801280b7 0x4a14ec3af0025 0xb0c00942a9914a 0xabe16280128557)) (q (w 0x4a15bc2e50025 0x55c0094015802a 0x4fe09f801282af 0x4a117c22f0025) (w 0x1dc00940dd81ba 0x2c6058801280ef 0x4a15cc37b0025 0x15ac00942bb920a))) (q (q (w 0x6760ce80128587 0x4a0e3c1c70025 0xc1c00942c58602 0xb5e2538012858f) (w 0x4a170c30b0025 0x6e400942e5861e 0x7ae0f580128373 0x4a174c3130025)) (q (w 0x30c00942f991de 0x47608e80128187 0x4a051c0a30025 0xc8c00942238446) (w 0x5de0bb80128603 0x4a064c0c90025 0x1f40094303867a 0xc1e19a801280fb))))) (q (q (q (q (w 0x592009c02d0025 0xae0f5802b03ee 0x24f2016c0a10019 0x1b42050c26702ea) (w 0xe84311871b071e 0x5d600384e50f8a 0x47a0fbc0cb0019 0x3840354267819e)) (q (w 0x39e26482a501ce 0xd841f284c9058d 0x7cc0e8819101ce 0x14403d80ef02ca) (w 0x33c03e829b03d6 0x28c20582af04ce 0x3404381f7005a 0x1c0c01986d2805b))) (q (q (w 0xb4064800c8067 0x97c49e402d80ba 0x28401481db02ca 0x594099827e810f) (w 0x132407082c68147 0x12bc234877301fa 0xaac14d807b00e6 0x32c066805b11ba)) (q (w 0xb4205800d01a2 0x30c486402d80ba 0x326097805a8187 0x71a066c0a50205) (w 0xb420584bd098e 0x65c0c881d0805b 0x17c03a822281a3 0xb6016800c80bf)))) (q (q (q (w 0x1c92073c05b0019 0x3be33a86a70542 0x592059c0b30219 0xb40ff81eb002a) (w 0x142086c1f7002b 0x28c10081dd003e 0x7dc0f5807d005a 0x4b431240a381ce)) (q (w 0x100c182859d0cf2 0x174003883f079e 0x59c216839b099a 0x8940b281c303a2) (w 0x1ec14d807d0062 0x71c039806d03d6 0x39c0fb810d0146 0x77410040a3805a))) (q (q (w 0x7c02880a30323 0x7dc073802d00fa 0x7ac0b240a3801a 0x94c16141978576) (w 0x7ac0b286ab0296 0x4340fb8197020e 0x1cc05941db8146 0x83406881dd00da)) (q (w 0x28c08281db0402 0x7dc073802d021a 0x28e3d782ac80db 0x1c355812505e1) (w 0xe6c3ad89410cf2 0x6a410f84c7085a 0x1cc1428165060e 0x7ac00a803100f6)))))) (q (q (q (q (q (w 0xb9403e805b0536 0xb403682f7032e 0x93c096401583ee 0x5600a800c80db) (w 0x172059c81f0541 0x5600a80d1819e 0x1034065812f0371 0x186016801500c2)) (q (w 0x5940ce822104d9 0xa420688810862 0x54030817b0196 0xa0423d40cb805a) (w 0x74409f801105fa 0x54030817b0196 0x239c3124015805a 0xdfc25482470cf2))) (q (q (w 0xa740fd83f50856 0x1440e3819102ca 0x8a4003801f1006 0xc41e7832505aa) (w 0x130c039820f00f6 0x7ac08f81070056 0x7dc01680150972 0x59200fc0d100ba)) (q (w 0x16f41c183070322 0x131402d80730986 0x14614e81068057 0x18626184c50eb5) (w 0xac20682ff00a2 0xb400a81f7003e 0xae0fb81eb01a2 0x7c015879f00c1)))) (q (q (q (w 0x7e00a84c1002a 0x16c14d82691151 0xb5c143402b80ce 0x2840e8802b081a) (w 0x97c0de80870972 0xb400a817b127a 0x1c41704015803e 0x56016801f002a)) (q (w 0xaec0ac829d062d 0x95c0f18238803f 0x2cc355402b809a 0x83c0e8816700a3) (w 0x16c00282850386 0x5dc15d82e503f2 0x5408681f70602 0x1aaa030c00d005a))) (q (q (w 0x4840d580718aa2 0x7c030810502aa 0x43418081770576 0x7e00a802d03ee) (w 0x7c030c12b0029 0x1b4a043c4c5003f 0xa8c02e87030692 0x130c03d8031008e)) (q (w 0xac25c805b00fa 0xae18081770052 0x32023c0470519 0x54030801f0056) (w 0x6ac020401f805a 0x3fc11c810f0296 0x11c00f810501fa 0x5dc0148061010e))))) (q (q (q (q (w 0x7e00a8301005a 0x14142820f00a1 0x59c15d81f900b6 0x5dc014801103a2) (w 0x46174800d0602 0x5e411c814b00e1 0x21c008810501fa 0xaec03080470982)) (q (w 0xc0401681770052 0x223a008c01f002a 0x18413880c9009a 0x5418081770052) (w 0x46016801102f6 0x12fc205860900b9 0x1cec3694015801a 0x1b9439382050742))) (q (q (w 0xc24153819f0e52 0x7c196805c803f 0x21cc20582791032 0x111c2e1401f8022) (w 0x1b9439386790e3a 0x254444d4029833e 0x1c49c845b04ea 0xf54034883b0682)) (q (w 0x4740cd807b0996 0x50414782a904da 0x82402a80ed028a 0xae01480c702ca) (w 0x5401580c7003d 0x1b4a00fc011097e 0x1794312871d036e 0xbb41cb800704ea)))) (q (q (q (w 0xc941fa837f0596 0x1fc015805d03e6 0x9b401480c702ca 0x7c265811900f6) (w 0x3400884bf002a 0x102c0fe4015898a 0x560068015042a 0x12ac47681130da1)) (q (w 0x183c04b85950026 0x155c29884f7103a 0x1992009c00702ea 0x4c33882df0406) (w 0xc541b48371000e 0x12c428a8451079e 0x156c142840b095e 0x4e25e801103c2))) (q (q (w 0x1d2400381c103ad 0x1a9c24585270146 0x188433a886d01de 0xa140f0855b0026) (w 0x219a009c1a30022 0x121c17783a1008a 0xacc0ba8993131a 0x1574270854f0e6a)) (q (w 0x1c28a80db0ad2 0x7cc18483d51076 0x9dc012876b030e 0x4408c807b00e6) (w 0xf400a80130346 0x109a009c00d00ba 0x1aac4ac86d3049e 0x1c9c33c86250e3a))))))) (q (q (q (q (q (q (w 0x7e0cf87290dca 0x271c0e9876904dd 0x182400f402983e2 0x174008840b003f) (w 0x4e009800d002a 0x15bc0c985590fe5 0x25c28885cf000e 0x2fc159808b011a)) (q (w 0x1aa433088ed02de 0xae008860f0d46 0x11403d8187029d 0xa144d5824f022e) (w 0x1d24293881d0eda 0x102c02e833f0052 0x20442c4804a8053 0x19942d882cd0036))) (q (q (w 0x18a433686710cee 0x102c02e833f0052 0x5bc0c6402983e2 0x187430586230526) (w 0x4c401581f10052 0x4400a805d067e 0x17401e840b0026 0x8c010853c8053)) (q (w 0xb603d811e8047 0x1a5c25e869d0202 0x17419f860f11da 0x102c0098011002a) (w 0x1c1400481488083 0x5bc0b680210006 0x1db42688231131a 0x440f88151049e)))) (q (q (q (w 0x1f8c14281f88007 0x102c19f80031326 0x1b12004c01103e2 0x26ac4058021897a) (w 0x7040e78045000e 0x5402e833f0012 0x7c4014840b0026 0x3aa004c0110082)) (q (w 0x10ec2c484771286 0x19c433b85b10016 0x17419f80090cda 0xa40a8840b0026) (w 0x26008804103e2 0x188c149816f015d 0x104004861d0c16 0x17401e8011002a))) (q (q (w 0xb40124009801a 0x4c00a800900ba 0x17400f800c8013 0x4400480138816) (w 0x1cd42144009802a 0x1db41c685270912 0x20240ec401f82de 0x12e40044025836a)) (q (w 0x1b4c04b88a28053 0x19e411986250e3a 0x1740cf86e50c12 0x44014800d0816) (w 0x7840404029802a 0x10626180f8805b 0x5400480290972 0x1aac03687288013))))) (q (q (q (q (w 0x5625d819f0dca 0xc402283b5119d 0x3402e8011002a 0x440b784c90982) (w 0xa63ba8008802b 0xa40ae801502e1 0x131c07c40158012 0x5426484bb0053)) (q (w 0x68c0f540098012 0x18a40258018802b 0xcfc00140198cda 0x149c3a481d30346) (w 0x12fc351824f0eda 0x1c6400884b90e36 0x1141da86ca8007 0xa023c0110062))) (q (q (w 0xe30e80470976 0x12ec38c81f109ad 0xe008871d0006 0x26443fb81810da5) (w 0x440cf86e5012e 0x12ec023c00d00ba 0x12e0ae801102de 0x12e41cc81a10d51)) (q (w 0x13635385cf0326 0xc5417185670a39 0x12f41b8814e80a3 0x12e439280511072) (w 0x5f402682b1049e 0x15bc2938007028e 0x1d24045808d012e 0x7543fb84bf0a22)))) (q (q (q (w 0x440b7804710a6 0x26aa026c00d00ba 0x12f4362880b0972 0xed400384bf0d2e) (w 0x13401881c1008a 0x3402e840b008e 0x1342023c01102de 0x5bc25f860f0582)) (q (w 0x7a026c6210022 0x12fc464860f0582 0xc40e083b5000e 0x11c3108625009a) (w 0x3400180110096 0x2fa00fc40b00ba 0x1b9404b8011002a 0xed43694015833e))) (q (q (w 0x4400a8031008a 0x5625d800d00ba 0x25c0d180850da5 0x67c37281eb0c12) (w 0x1a023c00d00ba 0x10c1ac885704c2 0xc541e883e30f0e 0x12f427d869c8087)) (q (w 0x1a5c01581a50046 0x13e428584b90086 0x18b434f81ed03d2 0x1cb442982190d4e) (w 0xf2015c011097e 0xae008802b03e2 0xc402283b504b5 0x5402384bf0056)))))) (q (q (q (q (q (w 0x174006800302de 0x7c008840b0012 0x12fc25d82128007 0x4400f80030c4a) (w 0x2f4144816a8007 0xc0c13188110bd6 0x19b419f83150346 0x11dc4a181f4802b)) (q (w 0x19d425c86770876 0x1f8c00c84d0803f 0x2542c4801f002a 0x5633a866d0432) (w 0x4401883b50b61 0x12fc00a86608033 0x19e4006805d0022 0x540f881de802b))) (q (q (w 0x19e425d86750032 0x3400186710c16 0x44004840b00ba 0xc26480288007) (w 0x5bc26d40158976 0x1c744ac86d30612 0x1c9c28a8609065a 0x102c26284cb00ba)) (q (w 0x6402080128033 0x5400182d9001e 0x4743ad40138022 0x12fc02e81a7097a) (w 0x4140048013016e 0xe068800d0006 0x261ce829f0771 0xb9c1c887b905a1)))) (q (q (q (w 0x22c07a8439086a 0x14ac02e80090312 0x183c3b6852f0f32 0x190a004c011097e) (w 0x1854009c9790f3a 0x74c0d181310012 0x14bc0b387490f32 0x188c3b684d10a4e)) (q (w 0x12ec31081f108ce 0x4400184bf0c1e 0x1fa403240098c26 0x269c29384390e92) (w 0x2200ac1f10eda 0x4402e804f0972 0x4a004c003001a 0x188c3b6852f0f32))) (q (q (w 0x70430a860f08ce 0x4425d8621097e 0x172004c4b90012 0x440048013809e) (w 0x662004c003001a 0x4c40cc401990a6 0xd2c0d18137003f 0x23407d80150036)) (q (w 0xa602e80110116 0x3d425182f50579 0x7c424182110e86 0x54c3fa87bb09e2) (w 0x4420f802901ee 0x178c045801e8053 0x6c07187f50346 0x44014872503e2))))) (q (q (q (q (w 0x34c15c401b80ba 0x7e02e88530262 0x204c00f81930285 0x4425f801b0916) (w 0x22c00c401b80ba 0x8c446185d30176 0x6c12d89ab01c6 0x12ec02e84bf0022)) (q (w 0x6e001800d0012 0x128c25083a50579 0x1db424182110e4a 0x1d0c04b88e70fea) (w 0x1654277852709e2 0x6cc02c85768053 0x93c0f8881d08be 0x149c01488390916))) (q (q (w 0x25c2ca815309de 0x12fc20f801b000e 0x4425d80090006 0x173c06780188037) (w 0x6625f808b011a 0x59c21c846f0ae9 0x60a015c4f501ea 0x9ac44183a90636)) (q (w 0x12f434e89950a06 0x440f4802b0496 0x1aa4353869f0c5a 0x13cc2a484f1097e) (w 0xae07b84ef0aba 0x10e4032834b1239 0x144c27884bf01ea 0x4407b84f30a92)))) (q (q (q (w 0x662020c0030012 0x4c402085d5013a 0x64015845f0346 0x1a5c008800900ba) (w 0x6c35484bb0d4e 0x66001800d097e 0x157448e84fb0c85 0x64003859509de)) (q (w 0x2425f801b0d52 0xe8401040198976 0x1c2958097006a 0x1b444d581c10562) (w 0x6402288ed04b6 0x4425d8009097e 0xc00680130972 0x50c2d940098022))) (q (q (w 0x7c0c4808b0fea 0x66008805d03e2 0x14040b980010349 0x9540d984d309fe) (w 0x1fd43c8845f030a 0x3c40fa40019322 0x2c2b48019000e 0x18a406a867503e2)) (q (w 0x19dc25f86610cda 0x16c425d80110cca 0xc006860b0022 0x3400980090972) (w 0x1aaa004c0030022 0xc7c011400b898a 0xc742bc80250e56 0x74c12481b309f2)))))))) (q (q (q (q (q (q (w 0x1b4c119876d103a 0x1ff428985270e26 0x13cc27781690e4e 0xa9c04b859502a6) (w 0x4c0cf80068027 0x4420f849b0016 0x1c0c03189b88017 0x157435584cb0da6)) (q (w 0x1c2ca84ef0e4e 0xc004800b033e 0x1b9412780288027 0x4c0cf87290c7e) (w 0xc20f80110016 0x2e00486250012 0xaf2009c0090316 0x1fd407a83a50422))) (q (q (w 0x1ca4127809b11ce 0x25c2ca815309e2 0x107c008819f000e 0xc00984c108d6) (w 0x24312800b0012 0x2c004855e8017 0x2e00486250022 0x68c0d980c108a9)) (q (w 0x1db40e9824f0492 0x18fc3558233103a 0x1ca407982be8027 0x144c2938013098a) (w 0x165427984ef0ffa 0xc54393841f0022 0x1b9404b800d00ba 0x33c1da4013833e)))) (q (q (q (w 0x3400980310033 0xc005800900ba 0x1c0c0dd87288007 0x67c26384c1000e) (w 0x24005800300ba 0x19e40048625001a 0xdc408040038012 0x2c434b869d000e)) (q (w 0x1c0d781c1025e 0x9da004c01100ce 0xc2405d83d10962 0xd2c022873b10d6) (w 0x4e09782b88017 0x4400583a10d52 0x4bc058400b80ce 0x4403386970037))) (q (q (w 0x86049823a803f 0xf5c1a981630305 0x8e06d864307b2 0x207414280cf052d) (w 0xfc01185690a62 0x1a5c368801f0072 0x4400586c70c5e 0x2e010808300ce)) (q (w 0x2c255801b0409 0xc00484b90022 0x1aaa004c05d007a 0x19c00886d30026) (w 0x2600487270006 0x12f4005c0670d55 0x1b4a00dc0090006 0x6c39380110026))))) (q (q (q (q (w 0x4e0018009097a 0x14e200dc4b90c49 0x6c0e08015025e 0x184c00886190f3a) (w 0x188400180670c1e 0x5600987a50026 0x99412381950a6d 0x186400d86230742)) (q (w 0x19c30786210c26 0x4c00a86150f4a 0xa44009c0110006 0x63a00ac0030022) (w 0x12f4004401b8742 0x2664184875c803f 0x1aac11982cd0a9a 0x1c7431f87130da6))) (q (q (w 0x102c00886e512be 0x19c00a8009003e 0x188a004c0130006 0xa4430a84b90036) (w 0x4c30e80110006 0x189400486210c26 0x189400489790012 0xbec3df40098012)) (q (w 0x24006401389ee 0x560d181d28013 0x128a00dc4c10011 0x12043a1849f05a6) (w 0xe7c07b83b109e2 0x1d2c122401f808a 0xdcc123818302c2 0x1114215817d0486)))) (q (q (q (w 0xd1c1a1847d0872 0x181c18488510682 0x11840e4851705b6 0x1dc3e780c701ba) (w 0x22c04785e50272 0x7940f785c3003e 0x11ac0058045083e 0x1c4c31f805d000e)) (q (w 0x4412e892f0e06 0x58200fc4bb0e52 0x11f421c842b0f06 0x1f3c06e8461040e) (w 0xd044a5813900ee 0x22c04786430bca 0x4c00085690b2e 0x18fc3898703003e))) (q (q (w 0x11420f822d0e52 0x97400384bb0016 0x2400d800d0022 0x1b4c00484c70006) (w 0x5fa000c0090976 0x131c25d870301be 0x400d80090006 0x12da000c00902ba)) (q (w 0x394000400980ce 0x86c01640018006 0x12fc3ad88770007 0x2ac3e7400b820a) (w 0xb14076807f060e 0x1aac04185c30bca 0x44408581150016 0x8fa005c001040a)))))) (q (q (q (q (q (w 0x2e02e800b097a 0x12f43ad80030361 0x17a001c001020a 0x20c00080f90726) (w 0x2c08482a70006 0x6006805d0002 0x1892005c20b08f9 0xe000805d0006)) (q (w 0x600180010779 0x8aa001c05301fd 0x462009c01100a6 0x53200dc2f904e6) (w 0x4c029822f046e 0x7e00880010006 0x8600384b9033d 0x24445680370de9))) (q (q (w 0x1aac38185e511b6 0x4407d8295070e 0x8425c8001000a 0x14c05381028043) (w 0x1faa011c0010022 0x40c0a6807501c2 0x4c0298119046e 0x12e400080110006)) (q (w 0x24443440138042 0x1c0c4a8867911b6 0x1c9c00385e50da6 0x409580128043) (w 0x29414582408027 0x4bc14b811f037e 0x4c25c8001033e 0x236c09a895a804b)))) (q (q (q (w 0xd2c16e830910f6 0x1c7437280790066 0x1c9c0cf86d30e06 0x4008802500ba) (w 0x409580130972 0x1ec018801a8027 0x1aac11980198032 0x4402e800d05e6)) (q (w 0x4ac00984b90002 0x219c3ed40138002 0xc241ea89c50746 0x1d413d81570ee6) (w 0x4400180fb052a 0x3f407f8031001e 0x3e02e8001020a 0x26409340258026))) (q (q (w 0x3fc01280298092 0x4c082800101fa 0x27c01d8126804b 0x409580fd004a) (w 0x872009c013020a 0x1d42012c001014e 0xa544ae859d0af6 0xe842ae86ab003e)) (q (w 0x198427d86a90c86 0x7e00980010d3a 0x1b44332874300ad 0xfb413285270a56) (w 0xae0f889370b3a 0xb614a8053046d 0x1c0433580a90bb1 0x24dc1f6802b0a56))))) (q (q (w 0x3ec009801f03e2 0x7e0088001005a 0x7c003802500b9 0x29c19b8846803f) (w 0x9600f805d0002 0xbe439684e10029 0x1ec01880490ad2 0x3417983b502be)) (w 0x1c00f80010022 0x1a7400986a9004a 0x1580ba 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,158),(1,7600779221730224898095),(2,12215115830),(3,1753174),(4,1117019166458961984),(5,8892393620597372166289),(6,234),(7,72543814246069860931158049),(8,46),(9,136905305620672),(10,72543814183013966710046752),(11,70427603630808318149271692),(12,39050514746358367838725915430590210080),(13,4442288457914184637838891568857102),(14,12953313437),(15,72543814246069860931158048),(16,5111761500860577662436440498438176),(17,118211325673616),(19,1040432131317530791),(20,67707483715244299302068257),(22,113260369223727),(27,794823699591872109683300106262),(41,113259362508847),(46,218),(49,1135043460573347929),(51,1581239),(65,1277980),(68,240186966941230172021448769553),(86,62476170250782487533876831007606669346),(90,12953559221),(92,1058466322378367130),(97,1008911880318836769),(98,123709756268701),(99,15772000427),(102,100615985512590),(107,129207382008015),(108,1135030266097795105),(110,132506923581613),(116,1008911880318746657),(125,1966192),(143,11946770586),(145,36573806464473370882072601),(148,1008911880117485601),(149,1302683),(151,1499315),(153,16980091053),(171,120410617757855),(178,12081004712),(195,1139534415481421978),(213,15100797081),(214,8670992152169519923359),(226,129205569691802),(229,927842139223859247),(230,1058466322848153759),(267,12282282134),(275,103364831731866),(286,129207314800791),(294,544983387359043609),(296,14429716639),(300,12416622746),(302,1974487),(315,14698496188),(318,139100369076378),(321,1482909),(331,12617965722),(332,9298023803246062305434),(347,128657558978607),(359,1117015867454570701),(377,14094557338),(380,120408470012063),(390,8892393607402762928297),(402,120410617782426),(429,100615985512481),(463,3579060206902842753046),(474,1058466322848104590),(502,96723215973969593341706272),(517,1884387),(537,8560329705973257412745),(718,1116998272919207993),(949,1058466323049865370),(953,120960977617055),(955,123709756620959),(966,16175071328),(981,3383607),(1024,129206173802669),(1062,1013431422864801934),(1070,103916131229846),(1109,534850550051423518200377278608),(1130,120410684514446),(1180,1117015867252736089),(1189,1135020365459497041),(1192,1135033563759697991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518939 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x44006801905e5 0x4407d81f10002 0x4ac00f801500ba 0x4cc01340158002) (w 0xa5c052821704fa 0x2400086ab025e 0x332004c0150026 0x44097801b0062)) (q (w 0x7c407d40138002 0x2400a80110026 0x26000812b00ba 0x4004812b001d) (w 0x3f407f835b0052 0x2408280010256 0x22007c4c10013 0x163c05640138976))) (q (q (w 0x8d41f687ab03ce 0x244126839f006e 0x1aac33c86d30c7e 0x562ce87290bca) (w 0x24e4003846b0026 0xb4007800904ba 0x17420f80110002 0x544a881228027)) (q (w 0x17400287290bca 0x1c009846b0976 0x3c004825d1272 0x1e340088001005a) (w 0x252c04440058012 0x1e03186d30b86 0x72c42e84bb0531 0x440978297014a)))) (q (q (q (w 0x1600280090002 0xb3c0ad82591155 0xfd415282c90982 0x2004070814d0976) (w 0xdc41b7806f01fa 0xc5406b82770092 0x1741da876b047a 0x3400280090002)) (q (w 0x592002c0010256 0xa0c1b284450016 0x55c063844d0172 0xb403a82f90252) (w 0x24008800300e6 0x4002810501fa 0xd94186400b80ba 0x82c0ab80b9089a))) (q (q (w 0x4a4141816500ba 0x1cc08f802d00ea 0x2c20580dd0006 0x41407e80090022) (w 0x172001c001000a 0x4ac0088003056e 0x12407440038002 0xc061810501fe)) (q (w 0x942001c001000a 0x1600080230276 0xd9c00b843300d5 0xfd410482cb05d6) (w 0x1dcc0d68165005e 0x1d403980b5064a 0x71409d80fd044e 0x12fc008802d003a))))) (q (q (q (w 0xc2400387028013 0x2402988d502ae 0x400284bf00ba 0x132400184c50022) (w 0x12fc01040078006 0x1c264800300ce 0x4008802d000a 0x4095800d0006)) (q (w 0x73415a8276800b 0xc002805d062a 0x172002c00d0002 0x425f801d01b2) (w 0x3f2001c0050006 0x235403a8053027a 0x1aac0f8801a800b 0x1cc01884c701f6))) (q (q (w 0x61c09e80fd01fe 0x40088003000a 0x1c029884c800f 0xc00880050ee6) (w 0x12f400140058002 0x16002805c800f 0xc00083150eed 0x16006800500ba)) (q (w 0x2600081ab0005 0x1792005c4cb0005 0x31435580830236 0x2400080050006) (w 0x4ac02e80070016 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h59 h61 h73 h95 h97 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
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
  have u62 := (R u63 (R u61 (R u57 Z3125 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3135 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3136 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3137 57) 61) 63)
  have good : Claims4 f s2518939 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1214,Z2474,(R Z3956 u53 53)⟩,⟨(R u73 Z486 73),(R Z1498 u125 125),(R u61 (R u57 Z2918 57) 61),(R Z4054 u29 29)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1837 98),Z3495,Z4139⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z2157 98),Z3828,(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1319 82),Z2604,Z3977⟩,⟨Z545,Z1545,(R (R Z3093 u59 59) u64 64),Z4072⟩,⟨Z792,(R u34 Z1922 34),Z3579,(R Z4160 u53 53)⟩,⟨Z1021,Z2229,Z3895,Z1021⟩⟩,⟨⟨Z318,(R (R Z1390 u95 95) u123 123),Z2670,Z4017⟩,⟨(R u73 Z645 73),(R u34 (R u1 Z1666 1) 34),(R u128 (R u127 Z3295 127) 128),Z4103⟩,⟨Z815,Z2011,Z3670,Z815⟩,⟨(R u82 Z1109 82),Z2267,Z3916,(R u82 Z1109 82)⟩⟩,⟨⟨Z400,Z1425,Z2783,Z4035⟩,⟨Z713,Z1770,Z3339,Z4120⟩,⟨(R u82 Z912 82),Z2053,Z3760,(R u82 Z912 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2359,Z3936,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1225,(R Z2511 u53 53),Z3963⟩,⟨Z498,Z1514,(R u61 (R u57 Z2930 57) 61),(R Z4058 u29 29)⟩,⟨Z780,Z1852,Z3517,(R Z4143 u53 53)⟩,⟨(R u18 Z983 18),(R (R Z2191 u47 47) u59 59),Z3832,(R u18 Z983 18)⟩⟩,⟨⟨Z287,(R u82 Z1332 82),(R (R Z2620 u55 55) u59 59),Z3983⟩,⟨(R u73 Z554 73),Z1617,(R Z3121 u123 123),Z4077⟩,⟨Z796,(R u98 Z1942 98),Z3615,(R Z4167 u62 62)⟩,⟨Z1053,Z2235,Z3901,Z1053⟩⟩,⟨⟨Z335,Z1395,Z2692,Z4022⟩,⟨(R u73 Z651 73),(R u98 Z1735 98),(R u128 (R u127 Z3299 127) 128),Z4107⟩,⟨Z821,Z2017,Z3684,Z821⟩,⟨Z1126,Z2307,Z3922,Z1126⟩⟩,⟨⟨Z404,Z1430,Z2805,(R Z4040 u45 45)⟩,⟨Z718,Z1789,Z3439,(R Z4125 u45 45)⟩,⟨Z922,Z2064,Z3764,Z922⟩,⟨Z1186,Z2364,Z3943,Z1186⟩⟩⟩,⟨⟨⟨Z185,(R u57 Z1239 57),(R u34 (R u18 Z2551 18) 34),Z3967⟩,⟨Z522,Z1529,(R u57 Z2968 57),(R Z4063 u29 29)⟩,⟨Z784,Z1881,Z3539,Z4150⟩,⟨(R u82 Z999 82),Z2211,Z3860,(R u82 Z999 82)⟩⟩,⟨⟨Z300,Z1355,(R (R Z2642 u119 119) u123 123),Z3995⟩,⟨Z610,(R (R Z1631 u31 31) u64 64),(R u128 Z3219 128),(R Z4083 u45 45)⟩,⟨Z806,(R (R Z1982 u47 47) u55 55),Z3619,Z806⟩,⟨(R (R Z1072 u69 69) u81 81),Z2252,Z3906,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1403,(R (R Z2747 u119 119) u125 125),Z4026⟩,⟨Z660,(R u98 Z1740 98),Z3318,Z4112⟩,⟨(R u18 (R u1 Z836 1) 18),Z2025,Z3719,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3926,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1445,(R (R Z2880 u55 55) u64 64),Z4044⟩,⟨Z724,Z1799,Z3463,(R Z4129 u45 45)⟩,⟨Z936,(R u73 Z2103 73),Z3789,Z936⟩,⟨Z1191,Z2369,Z3947,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z1288,(R u98 (R u82 Z2583 82) 98),Z3972⟩,⟨(R u73 Z539 73),Z1534,(R Z3016 u121 121),Z4068⟩,⟨Z788,(R (R Z1901 u69 69) u97 97),Z3572,Z4154⟩,⟨(R u82 Z1009 82),(R (R Z2221 u111 111) u123 123),Z3866,(R u82 Z1009 82)⟩⟩,⟨⟨Z314,(R (R Z1367 u31 31) u59 59),Z2647,(R Z4007 u53 53)⟩,⟨Z615,(R u128 Z1651 128),(R u128 (R u127 Z3291 127) 128),(R Z4093 u53 53)⟩,⟨Z810,(R (R Z2005 u111 111) u119 119),Z3639,Z810⟩,⟨(R u18 Z1089 18),Z2257,Z3911,(R u18 Z1089 18)⟩⟩,⟨⟨Z377,Z1413,Z2753,Z4030⟩,⟨Z678,Z1751,Z3328,Z4116⟩,⟨(R u82 Z906 82),Z2041,Z3745,(R u82 Z906 82)⟩,⟨Z1161,Z2344,Z3931,Z1161⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R Z1494 u95 95),(R u128 Z2900 128),(R Z4049 u62 62)⟩,⟨Z752,(R u98 Z1827 98),Z3488,Z4134⟩,⟨Z952,(R u98 Z2148 98),Z3813,Z952⟩,⟨Z1202,(R (R Z2456 u47 47) u64 64),Z3952,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1215,(R u128 Z2477 128),Z3957⟩,⟨(R u73 Z488 73),(R (R Z1499 u95 95) u125 125),(R u61 (R u57 Z2919 57) 61),(R (R Z4055 u29 29) u45 45)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1839 98),Z3496,(R Z4140 u62 62)⟩,⟨Z970,(R u98 Z2160 98),Z3829,Z970⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1323 82),(R (R Z2615 u55 55) u59 59),Z3979⟩,⟨Z548,Z1546,(R (R Z3094 u59 59) u64 64),Z4073⟩,⟨Z793,Z1929,Z3602,(R (R Z4161 u53 53) u62 62)⟩,⟨Z1023,Z2230,Z3896,Z1023⟩⟩,⟨⟨Z319,(R (R Z1392 u95 95) u123 123),Z2671,(R Z4018 u29 29)⟩,⟨Z647,(R u34 (R u1 Z1668 1) 34),(R u128 (R u127 Z3296 127) 128),(R Z4104 u45 45)⟩,⟨Z816,Z2013,Z3672,Z816⟩,⟨(R u82 Z1113 82),Z2269,(R Z3917 u62 62),(R u82 Z1113 82)⟩⟩,⟨⟨Z401,Z1426,Z2787,Z4036⟩,⟨Z714,Z1777,Z3399,Z4122⟩,⟨(R u82 Z914 82),Z2055,Z3761,(R u82 Z914 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2361,Z3938,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1227,(R (R (R Z2538 u81 81) u97 97) u121 121),Z3964⟩,⟨Z512,(R (R Z1525 u29 29) u62 62),(R u61 (R u57 Z2931 57) 61),(R Z4059 u29 29)⟩,⟨Z781,Z1856,Z3521,(R Z4144 u53 53)⟩,⟨(R u18 Z985 18),(R (R Z2193 u47 47) u59 59),Z3833,(R u18 Z985 18)⟩⟩,⟨⟨Z288,(R u82 Z1334 82),Z2624,(R Z3985 u29 29)⟩,⟨Z557,(R (R Z1628 u31 31) u64 64),(R u128 Z3214 128),(R Z4078 u62 62)⟩,⟨Z797,(R u98 Z1943 98),Z3616,Z797⟩,⟨Z1058,Z2240,(R Z3902 u29 29),Z1058⟩⟩,⟨⟨Z336,Z1398,Z2699,Z4023⟩,⟨Z654,(R u98 Z1736 98),(R u128 (R u127 Z3300 127) 128),Z4108⟩,⟨Z826,Z2019,Z3686,Z826⟩,⟨Z1129,Z2311,Z3923,Z1129⟩⟩,⟨⟨Z405,Z1437,Z2859,Z4041⟩,⟨Z719,(R (R Z1794 u67 67) u97 97),Z3445,(R Z4126 u45 45)⟩,⟨Z924,Z2091,Z3774,Z924⟩,⟨Z1187,Z2365,Z3944,Z1187⟩⟩⟩,⟨⟨⟨Z186,Z1262,(R u34 (R u18 Z2557 18) 34),Z3969⟩,⟨Z529,Z1530,(R u57 Z2969 57),(R (R Z4064 u29 29) u62 62)⟩,⟨Z785,Z1886,Z3540,(R Z4151 u62 62)⟩,⟨(R u82 Z1000 82),(R (R Z2217 u111 111) u123 123),Z3861,(R u82 Z1000 82)⟩⟩,⟨⟨Z308,(R (R Z1363 u31 31) u59 59),(R Z2643 u119 119),(R Z3997 u45 45)⟩,⟨Z612,(R u128 Z1645 128),Z3222,Z4085⟩,⟨Z807,(R (R Z1983 u47 47) u55 55),Z3620,Z807⟩,⟨(R u18 Z1081 18),Z2253,Z3907,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1404,(R (R Z2748 u119 119) u125 125),Z4027⟩,⟨(R u73 Z663 73),(R u98 Z1742 98),Z3321,(R Z4113 u62 62)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2028,Z3721,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3928,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1446,(R (R Z2881 u55 55) u64 64),(R Z4045 u53 53)⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1811 34),Z3464,(R Z4131 u45 45)⟩,⟨Z941,Z2117,Z3792,Z941⟩,⟨Z1192,Z2370,Z3949,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R u18 Z1299 18),(R u98 (R u82 Z2586 82) 98),Z3974⟩,⟨(R u73 Z541 73),Z1535,Z3071,(R Z4069 u45 45)⟩,⟨Z789,(R u34 Z1910 34),Z3575,Z4156⟩,⟨(R u82 Z1010 82),(R (R Z2222 u111 111) u123 123),Z3868,(R u82 Z1010 82)⟩⟩,⟨⟨Z315,Z1369,Z2652,Z4009⟩,⟨Z618,(R u128 Z1652 128),(R u128 (R u127 Z3292 127) 128),Z4095⟩,⟨Z811,(R (R Z2008 u111 111) u119 119),Z3641,Z811⟩,⟨(R u18 Z1094 18),Z2258,Z3912,(R u18 Z1094 18)⟩⟩,⟨⟨Z378,Z1421,(R (R Z2778 u53 53) u62 62),Z4032⟩,⟨Z681,Z1752,Z3333,Z4117⟩,⟨(R u82 Z907 82),Z2043,Z3756,(R u82 Z907 82)⟩,⟨Z1167,(R (R Z2354 u45 45) u62 62),Z3933,Z1167⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R (R Z1495 u95 95) u125 125),(R u128 Z2903 128),(R Z4050 u29 29)⟩,⟨Z761,(R u98 Z1828 98),Z3489,Z4135⟩,⟨Z961,(R u98 Z2151 98),Z3816,Z961⟩,⟨Z1211,(R (R Z2458 u47 47) u64 64),Z3953,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1218,(R Z2483 u111 111),Z3959⟩,⟨(R u73 Z489 73),Z1500,(R u57 Z2922 57),(R Z4056 u29 29)⟩,⟨Z777,(R u98 Z1840 98),Z3498,Z4141⟩,⟨(R u18 Z972 18),Z2166,Z3830,(R u18 Z972 18)⟩⟩,⟨⟨Z255,(R u82 Z1325 82),(R (R Z2616 u55 55) u59 59),(R Z3980 u62 62)⟩,⟨(R u73 Z550 73),Z1552,(R (R Z3096 u59 59) u64 64),(R Z4074 u53 53)⟩,⟨Z794,(R u98 Z1936 98),Z3613,Z4163⟩,⟨(R (R Z1048 u29 29) u53 53),Z2231,Z3897,(R (R Z1048 u29 29) u53 53)⟩⟩,⟨⟨Z320,(R (R Z1393 u95 95) u123 123),Z2679,Z4019⟩,⟨Z648,(R u34 (R u1 Z1669 1) 34),(R u128 (R u127 Z3297 127) 128),Z4105⟩,⟨Z817,Z2014,Z3680,Z817⟩,⟨(R u82 Z1115 82),Z2270,Z3918,(R u82 Z1115 82)⟩⟩,⟨⟨Z402,Z1428,Z2788,Z4038⟩,⟨Z716,Z1778,Z3420,(R Z4123 u62 62)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2056,Z3762,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1182,Z2362,(R Z3939 u62 62),Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1230,(R (R (R Z2539 u81 81) u97 97) u121 121),(R Z3965 u29 29)⟩,⟨Z518,Z1527,(R (R u57 Z2936 57) u59 59),(R (R Z4060 u29 29) u53 53)⟩,⟨Z782,(R (R Z1877 u45 45) u53 53),Z3525,Z4145⟩,⟨(R u82 Z997 82),(R (R Z2195 u47 47) u59 59),Z3854,(R u82 Z997 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1341,Z2636,Z3987⟩,⟨Z565,(R (R Z1629 u31 31) u64 64),(R u128 Z3217 128),Z4079⟩,⟨Z804,(R u98 Z1948 98),Z3617,Z804⟩,⟨Z1064,Z2242,Z3903,Z1064⟩⟩,⟨⟨Z346,Z1400,Z2736,(R Z4024 u45 45)⟩,⟨(R u73 Z656 73),(R u98 Z1737 98),(R u128 Z3316 128),(R Z4109 u53 53)⟩,⟨Z829,Z2020,Z3688,Z829⟩,⟨Z1135,(R (R Z2323 u111 111) u125 125),(R Z3924 u29 29),Z1135⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1442,Z2872,Z4042⟩,⟨Z720,(R (R Z1795 u67 67) u97 97),Z3452,(R Z4127 u45 45)⟩,⟨Z934,(R u73 Z2094 73),Z3784,Z934⟩,⟨Z1189,Z2367,(R Z3945 u29 29),Z1189⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u73 Z1267 73),(R u34 (R u18 Z2560 18) 34),Z3970⟩,⟨Z530,Z1532,(R Z3013 u121 121),Z4065⟩,⟨Z786,Z1892,Z3542,(R Z4152 u62 62)⟩,⟨(R u82 Z1007 82),(R (R Z2219 u111 111) u123 123),Z3863,(R u82 Z1007 82)⟩⟩,⟨⟨Z309,(R (R Z1364 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),Z3999⟩,⟨Z613,(R u128 Z1648 128),Z3223,Z4088⟩,⟨Z808,(R (R Z1984 u47 47) u55 55),Z3632,Z808⟩,⟨(R u18 Z1083 18),Z2254,(R Z3908 u45 45),(R u18 Z1083 18)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1407,(R (R Z2750 u119 119) u125 125),Z4028⟩,⟨Z671,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3325,(R Z4114 u45 45)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2031,Z3722,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2329,Z3929,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1481,(R (R Z2883 u55 55) u64 64),Z4046⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1813 34),Z3465,(R (R Z4132 u45 45) u62 62)⟩,⟨Z948,(R u34 Z2128 34),Z3794,Z948⟩,⟨Z1197,Z2381,Z3950,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u18 Z1306 18),(R u98 (R u82 Z2587 82) 98),Z3975⟩,⟨(R u73 Z542 73),Z1536,Z3091,Z4070⟩,⟨Z790,(R u34 Z1916 34),Z3577,(R Z4157 u62 62)⟩,⟨(R u82 Z1011 82),Z2223,Z3875,(R u82 Z1011 82)⟩⟩,⟨⟨Z316,(R Z1388 u95 95),Z2664,Z4013⟩,⟨Z620,(R Z1653 u95 95),(R u128 (R u127 Z3293 127) 128),Z4099⟩,⟨Z812,(R (R Z2009 u111 111) u119 119),Z3642,Z812⟩,⟨(R u82 Z1103 82),Z2262,(R Z3913 u53 53),(R u82 Z1103 82)⟩⟩,⟨⟨Z384,Z1423,Z2781,(R Z4033 u62 62)⟩,⟨Z692,Z1763,Z3335,Z4118⟩,⟨(R u82 Z909 82),Z2044,Z3758,(R u82 Z909 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2357,Z3934,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u73 Z455 73),(R (R Z1496 u95 95) u125 125),(R Z2908 u119 119),(R Z4051 u29 29)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1829 98),Z3491,(R Z4136 u53 53)⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z2152 98),Z3823,(R (R Z964 u67 67) u81 81)⟩,⟨Z1212,(R (R Z2459 u47 47) u64 64),Z3954,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1224,Z2488,(R Z3960 u62 62)⟩,⟨Z497,Z1512,(R u61 (R u57 Z2929 57) 61),(R Z4057 u29 29)⟩,⟨Z779,(R u98 Z1841 98),Z3506,Z4142⟩,⟨(R u18 Z981 18),Z2170,Z3831,(R u18 Z981 18)⟩⟩,⟨⟨Z256,(R u82 Z1329 82),(R (R Z2619 u55 55) u59 59),Z3981⟩,⟨(R u73 Z551 73),Z1606,(R u128 Z3115 128),Z4075⟩,⟨Z795,(R u98 Z1937 98),Z3614,(R Z4164 u62 62)⟩,⟨Z1051,Z2233,Z3900,Z1051⟩⟩,⟨⟨Z334,Z1394,Z2680,Z4020⟩,⟨(R u73 Z650 73),(R u34 (R Z1729 u2 2) 34),(R u128 (R u127 Z3298 127) 128),Z4106⟩,⟨Z820,Z2016,Z3683,Z820⟩,⟨(R u82 Z1120 82),Z2275,Z3919,(R u82 Z1120 82)⟩⟩,⟨⟨Z403,Z1429,Z2802,Z4039⟩,⟨Z717,Z1780,Z3434,(R Z4124 u45 45)⟩,⟨Z917,Z2058,Z3763,Z917⟩,⟨Z1184,Z2363,Z3940,Z1184⟩⟩⟩,⟨⟨⟨Z184,Z1235,Z2541,Z3966⟩,⟨Z519,Z1528,Z2965,(R Z4061 u29 29)⟩,⟨Z783,Z1880,Z3536,Z4146⟩,⟨(R u82 Z998 82),(R (R Z2196 u47 47) u59 59),Z3858,(R u82 Z998 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1349,(R (R Z2641 u119 119) u123 123),Z3993⟩,⟨Z588,(R (R Z1630 u31 31) u64 64),(R u128 Z3218 128),Z4081⟩,⟨Z805,(R (R Z1979 u47 47) u55 55),Z3618,Z805⟩,⟨(R (R Z1070 u69 69) u81 81),Z2250,Z3904,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1401,Z2745,Z4025⟩,⟨(R u73 Z657 73),(R u98 Z1739 98),Z3317,Z4110⟩,⟨(R u18 (R u1 Z833 1) 18),Z2021,Z3716,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1141,(R (R Z2325 u111 111) u125 125),Z3925,Z1141⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1443,Z2878,Z4043⟩,⟨Z722,(R (R Z1796 u67 67) u97 97),Z3460,(R (R Z4128 u45 45) u53 53)⟩,⟨Z935,(R u73 Z2097 73),Z3787,Z935⟩,⟨Z1190,Z2368,Z3946,Z1190⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u73 Z1273 73),(R u98 (R u82 Z2577 82) 98),(R Z3971 u45 45)⟩,⟨Z531,Z1533,(R Z3015 u121 121),Z4067⟩,⟨Z787,(R (R Z1900 u69 69) u97 97),Z3543,(R Z4153 u53 53)⟩,⟨(R u82 Z1008 82),(R Z2220 u123 123),Z3864,(R u82 Z1008 82)⟩⟩,⟨⟨Z310,(R (R Z1366 u31 31) u59 59),(R (R Z2646 u119 119) u123 123),Z4002⟩,⟨Z614,(R u128 Z1650 128),(R Z3228 u125 125),Z4091⟩,⟨Z809,Z1997,Z3635,Z809⟩,⟨(R u18 Z1087 18),Z2256,Z3909,(R u18 Z1087 18)⟩⟩,⟨⟨Z353,Z1412,(R (R Z2752 u119 119) u125 125),(R Z4029 u53 53)⟩,⟨Z677,Z1746,Z3327,Z4115⟩,⟨(R u18 (R Z900 u2 2) 18),Z2040,Z3724,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2342,(R Z3930 u45 45),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1490,(R (R Z2884 u55 55) u64 64),Z4048⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1826 98),Z3467,Z4133⟩,⟨Z950,(R u98 Z2145 98),Z3800,Z950⟩,⟨Z1200,Z2435,(R Z3951 u45 45),Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u82 Z1316 82),Z2594,(R Z3976 u53 53)⟩,⟨Z544,Z1542,(R (R Z3092 u59 59) u64 64),Z4071⟩,⟨Z791,(R u34 Z1917 34),Z3578,(R Z4158 u53 53)⟩,⟨(R u82 Z1012 82),Z2228,Z3881,(R u82 Z1012 82)⟩⟩,⟨⟨Z317,(R (R Z1389 u95 95) u123 123),Z2665,(R Z4015 u62 62)⟩,⟨(R (R (R Z643 u9 9) u29 29) u45 45),(R u34 (R u1 Z1663 1) 34),(R u128 (R u127 Z3294 127) 128),(R Z4101 u62 62)⟩,⟨Z814,(R (R Z2010 u111 111) u119 119),Z3661,Z814⟩,⟨(R u82 Z1107 82),Z2265,Z3914,(R u82 Z1107 82)⟩⟩,⟨⟨Z392,Z1424,Z2782,(R Z4034 u29 29)⟩,⟨Z711,Z1764,Z3337,(R Z4119 u53 53)⟩,⟨(R u82 Z910 82),Z2052,Z3759,(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2358,(R Z3935 u53 53),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z1497 u95 95) u125 125),(R u61 (R u57 Z2917 57) 61),(R Z4053 u29 29)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1836 98),Z3493,Z4137⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z2154 98),Z3826,(R (R Z966 u67 67) u81 81)⟩,⟨Z1213,(R (R Z2460 u47 47) u64 64),Z3955,Z1213⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
