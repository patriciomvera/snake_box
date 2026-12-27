import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2561600 : Store4 := (node (node (node (node (node (lf 155655) (lf 12416639157) (lf 3457297) (lf 119861129461846)) (node (lf 17044108140551) (lf 120410282221707) (lf 3539291) (lf 17044108140551)) (node (lf 319523) (lf 12691760790363645214744) (lf 10201464856) (lf 319523)) (node (lf 26941189349391) (lf 1630362445917470794) (lf 119858445107246) (lf 26941189349391))) (node (node (lf 11208351879) (lf 103366643826842) (lf 3260709) (lf 14630748250)) (node (lf 48932092846103) (lf 1504245711217672206) (lf 3506539) (lf 48932092846103)) (node (lf 1026919682631073954) (lf 120410617757850) (lf 15369207836) (lf 1026919682631073954)) (node (lf 62126769446957) (lf 110016382146554406048989228) (lf 15369420854) (lf 62126769446957))) (node (node (lf 13624270987) (lf 1441187618913452064) (lf 3506491) (lf 15704342630)) (node (lf 120409073885339) (lf 133605092909203) (lf 3391869) (lf 120409073885339)) (node (lf 15637749927) (lf 53332555735073) (lf 827422) (lf 15637749927)) (node (lf 6863008549520194945170) (lf 2007157) (lf 133053390143546) (lf 6863008549520194945170))) (node (node (lf 1543675923) (lf 98531217821732469624815622) (lf 3293515) (lf 1543675923)) (node (lf 18144022470681) (lf 5973401683) (lf 15704342544) (lf 18144022470681)) (node (lf 8633913990596238000266) (lf 1908965) (lf 14631067738) (lf 8633913990596238000266)) (node (lf 3825655859) (lf 134155989614776) (lf 786499) (lf 3825655859)))) (node (node (node (lf 1204359) (lf 12416524441) (lf 3522841) (lf 14362132566)) (node (lf 84023517546404981246148614) (lf 128656552321162) (lf 3473761) (lf 84023517546404981246148614)) (node (lf 1368227) (lf 14564368537) (lf 10469269532) (lf 1368227)) (node (lf 1360112928808026126) (lf 129207851638955) (lf 128654538260526) (lf 1360112928808026126))) (node (node (lf 13356032135) (lf 35738222026797) (lf 3211559) (lf 917600)) (node (lf 1269787) (lf 53331750412305) (lf 3375473) (lf 1269787)) (node (lf 100617059377319) (lf 68725987057755) (lf 133051376877596) (lf 100617059377319)) (node (lf 11879694504) (lf 1657386792527921232) (lf 133053121708086) (lf 11879694504))) (node (node (lf 7453250302387237781643) (lf 614467) (lf 3408193) (lf 15704391786)) (node (lf 51129237069837) (lf 5973385299) (lf 3383707) (lf 51129237069837)) (node (lf 58827831894059) (lf 1585320401054597152) (lf 917534) (lf 58827831894059)) (node (lf 4094074931) (lf 16443662517) (lf 14362001472) (lf 4094074931))) (node (node (lf 5570224147) (lf 5973286983) (lf 3457359) (lf 5570224147)) (node (lf 35736342749209) (lf 5839151127) (lf 85772107743256) (lf 35736342749209)) (node (lf 3288702989) (lf 7047274567) (lf 15704342563) (lf 3288702989)) (node (lf 101717107957927) (lf 1711436585662906428) (lf 16241279043) (lf 101717107957927)))) (node (node (node (lf 1335443) (lf 1414163272303001626) (lf 3359007) (lf 14362312790)) (node (lf 118207768879239) (lf 5436448781) (lf 3309923) (lf 118207768879239)) (node (lf 10773348927599370633250) (lf 1558296054712647706) (lf 102265050841116) (lf 10773348927599370633250)) (node (lf 96768768655502) (lf 1062978719843958954) (lf 102266795671606) (lf 96768768655502))) (node (node (lf 1006739467) (lf 68723570860061) (lf 3359023) (lf 1876070)) (node (lf 50029859659795) (lf 62128917192721) (lf 3506545) (lf 50029859659795)) (node (lf 819747502366670982) (lf 68725987057741) (lf 12214255646) (lf 819747502366670982)) (node (lf 102816619602099) (lf 1990771) (lf 12482887738) (lf 102816619602099))) (node (node (lf 43433863553039) (lf 1679561) (lf 3547567) (lf 1015920)) (node (lf 121508719730843) (lf 7852433429) (lf 12214255632) (lf 121508719730843)) (node (lf 96218878664843) (lf 106994141370980030466244642) (lf 12215148598) (lf 96218878664843)) (node (lf 7852204085) (lf 942135) (lf 835648) (lf 7852204085))) (node (node (lf 12013723795) (lf 14564270279) (lf 3277139) (lf 12013723795)) (node (lf 53330676293663) (lf 118761685926086) (lf 100065759117336) (lf 53330676293663)) (node (lf 11879686315) (lf 13208337187768711561254) (lf 16241680498) (lf 11879686315)) (node (lf 101167352135830) (lf 3293443) (lf 786510) (lf 101167352135830)))) (node (node (node (lf 4764852231) (lf 103916399583387) (lf 3490079) (lf 14630568026)) (node (lf 819738705199775878) (lf 15906611405) (lf 3211625) (lf 819738705199775878)) (node (lf 1876137) (lf 120410684874907) (lf 117658213859356) (lf 1876137)) (node (lf 35737416622121) (lf 68726792478797) (lf 117659958689846) (lf 35737416622121))) (node (node (lf 5033517067) (lf 103916399665309) (lf 3162419) (lf 16241279077)) (node (lf 102814874558611) (lf 133605092925651) (lf 3449251) (lf 102814874558611)) (node (lf 3825606697) (lf 121510666338508) (lf 639006) (lf 3825606697)) (node (lf 102816619585683) (lf 134156727894226) (lf 15369453626) (lf 102816619585683))) (node (node (lf 11678113930) (lf 125358554317000) (lf 3293509) (lf 11678113930)) (node (lf 17044242358287) (lf 14832836821) (lf 14362001424) (lf 17044242358287)) (node (lf 102816082649227) (lf 860261) (lf 1335374) (lf 102816082649227)) (node (lf 16443154611) (lf 2007257) (lf 1015872) (lf 16443154611))) (node (node (lf 14161436819) (lf 58829979639883) (lf 3359067) (lf 14161436819)) (node (lf 35736342700049) (lf 1777753) (lf 117657945423896) (lf 35736342700049)) (node (lf 15906250925) (lf 15638012073) (lf 102266258800686) (lf 15906250925)) (node (lf 1515577) (lf 3514795) (lf 15704342606) (lf 1515577))))) (node (node (node (node (lf 548871) (lf 101717107875993) (lf 3490065) (lf 14362083414)) (node (lf 30238650343447) (lf 129206375243915) (lf 3318163) (lf 30238650343447)) (node (lf 352291) (lf 14564384981) (lf 133051108442136) (lf 352291)) (node (lf 1360113478899417126) (lf 1630362445917470762) (lf 11677728814) (lf 1360113478899417126))) (node (node (lf 13355835527) (lf 103366643761306) (lf 3309861) (lf 1876064)) (node (lf 84628054144109948558278664) (lf 53331750412365) (lf 3539307) (lf 84628054144109948558278664)) (node (lf 1368103) (lf 1810525) (lf 10469818396) (lf 1368103)) (node (lf 62126769446953) (lf 130307900154029) (lf 12214648886) (lf 62126769446953))) (node (node (lf 11476885643) (lf 1441187618913386528) (lf 3522875) (lf 917606)) (node (lf 120409073868947) (lf 133605361344659) (lf 3416479) (lf 120409073868947)) (node (lf 12416589993) (lf 1585320401323098192) (lf 1875998) (lf 12416589993)) (node (lf 8929043885775664726162) (lf 68727329415253) (lf 12483264570) (lf 8929043885775664726162))) (node (node (lf 1812111379) (lf 118210990497927) (lf 3342667) (lf 1812111379)) (node (lf 35736342749213) (lf 5973401671) (lf 917520) (lf 35736342749213)) (node (lf 3288703019) (lf 1941733) (lf 1335392) (lf 3288703019)) (node (lf 3825655847) (lf 68726792364093) (lf 835651) (lf 3825655847)))) (node (node (node (lf 1335431) (lf 1531963) (lf 3375389) (lf 128657222615126)) (node (lf 100615582834835) (lf 1679437) (lf 3490145) (lf 100615582834835)) (node (lf 1400995) (lf 14564270233) (lf 10940022812) (lf 1400995)) (node (lf 792729753094504590) (lf 129758144512202) (lf 11677859886) (lf 792729753094504590))) (node (node (lf 9740205152083120300038) (lf 35738222026781) (lf 3309863) (lf 16241279072)) (node (lf 32437673631771) (lf 62127843434513) (lf 3408241) (lf 32437673631771)) (node (lf 100616656707719) (lf 53332555816989) (lf 10469998620) (lf 100616656707719)) (node (lf 11879678120) (lf 1657386792527921200) (lf 12214829110) (lf 11879678120))) (node (node (lf 1171471) (lf 680003) (lf 3473729) (lf 133056611369066)) (node (lf 51131384569877) (lf 7852433491) (lf 10469212176) (lf 51131384569877)) (node (lf 90067113590792198824411146) (lf 12986944727638820388896) (lf 16241279006) (lf 90067113590792198824411146)) (node (lf 7852171315) (lf 1103514964915290292) (lf 14630469696) (lf 7852171315))) (node (node (lf 3422773267) (lf 5973352521) (lf 3490127) (lf 3422773267)) (node (lf 53328528793625) (lf 5839052823) (lf 10200793112) (lf 53328528793625)) (node (lf 7315267629) (lf 7047274535) (lf 917539) (lf 7315267629)) (node (lf 101717107957911) (lf 1711436585126035516) (lf 1015875) (lf 101717107957911)))) (node (node (node (lf 89070240874630) (lf 1414163272302936090) (lf 3408159) (lf 14630518874)) (node (lf 118209782161559) (lf 7315628109) (lf 3342691) (lf 118209782161559)) (node (lf 1417379) (lf 1558296054712582170) (lf 10469507100) (lf 1417379)) (node (lf 96218677297294) (lf 129207784521898) (lf 12214337590) (lf 96218677297294))) (node (node (lf 1812062219) (lf 68723839311925) (lf 3457327) (lf 15705350250)) (node (lf 32437673615371) (lf 1728595) (lf 3539313) (lf 32437673615371)) (node (lf 3288670247) (lf 68725987057693) (lf 12482723870) (lf 3288670247)) (node (lf 100617462112403) (lf 7852679219) (lf 117660227125306) (lf 100617462112403))) (node (node (lf 43432789794827) (lf 1745097) (lf 3178821) (lf 16241361010)) (node (lf 121508719763613) (lf 14564368595) (lf 12482723856) (lf 121508719763613)) (node (lf 129204361732267) (lf 128658163130530) (lf 524323) (lf 129204361732267)) (node (lf 12416622771) (lf 843863) (lf 15704342592) (lf 12416622771))) (node (node (lf 14161207443) (lf 15638012103) (lf 3178841) (lf 14161207443)) (node (lf 53328528777241) (lf 118761685926038) (lf 10201071640) (lf 53328528777241)) (node (lf 12684992683) (lf 1908841) (lf 1015843) (lf 12684992683)) (node (lf 828762948696850582) (lf 3326211) (lf 827470) (lf 828762948696850582)))) (node (node (node (lf 2617434119) (lf 102816351084699) (lf 3522847) (lf 128657491050586)) (node (lf 963853893275631750) (lf 1504246261309063238) (lf 3342697) (lf 963853893275631750)) (node (lf 1482925) (lf 120960977617098) (lf 119857237147676) (lf 1482925)) (node (lf 35737416622097) (lf 68726792478765) (lf 119858981978166) (lf 35737416622097))) (node (node (lf 11476770955) (lf 103916399599773) (lf 3359035) (lf 16242221170)) (node (lf 120407060603027) (lf 133605361361107) (lf 3187075) (lf 120407060603027)) (node (lf 7046897705) (lf 121510666338460) (lf 14362001438) (lf 7046897705)) (node (lf 133603213631667) (lf 134156727894194) (lf 12483084346) (lf 133603213631667))) (node (node (lf 11678113926) (lf 1630279) (lf 3342661) (lf 11678113926)) (node (lf 1288047087694594070) (lf 16443482325) (lf 14630469648) (lf 1288047087694594070)) (node (lf 129205167055019) (lf 893029) (lf 14362001443) (lf 129205167055019)) (node (lf 12685090997) (lf 2007225) (lf 639043) (lf 12685090997))) (node (node (lf 954862087519248530) (lf 99739700883462732043010058) (lf 3391835) (lf 954862087519248530)) (node (lf 53328528744465) (lf 53332287348761) (lf 119856968712216) (lf 53328528744465)) (node (lf 12684992653) (lf 128108407095464) (lf 11677466670) (lf 12684992653)) (node (lf 35737953558553) (lf 3547567) (lf 917582) (lf 35737953558553))))) (node (node (node (node (lf 9518817198302440800262) (lf 12416639145) (lf 3162391) (lf 14362124374)) (node (lf 47830836387863) (lf 129207314768011) (lf 3375457) (lf 47830836387863)) (node (lf 417827) (lf 14564384969) (lf 10201563160) (lf 417827)) (node (lf 1360113478899417102) (lf 1630362445917274154) (lf 15369355310) (lf 1360113478899417102))) (node (node (lf 11208417415) (lf 102816283967642) (lf 3326245) (lf 835680)) (node (lf 84628054252200188107210772) (lf 53331750412361) (lf 3309933) (lf 84628054252200188107210772)) (node (lf 88858040197222780681601030) (lf 53332555817045) (lf 128653330300956) (lf 88858040197222780681601030)) (node (lf 62126769446929) (lf 130307430383788) (lf 128655075131446) (lf 62126769446929))) (node (node (lf 13624369291) (lf 1441187618644951072) (lf 3350935) (lf 16241279078)) (node (lf 120409073868939) (lf 981902380739747986) (lf 3506557) (lf 120409073868939)) (node (lf 8560118009301034123400) (lf 1585320401323098144) (lf 835614) (lf 8560118009301034123400)) (node (lf 8929061900174174208146) (lf 13724904574675183108148) (lf 548928) (lf 8929061900174174208146))) (node (node (lf 1812127763) (lf 13423403142) (lf 3359055) (lf 1812127763)) (node (lf 53328528793629) (lf 5973401623) (lf 16241278992) (lf 53328528793629)) (node (lf 4094009387) (lf 2007269) (lf 835619) (lf 4094009387)) (node (lf 3825655831) (lf 1711436585663037532) (lf 15704342595) (lf 3825655831)))) (node (node (node (lf 1204363) (lf 33539064422427) (lf 3391773) (lf 14362214486)) (node (lf 118207768879251) (lf 6241755211) (lf 3514795) (lf 118207768879251)) (node (lf 1466531) (lf 1794139) (lf 95667980976156) (lf 1466531)) (node (lf 96768768688294) (lf 129758144512170) (lf 133052584837166) (lf 96768768688294))) (node (node (lf 109961364447366) (lf 68723839311931) (lf 3309867) (lf 1015904)) (node (lf 50029859676187) (lf 62128917192781) (lf 3457393) (lf 50029859676187)) (node (lf 100617059360903) (lf 68725718605853) (lf 1335326) (lf 100617059360903)) (node (lf 1466419) (lf 1657386792527724592) (lf 12482773050) (lf 1466419))) (node (node (lf 25840603766799) (lf 811075) (lf 3506497) (lf 15704490090)) (node (lf 85837127663781805736280084) (lf 7852466261) (lf 245776) (lf 85837127663781805736280084)) (node (lf 90068884478223274941366282) (lf 1859683) (lf 1015838) (lf 90068884478223274941366282)) (node (lf 4094107701) (lf 942183) (lf 786496) (lf 4094107701))) (node (node (lf 5570453523) (lf 7047094345) (lf 3539279) (lf 5570453523)) (node (lf 35736342749201) (lf 119311441748167) (lf 10939990040) (lf 35736342749201)) (node (lf 7315365933) (lf 6913024071) (lf 1335408) (lf 7315365933)) (node (lf 100617327796375) (lf 3162371) (lf 14362001486) (lf 100617327796375)))) (node (node (node (lf 1543626759) (lf 1414162721943142426) (lf 3440927) (lf 14630559834)) (node (lf 118209782145171) (lf 14832738507) (lf 3359079) (lf 118209782145171)) (node (lf 1417385) (lf 1558295504352788506) (lf 10469531676) (lf 1417385)) (node (lf 1450033) (lf 1941613) (lf 12214362166) (lf 1450033))) (node (node (lf 5033287691) (lf 68723839311917) (lf 3506479) (lf 917605)) (node (lf 50029859659787) (lf 102158438002440724053245970) (lf 3309941) (lf 50029859659787)) (node (lf 3825541159) (lf 121510733455517) (lf 524318) (lf 3825541159)) (node (lf 133602945179827) (lf 7718330451) (lf 119859250413626) (lf 133602945179827))) (node (node (lf 43432789794823) (lf 1745101) (lf 3195205) (lf 43432789794823)) (node (lf 121508719730837) (lf 14832804051) (lf 524304) (lf 121508719730837)) (node (lf 102815948431499) (lf 133056209641634) (lf 1335360) (lf 102815948431499)) (node (lf 12685058227) (lf 843831) (lf 917568) (lf 12685058227))) (node (node (lf 12013756563) (lf 13490512009) (lf 3211609) (lf 12013756563)) (node (lf 53328528777233) (lf 118761685827734) (lf 10201096216) (lf 53328528777233)) (node (lf 15906218155) (lf 62129454243913) (lf 1335420) (lf 15906218155)) (node (lf 101167352037526) (lf 3350935) (lf 1876046) (lf 101167352037526)))) (node (node (node (lf 4764917767) (lf 846779546229620890) (lf 3178789) (lf 14630649946)) (node (lf 1253401) (lf 1504246261309063182) (lf 3359083) (lf 1253401)) (node (lf 1876141) (lf 120960977617050) (lf 10469769244) (lf 1876141)) (node (lf 62126769446959) (lf 68727060930637) (lf 12214599734) (lf 62126769446959))) (node (node (lf 10403045515) (lf 103915929829532) (lf 3391803) (lf 1015909)) (node (lf 102814874558603) (lf 133605361377491) (lf 3219847) (lf 102814874558603)) (node (lf 11879653543) (lf 121510666272924) (lf 14630469662) (lf 11879653543)) (node (lf 133602945163411) (lf 134156727763122) (lf 128655343566906) (lf 133602945163411))) (node (node (lf 82209907429036952849072140) (lf 56630151028807) (lf 3162439) (lf 82209907429036952849072140)) (node (lf 1288047087694594062) (lf 14832803989) (lf 786448) (lf 1288047087694594062)) (node (lf 129204361715851) (lf 958565) (lf 14362632278) (lf 129204361715851)) (node (lf 12685058197) (lf 16443449529) (lf 14362001475) (lf 12685058197))) (node (node (lf 1237015) (lf 99740291233316286277107722) (lf 3473755) (lf 1237015)) (node (lf 53330676293657) (lf 53332287332377) (lf 10201333784) (lf 53330676293657)) (node (lf 15906349229) (lf 1925227) (lf 11677581358) (lf 15906349229)) (node (lf 35737953542169) (lf 3383707) (lf 16241279054) (lf 35737953542169))))) (node (node (node (node (lf 1138823) (lf 12416639129) (lf 3424537) (lf 15369683030)) (node (lf 47832447049751) (lf 119860459298954) (lf 3408225) (lf 47832447049751)) (node (lf 811043) (lf 14564384921) (lf 10469228572) (lf 811043)) (node (lf 1360113478899384334) (lf 130307900334251) (lf 11677777966) (lf 1360113478899384334))) (node (node (lf 13355901063) (lf 1548349) (lf 3162407) (lf 15704342624)) (node (lf 7969822190145161560200) (lf 62128917192783) (lf 3285391) (lf 7969822190145161560200)) (node (lf 88859811120682653817520134) (lf 53332555817037) (lf 10469900316) (lf 88859811120682653817520134)) (node (lf 11879694508) (lf 62129722499121) (lf 12214730806) (lf 11879694508))) (node (node (lf 13624500363) (lf 581699) (lf 3375425) (lf 1015910)) (node (lf 837755303000948874) (lf 1089990970819895442) (lf 3539325) (lf 837755303000948874)) (node (lf 1400875) (lf 1585320401323032608) (lf 15704342558) (lf 1400875)) (node (lf 3825639475) (lf 16443662549) (lf 639040) (lf 3825639475))) (node (node (lf 3422740499) (lf 1646665) (lf 3408207) (lf 3422740499)) (node (lf 18144022437905) (lf 5839151175) (lf 1015824) (lf 18144022437905)) (node (lf 4094042157) (lf 7047274595) (lf 1335398) (lf 4094042157)) (node (lf 3691307031) (lf 1711436585663037500) (lf 917571) (lf 3691307031)))) (node (node (node (lf 1335435) (lf 1414163272303001642) (lf 3490077) (lf 133055269191766)) (node (lf 100615582834823) (lf 7315529805) (lf 3539297) (lf 100615582834823)) (node (lf 1859747) (lf 1558296054712647754) (lf 100066027552796) (lf 1859747)) (node (lf 96768768688270) (lf 129758144315562) (lf 11677958190) (lf 96768768688270))) (node (node (lf 1138699) (lf 68723570860085) (lf 3326251) (lf 835685)) (node (lf 32437673615379) (lf 62128917192777) (lf 3482023) (lf 32437673615379)) (node (lf 783718705347707014) (lf 68725987057749) (lf 11677319198) (lf 783718705347707014)) (node (lf 92487031301390908245950482) (lf 1657386792259289136) (lf 12482797626) (lf 92487031301390908245950482))) (node (node (lf 43432789811215) (lf 11953940565911115726914) (lf 3522881) (lf 16241279088)) (node (lf 85837127663781805736280076) (lf 5973385237) (lf 11677319184) (lf 85837127663781805736280076)) (node (lf 102816082665643) (lf 63229100089443) (lf 11678277678) (lf 102816082665643)) (node (lf 3825639445) (lf 942167) (lf 1876032) (lf 3825639445))) (node (node (lf 10403111059) (lf 7047159881) (lf 3162451) (lf 10403111059)) (node (lf 53328528793617) (lf 119311441748119) (lf 95667712540696) (lf 53328528793617)) (node (lf 7315234829) (lf 6912794663) (lf 16241279011) (lf 7315234829)) (node (lf 101167352135846) (lf 3187075) (lf 14630469710) (lf 101167352135846)))) (node (node (node (lf 2617368583) (lf 103916399648923) (lf 3473695) (lf 15369715802)) (node (lf 118209782145159) (lf 15906480331) (lf 3178857) (lf 118209782145159)) (node (lf 1482921) (lf 121510733439179) (lf 10469621788) (lf 1482921)) (node (lf 35737416622125) (lf 68727060930667) (lf 12214452278) (lf 35737416622125))) (node (node (lf 2885902347) (lf 68723839311901) (lf 3522863) (lf 1876080)) (node (lf 50031738740763) (lf 120410953392339) (lf 3342709) (lf 50031738740763)) (node (lf 7046766631) (lf 121510733389981) (lf 548894) (lf 7046766631)) (node (lf 133603213615283) (lf 133605898215603) (lf 12483035194) (lf 133603213615283))) (node (node (lf 43433863667727) (lf 1876173) (lf 3260741) (lf 43433863667727)) (node (lf 8117414155484147122316) (lf 16443416787) (lf 638992) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 827491) (lf 1335363) (lf 129205167038635)) (node (lf 12148170901) (lf 712759) (lf 16241279040) (lf 12148170901))) (node (node (lf 14161240211) (lf 1663051) (lf 3277145) (lf 14161240211)) (node (lf 53330676293661) (lf 118211594469526) (lf 10201186328) (lf 53330676293661)) (node (lf 12685025453) (lf 13282128667113555558440) (lf 100067235512366) (lf 12685025453)) (node (lf 100617260679318) (lf 3482023) (lf 835662) (lf 100617260679318)))) (node (node (node (lf 10134610055) (lf 103366643826858) (lf 3195173) (lf 133055537627226)) (node (lf 48929945346057) (lf 1504246261309030414) (lf 3391851) (lf 48929945346057)) (node (lf 1876149) (lf 120960977551514) (lf 10469810204) (lf 1876149)) (node (lf 62125695688721) (lf 68727060930605) (lf 12214640694) (lf 62125695688721))) (node (node (lf 11476787339) (lf 35738221944865) (lf 3473723) (lf 1876092)) (node (lf 120407060603019) (lf 120410953375891) (lf 3375485) (lf 120407060603019)) (node (lf 12416524455) (lf 121510263619740) (lf 786462) (lf 12416524455)) (node (lf 133603213598867) (lf 133605831098546) (lf 12483166266) (lf 133603213598867))) (node (node (lf 82209907429036952849072136) (lf 56630151012359) (lf 3162443) (lf 82209907429036952849072136)) (node (lf 1288047087694561294) (lf 1761367) (lf 835600) (lf 1288047087694561294)) (node (lf 129205167022219) (lf 1876195) (lf 14630469667) (lf 129205167022219)) (node (lf 1499191) (lf 1777849) (lf 14630469699) (lf 1499191))) (node (node (lf 17044108140563) (lf 129207314784459) (lf 3490139) (lf 17044108140563)) (node (lf 53330676293649) (lf 53332287234073) (lf 10201382936) (lf 53330676293649)) (node (lf 1433647) (lf 58830516477995) (lf 117659421818926) (lf 1433647)) (node (lf 35737953443865) (lf 3293449) (lf 1015886) (lf 35737953443865))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19560cf81a50af5 0x1954267819d09a9 0x1956153829a899f 0x104224ac4c90929) (w 0x195e22384118992 0x1324223465981b6 0x197632b82428cb7 0x1132227c3fb089d)) (q (w 0x197e20c824507f2 0x10c2330c0b70b6d 0x3c41a446638992 0x199e20884848ccb) (w 0x132421d466981be 0x152415884cc8877 0x7dc09f81f08cd7 0x10c632d84308cdb))) (q (q (w 0x12a232dc1f903e1 0xfec20d466f8992 0x100e24684028837 0x7c2338c15b0325) (w 0x67412246738376 0x10cc25784168ceb 0x19e603e81f08cef 0x3c433dc0b701b9)) (q (w 0x19fe0a481848cfb 0x1a0607880ed09b9 0x1a0e08681bf0025 0x6bc20e84bb0871) (w 0xa409741af8222 0x63c020838e8873 0x1a1e33b80dc8d0b 0x1a26121865701bd)))) (q (q (q (w 0x1a2e26084c3090d 0x122a346c55d0025 0x1a46226868f891a 0x12bc2344693868e) (w 0x11ae246846a88d3 0x199c1a34435886a 0x130426184488d2b 0x1a6626484788d2f)) (q (w 0xfe4220469b890a 0x10f6261843c8d3b 0x1a7423f469f8826 0x15862b080128d3b) (w 0x4a350c699097d 0x155400946a38aea 0x158e2b180128aab 0x109412783f508b5))) (q (q (w 0x1a9e15e82f08d4b 0x61c219c3f70865 0x6b410846a98896 0x15462a880128d57) (w 0x16aa21bc3fb086d 0x130c26046ad87ae 0xfe61fc84188d5f 0x1066303855d0241)) (q (w 0x4822aec453049d 0x10922bac63f0aea 0x116c1fac11107ea 0xeea0e7c24f039e) (w 0x10c10f442586ca 0x198c242463f8442 0x1ace34882428d63 0x7da35ac2bf05e5))))) (q (q (q (q (w 0xe3a35bc109021a 0x1aa412146b982b6 0x1af626484648d77 0x1b0614f86bf890a) (w 0x105a361c4c308f5 0x1b1e14f86c588d2 0x77416e80d500f5 0x35636380de80f7)) (q (w 0x776116822b0a55 0xb7628682370b1d 0x4a364c65f01bd 0x1adc00946cb8a9e) (w 0x15662ac80128d6f 0x1b360c3867701bd 0x183a097c109025d 0x7c2367c3d3079a))) (q (q (w 0x12b2368c08b0372 0xcb430946d387ee 0x127236ac51d0c5a 0x76c110449d8992) (w 0x12ec1f646d783a6 0x444002841d0db3 0x61421882428db7 0xfbc1f680048dbb)) (q (w 0xfbe35784aa87db 0x110a0b0c17102c1 0xd7c1aa43fb87f6 0x10ec25f4355821e) (w 0x10c02283928887 0xfc02083928dbf 0x19be33784648dc3 0xfde25683f70895)))) (q (q (q (w 0x12b629f804d09b9 0x1b8e0b98177031d 0x11ba24fc4c3093d 0x117a237c4530976) (w 0x9ec229845f8976 0x66c271427b849e 0x1b960bf819d0b16 0xc82373c39707d5)) (q (w 0xe5c1d646e9857a 0x9401482f68dd7 0x1bbe16c82588ddb 0x962378c0450511) (w 0x4540d346f385aa 0x4fc09741a78352 0x7dc37ac1f10353 0x13b627680128def))) (q (q (w 0xff61fe84bf07d5 0x93c00286d908a5 0x1b660dd81f688a7 0x44237cc1bb0449) (w 0xd7c1a946a58d4a 0x1ace359834486a7 0x95619d82550679 0xbca19dc48d0961)) (q (w 0xb6c1dc433d857a 0x1bee02684d08963 0xc8c06d86670689 0xaf4374831b0152) (w 0xc8414a831c8dfb 0x1c0604280da8dff 0x104a381c1bb077d 0x1bc418d47058986)))))) (q (q (q (q (q (w 0x8dc12046f1863a 0xc3c1fe84788e0f 0xe061cb838087fb 0x11ea23cc0b701b5) (w 0xc4c23c847b8e0a 0x2b41894705816e 0x199c1a4470984f2 0x1c3605580da8e17)) (q (w 0xd12387c3290625 0x122a388c3110d36 0x6ec1dd433b8676 0xdd415783a88e27) (w 0x1c5e15e85808e2b 0xd2438cc6bf0535 0x1c7638580da8e37 0x14ba38fc2a70751))) (q (q (w 0x57c37c472181d6 0x1c96153858a8e47 0xd12393c3c70771 0xf4c2bf4729890e) (w 0x4ac10181f48e57 0x116e22d824e8407 0x90434bc69707d5 0xbc2396c22d01fa)) (q (w 0xf4c2c3472f8606 0x99439787318afe 0x1cce13282f08e5f 0x36a39ac44307d5) (w 0x113c38346678cce 0x9c1794737891e 0x1cee181873985e2 0x1cf6277820707c1)))) (q (q (q (w 0x1cbe397873b0e61 0xd0a39bc7370689 0x15e239dc3a90676 0xf542bb473f843e) (w 0x1cce39c87328e83 0x1c723a1c7410b0d 0x13bc29780eb016e 0xbdc17c830700fa)) (q (w 0x7d23a2c57905e2 0x1d1e1328029004e 0x15f415382050e8a 0x6d40dd81210e56) (w 0x162c2c2854f0e86 0x133c1d647498b0e 0x130c255857d054e 0xef41e083e50982))) (q (q (w 0x162c1d183950e92 0x1cbc12c858f0652 0xa9c1d647498b0a 0x7c4012812e8e97) (w 0x1d242c1412f83de 0x1d2418d85808e93 0x1cbc12c8299052e 0x1cd410747498b0a)) (q (w 0x15e40a3857b045a 0x6b41db81bb0726 0xd1a39ac749072a 0x3c4297474d8d36) (w 0x130c24383470e9f 0xca41e083e50982 0x8b439f47518af6 0xdcc39e473f844e))))) (q (q (q (q (w 0xd1c1d482f901fa 0x130c24384ab0686 0xe1c39f83eb0982 0x1cd42bd87510776) (w 0xca43a1857d054e 0xe1e2c583950b1e 0x160a255c2b90e55 0x12ac3a44387870e)) (q (w 0x161414b82590b0e 0xaf43984387870e 0xe1e3a483870b02 0x12ae1e481b50775) (w 0x2a4390871d0a5d 0x1d1417b872300fa 0xbe42a782650026 0x15dc399830709de))) (q (q (w 0x15ea260c58707aa 0x13022a7c20f045a 0x15dc13282f7012a 0x7ca260c58707aa) (w 0xe3a0f9c3bd07ba 0x153c32a814704ee 0x1234264844108ca 0xca41a1848b090a)) (q (w 0x7cc0d6858f054e 0xbdc12d86d90af2 0x15dc26086ed012e 0xa9c2c3838707aa) (w 0x162c39982f90afa 0x14bc03e86fc83e7 0x1ccc17c826505ee 0x7e4383857a88cb)))) (q (q (q (w 0x1194376809703ea 0x3cc2c383d50aee 0x1134399830709de 0xbe41a1848b091a) (w 0x163c2be8733054e 0xc6c19183370a1a 0x9640f9858104fe 0x3ce2c1858b0b0a)) (q (w 0x8520f9c3dd03e1 0x3cc3954215816e 0x5041bd40f38b0e 0xf240da83bc8283) (w 0x119605b831286f7 0xd1a22cc459049d 0x13c245c29d0d7e 0x11be237824e8983))) (q (q (w 0x11fa264c6c10691 0x1cbc079447f891a 0x1436062832081e7 0xe341c58047050d) (w 0x161602780dc8a9f 0x37235fc1fb0489 0xd4a360c04f0d8e 0x4340e24353821e)) (q (w 0xf2e1b283ca838b 0x4c20e1c10d0385 0x4340e041318212 0xe961b183a48383) (w 0x5320b0c10b02c1 0x42421c414d8206 0x98612382608873 0xdda13ec24904f9))))))) (q (q (q (q (q (q (w 0xd741e2437786b2 0x4960808124878b 0xad21d0c35b0741 0x40c0a542b58496) (w 0x49e08081268297 0x80a083c10706a1 0x4140d74203811e 0xd461f88004835f)) (q (w 0x442002c3f30009 0x107c08843f1883a 0x1076210811087e7 0x93a088c4230221) (w 0x115c127441f88aa 0x1036261840c849f 0x1002203c4b9080d 0x12342074401895e))) (q (q (w 0x10262288408881f 0x1012210c4bb08b9 0x12ec21344058976 0xfce25e83f28847) (w 0x107220fc4bd083d 0x129c127441d894e 0xffe24183fe849f 0xd42213c48308c1)) (q (w 0x120c22c43518906 0x10be222842e88a3 0x4a002c4450009 0x43c00941098212) (w 0x42e0858012821f 0x4a086c10d0025 0x155c00941138226 0x11562968012888b)))) (q (q (q (w 0x4a22bc5670025 0x15b400944598ae2 0x4e285801288bb 0x482005c00b0241) (w 0x44090400f801e 0xd5c12681068023 0x4863618466820f 0x1186007800b0219)) (q (w 0x120e00480730ded 0xeb2106c20d0709 0xb54258448d87ee 0xeec16b83be894f) (w 0x12c636280dc895f 0x90a25cc23507e9 0xb1225dc22d07ee 0x1e416244bd80e6))) (q (q (w 0x123624682428987 0xa72285c2b30779 0x13c15584b18962 0x155e0d6865a8a5b) (w 0x159e04a80970d95 0xa6a2b6c121061d 0x9e41fe457184b6 0x11ec18843fd872e)) (q (w 0xea4337829a8cb7 0x15c62b882f08cdf 0xbd2363c1750749 0x8408446fd80fa) (w 0x19e60d686788e43 0x5b41d084510949 0x1ce403786ca8743 0x11436544a585e6))))) (q (q (q (q (w 0x1ce418d831d00de 0xe7435246cb85e6 0xe5c1d4472b873e 0x1cd605480da8e5f) (w 0xbca39ec2770635 0xfdc1d7473f8566 0xcb41884745848a 0x1e42414749815a)) (q (w 0x11be23782b48907 0xd0a00cc01904c1 0x3f412042618d1e 0x1d4e35783e48ea3) (w 0xc3c12d82b305e1 0x6414d47558caa 0xd413e4019853a 0x1b2a01ac29f0536))) (q (q (w 0xfd424d46cb857a 0x1ba405f833e8937 0xfa434583448eaf 0x1d6e34883448eb3) (w 0xa1412882530ead 0x1ba23abc2bd01e6 0x1a5406d475d817e 0x1d8605e82228ebf)) (q (w 0xea23b1c22707d1 0x1f439f4765873a 0x1d9e0dd81ee8e7f 0x36a39fc73f0621) (w 0xfd425b465b8cb6 0x1da60fc8240896f 0xcd619b833504b1 0xe2c1c982990d8d)))) (q (q (q (w 0xd422f855c8d8f 0x98e13182f488bf 0x8c41a3868b07d5 0x74c0e2476b8666) (w 0x9620e9c1f703ea 0x161a3b6c3050606 0xc2412c476f879a 0x1dbc2c643098616)) (q (w 0x9dc18b85708617 0x15c61168240862f 0x1c6a3b7c22d0485 0xbe412d82ed0e7a) (w 0xe461aa839085db 0x195239ec73f01b5 0xeba39fc2f104b6 0x12741c044bb8976))) (q (q (w 0x1dce11686b28ee3 0xeea3bac69b0625 0x1a6418741f383e6 0xd0c1c5848504ee) (w 0x162c0f882a7076e 0x15dc17c832907be 0xbbc159838707aa 0xf4c2bf830501e6)) (q (w 0x3cc38b830b0b0e 0x161c1e9857f060a 0x55c10f40f38616 0x1da40f843878376) (w 0x1c8c1108567044e 0x2a405b85790376 0x1a64185852f0e7a 0x1214227841b0e86)))))) (q (q (q (q (q (w 0x1cc43a78347091e 0xca42c5857b054e 0x1d022bbc58f01e6 0x1d5c17985870ace) (w 0xefa2b3c6cb057a 0x159c39845798586 0x163c07985770b02 0x1cea079c30b0b06)) (q (w 0x12122b3c2a7072e 0x159c1a183670ee2 0x9e42c3858b054e 0x163c19482f90b12) (w 0xc3a2b3c0f30b06 0x1af434c865505ce 0xb9e1538343090a 0x121435e86990ea9))) (q (q (w 0x15ec153874f068e 0xca42c482790b16 0x15b432a45778b1e 0x162c17382e305c2) (w 0x163c19485770afe 0x160c2b3858904f2 0xd4c1dc42e781e6 0x121c35783e50782)) (q (w 0x159e15383970686 0x162a2b6c08301b5 0xaf417c85890ace 0x160c398858f0616) (w 0x159e173858101e6 0x1c742bbc07d05ed 0xc7405482f905da 0x13bc29780eb0e4a)))) (q (q (q (w 0x1282176c2bd060e 0xbb439844ef8d1e 0xb9c2c085830616 0x1292176c5670646) (w 0xfac37482dd017e 0x121c35e86af062e 0x15ec3a78347090a 0xaf42c782a7072e)) (q (w 0x16242c586cb0646 0xc5e0dd822085bb 0xbb418582dd0e61 0x160c07982e70b02) (w 0xb76153872e81e7 0xb9e1dc84c30775 0xc7a176c1bb025d 0x68c1fa430b866a))) (q (q (w 0x71c0d744a58342 0x114425a83c48987 0x14be14a86ee896b 0x1c8a1e2c4b70789) (w 0x25417944b7818a 0x30c19045678582 0xa54379457b8586 0x161e19d83488b07)) (q (w 0x8822c4c33b075d 0x1a74109458b8d06 0x3ce079857c8b1f 0x1a7601280730211) (w 0x88a365c3290ee5 0xb3c0e746f382b2 0x33409c81690522 0xccc39b4169819e))))) (q (q (q (q (w 0xbe412d84c8839f 0x892167c2f305ee 0x1a4c3b7471782b6 0x1a5c3b746938652) (w 0x1c961fb86ea8d2f 0x12397c4310309 0xfa2398c0af0166 0x1cde119824103a2)) (q (w 0x1cee11181d50449 0x1cf605b87750685 0x5860c881610325 0x1d0618f80770635) (w 0xc3a25ec2d30979 0x1a0c2bc47438d36 0xf241dd474f8aa2 0x1d410f41b7836e))) (q (q (w 0x2b406e47558446 0x7d41ef82f48eaf 0x7ec18384fc8ed3 0xbc434e82f48ee3) (w 0x1dd60ea823c8ee7 0x7023bbc0710219 0x1de61df83b903b2 0xbcc3bdc27104c9)) (q (w 0x1dfe15f877d85ee 0xefa3c0c2bd077d 0x1e0e15e83b903b2 0xefa36dc1650db5) (w 0x70615e87830382 0x1c960d287250edd 0x1e1608581090325 0xe923b8c7710b39)))) (q (q (q (w 0xac426c47878532 0x1bac19d834a8f13 0x1afe0ce86be8697 0x1dea218c4310305) (w 0x1e2e17b82f30046 0xef23c6c17d0749 0xa5c1c9478f80e6 0xf4c3214297871a)) (q (w 0x15c26647918c1a 0x13426b479380a2 0x164a3c9c7930a72 0x1e5e2e8879587aa) (w 0x1e662cb83d50bed 0x13743cdc2ab075d 0xf54321479d8be2 0xf54312479f8b4e))) (q (q (w 0x8dc28e47a18b3a 0x14d407784d48f47 0xf4c2a247a58b9a 0xf5431847a78a76) (w 0xf542cc47a98b42 0xf5c2d147ab87a6 0x145a3d6c7ab0c12 0x1ebe2d885390156)) (q (w 0x16fc2a480ab0a4d 0x1ece19983448f63 0x18023dac0830d91 0x1e923dbc59b07ae) (w 0xf542a247b98d02 0x16aa3dec5310f77 0xa723dfc64707aa 0x3dc28347c1854e)))))))) (q (q (q (q (q (q (q (w 0x88a3dcc7b90a6a 0x1e3614b838d0f1a 0x1f0e2e380570a69 0x52e0a583510859) (w 0x18ec007800b08b1 0x63401e8720885b 0x88c3aa818d831e 0x2c00784548e43)) (q (w 0x1d562a180110a86 0x2c00780110aa9 0x54c0b047c58b9e 0x1b8c11141618326) (w 0xac42fd47c7829e 0xcac29547c98552 0xf741dc47cb8652 0x9e414d47cd85e6))) (q (q (w 0x1f4613c829c8f9f 0xa223e9c2c10ef9 0x7da144c3210dfe 0xccc31047d5825a) (w 0x1ba23e5c7cb0a36 0xf0428547d78082 0x1b563e586d48a17 0x2623ecc3970a8d)) (q (w 0xe2a3edc2f30e72 0xd1a3eec38d008e 0x11406347df854e 0xc4e13c83128fc3) (w 0x84a3f1c0c10639 0x198c21d81850066 0x5241c140338292 0x1f9e194853c8fcb)))) (q (q (q (w 0x19323f4c0790389 0xbec2f647eb84f2 0x57434247ed89ee 0x386070856c8d0b) (w 0x15b6191831d0da9 0x108c20f8003024d 0x4dc1bb84970932 0x3fc29f400386b2)) (q (w 0x165a07fc681099a 0x168a24cc5a7054e 0x51c1c7468187a6 0x12f617784bc8fdf) (w 0x1e920a0c3610281 0x4423040ff81fe 0x1e9604b87d488c3 0x12d2237c24b08dd))) (q (q (w 0x40c0a544b586ba 0x1e2e00f878a8297 0x16a395c35b0e55 0x74a02cc059000e) (w 0x24063405b825a 0x5b435241d3800e 0x132c15485168d4b 0x1fc6159877c8fab)) (q (w 0x1b9a3f9c26505e9 0x6323fac4870d5e 0xedc1aa47f78086 0x126e24d83768ff3) (w 0x1fee26e82ab0be1 0xe961c682970749 0x8823fec0110f09 0x24c0f847ff80de))))) (q (q (q (q (w 0x200e0a787209003 0x2c0078011021d 0x6c4230480586be 0x3c0088108900f) (w 0xb5e16b83ca9013 0xee2405c04f0b2d 0xaf439c480d857a 0x1fd63fa87de901f)) (q (w 0x20400248118666 0x205636983ae9027 0x1baa40bc2850a19 0x201a1f7c6e707de) (w 0x206611282230476 0x87611c81b10439 0x133240dc1bb043d 0x201c09740fb81f6))) (q (q (w 0x1d9c01281f0903b 0x201c0f8481f8376 0x1bba410c0250256 0x9c617982f704e2) (w 0x7d2377c1a50999 0xf2a411c021003e 0x1b8a1e5c1bb0362 0x872412c225007a)) (q (w 0x209410f421d817a 0xe940bc838c904b 0x67e0cf84cc904f 0xfa2414c09503e1) (w 0x1512285c3110a16 0x20b62a5882b879a 0x2012417c0c30319 0x1ba2418c201040a)))) (q (q (q (w 0x37a419c043008e 0xda43cd42eb85d6 0x2dc20b86c10da6 0x1b0602782ab0cf6) (w 0x20d6008800b0215 0x44007800b0ab1 0x9e430948378bea 0x9e438248398be2)) (q (w 0x20ee02885fc8e0b 0x158a41ec3d50c89 0x20fe00780110016 0x39e07380eb09b9) (w 0x61241fc623107d 0x2c22b46b18d62 0x2106318800f0022 0xa72216c0110859))) (q (q (w 0xc72421c185086a 0x9c615e86ff04e2 0x19a63ef80570cd1 0x57c1c987f90449) (w 0x1c0a3fcc50d018a 0x15ec16182250712 0xf6c38942c38186 0x1e2c37686708713)) (q (w 0x674121457b857a 0x902423c447108b 0x532424c1fb01d2 0x5361078211006e) (w 0x212e0de878f03e1 0xdda3c7c7770f1d 0x1b3209bc36b026e 0x133c2ea437780ae)))))) (q (q (q (q (q (w 0x6ec1de44cf8dca 0x1e403882f28d9b 0x1b963c483ac80f3 0x1142426c7890c19) (w 0x8cc25c484f865e 0x56c41387208973 0x2146113822d0b66 0x2072429c0f10a75)) (q (w 0x1f740ab868d0406 0x80e3688607071a 0x1c82346c2ad0ec9 0xe341d2882702fa) (w 0x214c122417d82b6 0x1f7631f869c8ecb 0xd9c40ec84d075d 0x112c369860d0c06))) (q (q (w 0x1844429876e909b 0xe9402387f890ab 0x1d9c33981150d3a 0xb12023c70305da) (w 0x1c0c02383c70906 0xf5436785990e26 0x7e442a85b302fa 0x180c1a6884d0eca)) (q (w 0x17b2023c60b0b92 0xf9c19483a7006a 0x5340e583e9006b 0x124c213842f094a) (w 0xd9c1b6868d0922 0xf3435786d3020e 0x1124225843b0d7a 0x180c2ad8605088e)))) (q (q (q (w 0x5f42d988510342 0x1834023819d0afe 0x18441a6860b0b92 0x1a3401a87368397) (w 0x10ec3698469097e 0x71c0e8814d087e 0x124c213842f094a 0xd9c1b681070922)) (q (w 0x16cc0e58241079a 0x15fc428817d10a6 0x182c023819d0342 0x180c1a6855b0c0a) (w 0xd630686110b92 0x8b43b783410dcd 0x12a437584bf088e 0x19cc3ee8766808f))) (q (q (w 0x89c2d981bb0e06 0x7e442982430ede 0xeac259844f0eca 0xd341ea83670b32) (w 0x18441cb85c90c06 0xd41a7860f0c1a 0xcc4197845a806b 0x5360d284d8820f)) (q (w 0xd630685c9006a 0x213a0e5c2850725 0x5c09343418662 0xd2200bc183030a) (w 0xabe15783a904de 0x106201ac0350c11 0xf6c1e481ef0252 0x54c10781ad0776))))) (q (q (q (q (w 0x1f042f6434d828e 0x63c1c9804b04ee 0x1824367834d104e 0x90c223843b0d7a) (w 0x18440be88510b66 0x9ea1a6c60310a6 0xca4198832f054e 0x1bac38a803904f7)) (q (w 0x1b4c1c083830dce 0x1124225849d0d5e 0xe5c116876f008e 0xe9e0ac8824869f) (w 0x7c4094869d0832 0x1c0c0dd838903de 0xd3c2d986cf036e 0x214c1a6860b0c12))) (q (q (w 0x18142ee86030c22 0x18221a6c5c9006a 0xeee2cc834f87aa 0x1b9c37582af04f5) (w 0x1b4c347803904f7 0x11341c083830d5e 0x1dbc24e84490896 0x18142ee822d008e)) (q (w 0x18441cb8603006a 0x1b4c347827a808f 0x1124225844d0d5e 0xeea13dc3970486) (w 0x15c2f6434d869a 0xf1e11686dd0a76 0x207420cc36b0c11 0x112c33186d30306)))) (q (q (q (w 0xe541c68147088e 0x48c3b386ce884f 0x77c3318183002e 0xbfc17e872a802f) (w 0x108c00b8485068a 0x80c27c81ff07e2 0x90c0fc823307c6 0xf1c2d984270eca)) (q (w 0xe541cf838d028e 0x15fc2ad86050bba 0x1b92101c60310a6 0x18021c6c44b0da6) (w 0x9dc05480c10e1e 0xe7e30183930f1a 0x4d41f88423002d 0x1a641cf81470306))) (q (q (w 0x7e42ad86050cc6 0xf941668344802f 0xab4088834108a2 0xabc1d583ad0276) (w 0x5c24284a9097e 0x8dc11a85b30a32 0x1d94121876f0466 0x180c4298203071a)) (q (w 0x15fc2ad86050bba 0x182c1dd834d0b92 0x206c3678608802f 0xe40a3827b044e) (w 0x18142ee83810706 0x11c2d98397006a 0x206a01ac60310a6 0x126c0c186cf028e))))))) (q (q (q (q (q (q (w 0x89c11982350832 0x90c1d582af0276 0x10dc34784a90eca 0x128c250849d089e) (w 0x214c02385b3006a 0xe5c2ad86050c06 0x5c1a6857f0b92 0x17b200bc6110776)) (q (w 0xe7401ac32f08be 0xeb41a3837506d2 0x18142ee86930976 0xe7419480348073) (w 0xeb41a3837506d2 0x1e2430285dd075e 0x112c22686d30d1e 0x1b4c35e8038806b))) (q (q (w 0x1dbc226868f0896 0x180c42986090f12 0x207c3ff810e8073 0x89c0fc863f0ce6) (w 0xd40dd8243048a 0x180c42980390b66 0x166435e83550c12 0x5c2e48611069e)) (q (w 0xd41be8352806b 0xf8c1a34017802e 0x214c1218789075a 0x111c2e486110c06) (w 0x5e00b84a9090a 0xd6370815d031d 0x5e2e4814d002d 0x1fe201cc329068d)))) (q (q (q (w 0x4b40c84047850a 0x5c306414d9046 0x80e05983ec802f 0x8ce1df84af0589) (w 0xb1635786c30a15 0x114a01cc2b10071 0xb44030801504d6 0xd1c1f482910062)) (q (w 0x33406e80db068a 0xfe434784bf019e 0x844220843b081e 0x5611880ab0666) (w 0xc605b83290ebd 0x80a030c11b0355 0xca41f441ab815e 0xa4633b81848407))) (q (q (w 0x1aac19480b70589 0x9e42324341816e 0x107c23a8300869b 0x5c40bc838e869f) (w 0xcc13d838482f3 0x111c24e8149072e 0xce116819d0486 0x84c107806b0985)) (q (w 0x974152829a80d7 0x9ee231845b04fa 0x10ec23c86790421 0x2dc12184470822) (w 0xe0e02b867a8537 0x138a1c6c1590ec1 0x5cc11e439d854e 0x6221cfc221044a))))) (q (q (q (q (w 0x1a221e3c0df0cee 0x199a1f1c7930336 0xfc6388834505d2 0xfc417082e50cb5) (w 0x1af4175829e87e3 0xbae24784850836 0xd2417282e301a9 0xf5c34040d585d6)) (q (w 0xbae1e7864485cb 0xe8c1c7440f87a6 0x106611b85168747 0x135a20fc1570745) (w 0x7d21cec7c9073a 0xaa42f741418282 0x109e37d85308847 0x214217c05701bd))) (q (q (w 0x11460078834887f 0x1b72216c63b0859 0x1d2a229c19b00a2 0xa141c74475833a) (w 0x124608481ee8907 0x124e23a833b0fbd 0x128e3ef833b0e3d 0x67415385890fbd)) (q (w 0x130e3f3854c894b 0x111c33181e7030d 0x149c11b865083cf 0x1f7c348867489b3) (w 0x142e1ea85d089f3 0x1d5a2adc323068d 0x2dc1f8457f8836 0x16261e9864687e3)))) (q (q (q (w 0x166626883d509bd 0x110412181810425 0xf542914181889a 0xa3c1d045b38a1e) (w 0x1362147c3e507d2 0x12421d0c2410cea 0x7941bb4491821a 0x79c36441e383c6)) (q (w 0x79e1e685a283cb 0x169a1bbc3cd0c49 0x22c22a46038fbe 0xe5c2fd4605811e) (w 0x1ab4308460b8bf2 0x2c00880128cb7 0xbac3044673801e 0x4422e42eb8d9e))) (q (q (w 0x1742304c00f0016 0x52410a4677879a 0xcae1958708842b 0x155233cc6a107c9) (w 0x5c42284681817a 0x79e1e881e682e3 0x1a360f3883d0b51 0x1202356c0ab01b9)) (q (w 0xcae19580e50afe 0x4623080110465 0x19220cfc19f0a91 0x14ca2bfc5bf0292) (w 0x1902367c5b100ae 0x1b9632586e1879a 0x175237dc0e50e19 0x13ca384c50101fa)))))) (q (q (q (q (q (w 0x13aa395c0f101d6 0x13fa3a5c0f101fa 0x18223b0c4f107aa 0xa9c38546098c6e) (w 0x17f221fc43f0e17 0x17fa3b2c5f7079a 0x13aa3c4c5170666 0x149a07dc72b01f6)) (q (w 0x28a3e4c6510666 0xf4c30c402b8056 0x162430840a38c02 0x180630585fe8b13) (w 0x1f762ff860b07d5 0xbec2e3843f0ba9 0x10fe39584f30a6a 0x1df2279c01f0db1))) (q (q (w 0x1f9e0fa82f70052 0x1fe604a8097021d 0x139240ec17f025d 0x190a411c5fd0552) (w 0x20d63278825879a 0x1af40c3836f053d 0x20f625984a9086e 0x19ca343c6870309)) (q (w 0x57c24845218a42 0x140417d860c8ce7 0x213e373861c909b 0x214629183d30a31) (w 0x214e27482fb0a31 0x133a41dc83b09c9 0x1c43ff44cf82fe 0xb0e0df82c28fff)))) (q (q (q (w 0x126a3c7c0090f1d 0x3b41f1449b86b2 0x56072801487c7 0x114207bc0f7039d) (w 0x1fa43f3417582ea 0xe5c31341cf83e2 0x21560dc810c8fd3 0xc6a37ec25b0df9)) (q (w 0x2ac1084857857a 0x49a42cc2310157 0xfcc0d784290002 0xd6c3f24001820a) (w 0x724099800106ae 0x854109818902ce 0x127c21981490cfe 0x2dc2098417087a))) (q (q (w 0x20a2000c0570706 0x6f441441058372 0x63c0c687d6824f 0x42c1d241339066) (w 0x59e04a86b48293 0x7260dd86f50db1 0x8560dc80950ded 0x39428980b90d01)) (q (w 0x89c36e43578a6a 0xe961128221028e 0x88c11081b90215 0xe4614283908443) (w 0x90a1f9c0bd0a0d 0x161c1d744298862 0x161e1fb86748863 0x14e20e5c15d0395))))) (q (q (q (q (w 0x1512340c5c701e2 0x115235ac5d101e2 0x1ee41ab80b901e2 0x15e60de857886af) (w 0x1fca090c1210f9d 0x1df4163825305a6 0x5744138034858f 0x8863798220806b)) (q (w 0x136a0c6c1950319 0x1dc1df42d38846 0x2f41ab442380ea 0x3c42e743578f72) (w 0x8b41a045438a86 0x25413846dd887a 0x9042ab82108de7 0xbd2220c44d0882))) (q (q (w 0x56411245578052 0x6f416083be8deb 0x1f96140831a8faf 0x1aa23bfc0950efd) (w 0x1bc2354c675033a 0x6741d547e58fca 0x1d4e1cb87528fe7 0xfba0a4c1130291)) (q (w 0x43c0a44827834a 0x192c39285c08293 0x8dc413485b89ca 0x4860908312904f) (w 0x19342ff83130c41 0x213e427861a90bb 0x1abc361885d0622 0x11c409c841c90bb)))) (q (q (q (w 0x1dbc39b816306ba 0x9041f482cb056a 0xc42036c06d02c7 0x13c27342b5816e) (w 0x13f4073853e883b 0xf5432040e781f6 0x1a042f844718b4a 0x189c07885d28b4b)) (q (w 0x217e07885ca8d03 0x6ba090c0b70241 0x1a8437341af80ce 0x20e429f822d08ca) (w 0x173431486130c4e 0x1f423f84409073 0x217e42f853c88ff 0xad2340c6810a8d))) (q (q (w 0x139a430c6990566 0xa9c1a5486381de 0xf121a5c6cb0baa 0x15ac31a82cb0736) (w 0x1b9c10183eb0272 0xb2e11687370ae2 0x175437383970419 0x9e4187834b0596)) (q (w 0x1a64247844f0626 0x121c3578485093a 0x8b4427420d868a 0x98426242cb8b96) (w 0x187416582a704c3 0x84c03481628697 0x2dc23c82b5045a 0x8342a385690ba6))))))))) (q (q (q (q (q (q (q (q (w 0x106c1fd86990d5e 0x123c2428487089e 0x9843734069868a 0x8b40788549054e) (w 0x98634d834282c7 0x175429a82a70e79 0x1a4340827902c6 0x14442140698696)) (q (w 0x18741a6854880a3 0xd2e02784d282c7 0xd3642480830cb1 0xce2340c6ab0589) (w 0x137234dc25104a6 0x3e63a584fd01f2 0x1aa365c47b0625 0x1cf6227857107f6))) (q (q (w 0xb6c1fd86ab0779 0xfac19c84c705aa 0xb6e19183950532 0x111c224843b0d01) (w 0xaa434a85848d03 0x2dc2c782b48d57 0x166e1ea859a8b1f 0xbc435e825b0f9d)) (q (w 0xff437382b3097e 0x121c3ef42f1854e 0x84c03682109087 0x123c24383fb10ba) (w 0x1b63ef868b0fbe 0xd1c109c2a508dd 0x113434c868f061e 0x4e41e2446f888e)))) (q (q (q (w 0x11bc2b8876f0e6e 0xe6c13c820d059a 0xe661f583e90732 0xd1c16482a30425) (w 0x131434c868f061e 0x9e41068399097e 0xfec0338210841b 0x12042098479041a)) (q (w 0x58c05b86dd01e2 0xec42b586350a92 0x19e16f82f10baa 0x2dc078868100d9) (w 0x15a432485d30a8e 0x19e4189406d8762 0xe426b420d872e 0x14e42d286dd090e))) (q (q (w 0x84e2f885fb0b8e 0xb7c41c806700d9 0xb26103880080cf 0x1a4c24781a30e79) (w 0x1a4c0d082a70fbe 0x1eec15382c901f6 0x1ef42a485410a7e 0xe2c0a383b70b1e)) (q (w 0xce414c8295071e 0x19c39982b305aa 0x84c34d83b10646 0x1b9c350831280cf) (w 0x160c3f7858e8627 0xc4c03687330566 0x14d42e680b705b6 0xb7c03385cf0baa))))) (q (q (q (q (w 0x19e109869b0646 0xce412e828b0969 0x129c090820d059a 0xc8c1a985d300d2) (w 0xa9c2e885c50762 0x14d405b85cd0baa 0xb2439587de80db 0x1b1c34c83b7090a)) (q (w 0x1ccc1598583056a 0x17341ea859300da 0x173c2ea85350ba2 0x84c033822d045e) (w 0x19e19182df0d36 0x104c036c43d0681 0x84e3ec8548841b 0x68c0d087ef00d5))) (q (q (w 0x1abc3b785710596 0x121c1ea844f07f6 0x187430a8347091e 0xa6442f85cb045a) (w 0x1ccc16a85830672 0x186430b83b10646 0x17bc30982a70d36 0x1192033c0670c3a)) (q (w 0x139a117c0f10e9a 0x153405b88630d56 0x19c2ff86210c5a 0x1a441c40678646) (w 0xa2e3f4862880d3 0x14e42d286dd0e51 0x1a42f885ef0b8e 0xbe41d8832305be)))) (q (q (q (w 0x784035406980ce 0x4e40b587ef041e 0xfec357857107d6 0x123c243835d089e) (w 0x8b41a286b30eb2 0x534093814882d7 0x18a40ce80f30d0a 0x1dbc2b8819503f2)) (q (w 0x3a41a686810b3a 0x14fc27e822d016e 0xa6419186130b9a 0x49e18382d90672) (w 0xbe414a829902d5 0xf7c3f3416b8646 0xf5403e82b30b26 0x14d42e88479056a))) (q (q (w 0x106c34c816b0b96 0x3ec1a2848f090a 0xc8c1838069024e 0xb6419c82f90762) (w 0x166c30c406980ce 0x58e0b18648824f 0x139a0b5c2790701 0x18842a680b70b0a)) (q (w 0x3f41a2848f0836 0xc8c18385050bfe 0x19c31685d905f2 0x38c29f406780d2) (w 0x1a63dc85cd0a3a 0x1c220f0c09704c5 0x10642ff4263854e 0x1b642ab81c8856b)))))) (q (q (q (q (q (w 0x9e41558050859b 0x133c2e985d509aa 0xaa615484c080a3 0x372155c38d0b15) (w 0x2e408542db8d96 0xc4e40d83170086 0x16b42db80f10a65 0x1ef407887948683)) (q (w 0xc5a1aec7a10d6a 0x1a6405484bf0ec6 0x9e402b830f05b6 0x18b42f886270a7e) (w 0x7ce25e81f285b7 0x19221ccc0b9021d 0x8fc375439b854e 0x127434784a90fbe))) (q (q (w 0x87a11fc2a70942 0xaac34180b90216 0x1d6c35f42ab871a 0x17ec2cb84f701fa) (w 0xe6220cc5f10b8e 0x9e41cd4399817a 0x18b21cdc2a1053e 0xe741f7428b8516)) (q (w 0x17e42fd857d033a 0xfbe2f885ff0b8e 0x119605e80b90ab1 0x138c27082f109cd) (w 0x1ed2178c14708a6 0x14fc27e819d00ae 0x17342ce86290ee2 0x173429f84fd01d2)))) (q (q (q (w 0x6ec0f9870288df 0xaa607782a883e7 0x127432a836d02d5 0x3c43ef84850d7a) (w 0x9e419185ad0a66 0x170c2df85b10b7a 0xf542c8436d8b6e 0xdb61b685ba8903)) (q (w 0x1ad2250c1590215 0x1f3c1d4834706d2 0xa9c3698469090a 0x1e7c23e8699072e) (w 0x121a1d4c279061e 0xbe41a2879f0ea6 0xacc1dc87330782 0xd743df84710752))) (q (q (w 0xc8c3cc83530f42 0x1284112435d8d36 0x6ec3d2831301a2 0xb6c178805081a3) (w 0x8941f780ff028e 0x124418980bd044e 0xc8c1668389012e 0xacc38983c10376)) (q (w 0x1f5c06880f30e06 0xdb41ae81f306a6 0x1461a9806704aa 0x9542cd87d701a1) (w 0x19c02885b50c32 0x217c24940d186a6 0x17bc19185cb0c26 0x3442c08621072e))))) (q (q (q (q (w 0x146028861b0c3a 0x9040ca82270e41 0xa6414a86b881a3 0xb5416c873283e7) (w 0xb3624085ba84ab 0x15c35842d580ce 0xe94054868685b3 0x1e843de805701e2)) (q (w 0x1e5c3cc879f033a 0x51c0798733076e 0x1ef416c87de85b7 0x1e5c237819d0e96) (w 0xbe418384190f3e 0x51c079832305b6 0xb540f9838b071e 0x95419c82950532))) (q (q (w 0x6120f9c69b00a2 0x124216ac19d0d9e 0x19ca16cc1f5025a 0x107c418881f020a) (w 0x1e943fc86b685b7 0xedc16a80f302ba 0x16b40a387330ace 0x5743fc82d885ab)) (q (w 0x60c1b5843085b3 0x212c16c80f3033a 0xb5417c83df07b2 0x1f7c153848f086e) (w 0x16b42db83410b7e 0x19c19185b10b76 0xe3c0a3838b03e6 0x95419c82950532)))) (q (q (q (w 0xe3c16d869b00a2 0xce414c82950716 0x7cc028869b04aa 0x19e068824480a3) (w 0x34618b80431035 0x3ca0f9c6af0fb9 0xf240084255831e 0x8c42dd401185ce)) (q (w 0x13c06f42998a46 0x6740f2867485ab 0x79602b819d03c6 0xfa216cc1df0d19) (w 0x1bf414f42db846e 0xbc6194861e85cf 0xc4e02781a50d11 0xce617e82ff08b5))) (q (q (w 0xa7a1a0c65701b9 0x6cc414435d886a 0xe960ce85d686db 0x12a41a382930759) (w 0x222149c2ad090a 0x61c06e801b00ca 0x13427243a981be 0xa4c20886630752)) (q (w 0x11cc23b8405049e 0x17a431c809d0602 0xb642eb80f1081e 0x194a04ec62b0a96) (w 0x211422d81ff0972 0x18e422382930cea 0x18ac2eb856f0bd2 0x4dc15688148753))))))) (q (q (q (q (q (q (w 0x91424b855d0896 0x204050803707da 0x61c06e818500fe 0x1044331883b01be) (w 0x18e404e85030752 0x175c078856f0bd2 0xa7a04ec62b0a96 0x274327413780ae)) (q (w 0x1394158805e813b 0x140c225809f0802 0x7e410382450d92 0x18ac07882d90b52) (w 0xbcc0ec82d680bf 0x1a941d6409f83e2 0x7f40ff86d30526 0x1b2434484170822))) (q (q (w 0xf820ecc0f101be 0x1d141b9809f813e 0x18e40ec807d0142 0x183c17c856f0bd2) (w 0x3c416c85a9081e 0x152c327805f0c56 0x17c15884e480bf 0x17f202fc64f0c56)) (q (w 0x194044801d053e 0x104435e80df01ba 0x101412782ad0526 0x17c180847308ee) (w 0xb642f4863901e2 0x193c207854b0c56 0x17e04a8458803b 0x175c0d2804f0039)))) (q (q (q (w 0xda438f401d8a96 0x106c16a84e48113 0x193c1538665091e 0x3ec03e854b0bfa) (w 0x16a417585d70126 0x1392050c62b05b2 0x28417f82fd003a 0x18ac04985030bfa)) (q (w 0x193c16c85a905d6 0x12fc19186e6803b 0x83c294843b01ae 0xec021822d002a) (w 0x63c329864b028e 0x7140ea81d7006a 0x15bc2f486390b82 0x193c1aa85d70c56))) (q (q (w 0x16a400e81f1035a 0x63a01dc00d05b2 0xee01d80a182b2 0x206419188270a51) (w 0x194c3c6831f0c96 0x16a42eb863b058e 0x193c175835505b2 0x216c32940d7801a)) (q (w 0x1704360861f0396 0x208c2fe81a501ae 0xfc01e804109ca 0x193c32283550076) (w 0x740fa812d0252 0x175c07882d90b52 0x6cc0e7403b8c56 0xec084810503e2))))) (q (q (q (q (w 0xbac00e81f5025a 0xee2a582d90b52 0xfe175809700bd 0xaa020c2d90b52) (w 0x4441a883ff00c6 0x7fc02a816d06ea 0xb541d683af039a 0x1b4c121824501be)) (q (w 0x1224227841b0812 0x3c438e8665091e 0x13c272402b854e 0xac17e82ff03b2) (w 0x15bc2f48639054e 0x175c2a5803b032a 0x140c01785fd0c56 0x1f402082eb0126))) (q (q (w 0x193c32282d90b52 0x4a4030803a8057 0xb642d4802b03ea 0xdcc17c809e805f) (w 0x1b4c34783af0692 0x14a2020c44b089a 0x7141c68653046e 0x90c0bb81f1001a)) (q (w 0x10b427282b10082 0x193c0fa8129005e 0xb642d4802b05d6 0x152c078803b032a) (w 0x194a017c5d70c56 0x42408285c10ede 0x13941588041005e 0x7d409682eb0c9e)))) (q (q (q (w 0x6542a580f10056 0x16a42eb862b0076 0xfc0fb402b85b2 0x12017c2d90b52) (w 0x714017403b80fe 0x1164096802b0402 0xbc2017c2d90b52 0xe5c175872d02ce)) (q (w 0x54c2e0802f0c96 0x175c3158151029e 0x814100842d03f2 0xb642d482070a06) (w 0x194c327802b07be 0x10601c84e4807f 0xeb442d83950721 0xbc27281a50562))) (q (q (w 0x10430f82eb02ce 0x112c22686d30d1e 0x3f40fc85c10ae2 0xb642d482070a06) (w 0xac1ef85d70c56 0xbe01f86530c9e 0x17f202fc0c11031 0x17c29483330fbe)) (q (w 0x113434780410c3e 0x194c01f802f00ce 0x81c28180fd0c9e 0x18ec01581f9040a) (w 0xb642d485d70c56 0xbe14880de8057 0x10ba01fc0f10a95 0xbf404e40418e16)))))) (q (q (q (q (q (w 0xac2c6862b05fe 0x6c09a86da80c3 0x61c0c28065006e 0x106c21b80df01ba) (w 0xdc0024063839a 0x61c0c280650036 0x1044331842f01ba 0x4ec24d400580ae)) (q (w 0x91403182428037 0x9cc0a04037889e 0xc1c10382f5013e 0xdc247834880c7) (w 0x18e42a5806100ae 0xe942eb856f0bd2 0x18ac2fe82a70b1a 0xbac03185030c9e))) (q (q (w 0xb642d4802b003a 0x7631585d7007e 0x1db2015c00d0fed 0xa9c264403f84fe) (w 0x18e11b884480c3 0xc3a032c19d0d65 0x1bc11240678652 0x6e4084409d8372)) (q (w 0x27e0fa81f1025a 0xc5206bc4ef02d5 0x2c3fe40fb88f6 0x3a41a6400f801e) (w 0x4d605c82328223 0x1c0209dc32d0589 0xba406d414181d2 0x59e194834482a3)))) (q (q (q (w 0x67433a80570e5d 0x6ce19487de82db 0xd220dcc2b1068d 0x9e418a41c5854e) (w 0x7560778530839f 0x75e18d87e10639 0x7c20ecc81b1069 0x18dc403860903b6)) (q (w 0x12c37141ff8252 0x1c1c223841101ba 0x152407181f103f2 0x175432880a9042e) (w 0x83e0ff823b0a4e 0x83c10bc6f91069 0x8820ffc1ff02e6 0x762107c1ff025a))) (q (q (w 0x762127c1ff029e 0x80404f40438086 0x4a412786090086 0x20d2021c20f03fe) (w 0x1822021c0430db2 0x9020ffc201040a 0x2a4074820f8cb2 0x87c1128549044e)) (q (w 0x10c0f581f900fa 0x14042ea81ff029e 0xd4c38141ff840e 0x5640ad87670d3a) (w 0x93c04e845c849f 0x9ce0ff8043103e 0xa4604a809708b9 0x10c14883cf0c19))))) (q (q (q (q (w 0x20d2139c2730c9e 0x85a0ffc1ff0ece 0x85e1398159007a 0x28610b80a104e5) (w 0x89412180a90cb1 0x182410e852701c6 0x89c050819502ee 0x1524139815900fa)) (q (w 0x7fc094804303da 0x9cc0ac81d90baa 0x2860ce81828087 0x106c0c280df033d) (w 0x1a7c42c4183886e 0x67e1e6801c830b 0x11d20ecc2b30629 0xd0412141ff87ee))) (q (q (w 0x7fe0ff8844842f 0x56c0c7813d0ce1 0x87602b82a0827b 0x9ce0d2865d0b09) (w 0x137a149c0ed0625 0x67c3b285d10626 0x6ec1108227105a 0x3fc01e801f00fa)) (q (w 0x6ec175401f8086 0x1332110c855012e 0x13fa150c5490f36 0x3ae2a2862501d6) (w 0x26a150c2a10a71 0x18a204dc76d0612 0xcac29142c5909a 0x67c37286190a8a)))) (q (q (q (w 0x171c15a8688858f 0x136412142b58a72 0x18c2e342d98baa 0x18e2fd85170bfe) (w 0xb1e2a28057058d 0x14e429f84a50a69 0x211c2e642e98a92 0x10621780410822)) (q (w 0xba629f84c305d1 0x1742178c6690ec9 0x10440cf8447108a 0xca417842ff885e) (w 0xbfc2ff85ef0be2 0x14d217fc2e9106a 0x113c20d8243085e 0xc4e261853e8603))) (q (q (w 0xcae21786c50439 0xf642078733002d 0x6c416b83cb04a6 0x7c0c942d78376) (w 0x7e11081ed02b2 0x88c113837305fd 0x106020883485ff 0x152429f80650a69)) (q (w 0x16600f805880cb 0x20d417880410be1 0xca42f7406580ca 0xc4c02085ff0be2) (w 0x3fc0328323063a 0x10617c8223044e 0xb1e0cf82c70ec9 0x18b4178c7a30b99)))))))) (q (q (q (q (q (q (q (w 0x1b540348065058e 0x10406280bd0dbe 0xd5417c807d05de 0x1962a186228083) (w 0x106079804105d5 0x1f8c12c82b705d5 0xde418583350502 0xd84079881905fe)) (q (w 0x1fec314428181fe 0x11b414e82b7873a 0x133c3c982b50602 0x1dd40bd804904ee) (w 0x6ec11182270502 0x3fc00f80f300fa 0x1e72024c22100b2 0x18c26782d90fbe))) (q (q (w 0x10443698447090a 0x1b5417480db082e 0x12405480c5017a 0x88403e837301fe) (w 0xf82024c01f01e6 0x7ac0dd80490082 0x10616b801f0442 0xb40a2802f0ea9)) (q (w 0x3fc0d384cf0f26 0xbac049830501e6 0xb6003807d07c2 0x60c01784b30541) (w 0xdcc07f84cf0f26 0x1040a38155005a 0x6ec00f80f305ae 0x7b40f5807d0362)))) (q (q (q (w 0x2f436a401f8442 0x1b7c3c6402d818a 0x5443a4404182be 0x12634c8411015a) (w 0x1661e984470a8a 0xfac0b782d10789 0x33c06682db0e6e 0x2b4024840b097e)) (q (w 0x4e42b285450c5e 0xf3c11b87070486 0x1642e8832d07a6 0xca41f8404987a6) (w 0xc5c1a9813480b3 0xb7c428823b070e 0x124186840f0376 0x2b6136801a80c7))) (q (q (w 0x18e16f80630f59 0xd94039866d0021 0x1c4c3818233095e 0x4b41cc40118376) (w 0xd4c338871710a2 0x33620781bb05be 0xf4c2a2804d09bd 0x4d64188766819f)) (q (w 0x12c06680cf01e5 0x207c1cc8850819b 0x44418840f05be 0x1142067c2df081e) (w 0x15120a2c13f0dae 0x93c03e80f3078e 0x4d4091814503e2 0x33406786f9028e))))) (q (q (q (q (w 0xb940dd801106be 0xf4c20782df00c6 0xf4c2dd8049061a 0x151402c86248023) (w 0xf4c051864707a6 0x18e0c2870c8093 0x7da066c01f03e9 0x6ec3c7884b028a)) (q (w 0x1dc18b86f902e6 0x9c36c40cf8d9a 0x8427940278052 0xa61a983888043) (w 0x4d60b98205106d 0x2a437c83170dae 0x19d422384110282 0x3a4014867101e6))) (q (q (w 0x25c27b85ed0a72 0x207c0fc86d9011e 0x5062e385fb0042 0x3dc1c3823b0a2d) (w 0x20dc3b985ff0fda 0x8041ef82070be2 0x207c0fc8027000e 0xa40a0812b0b8e)) (q (w 0x33c0894029903e 0x8041ed8809074e 0x17d401481bb0352 0x5cc3ff40cf827e) (w 0x63407940f7813a 0x104422388450486 0x145c29c80e301b6 0x27411280a908ca)))) (q (q (q (w 0x38e03e85c70376 0x3cc0ce85a50851 0x89c0718147049e 0x48c2e385fb0052) (w 0x5060dd80cf03e2 0x54631f87ff0ab1 0x6ec06781f10282 0x4d407140cf8052)) (q (w 0x1d9c0a8822703b6 0x6ec2fd80cf0db2 0x201421240298052 0x6ec37c8173028a) (w 0x42a067c1db027e 0xc5a071c81b0ffe 0x6ec0f881f7019e 0x4d610c882e819f))) (q (q (w 0x7ba09fc76d03c1 0x4fc12c40cd819a 0x4ac10280cc827f 0x51610285748283) (w 0x1e020a8c36302e9 0x6742bf415586a6 0x1764078862c82df 0x5d6004821482e7)) (q (w 0x38a0bdc0090efd 0x3bc35540d181a2 0x3be0ad818e81c7 0x85a099c00d0265) (w 0x203a026c04d0336 0x15c0794183860e 0x63606286f4830b 0x15320c7c12901e5)))))) (q (q (q (q (q (w 0x18c2a2419b883a 0x14ea0d3c5230c8e 0xf4c28c861100c6 0xe5c3b54063834e) (w 0xf4c02485ba834f 0x25c04a81128353 0x8b4106867c8363 0x1534349853483c3)) (q (w 0x73a0f5c53d0a66 0x6fc1df41cf816e 0x53c0c941bf8582 0x836025879301e6) (w 0x152210ac7eb0c41 0x7ac10bc5350dde 0x86619485fe83d7 0x8862a480570bf5))) (q (q (w 0x77428882370b85 0x86610c85ee83bb 0xebc1d582a70c01 0x9b61168696846f) (w 0x5461c581510725 0xd0a140c2a70b7d 0x171a131c34504c6 0x1d72150c5d5054e)) (q (w 0x15406f42b5850a 0x54e0a983a28583 0x1ddc037810f077d 0x1ce414282f3063a) (w 0x41a163c857057a 0xa961a28349054a 0x1e041a9803f058d 0xc740548211035a)))) (q (q (q (w 0xfe15e863110ae 0x1c4086876d101d 0x1ba413886ff050a 0xd4c0d682110152) (w 0xfa41e083b9077a 0x18c415e803f0646 0x41a01fc6af087a 0x1f7c0e284bb04de)) (q (w 0x111c0ce82a7000a 0x8b4422844d0d1e 0x5a61358168820f 0x1342135c81f0391) (w 0x9ca168c5970b0a 0x6741d6427381da 0xd1c0b4834485af 0x111c24282430482))) (q (q (w 0x8ac2098411081a 0x146374805082d3 0x17216cc0090fa5 0x100c34781b90192) (w 0xc8c0dc405d8562 0xaf43c540c98d1e 0xb6e34187168373 0x175427180ed0a91)) (q (w 0xb9605b831481db 0x5a004c00900b5 0x1cc067405b8352 0x6ec381823300ee) (w 0x3cc0ca880280e7 0xe84122822703ba 0x67c29141a98482 0x4ba174c1bb033f))))) (q (q (q (q (w 0xe7c112811702b2 0xa9c28b412f85d2 0xd5c1f9802d0ebe 0x149c28e812f0152) (w 0xba40f8802500fa 0xdec207412f819a 0x3dc3ff8519047a 0x4bc009869d020a)) (q (w 0x33417481f1004a 0x3de4148850804b 0x3de07b81bd033d 0x3cc096802b0921) (w 0x1a41218845032a 0x6b4108843b088e 0x77429381f103ea 0x3dc01285110a26))) (q (q (w 0xac07941058152 0xae1218845032a 0x111c20880db0a0d 0x77429380130056) (w 0x2a407b80250a26 0x74c034810500fa 0x32418f402b804a 0x149428d844d050a)) (q (w 0x694392829b0ede 0x14ac29384cb0faa 0x1a4012851103ba 0x141c28e85130056) (w 0x25c0d680628057 0x4b40fa81ef00fa 0x4c28b810701e6 0x3dc03485070056)))) (q (q (q (w 0x142428f80250a22 0x14ac293851d0a2a 0x1f7c28b40138a26 0xae0d284ca804b) (w 0x15b2009c0130b65 0x952031c7cb057a 0x912064c195033a 0x144c293802b8056)) (q (w 0x9207bc01303f2 0x1a407b844d0d1e 0x145a012c5270a3a 0x111c20885070b0a) (w 0x1a426581a5048a 0xc8c3e5831f0152 0x144c293851d004a 0x132a012c01303f2))) (q (q (w 0x9dc29385170a5a 0x1f02082c0250a0e 0x111c28b86bd041a 0x8140f485210352) (w 0x7e428985270a3a 0x1b5c1cf802504ee 0x4c03481050152 0x1f540318346820f)) (q (w 0xf5c00b80790386 0xf7c28e844d0d1e 0x41405486d7073e 0x41c287801300d2) (w 0x144c29380690056 0x1da2015c01303f2 0x96c42987730362 0xf7c2938655038a))))))) (q (q (q (q (q (q (w 0x814290802504ee 0x111c35e80fd0402 0x13a43a8844d0d1e 0x7e428e85b3040e) (w 0x144c01581dd0026 0xd9c00c40138a2e 0x1494210838105ba 0x9a417182850aba)) (q (w 0x7143e58331065e 0x145c15387df0caa 0x1af424e86d30d1e 0x3dc223844b089a) (w 0x9413b801300d2 0x147c28e85270a56 0x1a440e240138a2a 0xfc24340198cea))) (q (q (w 0x1c416c40258532 0x1cca015c779077e 0xfe12983030572 0xc8c19b80250685) (w 0x1db413f864710ae 0x17dc153863105f2 0xac1a9879f07aa 0xf4400e820b057a)) (q (w 0x960ef83d70776 0x1443ef82770e31 0x115c04680bb01d6 0xc8c128833f056a) (w 0x203c163873304b6 0xd4c012833d0d4e 0x82c2fb802b054e 0xf5c1dd82bd0f3e)))) (q (q (q (w 0x18941e8801d03be 0xf5c1dd803f07aa 0x961e8801d03be 0x151405b80e309bd) (w 0x17dc09386250652 0x77c1ea80250c8e 0x9dc191848a804b 0xc6a015c321063a)) (q (w 0x104413b84850ab6 0xac05480dd0962 0x18e10381f08057 0x155201dc03b0671) (w 0xb5203cc097012a 0xc3a071c04f05ce 0x3ae23386c305c2 0x7207bc7810039))) (q (q (w 0x202c268406d80da 0x41e1df801c820b 0x3ca097c2d90039 0x8b4108419f8e2e) (w 0xaf400e41a9816e 0x6d60da801c8363 0x720dec3b90039 0x1a0c00e41c3877a)) (q (w 0x7761db801c83a7 0x720f4c2bb0039 0x1ba400e41bb8376 0x9461d88354841b) (w 0x72129c7030039 0x1b6400e42558e46 0xa66353801c84d3 0x7214dc2ed0039))))) (q (q (q (q (w 0x1e0c00e41c18382 0x6de0db801c8573 0x7215dc74f0039 0x203c00e42bd8f9a) (w 0xb66406801c85ab 0x7216ec81f0039 0x206c00e42e18e26 0xba63b3801c85c7)) (q (w 0x72176c8330039 0xe1c00e42ef8af6 0x9c6138801c85ff 0x72161c2c30039) (w 0x8cc00e43018956 0xbae1d882ea8467 0x72181c3b10ec9 0x1f5c00e41c98392))) (q (q (w 0xc562bc801c8617 0x72099c1330039 0x108c00e431b8de6 0xaae155801c865b) (w 0x72199c8570039 0x93c00e43358df2 0xc5e18b801c849f 0x72014c0290039)) (q (w 0x33c00e413b8276 0x346068801c819f 0x720aac1550039 0x8400e41838306) (w 0x9e013801c8043 0x721a0c7270039 0x14400e42c7858e 0xad615a801c80a3)))) (q (q (q (w 0x720dfc1bf0039 0x78400e426b84d6 0x261d8800883c3 0x7216dc2db0039) (w 0xcf400e4343896e 0xfe01f801c867b 0x72039c0730039 0x6c4144401d8372)) (q (w 0xa2617c83e08373 0xeaa1a6c44307cd 0x1c6a056c3ad015a 0x16843b64355854e) (w 0x13440ea859c86af 0x104435e80e283ab 0xcb4038827081c7 0xd5a038c1c101ee))) (q (q (w 0x169a0e0c1b10dfe 0x1c641a3432d854e 0x165c2ce81d5065a 0x9dc0e0829904b6) (w 0x6c418e820d0646 0x16ac33387b28383 0xc7428780a90a62 0xbdc03e81d50fc6)) (q (w 0xa642ce82f90362 0xb421abc5a100e2 0x1214208853103aa 0xaec16a82f9068a) (w 0x7540e080a9018a 0x167419185a100e2 0x1674196871a8383 0xaec16a82f90b2e)))))) (q (q (q (q (q (w 0xd5c13b80c504b6 0x1c40e08333063a 0x7060d885a103aa 0xccc0e0827f06a5) (w 0xaee16a85a10eda 0x1bc17b877b0679 0xc7402282bb0aa2 0x182022c1b10666)) (q (w 0x165c0ea825b020a 0x14c43af85770a62 0x6c429780510152 0x1142ce82a70646) (w 0x75417c85970b42 0x1672028c5a7060a 0x1c3420884850c06 0xad42c885310a1e))) (q (q (w 0x7540378551102e 0x1f416a80450646 0x6c40288597067a 0x1f7c17e828e820b) (w 0x121425f8347068a 0x1af432a85a6851f 0x16542cf85ab051e 0x96c022832303aa)) (q (w 0x994133859706fa 0x23427882770532 0x70c1e081c1021e 0x41410682850eee) (w 0x6c402882d5067a 0x1160e083530b3a 0x22028c5a30f56 0xf343184009812e)))) (q (q (q (w 0x181c16c854e820b 0x47c082884107a6 0x4741b2811906be 0xa220e0c36304ae) (w 0x1a3c2b8834503f2 0x1b9c26384c5089e 0xb6430b832900ca 0xd7c42083d30c0e)) (q (w 0x18dc311836106ca 0x4643e28575045a 0x18cc2dc811d023e 0xb82032c1050382) (w 0x1941b2835f020a 0x1d0c1a340658f52 0x11e405b80fa820b 0xb3207dc6210b86))) (q (q (w 0x69c2ec4025804a 0x17342e985d50b5a 0x7e40f741198a26 0x1bac19d8038823b) (w 0x49c2cc87bf0562 0xe63d0879f08e2 0x47e032876d0fb5 0x2a0d3c06504b1)) (q (w 0x1943b6400b80ca 0x75603283088383 0x20820f7c06508c1 0x194138425780ca) (w 0x9c6032845084b3 0x3a142c0650635 0x19402f400f80ca 0x5c6032817080bf))))) (q (q (w 0x4fa04dc0650135 0x194038413f80ca 0x14d410b824280cb 0x80412b80cc80e3) (w 0x92417242178236 0x92403342898496 0xf542f140678496 0x960ef8024851f)) (q (w 0xac623486550bc1 0xaee2ee83d30bc5 0x14dc2d786fb0a29 0x111403e8343056a) (w 0x5ec0d885e10efa 0x168c28f0b2a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,31738066279019207557824551),(2,8377647825138995449960361045000223),(4,7932937721842857205875),(5,98967590600839),(7,810744151738220686),(8,562999987039322144),(9,1277980),(10,2535548817783202240660741470543901),(11,1753174),(12,279803768576604373966018437152),(13,31738066224965565326655522),(14,986406525491798130),(15,102816619585687),(16,842273745229897842),(18,1523767),(19,896319142465953906),(20,102816619053134),(21,542281209391555010140188172302),(22,102814740209757),(23,14508844018487257410486286),(24,309514329630138465305336471574),(25,20771479611373918284407259527203119136),(26,129207784300683),(27,71946493676246668789299004826024402958),(28,1053962171786330144),(29,136129065463146919049809389030130734678022),(31,14430150770),(32,129207784398987),(33,102816619552880),(34,986406528108871734),(35,129207314636939),(36,981902372349894688),(38,19647258389713345988214801),(40,120408737988662),(44,37782510941182860168790047),(45,119861130248224),(46,8701433523733667265032464413892622),(47,8080516178031825715357),(48,34155733468823776454246414),(49,100617260572822),(50,8338914727845095194738),(51,1558314197057232963),(52,1277985),(53,52174511276858908223245567086349860904),(54,1032479775902164654429017956383),(56,175925887238174),(57,8338910223695779127410),(60,968374535333167168),(61,121508719665298),(68,111225344855151933546684487),(77,977393279460065414),(78,842273747041968275),(79,6899911046515867697290),(80,11142342363015744405542),(81,14631485530),(85,11584825526706189361181),(86,7464206541237453734074509424951330),(100,765690009562390577),(102,102816686727334),(103,842273745968218226),(104,6936818045460558168178),(106,29319661219454985995280398),(107,106692315775975040398090319),(112,10551785325185745502233),(113,1022603762376443580140264611857),(115,1245217),(117,12359732910584870133834),(118,917537),(119,1058448728581857422),(121,1425454),(123,1017933926738837618),(124,10201079841),(125,539798076754199746246133145622),(127,33),(130,29319845736436971480891424),(131,124258908258418),(132,91819019944070),(133,94018043199622),(134,98416089710726),(135,124804368777350),(136,2398346975798534291481),(137,95117554827398),(140,8633913981794037268512),(142,100617260679225),(143,7933045819779256090770),(144,264946977058590268120166260767),(146,10846928735012546469894),(147,14631223386),(151,118207567519858),(152,100066833784966),(153,8080642274973436698738),(154,8080525187430506422427),(155,12322785372643577421855),(157,1032495794575179479080858001434),(158,1058448728514699406),(159,968390481808908423),(160,102816619503751),(162,833266548458487932),(164,129202415288454),(165,163425616307353245215308726278),(166,828762948562706567),(168,1058470170803470504),(169,1058458625931337901),(170,1053962723757801586),(176,6862977020473640075402),(177,104580717454738217274826811),(179,12987070831177367224352),(180,390660774542806199975480254115423709274138),(181,109412398870107956041179215),(182,279798327561762288056119066655),(183,8633913931764177690667),(184,98967926169768),(185,8321769503),(186,968376736504201363),(188,129206173704365),(189,120410953146515),(190,129207784399023),(192,1059696320886729280101571313679),(193,986406526162886770),(194,95662813470735),(198,986391134678147211),(199,100616656707630),(205,8322146319),(207,1058448728715903022),(211,14228750536),(212,94905288935630121780789279),(213,117570471193471488694116358),(215,282280554095039643588122443799),(216,120410953375858),(217,106390084321065885076414496),(218,100617462112370),(219,124257364779122),(220,8634062633022300176498),(221,102816619585650),(222,134155586912370),(223,1017931725836279922),(224,14564384972),(225,134154512908402),(226,12987016787981637378080),(228,6899906537966760149106),(229,1058470171944280203),(231,104576031409769848825667615),(233,842271545871089778),(234,14564294809),(235,8117553796211801292946),(236,1558361475654434842),(238,124808731189362),(240,309519467786282299260091490318),(241,23878388113937700028153887),(242,34155069282441135797829663),(243,1491059),(244,120410819158130),(245,8043618138999738335262),(247,98968060395688),(249,1878129693648601148),(255,279807093454649707523289243680),(257,14020088509750865256508),(262,986406529451376754),(263,19647258430245742634549270),(265,128651249950750),(266,1053962167894270027),(267,102816619602055),(268,119853277749326),(270,12322780866295170981919),(272,7516577807),(279,240188176272882659873069162527),(281,8338910223695174844530),(283,13577857542692421771312),(287,7362824205291480153206371719323709),(295,56524071293057989585592434),(296,1859699),(297,1017928977057505394),(298,8670811988389457387634),(299,6899911046515666509959),(300,986406526230118514),(304,1562802403186245712),(305,12987192428367373336655),(308,842273746773524594),(309,6899911046515800588402),(310,37782916774043986778521632),(312,98967590625448),(313,34155069282443883503108113),(317,4549806655356813774617112663118893514687528970),(318,12175328519691929477130),(320,837722862441324602),(322,8080642278820318175346),(324,1558295503346032671),(325,15704367200),(327,548919),(328,968374535333167216),(329,34155069282443883503075345),(331,129207784546474),(332,986407080079966322),(333,6899911046515800735858),(336,6510223424),(338,8276094665860160089353458796740640),(340,3579082724901046706193),(341,6936818041062914310258),(343,111234162421339913628229664),(344,15680241412846687666243),(346,8670956121169920614514),(347,81),(348,1017933926738862194),(349,1753155),(350,8338896710697739272306),(352,10551893412126692392967),(353,8670956105778502721650),(354,117657945636953),(355,8670960626972531286130),(356,118209782366361),(357,114856586921469712085499963),(358,12483739706),(359,532377691032703401500782886926),(360,86446867058567154368397379),(361,119853277724753),(362,986407080079450226),(363,13577312604387119996975),(364,1099002568590942322),(365,71031291772857637833588850),(366,842274297670066290),(368,1099002566443196530),(369,846779546565165170),(371,100953275899579284265820174),(372,842274297670320242),(373,1753203),(374,986406527370879090),(375,71032472544640484764606578),(376,85770296361021),(383,8670816494190054449266),(384,124257096343666),(385,942158),(389,1017931725567844466),(393,14630494238),(394,1017933924591100018),(395,846779546565034098),(405,23879015370789649801011222),(409,990912328974811250),(410,842273747041992818),(412,123314123386405014953541657),(416,124259109847154),(417,8670956105778502656114),(421,837712965292777487),(422,1418702609883955260),(423,247614909629780805311978291224),(424,14942159955973048975366),(425,1917155),(426,34155733468823776722993184),(430,1364634672860545038),(438,968375087236817043),(443,942176),(448,13356005721448725102666),(449,86441553765684210439553055),(460,1022419930287661190),(461,100953939450947229094297614),(463,842272098311438490),(477,14362787926),(483,14206428078128464511811598),(497,2398346971400487747601),(506,15089887040847405711394),(508,3514655),(509,3547451),(510,309519165923766794971811274812),(515,3449113),(520,3383583),(525,3547423),(531,100059182391311),(532,19647258394225192691089440),(535,10551893420373096783894),(537,3481903),(539,3547439),(540,109413085282471),(541,3383611),(543,5608247095404609789983),(544,1059731987518848873676346228762),(545,3121467),(551,3547457),(553,23878683284360327426474001),(554,80273610948638),(555,80273610948710),(558,80273610948720),(559,454634856505781752285016908601761049657410),(564,3481935),(565,3514703),(568,15704965226),(570,111225344855148633803726895),(572,10551947470165694996502),(575,859185698018648258062359674903),(577,1062978719373934731),(582,34156139261156903793066016),(586,3383655),(588,100062068351030),(590,3383659),(591,3416427),(592,842269349062525062),(593,34156139369260889183739936),(598,6442835983),(600,24181431311140196295327758),(602,35365286459720864111280180),(604,123617277192009961460531234),(630,684627416971264024),(636,279803768724178326555694850080),(645,524343),(646,986403780672577675),(682,80273610948672),(684,80273610948686),(686,14315123807345938333762),(688,981864992377716826),(689,80273610948704),(696,11806479192865622130720),(698,98967590600828),(707,13614206068893428342816),(708,1753212),(770,824242854582894622),(773,128651249950798),(810,12322934001327489499206),(811,2629919),(813,14362787964),(815,1292568830941724704),(816,837722313356206107),(817,3383599),(821,6510223390),(823,34156139369251542462447686),(824,1058448728514674830),(826,11806425149669892284448),(827,942144),(829,10551947470165694996494),(830,86441775180659589822799886),(831,11142315338119512449038),(834,1062978716488294539),(836,19647258394216945615552526),(837,3121505),(839,3514721),(841,309514329630138468605683433504),(842,1292586425543950368),(844,3383643),(847,2580767),(849,80273610948732),(852,34154552733070276633559054),(854,10551803340134145040398),(855,3416445),(859,824241204979908742),(861,19647258394225192422604814),(862,3383631),(865,3416411),(871,102258474082319),(872,842274297670213779),(873,3481969),(874,14631010397),(880,15704416362),(883,14020088508102268911676),(886,118211594215559),(888,1053963273782313164),(891,824256600021844102),(893,10551974491763392094230),(895,120410617782426),(898,264946977058585753522872246294),(903,12765709902292852490266),(904,29319845736440270149648410),(906,13577312604388663763017),(910,29319698112917294823981078),(914,309519165923712737481087778833),(920,123615100291544634567647238),(922,1288114707726852118),(924,118761685926023),(925,102816485294234),(927,827009236169938983353821290570),(928,120960977551507),(931,109964518949047),(939,10551947455322220896270),(940,37783211944482009621430304),(943,29319845686869884500394006),(944,12215058456),(948,968382783818088598),(949,37782916796570231252451357),(951,11806479192865622065184),(958,118211594076294),(962,788210208669253766),(963,15906611372),(964,85768417288270),(966,1058470169796755610),(968,1753200),(971,1491008),(972,1491022),(975,1491056),(976,1491040),(978,968374537145409671),(979,1753118),(982,1753270),(983,102265051004955),(984,102265051283483),(987,119861130215514),(990,1490974),(991,1491068),(992,12322934001327489499150),(993,4295352335),(995,842269349196808334),(996,85769423954013),(1000,12322906976431257542670),(1007,12987016787981905813536),(1010,1053963273782313099),(1011,968389380955103382),(1016,118207567413331),(1017,13577312604388730609711),(1018,309519165923789313519502458912),(1032,309519165923789306371401580573),(1033,1012654900665982928595003260938),(1035,1058466323049701515),(1038,828762948696866863),(1042,942192),(1045,942110),(1054,111527207249060129654824974),(1055,98967590600800),(1057,15348200029416728420384),(1058,11806425149670160719904),(1070,126039150752886889338339354),(1072,15237960914989107077151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561600,get4 s2561600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xbe427a80fd06a9 0x92412382d50306 0x179c15d85e10b8a 0x17941c085ea81fb) (w 0x106c15d824d05a2 0x1954233849f08da 0x91c2f382490bc2 0x41207ec5db01fa)) (q (w 0x982082c24b0492 0xc5a033c0670652 0x412125c2270152 0x17ac15380f90652) (w 0x171416480290bc2 0x6ec2f380fd0bbe 0x19a07cc28f0b2a 0x1954153832901d6))) (q (q (w 0x91c01485e10bd6 0x179c07e85df0492 0x3e42ee828f0b2a 0xa24158847c80cf) (w 0x3f42ef8249048e 0x179c2ed80670b5e 0x8ac05540678a6e 0x19c1e685e28157)) (q (w 0x85c0a0827080cf 0x3e619f86f081d7 0x2d602980b501b9 0x1fe033807f1025) (w 0x902005c1410015 0x1f410740fd8cae 0x42435b80e9023a 0x155411982c909da)))) (q (q (q (w 0x2e4054839908aa 0x2c0dd80bd0182 0xb8c11382390476 0x2f632f80dc8173) (w 0x57c0ab82570215 0xc7c3a080c6820b 0x11543c28184818f 0x4c2084c04b0ab2)) (q (w 0x3a085c671027a 0x56c09e87c70e76 0x18b415582f0801f 0x19ac0f5411d844e) (w 0x4f619487108263 0x432005c2170015 0x5c02280f70616 0x1161e983cd07aa))) (q (q (w 0x17ec2a482a909c5 0x187409e865082bf 0xbe415981b10c52 0x33c17a82f70152) (w 0x20943cf8027012e 0x30c062845c804f 0xf041d981c2827b 0x194400a82310eb2)) (q (w 0x70413f80c70646 0x15ac00682f305f2 0x1dc03a806f0c6a 0x18a407280c30b7e) (w 0x19c2a480bb0a4e 0xf3418a83530f22 0xa12006c79f0c86 0x343c8879f104a))))) (q (q (q (q (w 0x90409c806a801b 0x5622783fb0486 0x1ae31482c504c5 0x1be37d869f0155) (w 0xd4203ac08d05e5 0x19c2ae407780ce 0x2ae03384b4811b 0x1cc205dc06708bd)) (q (w 0x19c0a540c780ce 0xce033803281cb 0x6aa09cc06704f5 0x19c01b414b80ce) (w 0x6ae0338338806f 0xd3a002c0670009 0x19c15241eb80ce 0x5a603381688457))) (q (q (w 0x1cd201dc0670075 0x72412a854900fa 0xd4c0ba8027021e 0x92c10140278f3e) (w 0xb8415983c10622 0x9c3cf832904a6 0x121434c848f0836 0x19440b384870d5e)) (q (w 0x10c3cf40278f22 0x2e419a4027804e 0xf1c11e814700cf 0x45c08a807d01a2) (w 0xba414d826b0246 0x10c07981f905ba 0x3f205cc5d501d2 0x25c068842f044e)))) (q (q (q (w 0x4ac21c40fd80fa 0x3f40fb82f50dee 0x3cc07482210172 0x1e7c02181bb0baa) (w 0x37205cc5490bf6 0x3a622380a90822 0x1bfc04b8091023d 0x24600681b104b2)) (q (w 0x121405280cb0689 0x38420a8411080e 0x3c40fd80830222 0x6ec04b81f68107) (w 0x20c0c18500814b 0x24405480c10a4e 0xb5417c86290baa 0x6c437680a50b4e))) (q (q (w 0xc8c0af40838a92 0x4f4190831d04ee 0x20e0d886290106 0x14043cf81bb0591) (w 0xbe401340918172 0x187431480ed0122 0x12400b40278106 0x17607a805c8093)) (q (w 0x1764273804d0a99 0x134c3b584ca809b 0x79c03287ac8107 0x2961e980168123) (w 0x19205cc1b10639 0xf343234065837e 0x8140b081ee8197 0x1da40da81f50046)))))) (q (q (q (q (q (w 0x1efc04b87a5025a 0xd740c340e1800e 0x20f41d7836b06d2 0x3bc0c2802881db) (w 0x10442a680dd0096 0x5dc0548241088e 0x55c17f8335044e 0x2a402640f18bb2)) (q (w 0x6ec08d823b073e 0x512026c22701e6 0xf8c27340f583b6 0x13407a81f100fa) (w 0x3cc2ec81bb044e 0xb7406881f0809b 0x5b432840f58376 0x51c07985d90bfe))) (q (q (w 0x13407a82e303f2 0x8540ec8106809b 0x90c0ca80ef06a6 0x104431086c3088e) (w 0x36c0c6803d0826 0xcd404e80a90d46 0x3d403e824f044e 0x17640dd82dd03e2)) (q (w 0x8540ec403d809a 0x4b40aa877d0c42 0x21434c82690c22 0x904107844700fa) (w 0x87c19a82270152 0x15d4282814f01e2 0x7e41008207040a 0x1342ec81bb007a)))) (q (q (q (w 0x153201ec54d0bfe 0x3ca01ec03d02e6 0x754053404d82fa 0xa9c01540858412) (w 0x29e1cb84a2813b 0x3be19486950cf5 0x6a078c15d0905 0x9140e281cd04de)) (q (w 0x6e22384850486 0xa7a07ec0810075 0x16b2088c39b05a6 0x5e208dc5cb016e) (w 0x50c0b8411f8506 0x3ca095c1910326 0x1f4220413d8316 0x5160a780f28287))) (q (q (w 0x3ca0a7c2290485 0x7a41a0400f801e 0x57e330861282ab 0x6220b0c00d08b9) (w 0x61a0b6c1030202 0xeba0b7c18902de 0xd1a00dc2a70036 0x8aa0b8c2a30662)) (q (w 0x7f41fa81738356 0x1134122417982e2 0x13c0d280bd00ba 0x53c254801a80bb) (w 0xc8c0b4401b888e 0x149c3d881d70d5a 0xa9c2b58635001a 0x3da006c0570056))))) (q (q (q (q (w 0x15aa05ec10d021e 0x4aa050c1010142 0x4b43d281f5036a 0x1f940864101812e) (w 0x74080410d820e 0xbe419182c6821f 0x1102095c1c50fbe 0x4a40f7414f87f2)) (q (w 0x4a60f881f5036a 0xde21b816d006d 0x18b4314822d04e5 0x16dc2f8815f09ba) (w 0x31c03f82c082bf 0xa042d8407f8166 0xd1c34582ca818f 0x5f6100836c82d3))) (q (q (w 0x16ea04ac095025d 0x99c132412f879a 0xec17a81eb030b 0x50e34781428317) (w 0x64615387df0062 0x32c1168329104a 0x32e181812f016e 0x11e40e7807d0fe1)) (q (w 0x18620d5c4110d32 0x37a065c0cb079a 0x1af4247841b05ce 0x38c26941b5890a) (w 0x38e2df87df090a 0x9dc03e81530251 0xf7c1a5829d01be 0x106c35e80e30382)))) (q (q (q (w 0xca43ef848f090a 0x3b2071c5bf0b86 0x16c43678129833a 0x38c02d41538b7e) (w 0x16c4063815301e6 0xe54044405b8b76 0x1b4c234838f053e 0x19f4258841704ee)) (q (w 0x5240ae819b016e 0x226323865101c2 0xca40368487068d 0x25415b8089045a) (w 0x5240ae80c88113 0x12c22481010ede 0x17fc11681e100da 0x22604a80890bf6))) (q (q (w 0xa9c0ce80ed0035 0x784219816d0ca2 0xe0c02b84170822 0x1dbc036844881c7) (w 0x17ec0ce85ff045a 0x22604480f301c6 0x16600b80590b11 0x16e065805b0112)) (q (w 0x29c1a3836701ad 0x31c2de85c30652 0x2262dd85b10b7e 0x105c15984690e7d) (w 0x62a063c47901f6 0x71417c80c700fa 0x18f416f81ab090a 0x14c02a80e10ae6))))))) (q (q (q (q (q (q (w 0x8bc2588325064e 0x193410a8651054e 0x11fc38240c7816e 0x64405b864902c6) (w 0x2dc063822d0652 0x432040b78112 0x11a40b7839b06de 0xe0c02b84170866)) (q (w 0x2240ef80b701e6 0x6a40e381ae8003 0x106c1fd857108f2 0x131c0d181a1089e) (w 0x8b430586e704da 0x17ec2f985ff0432 0x2240ef80010bf2 0x32c02d808900b2))) (q (q (w 0x53434285608003 0xfac0ca81f9072a 0x113c357876f0ae2 0x8b43ef848f090e) (w 0x8b414984da80b3 0x18c07e84fa80b7 0xb3c0da81dd038a 0x157c02d807d01b2)) (q (w 0x226059861d0c2a 0x106c35e807f0271 0x71427d848f090a 0x2cc04482f9060e) (w 0xdf430e86150abe 0x2ec3d2818480ff 0xbcc12d846b03ba 0x16c03e82f50882)))) (q (q (q (w 0xcc4116837d0c2a 0x17bc04a8059065e 0x50c38e405b8c42 0x1fc02d82f9038a) (w 0xcc411682d30c32 0x187404a8059065e 0x1da202cc6210bde 0x25c09681010046)) (q (w 0x25402c80350ac2 0xd602b81288047 0x3cc2da80230091 0xb4c2f7861d006a) (w 0x74405540238c32 0x111c1f382af0ae2 0x105c20886af0da6 0x8b406f81b50826))) (q (q (w 0x12541bf837080b3 0x19bc25984a9002a 0xdd412e8715024a 0x52c03b808d0856) (w 0x12340d081a3006a 0x7aa00ac0af0166 0x6d42548081055e 0x18417c86bd00b2)) (q (w 0xb7c02a825f0222 0x24c0bc84fa806b 0x83c208814f090a 0x8b430a855f01b6) (w 0x81c133874680b3 0xec17a84fb03d6 0x1a3c02981c505f2 0x1f40a7844101ba))))) (q (q (q (q (w 0x68401a801500b2 0xcc4197848d0346 0x18841168169072e 0x18742da81df05be) (w 0x157c30a82d30bde 0x28c011861b0c32 0x60af80cb0002 0x1b4421401583ce)) (q (w 0x1e7c3df822d0652 0x5409382cd0f32 0x600087a10002 0xa9c323872509bd) (w 0x115c0e586e1104a 0x9440bd83cd0012 0x5602784de8013 0x260008009025d))) (q (q (w 0x1f7c059828d04f9 0x37433f87c108c6 0x198c35e8005091e 0x67400d80370822) (w 0x159400480f300ae 0xc341e688250c5e 0xc0c1758001025e 0xbe416a810c8013)) (q (w 0x6c43af871d0646 0x6c41a5809c8037 0x16ec2df83d3002e 0x190c00a809c8047) (w 0xadc01540358362 0xae00480010362 0x64a01dc2b50211 0x6e407b82ed03da)))) (q (q (q (w 0xcfc04b803b06a6 0x25418e82590dfe 0x14e02581b1007e 0x139c07883950105) (w 0x43c084803b056e 0x6c153852680b3 0x11403e80bf00de 0x6b405481b10efa)) (q (w 0x1f9a00dc35301ee 0x6c16a809707ba 0x14c02c835305b2 0x25401a802b009e) (w 0x400480230362 0x2a41a682108037 0x6f418e81ad0782 0x5406a4023820e))) (q (q (w 0x5c3c883d3054e 0x2742df40158036 0x15c2dd80a50362 0xcac12d82988037) (w 0x9dc03e80970136 0x6c419082590dfe 0xccc13b821c8057 0x4fc17b833704b6)) (q (w 0x3405f81610522 0x2a406e841708d2 0x25401f809d0056 0x3600d80570362) (w 0x15c06a82a70f21 0x54079800d002e 0x7ca006c0010012 0x37c2ac8413056a)))))) (q (q (q (q (q (w 0x2e403e80970646 0x5605487af04b2 0x15640ca813301e5 0x111c04b8243108a) (w 0x5406e8411029e 0x16c42ff822d0bf6 0xcc15a85f8802b 0x14c04b80f30ab2)) (q (w 0x17cc05487af04b2 0x6e2ff80950b62 0xadc03e87890ebd 0x6c4087877d0076) (w 0x110c1084035812a 0xf040d6832307d2 0x182c16c81070046 0xee2ff81b106a6))) (q (q (w 0x70c37683dd03e9 0x1f40d6877d05e6 0xfe421d80db0422 0x3cc4228181088e) (w 0x5400d803b006a 0x2542fd85ff045a 0x17dc05285b10362 0x260008009001a)) (q (w 0x47c3c3400d86ee 0x4cc07881d7067e 0x6c40878563056a 0x9b40d284dc802b) (w 0xd4c14580230646 0x2540d88629002a 0x16dc316822d007e 0xac0748844802b)))) (q (q (q (w 0x8b400a80f3095a 0x17c42db80950c5a 0x3431280a50c52 0x242004c0010012) (w 0x36004800104a2 0x561a4816705a5 0x3ca00dc2bf00e9 0x4b4079402382b6)) (q (w 0xd60ac80f28057 0x3ca01dc17f0535 0x1e94079403f8ce2 0x16e17780f2808b) (w 0x3ca030c17f02e9 0x10c079406d813e 0x1be0c680f28087 0x3ca03ac13501e5))) (q (q (w 0x1284079407785b6 0x20608580f280ff 0x3ca041c11d01e5 0x14c079405980b2) (w 0x22608080f280a7 0x1c200dc3070035 0x2b2038c54d045a 0x2360e68397046a)) (q (w 0x362c9800d0a61 0x164c29880510001 0x36012800c8003 0x19dc00680091055) (w 0x60128000801b 0x6c404e804f00b1 0x17541e98017012a 0x17442e685c70a6a))))) (q (q (q (q (w 0x1df2012c00d0002 0x1f4242808910c2 0x3bc01887df0096 0x9402485cb0652) (w 0x171c2e685d90542 0x42d685d50a6a 0x113c0384025801a 0x14cc3d3812b091e)) (q (w 0x14fc09885490a72 0x9400680010012 0xc60d8809c804b 0x5c2ec80ef0b96) (w 0x173415087c301aa 0x16b42ea85350b8e 0x4aa024c00d004a 0x1a4c226853d0d1e))) (q (q (w 0x6742a687a70ede 0x14e42a4853f054e 0x402480090a66 0x12c2012c025001a) (w 0x171c08d85cb04f2 0xac15e81f48093 0x14c05f855500f2 0x17342e381b1013a)) (q (w 0x482027c009012a 0x172c19480a706d2 0x4641e98017009e 0xa842e883530bb2) (w 0x17542e385cd0ba6 0x401280090b5a 0x1c94266404f801a 0x14fc2a382a70a9a)))) (q (q (q (w 0x14cc29a85390a92 0x5a027c025009e 0x1f0c06a80490062 0x171c2e685d30542) (w 0x401280090baa 0x1532000c04f001a 0x152429f85470066 0x429985410a6a)) (q (w 0x7d2000c025009e 0x2004c08f0056 0x5c40b9400181fe 0x5e1058000801b) (w 0x9600082510099 0x3c03b801d0f59 0x1eb200ec001008e 0x74061814900b6))) (q (q (w 0x760008025008e 0x1d40bb800b0291 0x94417183350586 0x8c00e8047009a) (w 0x55c000401d8002 0x8e0118000804b 0x2018c1d30001 0x30c0004033818a)) (q (w 0x1260608000808f 0x2027c21b0001 0x88c0004053843e 0x16e112800080b3) (w 0x2038c1bb0001 0xd40004075828a 0x1de11d8000806b 0x203cc6d10001)))))))) (q (q (q (q (q (q (w 0x9a4000408984a6 0xee01d80008123 0x2049c78d0001 0x6dc00040978a1a) (w 0x27600b80e48137 0x201fc03f0001 0xb8c000409f902e 0x29617480008147)) (q (w 0x2053c2ff0001 0x18400040ab8586 0x2b619a800080c3 0x2036c06d0001) (w 0x17c00040af833e 0x10e021800080bf 0x2008c0170021 0x1bc00040178052))) (q (q (w 0x1be0a080008053 0x2059c0cd0001 0x33c000401f803e 0x2ee0688000816f) (w 0x2016c02d0001 0xd0c00040218042 0x1360268000817f 0x2039c0730001)) (q (w 0x85c000407f80fe 0x30e07580008183 0x2005c00b0001 0x414000406780ce) (w 0x2060408000818b 0x2007c00f0001 0x10400040838106 0xf601e80008083)))) (q (q (q (w 0x2013c0270001 0x13c0dc400181ea 0xd4c01a87ad01ee 0x21201ac1e7003a) (w 0x34c14c81ef04ea 0x3e40e081a700ee 0x1bfc003809900f6 0x1640dc82590172)) (q (w 0xf6416a40078362 0x55400380330062 0x19407b82d90572 0xd40f3801d06a6) (w 0x63c05940078f5a 0x5f41754035840a 0x30c03f831504e2 0xd400e835300ea))) (q (q (w 0x11422b404f800e 0xa402382eb079a 0x11e003804f00b6 0x16411388110c8d) (w 0x7e402e84de80b3 0x148c02c803300da 0xc0c37085d10a8a 0x74023801f079a)) (q (w 0x13c01a805f0086 0x4f2023c377000e 0x44c0bb802b0042 0x28c1808029047a) (w 0x17c0238071062a 0x741a98035009e 0x2403f401d800e 0xd4103805f00f2))))) (q (q (q (q (w 0x1c00e80e700d2 0x260b2809c800f 0x37c054804b001d 0x774167400f81b6) (w 0x1f405480d9015e 0x204376803e803b 0x374188804b0566 0x106c34c800f003a)) (q (w 0xca41a3848f090a 0x1e643df8127054e 0x79c026879f0f5a 0x2c4004400f800e) (w 0x1f44387838500aa 0x1af434c849d016a 0x1fd424784850836 0xe5c13c8329068e))) (q (q (w 0x11c43df8127054e 0x1ef4007879f0f32 0x263d080ff000e 0x3e03a80c300fd) (w 0x5ac34c83b5061d 0x1fd43ef823f090a 0x191c2e882790652 0xf3418186e10c32)) (q (w 0x94402680070086 0x7607f83770012 0x90c010c04b0191 0x4ec29e85cb01ba) (w 0x123c243844f0836 0x2a411386d50fbe 0x28c033803d0026 0x1c400b8023015e)))) (q (q (q (w 0x217442140298086 0x19c05482270daa 0xacc00780ad0146 0xd4c0398089012a) (w 0x10c00b80070052 0x1d5a007c009003a 0x112420982430042 0x4c05482270276)) (q (w 0x2bc0518067007a 0x4e02180710046 0x20c056802d07f9 0x11415980750226) (w 0x22441f803d012a 0xd4c313809b00e6 0x14fc30985cd0026 0x1c401a8007001e))) (q (q (w 0x2400e8043002e 0x443db400781fe 0x154a004c3bb0cb6 0x1ce2007c1030142) (w 0xa5c0e082870632 0x2c0a880250126 0x1040a4806f0182 0x79c003806104a2)) (q (w 0x234354401385d6 0xf9200ec19d0d76 0xab400183c3065e 0x8dc16b82af003a) (w 0xdc24784b3098e 0x18bc3238625072e 0x15c37083cd0aca 0x19dc181819d03be)))))) (q (q (q (q (q (w 0x2094009800703ce 0x51c02940039056 0x7c344802f044e 0x12e4120401380fa) (w 0x340cb819902f2 0x18d200ec447090a 0x7e1ac835b0fe6 0x2ca001c0ff0005)) (q (w 0x2a405b4021840e 0x1c21780dd00fa 0x1c02b8003002e 0x1732011c003002e) (w 0x7ec2cb4025887e 0x14006402989ee 0x1e643df87a10ec2 0x11343478447033a))) (q (q (w 0x3c00f87bd0cea 0x111c22586630da6 0x39c00387970cea 0x3b2002c003004e) (w 0x78c3d085a30932 0xc013819d00ae 0x14c2006c029000e 0x1e5c00684eb03f6)) (q (w 0x163d680e7000a 0x9c09581b30b95 0x104424283d30b92 0x14d42e685d10046) (w 0x14001803d002e 0x51c033400d81ce 0x454091823d0312 0xec0528001022e)))) (q (q (q (w 0x2ea007c0070006 0x62409180910016 0x89c05180a7028e 0x111c00781f90482) (w 0x8c20b84110866 0x1c001801700ae 0xbec00c85488017 0x7e0038003002e)) (q (w 0xc8c18982f9058d 0x14ec01384f90032 0xc00b8007003e 0x10a200cc53f09d6) (w 0x8f40ce8067028e 0x45409182270a92 0xec0528001022e 0x34005801903f2))) (q (q (w 0x14003800301ce 0xbe414c85ca8017 0x4dc1a487d104b6 0x11d2006c003000e) (w 0x1c10980270b0e 0xa8400640198006 0x5c0038057001b 0x121420b84690006)) (q (w 0x172200fc0230822 0x17342e9801f004a 0x39c002800b000e 0x7e409180a4803f) (w 0x1c0ce8675030e 0x342e940258006 0x1c02b800b0b9a 0x105c2348003002e))))) (q (q (q (q (w 0x39c0118411090a 0x94013400d800a 0x5c0038057001a 0x111c20b84330006) (w 0x1407380230822 0x4c02480b6801b 0x1ac00a801d0f92 0x140416286290c6a)) (q (w 0x340b68485007a 0x1044223801f004a 0x15c01184170866 0x140738003002e) (w 0x89c000400d800e 0x9c00c81ff03f2 0xc00b80070426 0x1e9c29f8003007a))) (q (q (w 0x2c073800d0a6a 0x27c05e4005800a 0x140c181b10036 0x522005c7ad0006) (w 0x1c40028063011e 0x2c05580bf0006 0x7943cc400b8006 0xc01380070a16)) (q (w 0x168c24c8128801b 0x342c98597084e 0x1c00180270f42 0x2e00580090f7a) (w 0x45c08a80670479 0x23c05d881d018a 0x18c10380210116 0xc0388005000e)))) (q (q (q (w 0xeea005c0ff0016 0x3603e808704b2 0x43404b8295067d 0x6c400d80f70062) (w 0xc0aa80050306 0x1e62009c3530f5a 0x83412d82770656 0x1c00283070532)) (q (w 0x12400687ad0006 0x3600580030026 0x36006800300a1 0xc013819d0071) (w 0x340048797000e 0x3a004c7bd0016 0x10cc02b8005040e 0x1c00b8023082e))) (q (q (w 0x1332005c0090006 0x89c003814708a6 0xcc008853c800f 0x14ec01e8007015a) (w 0x81c16486050002 0x5c038800500c6 0x2400585350006 0x1fe)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h55 h59 h72 h79 h95 h97 h103 h112 h115 h120 h124 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2561600 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z1424 124),Z3395,Z4114⟩,⟨Z517,Z1887,Z3741,Z517⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2247 u60 60),(R Z3936 u120 120),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1132,(R (R Z2721 u55 55) u61 61),Z4024,Z1132⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1496 u95 95) u125 125),Z3493,(R Z4132 u126 126)⟩,⟨Z575,(R (R Z1984 u47 47) u55 55),Z3808,Z575⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2328 u111 111) u125 125),Z3954,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1197,Z2776,Z4043,Z1197⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1629 u31 31) u64 64),Z3595,(R Z4153 u115 115)⟩,⟨Z654,Z2106,Z3874,Z654⟩,⟨(R u82 Z1000 82),Z2450,(R Z3973 u79 79),(R u82 Z1000 82)⟩,⟨Z1282,Z2965,Z4062,Z1282⟩⟩,⟨⟨(R u1 Z408 1),Z1770,Z3668,(R u1 Z408 1)⟩,⟨Z778,(R u59 Z2173 59),(R Z3913 u72 72),Z778⟩,⟨Z1074,(R u98 (R u82 Z2583 82) 98),Z3998,Z1074⟩,⟨(R u59 Z1345 59),(R u124 (R Z3121 u123 123) 124),(R Z4085 u112 112),(R u59 Z1345 59)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u124 Z1440 124),Z3439,(R Z4118 u115 115)⟩,⟨Z536,(R (R Z1901 u97 97) u103 103),Z3761,Z536⟩,⟨(R u82 (R u65 Z859 65) 82),(R u124 Z2265 124),Z3941,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2745,Z4029,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),Z1502,Z3500,(R (R Z4137 u112 112) u120 120)⟩,⟨Z618,Z2020,Z3826,Z618⟩,⟨Z948,Z2332,Z3958,Z948⟩,⟨(R (R (R Z1233 u72 72) u96 96) u120 120),(R (R Z2880 u55 55) u64 64),Z4047,(R (R (R Z1233 u72 72) u96 96) u120 120)⟩⟩,⟨⟨Z244,(R u34 (R u1 Z1666 1) 34),Z3615,(R Z4158 u120 120)⟩,⟨Z680,(R u34 Z2119 34),Z3881,Z680⟩,⟨Z1038,(R (R Z2460 u47 47) u64 64),(R (R Z3977 u79 79) u120 120),Z1038⟩,⟨(R u18 Z1293 18),(R u124 Z2995 124),(R Z4068 u96 96),(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1801 34),Z3684,(R u1 Z421 1)⟩,⟨Z783,(R u59 Z2186 59),Z3918,Z783⟩,⟨(R u18 Z1088 18),(R u59 Z2602 59),Z4007,(R u18 Z1088 18)⟩,⟨Z1369,(R (R Z3200 u61 61) u64 64),Z4097,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1470 u31 31) u61 61),Z3460,(R Z4123 u126 126)⟩,⟨Z547,(R u34 Z1918 34),Z3773,Z547⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2299 u47 47) u61 61),Z3945,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2751 u125 125),Z4034,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z195 1),Z1510,Z3536,(R Z4142 u115 115)⟩,⟨Z631,Z2031,Z3831,Z631⟩,⟨(R Z967 u115 115),Z2343,(R Z3964 u79 79),(R Z967 u115 115)⟩,⟨Z1262,Z2912,(R Z4053 u103 103),Z1262⟩⟩,⟨⟨Z310,(R u98 Z1735 98),Z3620,(R (R Z4164 u120 120) u126 126)⟩,⟨Z707,(R u34 Z2137 34),(R Z3901 u72 72),Z707⟩,⟨Z1052,Z2513,Z3984,Z1052⟩,⟨(R u18 Z1303 18),(R u63 (R u59 Z3031 59) 63),(R (R Z4073 u96 96) u115 115),(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1827 98),Z3703,(R u65 Z446 65)⟩,⟨Z787,(R (R Z2217 u111 111) u123 123),Z3923,Z787⟩,⟨(R u82 Z1103 82),(R Z2617 u55 55),Z4012,(R u82 Z1103 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3325,(R (R Z4105 u103 103) u112 112),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1481,Z3465,(R Z4127 u115 115)⟩,⟨(R Z559 u79 79),(R u98 Z1948 98),Z3794,(R Z559 u79 79)⟩,⟨(R u82 Z909 82),Z2320,Z3950,(R u82 Z909 82)⟩,⟨Z1187,Z2761,Z4039,Z1187⟩⟩,⟨⟨(R u1 Z213 1),Z1532,Z3553,Z4147⟩,⟨Z650,Z2093,Z3861,Z650⟩,⟨(R u18 Z981 18),(R (R Z2376 u112 112) u126 126),(R (R Z3969 u79 79) u103 103),(R u18 Z981 18)⟩,⟨Z1273,(R (R Z2959 u123 123) u125 125),Z4058,Z1273⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3639,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z735,(R u98 Z2154 98),(R Z3907 u72 72),Z735⟩,⟨Z1063,(R u34 (R u18 Z2557 18) 34),(R Z3994 u103 103),Z1063⟩,⟨(R u82 Z1323 82),(R u128 (R u124 Z3109 124) 128),(R (R Z4078 u96 96) u126 126),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z452 65),Z1866,Z3733,(R u65 Z452 65)⟩,⟨Z794,Z2223,Z3929,Z794⟩,⟨(R u82 Z1115 82),(R u124 Z2693 124),Z4018,(R u82 Z1115 82)⟩,⟨Z1394,Z3337,(R Z4109 u103 103),Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1428,Z3397,(R Z4115 u112 112)⟩,⟨Z518,Z1888,Z3756,Z518⟩,⟨(R u18 (R u1 Z836 1) 18),(R u124 Z2252 124),Z3937,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2722 u55 55) u61 61),(R Z4025 u112 112),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1497 u95 95) u125 125),Z3495,(R Z4134 u112 112)⟩,⟨Z587,Z2013,Z3809,Z587⟩,⟨Z917,Z2329,(R Z3955 u115 115),Z917⟩,⟨Z1200,Z2789,(R Z4044 u115 115),Z1200⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1630 u31 31) u64 64),Z3596,(R (R Z4154 u115 115) u120 120)⟩,⟨Z663,Z2109,Z3875,Z663⟩,⟨(R u82 Z1007 82),(R (R Z2456 u47 47) u64 64),(R Z3974 u79 79),(R u82 Z1007 82)⟩,⟨Z1285,Z2971,(R Z4064 u126 126),Z1285⟩⟩,⟨⟨(R u1 Z411 1),Z1781,Z3670,(R u1 Z411 1)⟩,⟨Z780,(R u59 Z2178 59),(R (R Z3914 u72 72) u120 120),Z780⟩,⟨(R u18 Z1077 18),(R u98 (R u82 Z2586 82) 98),(R Z4000 u112 112),(R u18 Z1077 18)⟩,⟨(R u59 Z1350 59),Z3197,(R Z4091 u115 115),(R u59 Z1350 59)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1447,Z3451,Z4119⟩,⟨Z541,Z1905,Z3762,Z541⟩,⟨(R u82 (R u65 Z862 65) 82),(R u124 Z2269 124),Z3942,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1176 u95 95),(R (R Z2747 u119 119) u125 125),(R Z4030 u120 120),(R Z1176 u95 95)⟩⟩,⟨⟨(R Z164 u2 2),Z1503,Z3505,(R Z4138 u112 112)⟩,⟨Z621,Z2021,Z3827,Z621⟩,⟨Z951,Z2333,(R Z3960 u126 126),Z951⟩,⟨(R (R (R Z1234 u72 72) u96 96) u120 120),(R (R Z2881 u55 55) u64 64),(R Z4049 u126 126),(R (R (R Z1234 u72 72) u96 96) u120 120)⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1668 1) 34),Z3617,Z4159⟩,⟨Z690,(R u34 Z2125 34),(R Z3896 u72 72),Z690⟩,⟨Z1044,(R Z2461 u64 64),(R Z3978 u79 79),Z1044⟩,⟨(R u18 Z1297 18),(R Z3016 u126 126),(R Z4069 u96 96),(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1810 34),Z3686,(R u1 Z423 1)⟩,⟨Z784,(R u59 Z2190 59),(R Z3919 u79 79),Z784⟩,⟨(R u18 Z1089 18),(R u59 Z2603 59),(R Z4009 u120 120),(R u18 Z1089 18)⟩,⟨Z1370,(R (R Z3201 u61 61) u64 64),(R Z4101 u126 126),Z1370⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1471 u31 31) u61 61),Z3462,(R Z4124 u112 112)⟩,⟨Z548,(R u34 Z1922 34),Z3774,Z548⟩,⟨(R u82 Z902 82),(R (R Z2300 u47 47) u61 61),(R Z3946 u96 96),(R u82 Z902 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2752 u119 119) u125 125),(R Z4035 u96 96),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z205 1),Z1513,Z3540,Z4144⟩,⟨Z632,Z2064,Z3832,Z632⟩,⟨(R u18 Z971 18),Z2345,(R Z3965 u79 79),(R u18 Z971 18)⟩,⟨Z1264,(R u59 Z2916 59),Z4054,Z1264⟩⟩,⟨⟨Z315,(R u98 Z1736 98),Z3632,(R Z4166 u126 126)⟩,⟨Z713,(R u98 Z2145 98),(R Z3902 u72 72),Z713⟩,⟨Z1053,(R (R Z2537 u97 97) u115 115),(R Z3987 u96 96),Z1053⟩,⟨(R u82 Z1316 82),(R u63 (R u59 Z3035 59) 63),(R Z4074 u96 96),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1828 98),Z3725,(R u65 Z447 65)⟩,⟨Z790,(R (R Z2219 u111 111) u123 123),(R Z3925 u96 96),Z790⟩,⟨(R u82 Z1107 82),Z2647,(R Z4015 u126 126),(R u82 Z1107 82)⟩,⟨(R Z1391 u123 123),Z3327,(R Z4106 u103 103),(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1490,Z3467,Z4128⟩,⟨(R Z560 u79 79),(R (R Z1979 u47 47) u55 55),Z3800,(R Z560 u79 79)⟩,⟨(R u82 Z910 82),(R (R Z2323 u111 111) u125 125),Z3951,(R u82 Z910 82)⟩,⟨Z1190,Z2762,Z4040,Z1190⟩⟩,⟨⟨(R u65 Z226 65),Z1534,Z3589,Z4148⟩,⟨Z651,Z2096,Z3866,Z651⟩,⟨(R u18 Z985 18),(R (R Z2378 u112 112) u126 126),(R Z3970 u79 79),(R u18 Z985 18)⟩,⟨Z1274,(R (R Z2960 u123 123) u125 125),(R Z4059 u115 115),Z1274⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z1746,Z3641,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z2160 98),(R Z3908 u72 72),(R (R Z747 u31 31) u47 47)⟩,⟨Z1064,(R u34 (R u18 Z2560 18) 34),Z3995,Z1064⟩,⟨(R u82 Z1325 82),(R u128 (R u124 Z3110 124) 128),(R Z4079 u103 103),(R u82 Z1325 82)⟩⟩,⟨⟨(R Z510 u66 66),Z1874,Z3735,(R Z510 u66 66)⟩,⟨Z795,Z2230,Z3930,Z795⟩,⟨(R u82 Z1119 82),(R (R Z2696 u115 115) u120 120),(R Z4019 u96 96),(R u82 Z1119 82)⟩,⟨Z1400,Z3339,(R (R Z4110 u103 103) u120 120),Z1400⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u124 Z1429 124),Z3422,Z4116⟩,⟨Z519,Z1898,Z3758,Z519⟩,⟨(R u18 (R u1 Z838 1) 18),(R u124 Z2257 124),(R Z3939 u126 126),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2724 u55 55) u61 61),Z4027,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1499 u95 95) u125 125),Z3496,(R (R Z4135 u112 112) u115 115)⟩,⟨Z588,Z2016,Z3816,Z588⟩,⟨Z938,Z2330,Z3956,Z938⟩,⟨Z1202,(R (R Z2805 u120 120) u126 126),Z4045,Z1202⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1631 u31 31) u64 64),Z3613,(R Z4155 u115 115)⟩,⟨Z664,(R Z2112 u97 97),Z3878,Z664⟩,⟨Z1021,(R (R Z2458 u47 47) u64 64),(R (R Z3975 u79 79) u115 115),Z1021⟩,⟨Z1286,(R Z2989 u60 60),(R Z4065 u96 96),Z1286⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R Z1795 u97 97) u103 103) u115 115),Z3680,(R u1 Z417 1)⟩,⟨Z781,(R u59 Z2180 59),(R Z3915 u72 72),Z781⟩,⟨(R u18 Z1081 18),(R u98 (R u82 Z2587 82) 98),(R Z4005 u115 115),(R u18 Z1081 18)⟩,⟨(R u59 Z1351 59),(R (R Z3198 u61 61) u64 64),Z4093,(R u59 Z1351 59)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1455,Z3452,(R Z4120 u120 120)⟩,⟨Z542,(R u34 Z1910 34),Z3763,Z542⟩,⟨(R u82 (R u65 Z864 65) 82),Z2276,Z3943,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2748 u119 119) u125 125),Z4031,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z189 u66 66) u72 72),Z1504,Z3524,(R (R Z4140 u112 112) u126 126)⟩,⟨Z622,Z2025,Z3829,Z622⟩,⟨Z960,Z2339,(R Z3962 u79 79),Z960⟩,⟨Z1235,(R (R Z2883 u55 55) u64 64),(R Z4050 u96 96),Z1235⟩⟩,⟨⟨Z308,(R u34 (R u1 Z1669 1) 34),Z3618,(R Z4161 u126 126)⟩,⟨Z694,(R u34 Z2131 34),(R (R Z3897 u72 72) u79 79),Z694⟩,⟨Z1046,Z2488,(R (R Z3980 u79 79) u126 126),Z1046⟩,⟨(R u18 Z1299 18),(R u63 (R u59 Z3029 59) 63),(R (R Z4070 u96 96) u112 112),(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1811 34),Z3688,(R u1 Z426 1)⟩,⟨Z785,Z2198,Z3921,Z785⟩,⟨(R u18 Z1094 18),(R u59 Z2608 59),(R Z4010 u120 120),(R u18 Z1094 18)⟩,⟨Z1381,Z3317,(R Z4103 u103 103),Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1473 u31 31) u61 61),Z3463,Z4125⟩,⟨Z554,(R u98 Z1936 98),Z3784,Z554⟩,⟨(R u82 Z906 82),(R (R Z2302 u47 47) u61 61),Z3947,(R u82 Z906 82)⟩,⟨Z1182,Z2753,Z4036,Z1182⟩⟩,⟨⟨(R u1 Z207 1),Z1515,Z3542,(R Z4145 u120 120)⟩,⟨Z633,Z2088,Z3848,Z633⟩,⟨(R u18 Z972 18),Z2362,(R (R Z3966 u79 79) u96 96),(R u18 Z972 18)⟩,⟨Z1265,(R u59 Z2926 59),Z4055,Z1265⟩⟩,⟨⟨Z318,(R u98 Z1739 98),Z3633,Z318⟩,⟨Z716,(R u98 Z2148 98),(R (R Z3903 u72 72) u96 96),Z716⟩,⟨Z1057,(R (R Z2538 u97 97) u115 115),(R Z3988 u96 96),Z1057⟩,⟨(R u82 Z1319 82),(R u63 (R u59 Z3036 59) 63),(R (R Z4075 u96 96) u120 120),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1829 98),Z3726,(R u65 Z449 65)⟩,⟨Z792,(R (R Z2221 u111 111) u123 123),Z3926,Z792⟩,⟨(R u82 Z1109 82),Z2653,(R Z4016 u126 126),(R u82 Z1109 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3328,(R Z4107 u103 103),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1494 u95 95),Z3488,(R Z4129 u120 120)⟩,⟨Z565,(R (R Z1982 u47 47) u55 55),Z3801,Z565⟩,⟨(R u82 Z912 82),(R (R Z2325 u111 111) u125 125),(R Z3952 u112 112),(R u82 Z912 82)⟩,⟨Z1191,Z2767,(R Z4041 u112 112),Z1191⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1552 u96 96) u126 126),Z3591,(R Z4151 u126 126)⟩,⟨Z652,Z2102,Z3868,Z652⟩,⟨(R u82 Z997 82),(R (R Z2379 u112 112) u126 126),(R Z3971 u79 79),(R u82 Z997 82)⟩,⟨Z1277,(R (R Z2961 u123 123) u125 125),Z4060,Z1277⟩⟩,⟨⟨Z377,Z1752,Z3642,Z377⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z2161 98),(R (R Z3909 u72 72) u112 112),(R (R Z748 u31 31) u47 47)⟩,⟨Z1065,(R u34 (R u18 Z2561 18) 34),Z3996,Z1065⟩,⟨(R u82 Z1331 82),(R u124 Z3113 124),Z4081,(R u82 Z1331 82)⟩⟩,⟨⟨Z512,Z1877,Z3738,Z512⟩,⟨Z796,Z2236,(R Z3931 u112 112),Z796⟩,⟨(R u82 Z1120 82),Z2700,(R Z4022 u103 103),(R u82 Z1120 82)⟩,⟨Z1406,Z3341,(R Z4111 u103 103),Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z1430 124),Z3434,Z4117⟩,⟨Z531,(R (R Z1900 u97 97) u103 103),Z3759,Z531⟩,⟨(R u18 (R u1 Z840 1) 18),(R u124 Z2259 124),(R Z3940 u79 79),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2733,(R Z4028 u115 115),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z129 65),Z1500,Z3498,(R Z4136 u112 112)⟩,⟨Z617,Z2019,Z3823,Z617⟩,⟨Z941,Z2331,(R Z3957 u120 120),Z941⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),Z2875,(R Z4046 u120 120),(R (R (R Z1232 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1663 1) 34),Z3614,(R (R Z4157 u115 115) u126 126)⟩,⟨(R Z665 u79 79),(R Z2115 u97 97),Z3879,(R Z665 u79 79)⟩,⟨Z1023,(R (R Z2459 u47 47) u64 64),(R Z3976 u79 79),Z1023⟩,⟨(R u18 Z1290 18),(R u124 Z2994 124),(R (R Z4067 u96 96) u103 103),(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z420 1),Z1799,Z3682,(R u1 Z420 1)⟩,⟨Z782,(R u59 Z2184 59),(R (R Z3917 u72 72) u126 126),Z782⟩,⟨(R u18 Z1087 18),(R u59 Z2596 59),(R Z4006 u115 115),(R u18 Z1087 18)⟩,⟨(R u59 Z1361 59),(R (R Z3199 u61 61) u64 64),(R Z4095 u120 120),(R u59 Z1361 59)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1469 u31 31) u61 61),Z3456,Z4121⟩,⟨Z546,(R u34 Z1917 34),Z3764,Z546⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2297 u47 47) u61 61),Z3944,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2750 u119 119) u125 125),(R Z4033 u126 126),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z194,Z1507,Z3525,(R Z4141 u115 115)⟩,⟨Z630,Z2028,Z3830,Z630⟩,⟨(R Z966 u115 115),Z2341,(R Z3963 u79 79),(R Z966 u115 115)⟩,⟨Z1259,(R (R Z2884 u55 55) u64 64),Z4051,Z1259⟩⟩,⟨⟨Z309,(R u34 (R Z1729 u2 2) 34),Z3619,(R Z4162 u120 120)⟩,⟨Z695,(R u34 Z2132 34),(R Z3900 u72 72),Z695⟩,⟨Z1051,Z2499,Z3982,Z1051⟩,⟨(R u18 Z1302 18),(R u63 (R u59 Z3030 59) 63),(R Z4072 u96 96),(R u18 Z1302 18)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1813 34),Z3697,(R u65 Z443 65)⟩,⟨Z786,Z2200,Z3922,Z786⟩,⟨(R u18 Z1095 18),(R u59 Z2614 59),Z4011,(R u18 Z1095 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3318,(R Z4104 u103 103),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1479,Z3464,Z4126⟩,⟨Z558,(R u98 Z1937 98),Z3793,Z558⟩,⟨(R u82 Z907 82),Z2307,(R Z3949 u103 103),(R u82 Z907 82)⟩,⟨Z1184,Z2755,(R Z4038 u103 103),Z1184⟩⟩,⟨⟨(R u1 Z211 1),Z1516,Z3543,(R Z4146 u120 120)⟩,⟨Z634,Z2091,Z3849,Z634⟩,⟨(R u18 Z974 18),Z2364,(R Z3967 u79 79),(R u18 Z974 18)⟩,⟨Z1268,Z2958,(R Z4056 u112 112),Z1268⟩⟩,⟨⟨Z320,(R u98 Z1740 98),Z3637,Z320⟩,⟨Z722,(R u98 Z2151 98),(R (R Z3906 u72 72) u103 103),Z722⟩,⟨Z1058,(R u34 (R u18 Z2551 18) 34),Z3991,Z1058⟩,⟨(R u82 Z1322 82),(R u63 (R u59 Z3037 59) 63),(R Z4076 u96 96),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z450 65),Z1852,Z3729,(R u65 Z450 65)⟩,⟨Z793,(R (R Z2222 u111 111) u123 123),(R Z3928 u103 103),Z793⟩,⟨(R u82 Z1113 82),(R Z2671 u60 60),Z4017,(R u82 Z1113 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3335,(R (R Z4108 u103 103) u115 115),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1495 u95 95) u125 125),Z3489,Z4130⟩,⟨Z574,(R (R Z1983 u47 47) u55 55),Z3803,Z574⟩,⟨(R u82 Z914 82),(R (R Z2326 u111 111) u125 125),Z3953,(R u82 Z914 82)⟩,⟨Z1192,Z2768,Z4042,Z1192⟩⟩,⟨⟨(R u65 Z232 65),Z1620,Z3594,(R Z4152 u126 126)⟩,⟨Z653,Z2103,Z3873,Z653⟩,⟨(R u82 Z998 82),(R (R Z2381 u112 112) u126 126),(R (R Z3972 u79 79) u112 112),(R u82 Z998 82)⟩,⟨Z1280,(R (R Z2964 u123 123) u125 125),(R Z4061 u120 120),Z1280⟩⟩,⟨⟨Z378,Z1765,Z3661,Z378⟩,⟨(R (R Z749 u31 31) u47 47),Z2170,(R (R Z3912 u72 72) u115 115),(R (R Z749 u31 31) u47 47)⟩,⟨Z1069,(R u98 (R u82 Z2577 82) 98),Z3997,Z1069⟩,⟨Z1341,(R u128 (R u124 Z3116 124) 128),Z4083,Z1341⟩⟩,⟨⟨Z513,Z1886,Z3739,Z513⟩,⟨Z797,Z2241,(R Z3934 u115 115),Z797⟩,⟨Z1129,Z2719,Z4023,Z1129⟩,⟨Z1411,Z3357,(R (R Z4113 u103 103) u126 126),Z1411⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
