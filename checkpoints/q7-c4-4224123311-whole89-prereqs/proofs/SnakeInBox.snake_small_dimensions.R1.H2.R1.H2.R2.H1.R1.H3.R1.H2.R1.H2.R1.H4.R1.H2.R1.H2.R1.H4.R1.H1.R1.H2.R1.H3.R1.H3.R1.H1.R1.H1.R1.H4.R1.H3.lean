import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s1968144 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 16443154611) (lf 1941613) (lf 12885426206)) (node (lf 14161207443) (lf 1630403) (lf 13872496542763149099064) (lf 12214599734)) (node (lf 106113677861009) (lf 1504245711217672206) (lf 3350935) (lf 2064462)) (node (lf 8633913991695749628042) (lf 139103053717661) (lf 10470162448) (lf 8633913991695749628042))) (node (node (lf 4764917767) (lf 101167352135830) (lf 1974385) (lf 12214255651)) (node (lf 12282175639) (lf 1876169) (lf 3195139) (lf 15369453626)) (node (lf 1482921) (lf 12470512450370236071954) (lf 3359055) (lf 2064480)) (node (lf 96218744414351) (lf 827491) (lf 131951059927056) (lf 96218744414351))) (node (node (lf 900812294115631238) (lf 136901614297241) (lf 134706483716275) (lf 15436374118)) (node (lf 6789122479188201341064) (lf 5973286921) (lf 3326221) (lf 131954281152576)) (node (lf 127005875364007) (lf 16443416725) (lf 3408225) (lf 131957099724906)) (node (lf 97318524493969) (lf 127558852591782) (lf 10201374744) (lf 97318524493969))) (node (node (lf 96216999387271) (lf 1532074) (lf 139104664330421) (lf 11677679662)) (node (lf 14765236372) (lf 1679437) (lf 3309861) (lf 16107044931)) (node (lf 1342104577880973346) (lf 12691900403601361141784) (lf 3309933) (lf 1342104577880973346)) (node (lf 1466419) (lf 136904835670185) (lf 1278030) (lf 1466419)))) (node (node (node (lf 1597575) (lf 1098979476296319124) (lf 132507057873101) (lf 737310)) (node (lf 99516339658901) (lf 598083) (lf 136905574121688) (lf 128655075131446)) (node (lf 1335331) (lf 62128917192783) (lf 3522881) (lf 15435874394)) (node (lf 129754184655018) (lf 53332555800657) (lf 95667175669776) (lf 129754184655018))) (node (node (lf 10134610055) (lf 35737953558553) (lf 1657386792259289136) (lf 12885426211)) (node (lf 1253401) (lf 1026937276964864194) (lf 3293443) (lf 133053390143546)) (node (lf 1876149) (lf 1744981) (lf 3539279) (lf 16108003440)) (node (lf 96768768655502) (lf 1908965) (lf 10470227992) (lf 96768768655502))) (node (node (lf 13624500363) (lf 106115288604825) (lf 134156727894194) (lf 16241279011)) (node (lf 7969822190145161576584) (lf 14564335817) (lf 3522841) (lf 639043)) (node (lf 8486285992611741450374) (lf 1777815) (lf 3514795) (lf 136355548954736)) (node (lf 132503030849681) (lf 62129454243913) (lf 131951596797976) (lf 132503030849681))) (node (node (lf 1187857) (lf 1581121) (lf 9298276040562678857908) (lf 126455514972206)) (node (lf 18144022437905) (lf 6241787981) (lf 3162411) (lf 16643981379)) (node (lf 129204361732267) (lf 14564270233) (lf 3457393) (lf 129204361732267)) (node (lf 102816485367955) (lf 1925227) (lf 1876124) (lf 102816485367955)))) (node (node (node (lf 1335443) (lf 3825655831) (lf 130307900154029) (lf 15435874334)) (node (lf 1237015) (lf 827469) (lf 139104664527069) (lf 16912924726)) (node (lf 1368227) (lf 62128917192721) (lf 3227973) (lf 16643981402)) (node (lf 11142049619144025096206) (lf 1585320401323032608) (lf 9664225296) (lf 11142049619144025096206))) (node (node (lf 13356032135) (lf 106115288719541) (lf 132506990739664) (lf 1597603)) (node (lf 84628054144109948558278664) (lf 15503794375) (lf 3482023) (lf 13087801408)) (node (lf 10847144912192639614982) (lf 14832804051) (lf 3211609) (lf 16644874360)) (node (lf 62126769446959) (lf 7047274535) (lf 95667712540696) (lf 62126769446959))) (node (node (lf 43431850270727) (lf 7084382990303170461848) (lf 136905641320661) (lf 2064419)) (node (lf 6107389983) (lf 15638012041) (lf 3440927) (lf 786499)) (node (lf 15637749927) (lf 1630359) (lf 3342691) (lf 16913465464)) (node (lf 106114751733905) (lf 132506789404873) (lf 1277982) (lf 106114751733905))) (node (node (lf 936836693155233928) (lf 12953518240) (lf 942183) (lf 136351119769646)) (node (lf 53328528793617) (lf 14832738507) (lf 3457327) (lf 737358)) (node (lf 102816082649227) (lf 1117012018828214424) (lf 3252619) (lf 102816082649227)) (node (lf 133603213631667) (lf 1630362445917274154) (lf 16241623154) (lf 133603213631667)))) (node (node (node (lf 4764803079) (lf 101717107957911) (lf 139104127393965) (lf 16643981342)) (node (lf 100615582834835) (lf 1679555) (lf 16980476124) (lf 12482887738)) (node (lf 19596607522) (lf 131955422757008) (lf 3162439) (lf 15704342624)) (node (lf 1360112928808026126) (lf 133606435250403) (lf 9664462864) (lf 1360112928808026126))) (node (node (lf 84122371432583) (lf 106115288719513) (lf 1085497268139327664) (lf 1335386)) (node (lf 101715631349911) (lf 1646665) (lf 3211529) (lf 12885729344)) (node (lf 100616656707719) (lf 16443449557) (lf 3490139) (lf 131956831289446)) (node (lf 106114751783085) (lf 127008828350631) (lf 13087473688) (lf 106114751783085))) (node (node (lf 43432789794823) (lf 1531963) (lf 134706483601589) (lf 105564793733166)) (node (lf 10738704532) (lf 58829979639883) (lf 3178789) (lf 15435874371)) (node (lf 15637749897) (lf 53332287332377) (lf 3391851) (lf 15637749897)) (node (lf 7084346957107568115856) (lf 128108608430249) (lf 12215091254) (lf 7084346957107568115856))) (node (node (lf 188435) (lf 581699) (lf 8121032793) (lf 12214362166)) (node (lf 53330676293649) (lf 15906611405) (lf 3424567) (lf 15435874382)) (node (lf 6862972516324592599178) (lf 1810525) (lf 3219847) (lf 6862972516324592599178)) (node (lf 8929043885775664726162) (lf 129758144512202) (lf 1335326) (lf 8929043885775664726162))))) (node (node (node (node (lf 1138823) (lf 12416622741) (lf 1639370194860933196) (lf 548894)) (node (lf 14161436819) (lf 1663171) (lf 136905641238745) (lf 12214640694)) (node (lf 88521156264080) (lf 1712209) (lf 3375425) (lf 786522)) (node (lf 11879686315) (lf 139103053652125) (lf 9663922192) (lf 11879686315))) (node (node (lf 4765048839) (lf 101167352037526) (lf 1657386792527921232) (lf 12215148598)) (node (lf 12282159251) (lf 1745101) (lf 3219847) (lf 126456320278586)) (node (lf 1876137) (lf 16309199059) (lf 3408207) (lf 15435874405)) (node (lf 96768768688294) (lf 860261) (lf 133050571571216) (lf 96768768688294))) (node (node (lf 900812294652502150) (lf 106115288703129) (lf 134706483585203) (lf 15704342563)) (node (lf 7969714099905612644488) (lf 14027399367) (lf 3457297) (lf 133053792796736)) (node (lf 127005338427527) (lf 9003002018649834406036) (lf 3440993) (lf 136355146301546)) (node (lf 132503030849705) (lf 127008761233574) (lf 15369175064) (lf 132503030849705))) (node (node (lf 79174434898054) (lf 12550815914) (lf 9298276040563618513076) (lf 11677728814)) (node (lf 2080563215) (lf 6241755211) (lf 3326245) (lf 16107724912)) (node (lf 1342130966965346338) (lf 16711885013) (lf 3342701) (lf 1342130966965346338)) (node (lf 102816619602099) (lf 8855486620552901755048) (lf 1278042) (lf 102816619602099)))) (node (node (node (lf 1204363) (lf 1499191) (lf 132507057873069) (lf 786462)) (node (lf 117108525703317) (lf 630857) (lf 136905574121656) (lf 131953610063926)) (node (lf 319523) (lf 53331750412305) (lf 3547567) (lf 15704342618)) (node (lf 1433647) (lf 53332555735073) (lf 100065222246416) (lf 1433647))) (node (node (lf 11208351879) (lf 66524816023607) (lf 132507057856721) (lf 12886237248)) (node (lf 31337759301641) (lf 1630279) (lf 3326211) (lf 136351925076026)) (node (lf 1026919682631073954) (lf 7852433491) (lf 3162451) (lf 16241279077)) (node (lf 96218677297294) (lf 1941733) (lf 10200793112) (lf 96218677297294))) (node (node (lf 111062084075659) (lf 136902151184553) (lf 134156727763122) (lf 16241680498)) (node (lf 7969822190145161560200) (lf 15638077641) (lf 3277083) (lf 1597518)) (node (lf 11879653543) (lf 14564253847) (lf 3539297) (lf 16913399920)) (node (lf 106114751766673) (lf 66528037642313) (lf 133051108442136) (lf 106114751766673))) (node (node (lf 82209907429036952849072136) (lf 1441187618644951072) (lf 991347) (lf 128654538260526)) (node (lf 35736342749209) (lf 7315628109) (lf 3309867) (lf 16644595832)) (node (lf 102815948431499) (lf 16711884953) (lf 3482023) (lf 102815948431499)) (node (lf 133603213615283) (lf 59930564976683) (lf 15436316774) (lf 133603213615283)))) (node (node (node (lf 1597587) (lf 3691307031) (lf 139104396091597) (lf 15704342558)) (node (lf 17044108140563) (lf 827477) (lf 139104597410012) (lf 105565599039546)) (node (lf 1400995) (lf 132505178579089) (lf 3260741) (lf 2064474)) (node (lf 1360113478899417126) (lf 1585320401054597152) (lf 13087408144) (lf 1360113478899417126))) (node (node (lf 7305658333200028598407) (lf 101717107974297) (lf 132506990739632) (lf 639011)) (node (lf 84628054252200188107210772) (lf 13490512007) (lf 3514795) (lf 12885540928)) (node (lf 100617059377319) (lf 16443416787) (lf 3277145) (lf 2064485)) (node (lf 62125695688721) (lf 6912794663) (lf 100065759117336) (lf 62125695688721))) (node (node (lf 25840603766799) (lf 9150449853405433594024) (lf 136905641320629) (lf 2064547)) (node (lf 6107389971) (lf 8560262142083443769480) (lf 3473695) (lf 1597536)) (node (lf 12416589993) (lf 118761350283414) (lf 3309929) (lf 12416589993)) (node (lf 132504104607913) (lf 132506789404841) (lf 1277987) (lf 132504104607913))) (node (node (lf 936845489248256136) (lf 12953452704) (lf 942135) (lf 16912859182)) (node (lf 53330676293663) (lf 15906480331) (lf 3506479) (lf 786510)) (node (lf 129205167055019) (lf 6241869899) (lf 3424633) (lf 129205167055019)) (node (lf 133602945163411) (lf 1630361895557480490) (lf 16644276344) (lf 133602945163411)))) (node (node (node (lf 2617368583) (lf 101717107859607) (lf 8855504637150434525356) (lf 2064414)) (node (lf 10268893331) (lf 1745091) (lf 139104597410012) (lf 12482986042)) (node (lf 1417379) (lf 131955422724240) (lf 3211591) (lf 16107044960)) (node (lf 97318524510375) (lf 8634112179769926238370) (lf 9664503824) (lf 97318524510375))) (node (node (lf 110512261111943) (lf 136902151184567) (lf 1990771) (lf 1335392)) (node (lf 101715631349909) (lf 5436416071) (lf 3293449) (lf 15369502784)) (node (lf 127005875314855) (lf 14564368533) (lf 3244381) (lf 133056342933606)) (node (lf 97318524526737) (lf 127558852821190) (lf 10201186328) (lf 97318524526737))) (node (node (lf 43433863536647) (lf 483371) (lf 139104933028053) (lf 11677491246)) (node (lf 120957017759892) (lf 129206375243915) (lf 3195173) (lf 15436636262)) (node (lf 8560118009301034123400) (lf 66526963769417) (lf 3506539) (lf 8560118009301034123400)) (node (lf 8855301943827497320616) (lf 136905372803273) (lf 12483526714) (lf 8855301943827497320616))) (node (node (lf 679955) (lf 614467) (lf 8121032761) (lf 13087719478)) (node (lf 88521223381137) (lf 1504246261309063238) (lf 3244349) (lf 16107044942)) (node (lf 8633913991695816810658) (lf 53332555817045) (lf 3416479) (lf 8633913991695816810658)) (node (lf 8929061900174174208146) (lf 129758144512170) (lf 11677319198) (lf 8929061900174174208146))))) (node (node (node (node (lf 1204359) (lf 16443187381) (lf 1639371844329701452) (lf 1597470)) (node (lf 1220629) (lf 1728707) (lf 136905641238713) (lf 15369420854)) (node (lf 105563922071696) (lf 53331750412365) (lf 3473729) (lf 827482)) (node (lf 15906218155) (lf 138553297895628) (lf 9663963152) (lf 15906218155))) (node (node (lf 11208302727) (lf 100617260679318) (lf 1657386792527921200) (lf 12482723875)) (node (lf 12282159239) (lf 1876173) (lf 3252619) (lf 128655343566906)) (node (lf 1482925) (lf 16309182611) (lf 3457359) (lf 15436914790)) (node (lf 792729753094504590) (lf 893029) (lf 136349106503696) (lf 792729753094504590))) (node (node (lf 11476787339) (lf 136902151184565) (lf 133605898215603) (lf 16107044899)) (node (lf 7969822190145161576596) (lf 14564270279) (lf 3490065) (lf 136352327729216)) (node (lf 127005875298439) (lf 1777875) (lf 3473761) (lf 16913350762)) (node (lf 106114751783057) (lf 1908841) (lf 126454038577176) (lf 106114751783057))) (node (node (lf 95667176464522) (lf 2588730) (lf 9150688575524852891828) (lf 11677769774)) (node (lf 1288047087694561294) (lf 7315497035) (lf 3162407) (lf 16241279043)) (node (lf 102816082665643) (lf 14564368537) (lf 3285391) (lf 102816082665643)) (node (lf 100617462112403) (lf 9150634525732254580904) (lf 1278048) (lf 100617462112403)))) (node (node (node (lf 1335435) (lf 31339772698647) (lf 139104127639757) (lf 827422)) (node (lf 954862087250813074) (lf 696393) (lf 136905573990584) (lf 133053121708086)) (node (lf 352291) (lf 62127843434513) (lf 3178821) (lf 16107044954)) (node (lf 26941189349415) (lf 1585320401323098192) (lf 102264245534736) (lf 26941189349415))) (node (node (lf 13355835527) (lf 66524279136281) (lf 132507057856689) (lf 548899)) (node (lf 48929945346057) (lf 56630151028807) (lf 3350935) (lf 16912957498)) (node (lf 1368103) (lf 6241853525) (lf 3277139) (lf 16242221170)) (node (lf 1450033) (lf 2007269) (lf 10200834072) (lf 1450033))) (node (node (lf 2195532) (lf 136902151184537) (lf 133605831098546) (lf 16643981347)) (node (lf 3959676947) (lf 14027399305) (lf 3359007) (lf 737347)) (node (lf 12416524455) (lf 1728711) (lf 3195235) (lf 136355683172466)) (node (lf 132504104607917) (lf 13282196222757368004680) (lf 136349643374616) (lf 132504104607917))) (node (node (lf 114909770817679) (lf 106115288670369) (lf 991335) (lf 131953073193006)) (node (lf 53328528793625) (lf 761933) (lf 3359023) (lf 2064451)) (node (lf 129205167038635) (lf 136903762026649) (lf 3506545) (lf 129205167038635)) (node (lf 133602810945683) (lf 1630362445917470794) (lf 15704752234) (lf 133602810945683)))) (node (node (node (lf 873787397950750854) (lf 11437233557518980268054) (lf 139104396091565) (lf 16107044894)) (node (lf 17044108140551) (lf 11953940565911115726914) (lf 16980541676) (lf 12482797626)) (node (lf 1466531) (lf 132505178546321) (lf 3293509) (lf 1876064)) (node (lf 1360113478899417102) (lf 1859683) (lf 9664315408) (lf 1360113478899417102))) (node (node (lf 1188989885118226438) (lf 136901614297269) (lf 132506990543024) (lf 1335374)) (node (lf 88520954929301) (lf 15503777927) (lf 3547567) (lf 12885639232)) (node (lf 96218610196615) (lf 14295916693) (lf 3359067) (lf 2064613)) (node (lf 62126769446929) (lf 128108608643271) (lf 102264782405656) (lf 62126769446929))) (node (node (lf 43432789811215) (lf 9150418326558640242840) (lf 139104664576213) (lf 100067235512366)) (node (lf 155035032076306) (lf 1663051) (lf 3490079) (lf 1597541)) (node (lf 15637815465) (lf 1777753) (lf 3342697) (lf 15637815465)) (node (lf 132503030800529) (lf 136904835915977) (lf 1335452) (lf 132503030800529))) (node (node (lf 936845490254913678) (lf 106115221553312) (lf 843831) (lf 102266795671606)) (node (lf 53328528744465) (lf 14832771277) (lf 3522863) (lf 827470)) (node (lf 129204361715851) (lf 6107586635) (lf 3449251) (lf 129204361715851)) (node (lf 133603213598867) (lf 130307900334251) (lf 2064540) (lf 133603213598867)))) (node (node (node (lf 4764852231) (lf 100617327796375) (lf 9298226494919463764140) (lf 11677319203)) (node (lf 100615582834823) (lf 1679561) (lf 3162371) (lf 12483035194)) (node (lf 1482915) (lf 1728595) (lf 3293511) (lf 16241279072)) (node (lf 97318524510351) (lf 8929260084949279064226) (lf 15369109520) (lf 97318524510351))) (node (node (lf 92919001391241) (lf 101717107875993) (lf 7718330451) (lf 1335397)) (node (lf 119307817394325) (lf 5973286983) (lf 3178765) (lf 126456722931776)) (node (lf 127004935774343) (lf 16443482325) (lf 3318163) (lf 136354877866086)) (node (lf 132503030849709) (lf 127558852821158) (lf 10201284632) (lf 132503030849709))) (node (node (lf 43433863667727) (lf 12550815914) (lf 139104933028021) (lf 13087653934)) (node (lf 120957017759892) (lf 128656552321218) (lf 3227941) (lf 15704342595)) (node (lf 1400875) (lf 53332287234073) (lf 3539307) (lf 1400875)) (node (lf 8855234388183685070992) (lf 136905372803241) (lf 12886179904) (lf 8855234388183685070992))) (node (node (lf 12013707411) (lf 680003) (lf 8120901689) (lf 12214452278)) (node (lf 106113677893785) (lf 1504246261309063182) (lf 3277117) (lf 16241279054)) (node (lf 8633859947400709554314) (lf 53332555817037) (lf 3383707) (lf 8633859947400709554314)) (node (lf 12416622771) (lf 129758144315562) (lf 12214255646) (lf 12416622771))))) (node (node (node (node (lf 1335431) (lf 16443154581) (lf 139104396091627) (lf 639006)) (node (lf 86321931657363) (lf 1859779) (lf 136904835801273) (lf 126456051843126)) (node (lf 105563922038928) (lf 53331750412361) (lf 3506497) (lf 1876058)) (node (lf 15906250925) (lf 121510263619740) (lf 10939924496) (lf 15906250925))) (node (node (lf 13355786375) (lf 1515577) (lf 1657386792527724592) (lf 12483584058)) (node (lf 819738705199775878) (lf 1876181) (lf 3260675) (lf 131953878499386)) (node (lf 1876141) (lf 1089987672217763986) (lf 3490127) (lf 16107044965)) (node (lf 96768768688270) (lf 1876195) (lf 16912613392) (lf 96768768688270))) (node (node (lf 13624270987) (lf 136901614280857) (lf 134156727894226) (lf 16107462768)) (node (lf 7969822186296669536392) (lf 15638012103) (lf 3522833) (lf 16913006656)) (node (lf 6715398561535624495238) (lf 1777863) (lf 3490145) (lf 133057014022256)) (node (lf 132504104607919) (lf 66528037642343) (lf 128653061865496) (lf 132504104607919))) (node (node (lf 95667176464518) (lf 2588736) (lf 9298262528114529304756) (lf 15369355310)) (node (lf 1318945) (lf 630859) (lf 3211559) (lf 16241942642)) (node (lf 96218878664843) (lf 16711885001) (lf 3375473) (lf 96218878664843)) (node (lf 133602945179827) (lf 9150666052578913616040) (lf 1278053) (lf 133602945179827)))) (node (node (node (lf 1597579) (lf 3825655847) (lf 139104127639725) (lf 1875998)) (node (lf 954862087519248530) (lf 827465) (lf 136904768684216) (lf 136351656640566)) (node (lf 811043) (lf 62128917192781) (lf 3195205) (lf 16241279066)) (node (lf 25841409253391) (lf 1585320401323098144) (lf 105562780467216) (lf 25841409253391))) (node (node (lf 11208417415) (lf 66524816023577) (lf 132507057660081) (lf 1597475)) (node (lf 48932092846089) (lf 12027736542807803314182) (lf 3449251) (lf 12885450816)) (node (lf 56628540203047) (lf 14564368595) (lf 3342675) (lf 16643981413)) (node (lf 35737416622097) (lf 1892455) (lf 10939990040) (lf 35737416622097))) (node (node (lf 1171471) (lf 136901614182553) (lf 139104933028083) (lf 16644333688)) (node (lf 6107160595) (lf 15638143177) (lf 3408159) (lf 1597530)) (node (lf 11342766217) (lf 1728663) (lf 3309923) (lf 16913416306)) (node (lf 132503030833297) (lf 136905372803303) (lf 16912678936) (lf 132503030833297))) (node (node (lf 792721505079378056) (lf 12953518256) (lf 991287) (lf 133052584837166)) (node (lf 35736342749201) (lf 14027432139) (lf 3408175) (lf 2064579)) (node (lf 129204227498123) (lf 136903761928345) (lf 3539313) (lf 129204227498123)) (node (lf 102816619585683) (lf 1630362445917470762) (lf 16107405424) (lf 102816619585683)))) (node (node (node (lf 1105927) (lf 101717107957927) (lf 132507057627309) (lf 16241279006)) (node (lf 30238650343447) (lf 1646787) (lf 16980541660) (lf 13087752250)) (node (lf 1859747) (lf 114912656949392) (lf 3342661) (lf 15435874400)) (node (lf 1360113478899384334) (lf 106994141352965631956762658) (lf 9664413712) (lf 1360113478899384334))) (node (node (lf 1188989885655097350) (lf 106115288719529) (lf 132506722107568) (lf 737315)) (node (lf 101715094462613) (lf 1035937878814244998) (lf 3383707) (lf 12885688384)) (node (lf 127005338443943) (lf 14832836821) (lf 3391835) (lf 128658296356966)) (node (lf 1369155863667154960) (lf 128108608413863) (lf 105563317338136) (lf 1369155863667154960))) (node (node (lf 43433863553039) (lf 9150449853405299277976) (lf 139104664576181) (lf 102266258800686)) (node (lf 121506840682645) (lf 50033081294923) (lf 3522847) (lf 1876163)) (node (lf 15637881001) (lf 66526963769429) (lf 3359083) (lf 15637881001)) (node (lf 132504104607889) (lf 136904835915945) (lf 11678220334) (lf 132504104607889))) (node (node (lf 172051) (lf 106115221553312) (lf 2039929) (lf 105565330604086)) (node (lf 53330676293657) (lf 15906513101) (lf 3244337) (lf 1876046)) (node (lf 129205167022219) (lf 1558296054712647754) (lf 3187075) (lf 129205167022219)) (node (lf 6863008549520194945170) (lf 130307900137643) (lf 286750) (lf 6863008549520194945170)))) (node (node (node (lf 2617434119) (lf 101167352135846) (lf 9298240007367613317292) (lf 11678277678)) (node (lf 10268893319) (lf 1745097) (lf 3187075) (lf 12483076154)) (node (lf 1417385) (lf 63228026183699) (lf 3342663) (lf 16643981408)) (node (lf 97318524477583) (lf 8929278099347788546210) (lf 126453501706256) (lf 97318524477583))) (node (node (lf 110511187435657) (lf 136901614297257) (lf 134706483716307) (lf 15435874339)) (node (lf 119309428072601) (lf 7047028807) (lf 3293453) (lf 128655746220096)) (node (lf 100617059360903) (lf 14832803989) (lf 3375457) (lf 16913317990)) (node (lf 106114751783081) (lf 1044962122311188646) (lf 10201333784) (lf 106114751783081))) (node (node (lf 96216999387275) (lf 1532082) (lf 136905641074869) (lf 11677581358)) (node (lf 14765260957) (lf 112163810721930) (lf 3260709) (lf 15705071722)) (node (lf 58827831894059) (lf 66526963769369) (lf 3244397) (lf 58827831894059)) (node (lf 8855301943827363070096) (lf 132506789159081) (lf 1597596) (lf 8855301943827363070096))) (node (node (lf 12013723795) (lf 811075) (lf 66527500640313) (lf 12214550582)) (node (lf 106113677893777) (lf 1504246261309030414) (lf 3326269) (lf 16643981390)) (node (lf 8633913990596238000266) (lf 1567303803656110156) (lf 83572547584016) (lf 8633913990596238000266)) (node (lf 12148170901) (lf 129207784521898) (lf 12482723870) (lf 12148170901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4e2cc81b30cc5 0x19623aac3a50805 0x163a3abc1b3036a 0x1d5e3ab85890362) (w 0xaa23acc30905f5 0x15f4266475b8592 0x140a3aec503099b 0xd7c2e4475f8afa)) (q (w 0x1aaa3b0c7490e36 0x12d4284476381a2 0x9ac25985068a13 0x15d42b944b389aa) (w 0x15ce068869c89ab 0xaa22bac3990775 0x15f4276476586d2 0x1da607983928ecf))) (q (q (w 0x3943b5c4cd0a7d 0x145429e84e08edb 0x8823b7c2950232 0x18523b8c225029a) (w 0x1d7c276477381a2 0x1dd60a883e68ebf 0x4623bbc57d0acd 0x12d426b44e189c2)) (q (w 0x1de62b8855e89af 0x1dee08c840309ba 0xa5420187790a21 0x13162a484c48807) (w 0x137425284fb04c9 0x5cc0d544a58232 0x1de60ae826089f7 0x1df625b84ed032a)))) (q (q (q (w 0x1dfe04e813f0445 0x9723c0c7670acd 0x7c412e47838882 0x1e1e0d8826a8f0b) (w 0x134a3c4c1f504bd 0x182a3c5c4f10ad6 0x1e3e381878d81a2 0x1a1a3b9c7730e19)) (q (w 0x1cf23c8c46d08de 0x1e463c8868f08ea 0x17fc3c9c15f0329 0x3bc2cc47958bf6) (w 0x11fc214479781e6 0x14fc2b3826b0726 0x7d400a447f8a06 0xe643844799822a))) (q (q (w 0x1e6e235846d0e1e 0x5223cec20508d1 0x3923cfc0310562 0x7da3d0c0ed012e) (w 0x61424a47a383fa 0x1e9e20384308f4b 0xf3c3d4c1410779 0x1b0432c86770d7a)) (q (w 0xdac24747ab8d8a 0x1ebe227844a8f5b 0x151a3d8c2430255 0x1ed628387b38a92) (w 0x15ac29247b78722 0x149e2a485268a4b 0x12bc27c47b989e6 0x13e62be8534895f))))) (q (q (q (q (w 0x18e400a45358a7e 0x1bbc00a46398d9e 0x18ac00a46ef8ca6 0x1b4c00a462b8d62) (w 0x189c00a463b8c76 0x61c13946278d2e 0x9243d847bb8932 0x1d961b287648f63)) (q (w 0x13c23dec1410345 0x14140cb84f18962 0xeac1d684948f7f 0x12dc27681968f83) (w 0xeac1d68492896f 0x1bfc237867c89db 0x19ec31180148f87 0x12d625a84f48c47))) (q (q (w 0x89227ac1b904e5 0xdac24647c58282 0x1f260a8812a8f8f 0x194c33981b90255) (w 0x6fc33947cb8e6a 0x143414a47cb8f96 0x44c08a825c8f9b 0x1f3c3e087b08f9f)) (q (w 0x1cd4329812a8f9f 0x90c12487cf0ca7 0x17f423786188e6b 0x46425684e28fa3) (w 0x138e0b28260895b 0x1f223e9c44f0919 0x123424783ad08a6 0x1d9c29f47c98222)))) (q (q (q (w 0x1f5e0b981a28fab 0x1b0a3ecc17307f9 0x1b123edc6c508d6 0x1c7a3eec67708de) (w 0x1f8634087df88de 0x11223f1c1c704dd 0xe641fd47e5889e 0x1fa62be85208fcf)) (q (w 0x1fb617f87eb8a7e 0x1d2a29bc57b0a6d 0x12223f7c73f079e 0x149426947f1889e) (w 0x4dc1e983c08fe7 0x1fde0e682728feb 0x6aa3fcc1410781 0xa1c1e147fb8282))) (q (q (w 0x12cc07247fd8502 0x1ffe0b882608967 0x200630f865d0029 0x18d636586350029) (w 0x111a047c1ff011d 0x392365c3a7075a 0x382401c1970f16 0x4440a448058706)) (q (w 0x201e0a884368293 0x10d421982cb07c9 0xea41d6848a9013 0x2640f782209017) (w 0xb241678436901b 0x20462588568901f 0x9522bec57d0aad 0x9aa409c11f024a)))))) (q (q (q (q (q (w 0x1efc1354815835e 0x155e3bb8556902f 0x97a40cc3ab0839 0x15dc24e481b83fa) (w 0x207608c800109b2 0x128625184a10001 0x127400044a38a36 0x60c0bf449d893e)) (q (w 0x207e2bd84ee893f 0x2086114822b0b99 0x19c2411c1d304dd 0x1962412c6ab02be) (w 0xe72413c6550456 0xc5a1cec117074e 0x20a621984350596 0x20ae022804707fd))) (q (q (w 0x1482416c22b04d5 0x12c428245218eee 0x1dde19e83868963 0x124a258c4b10ad1) (w 0x8ac3004569880e 0x20be19c84648457 0x1252418c201092d 0x15ec2ac48338802)) (q (w 0x20d611b826e8af7 0x10c241bc4010931 0x1e040ca483987a2 0x156640f85588f03) (w 0x14aa40fc33d0931 0x125a286c50d0aee 0x10dc360452b88b6 0x19b40d785a09077)))) (q (q (q (w 0x20fe0c581b1107b 0x1b1241ec7571079 0xcdc154422d845a 0x10d40aa83e49083) (w 0x81423343e58862 0x942421c489091e 0x55c1f1484583fa 0x6aa423c489091a)) (q (w 0x1e04213484982ea 0x16e42d780148f03 0x9c40a982548b5f 0x7c4112484b84e6) (w 0x213e11d8270909b 0xe6a428c3390925 0xc441c9439b874e 0x21562a4856c90a7))) (q (q (w 0x111a42bc1f104bd 0x5dc1304859867a 0xf841b3848890b7 0x12240ab848c90bb) (w 0x218624b867290bf 0x882431c1f10899 0xb0c1e0486583ca 0xe6422348678596)) (q (w 0x804221846490d3 0x107617c841c90d7 0xe32436c1d30865 0x21be18482fd0fd6) (w 0x9c2438c3cf086d 0x61c20e487381fa 0xe4a20ec4370862 0x21542a348758ed6))))) (q (q (q (q (w 0x4ac20583e68a8f 0x195a42ac45908a2 0x17ec42b887781a2 0xf0c0a881470cc2) (w 0x21e61cc861f0776 0xaa443dc4550ce5 0x21e41a682b1088e 0x197433383ff05b6)) (q (w 0x11640fb42db8732 0xb6c223844d02ee 0xb6e005861f0732 0x211c0fe840b0255) (w 0x195243cc48d10be 0xb6e16d866908ea 0x11441b188790895 0x21fe184842290fb))) (q (q (w 0x21f6228886910f9 0x17ea440c1770f09 0xb6c330888110ee 0x21de1e983bc85b7) (w 0x19b2441c3070725 0x199c43e48858612 0x11bc338487d8c3e 0x21ec225487d90fa)) (q (w 0x5443e865503e6 0xb6e30f865d05b6 0x112c43c833710c1 0x21e6333861f08a2) (w 0x4e443ec23d0445 0x222611c8270910f 0x3b407985b10cb2 0x22362fd888b81ce)))) (q (q (q (w 0x19c228bc5170529 0x21e6334887908da 0x4ac20f813d10ed 0xeec01883bc90ef) (w 0x115443b811f10aa 0xa8c1cc844708b2 0x199c30f82db10f2 0x215605085b085b7)) (q (w 0x195a215c42b0911 0x21de2fd80d104c2 0x9d243cc1770f31 0xe042eb47b18f62) (w 0x108c2a3838c911f 0x224e29084229123 0x109a44ac3090eb2 0xbc0a448978612))) (q (q (w 0x19ca44cc21f0442 0xb6c154889b881a 0x218216dc6670cba 0x226c15483330662) (w 0xb6e16d865d0cce 0x1ec2430c1530445 0x19642c485b103ae 0x39c07980f101da)) (q (w 0x88230fc6670c3e 0x53424740818102 0xef23d8c3d7077a 0x144414a489b8276) (w 0xeec3ba83c28a23 0x22761e284228eeb 0x19ca44fc3cf0911 0x113c24a48a1892a))))))) (q (q (q (q (q (q (w 0x229622784929147 0x229e0ae82d507f9 0x175a454c03106a5 0x5441f148ab8706) (w 0x114c0f3844a915b 0x145628a8294915f 0x111c226820108d1 0x1e0e3c184949163)) (q (w 0x19cc455c8ab0931 0xb6c333865d0552 0xbf43f583909167 0x143414a48b580aa) (w 0x1fb63f683928a1b 0x3c432c81d70b11 0x152429c48b781e6 0x152616d88a08a73))) (q (q (w 0x22ca450c46d0cd1 0x22c1a1487b90f6 0x152643d85488687 0xfec1fc804905bd) (w 0x209c117885490f7 0x55c13748278cb2 0x22ce1e7843090ab 0x9aa45cc2ab05fd)) (q (w 0x8ec24648bb8452 0xe76143839c917b 0xe6a047c07d011d 0x4540fd439b822e) (w 0x51e088814683f7 0x119a232c3ad08c9 0x45c1cf4467875a 0x7e608a81f8873f)))) (q (q (q (w 0x5e2193c285064d 0x44c0bd41798226 0x5fe089817e82f7 0xb7a0bec11302f9) (w 0xa0415b42df8506 0x118e1d68462856f 0x1e720fbc11503ed 0xeb4234479d875a)) (q (w 0x606089818088d3 0xb7220dc3ab0835 0xea41f142dd8506 0xf9e1d483e687c7) (w 0x1e8a20fc3ab083d 0x9a441e47a3822a 0x20be1d6882e907b 0x21aa24fc113093d))) (q (q (w 0x4443cf486b875a 0xabe13c82ae8f3f 0xf320b1c10d02c5 0xe9420243cd8746) (w 0xc8613e8320880b 0x4c20b0c10d02c1 0x43c1cb41318216 0x27604e8886872f)) (q (w 0x2254c4a90001 0x129c00044ab8956 0x129e26c81188003 0x46226cc4db0231) (w 0x137c08c44db89ba 0x137628782948233 0x130a14ac5130529 0x142c26344c38ad6))))) (q (q (q (q (w 0x132628584c8898f 0x139226fc5770a31 0x15dc27444e58aee 0x142e2bc854c89d3) (w 0x137226cc57909b1 0x15c426d44dd8af2 0x143e2b8851089b7 0x462000c5650001)) (q (w 0x159414a41198aca 0x12ee29e84ba852b 0x147225fc53d097d 0x14f425445118a7a) (w 0x144e29e85148953 0x13fa260c5010981 0x140425544ff8a02 0x44608880148957))) (q (q (w 0x5208ec11d0029 0x42400a4117822e 0x44e08980148213 0x5208ac1150029) (w 0x18f400a411b8236 0x14562fc80148a03 0x5228cc6410029 0x191c00a451d8c96)) (q (w 0x15362ea80148a7b 0x522b2c64f0029 0x1c09540158b0e 0x36006812a800f) (w 0x4aa008c0110255 0x9fc1cb412b8c62 0xa1c1cd43978742 0xe7e1d3839e8ad7)))) (q (q (q (w 0x45a2b8c33310d5 0x18bc0844117850e 0x140636a85008213 0x1452095c6d70255) (w 0x1b6c28c45158c0a 0x1476373851c8a33 0x153229ec6e30a79 0x1bac2b2454d8bbe)) (q (w 0x562c980148acb 0x4522bbc14503ed 0x148a2bcc083056a 0x8643d145878a6e) (w 0x3400381148bab 0x17e617c84348bbf 0x125a318c4130931 0xcc442c463d88aa))) (q (q (w 0x1124199844c8c83 0x10dc0c388188c8f 0x114444f464b8862 0x15f41ca83ec8c9f) (w 0xe5c25585508daf 0x44003880090b3 0x113c24b4801801a 0x221e1e7841c90d7)) (q (w 0x87a45fc57b07d9 0x104c33948c18296 0x22fe45f85229187 0x2316211852105f5) (w 0x125c2eb834101b9 0xffc0c2841e81bb 0x23262358670918f 0x232e24984010845)))))) (q (q (q (q (q (w 0x102466c0dd0551 0x10ca020c0c70276 0x12c421448cf8816 0x8e443948d184d6) (w 0x23561bc849691a7 0x235e1bc80df0bad 0x14bc157828d0641 0x7403d84ab0a3e)) (q (w 0x13e4297c75906ee 0xe34437853f0fd2 0x187432d82d911ae 0xebc330866d0612) (w 0x19aa450c6711142 0x19bc45088d98a92 0xde424c48a18cbe 0xfb246ec41311b7))) (q (q (w 0x199c4004405880a 0x237431e82a89003 0x18f6333865d06f2 0x22aa46fc4130929) (w 0x143419048e18826 0x1ec18383050a1b 0x14e43d98377071a 0x125420083ed0ab6)) (q (w 0x11541918447072a 0x18f447082a90652 0x1994333865d05b2 0x126229cc66f0cb6) (w 0x2362470c3f905e2 0xdda29cc66f0a72 0x14e445048d985b2 0x14e633986610cbe)))) (q (q (q (w 0x1d64450c01d055d 0x2332471c30905fa 0x233632e86670826 0x17ea472c4070931) (w 0xc0c45bc435116e 0x14e2473c38d071e 0x14e6338866308d6 0xc7c251c01d0945)) (q (w 0xddc3ac82fd11c6 0xe0c15448e98612 0x23b624c88eb8702 0x23be333865d0bae) (w 0x104c154888f01b9 0x19b447786670cba 0xd4c18e837681bb 0x2842b382ab09f2))) (q (q (w 0x11e432a8423118a 0xb6c33582d908de 0xc241af85b10802 0x197c06e866111de) (w 0x19cc464866f0ce2 0x11e444988e281bb 0xb6c33582d908da 0x19b424c835b0802)) (q (w 0x146c1c483790cde 0x196c332837d09ba 0xd0a447c35b06ae 0xaa21a1c4550646) (w 0x175c447834311ba 0x232433780dd06f2 0x197429c835f0b62 0x197c33886630cce))))) (q (q (q (q (w 0x12aa06ec6730cc2 0x7429cc51f00f6 0x238c3ac8377111f 0x19ac1e582d910de) (w 0x196c20082db1122 0x23bc46ec3090c3a 0x14fc27c87e908da 0xc241c6846b0cde)) (q (w 0x19c4336866306aa 0xf1c3bd889091e3 0x23c647886728ef7 0x153c4718397117d) (w 0x22fe26e85130a36 0x15f41f683950ee9 0x108c44a85670556 0x11b433488bf0796))) (q (q (w 0x100416d866b05b2 0x19c432d86650cce 0x1264337866d0612 0xde41be837b1192) (w 0x19cc32f866311e2 0xaa419b88cc91c7 0x19cc333865d0826 0x214619b8850919b)) (q (w 0x233442888ab0551 0x22ae33986670cba 0x238a466c1cf1001 0x37633080dd1156) (w 0xbf417d851b1141 0x22ae1ad838909ba 0x3ec32c875708fd 0xd7c2eb85b101fa)))) (q (q (q (w 0xeea23fc0e70726 0x97a471c2b107a2 0x187c2fd48f18402 0x23ce46d86728c3f) (w 0xe4247ac2b10775 0x108c2b687b3111a 0x100423784790caa 0x10fc24a488d8612)) (q (w 0x23e6477867291ef 0xb64335839910f5 0xe4429f84f906ee 0xd4c18e85fb1116) (w 0x28447c829d0562 0x11b423786690caa 0x19bc1aa865d111a 0x19c41af85b11192))) (q (q (w 0x21ea446c66d0612 0xe6447148fb853a 0xb1c161843091fb 0x10d4165843291ff) (w 0x240e47e82da9203 0x79c1dc887d1001 0xc8c223844b06a6 0x104c20a82a908aa)) (q (w 0xee605086670cba 0x111440082330441 0xac41e083530276 0x10541dc83d111c6) (w 0x284334866f0ce6 0x21f647e85488773 0x11bc32a83b911f1 0xd7c2d8888d08da)))))))) (q (q (q (q (q (q (q (w 0x23e646483550ce2 0x228617e88a105f5 0x23fc47188f706a5 0x2841dc867311f2) (w 0x11b423786690caa 0x16c4464866f06aa 0xee6446867106be 0xddc3ac888f1141)) (q (w 0x15d433582d910de 0x224415c82b1078a 0x187432d840111ba 0x1522446c6690612) (w 0x152632e839911f6 0x19ac16c852f10dd 0x1fa427c888d0a92 0xe34236853f0cd2))) (q (q (w 0x19c430e865b0612 0x14be1dc88c90cde 0xaa22a4c1d7086d 0x199c32e83291186) (w 0x7403d8858911b 0xbec17e837707da 0x14fc3f484f90afa 0x143242cc2d9071a)) (q (w 0x19941bb807b111a 0x39c06e488d8cb6 0x14dc2a0838f01bb 0x105430f4537911a) (w 0x156c3d9838f0c96 0x238c1e8839507da 0xc1c1828537053a 0x196c20088590606)))) (q (q (q (w 0x19ac16c83b90c3a 0x19c4236866910fa 0x2324337852f0cda 0xc8414688a08a6f) (w 0x4250852d0a36 0xbf41bb801d00f6 0x14fc3f484f905f6 0x79c110428d871a)) (q (w 0x12044008227104e 0xf141e981cf03ae 0x13543388431086a 0x143419588e70a86) (w 0x196c332837700f6 0x195443e866b05b2 0xe3c29f84f90cde 0xc141858589116e))) (q (q (w 0x14dc1468303060e 0x19a443e866b05b2 0x14bc336846d08de 0x19c430e865b0772) (w 0xfe2190c8c90cde 0xb64335832b8732 0x199433488ab05aa 0xee61bd837d0cb6)) (q (w 0x159c3f483731155 0x19941c484010846 0x12061bd837d0cb6 0x235a26ac37901bd) (w 0x14943f4854508fe 0xe2433684810772 0x15ec20243b98cde 0x19ac16c88ab0a46))))) (q (q (q (q (w 0xe5c1dc842110fa 0x153c23684790cd2 0xd6c28785130abe 0x19bc338865b0cca) (w 0xc841bd837d1192 0x101619184468773 0xfb41ca88e30c79 0x1004481866b05b2)) (q (w 0x4ec1e0447f8ce6 0x101622a84048903 0xda407d803f0191 0x1964413822f0b62) (w 0x75c13b4369844e 0x19641b4826a8a1b 0xf4421b81ad03ae 0xc2c1c585890c7a))) (q (q (w 0x142433985d70606 0x11b4334847f0aba 0x19c4464866f0642 0x75c30f839283af) (w 0x105423f855b0f66 0x19a419086730772 0x2324337867108da 0xc8433983790932)) (q (w 0x15d42b3889c83af 0x22fc450866b0fd2 0x146c18486690cde 0xda632d866509ba) (w 0x79c1c5c4570891 0x15d420783d91002 0xda416c866b0732 0x19a433782b90562)))) (q (q (q (w 0x3741c943698802 0xf2c211856d0f66 0xb6c33582d9117e 0x196c332840106d2) (w 0xdec1be88c90cde 0x11b41dc83210ce6 0xc24338846f0caa 0xc8447981d70cda)) (q (w 0x143c29d837e81bb 0xc8628884e083af 0xbac20143699142 0xee6256855486ff) (w 0x19821e5c7b5071d 0x78c12f40dd81ba 0xf0c16383bc8807 0x143e221825e88ff))) (q (q (w 0xe6419582f110f5 0xb2416787a68a23 0x14be47b887a8a5b 0xeea29bc44104bd) (w 0x107a29dc3c50556 0x107e1ff83f902da 0x87a2a0c16d04c1 0x374331454383e2)) (q (w 0x153e238866881bb 0x9ba2afc24d04e1 0xc40a345d78476 0x7ea30fc3bd0776) (w 0x18f6112822303fa 0xc5a332c22704d5 0x10cc2188153119a 0x209e1ed82a88ce3)))))) (q (q (q (q (q (w 0x21661b383630551 0x199243dc3d511e9 0xdb415446658a12 0xcf4421436d86de) (w 0x1d6a421c3cf113e 0x12623adc33705ea 0x1034154487d881e 0x1962447c499111b)) (q (w 0x54c1358801039a 0x22761138901035a 0x2b603580ad01c9 0x232a455c4190931) (w 0x122a45bc3c50906 0x125a45fc45d046a 0x7bc11248c388ba 0xccc1db83529193))) (q (q (w 0x284247848d0446 0x8d424648cb8482 0x227246bc45f119b 0x196407c83910f6a) (w 0x200418a81cd0b12 0x54c18182f50ce2 0x10c41bc848f08ba 0x23941e7889f0866)) (q (w 0x19c606e8663080e 0x5341e082b1111d 0x117440083d7091e 0xde4295887d092e) (w 0x2002447c6670cba 0xf1424788bf047e 0x2276200840f0846 0xf5c46ec23f091d)))) (q (q (q (w 0xae41ba88e891cf 0x187432d88ef075e 0x227429f84f90fd2 0x222c1c885451022) (w 0x1954330888f0bf6 0x198c184866f08e6 0x37433986710cda 0x22fc0b6880086eb)) (q (w 0xb541ea865707fa 0xdd41bb88ef01a2 0x13e4408889d11ce 0x222c1c8853f0a8a) (w 0x223c23986550bf6 0x1984338866d0612 0x19cc06e86630cde 0x10cc0a9848e86eb))) (q (q (w 0x32232bc40707ba 0xdd42a74671807a 0x57443b43758cde 0x108c2b3857d07e2) (w 0xc2433582d90802 0xf141bc84990cda 0x19bc2388669079e 0x1fa427c88e890ef)) (q (w 0x108c4488567057a 0x223e18482d9112a 0x21dc447840111dd 0x19a41e783d50cda) (w 0x187432d83c508e2 0x19841ba866b0cde 0x21de06e86730cc6 0xaa4400841911dd))))) (q (q (q (q (w 0x11cc32a887b11ce 0x199c244845b08ba 0xdd432e839f0cde 0x153c43b80dd0ce6) (w 0xbe447743758cde 0xe4c2a28811116e 0xd541e7866d0612 0xd9c32e866710b2)) (q (w 0xe7c20688ee90ef 0x17ec44588770776 0x19543318673068e 0x1974333885908e6) (w 0xdd406e866f06ce 0x21de1a383ba86eb 0xdd633783750a9d 0x187a2a7c4531199))) (q (q (w 0x103424a488b8f62 0x199c32e8859111f 0x103c24a4891889e 0x217c2a78801112b) (w 0x229244ec44f1122 0x19741ea82db0a22 0x11d444e865485b7 0x224424482db0cd2)) (q (w 0x3741ba8673089e 0xa341e7888485b7 0x221630e865b0cd2 0x114c2a586650915) (w 0x75407b8801071e 0x10dc32c81ad039e 0xc2c33685890a92 0x196c14683030612)))) (q (q (q (w 0x3741ba843b0c3a 0x10e60e78438851b 0x111a2a4c8d51109 0x19741d7839b068a) (w 0x152446a828c8b13 0x10ec1b585b10b12 0x113c1aa866b05b2 0xb6c339837501ba)) (q (w 0x20cc211428d8cc6 0x3dc1c885451022 0x90411d85b10cb2 0x159c36b86408a93) (w 0x100417c84230552 0x19a41ea8497092a 0xc242a4865508ea 0x123416c86670cba))) (q (q (w 0xdd42278489078a 0x237c154454981ba 0xf3c1ed839b080a 0x199c32e85490cda) (w 0x19cc22784890cd6 0x113c46a80dd06ea 0x3741ba828d0ce6 0x37633082db0cc6)) (q (w 0xa3622981eb0895 0x12a216dc4150929 0x7c444c437580f2 0x15260aa83e28737) (w 0x5e22c4c4090551 0x3ec06c45b1830a 0x102c0e784348c3b 0x19763b683908cab))))))) (q (q (q (q (q (q (w 0x198e24782411115 0x109a295c52b0551 0xa7c1c346658a8e 0x19a608082708ccf) (w 0x21ca335c0ff04e1 0xbc4420466d849a 0xc8c22884468daf 0x14b442882a89067)) (q (w 0xf4c436452d880e 0x198e1e786629083 0xe4a06ec0dd0cbd 0x2146211865f8a8e) (w 0x1dd2436c32f064d 0x123a442c3bb059e 0x106a445c3d7049e 0x61413048918546))) (q (q (w 0x10a245bc41b113b 0xc4442985478a8e 0x23561248270919b 0x123246fc79904bd) (w 0x1d6c24448e988ba 0x115c24b48ef8926 0x23d6293855a91e7 0x10c247bc24b091d)) (q (w 0x23e620984930906 0x125247dc1870929 0x6b413748ff840a 0x241619c84669207) (w 0x199442949078916 0xf1421449098622 0x2436117868e9217 0xffa487c54b0721)))) (q (q (q (w 0x1d7c0ca49118732 0x244e06684aa8ebf 0x98a48ac0cf0951 0x34311491783d6) (w 0x99248cc6850022 0x247627f891b81a2 0x246248fc0d10ce9 0x1840d44919800e)) (q (w 0x248e0b982609243 0x1762492c1bd034d 0x34433f492781c2 0x6aa495c6751253) (w 0x6a224fc1a9093e 0x4dc1de492d8392 0x24c61bc838e925f 0x14d61c7853506ed))) (q (q (w 0xffc1fd82f305bd 0x1fae3f582fc9267 0x9d2342c6851231 0x9c248cc1d10492) (w 0x72c13949358486 0xcac1cc88c6926f 0x7ac2298448918f 0x24ee09b81a29273)) (q (w 0x1a1249ec2f907c9 0x109a49fc2430492 0x20dc21349418802 0x10bc0c281a6906f) (w 0xbbc18b49439032 0x251e03f8114928b 0x1134223820103ed 0x252e13786b69293))))) (q (q (q (q (w 0x6aa4a6c1410445 0x51a4a7c1130222 0x25461dd83c302a2 0x16c41fc49538562) (w 0xbe41c345b187fe 0x255e24b849512ab 0x12524acc80b0e61 0x6c445d495b8756)) (q (w 0x9fc1d0881c9177 0x25760e6826e8743 0x257e015802d0785 0xef24b0c08d01c1) (w 0x203c2c44963879e 0x25961db81488b13 0x259e25084e70261 0x111c447828510b1))) (q (q (w 0x223e227895b089e 0x7f41d488950bbd 0x223c246885f0912 0x112422382850106) (w 0xbcc1ff488f889e 0x1742c142f387f6 0x14c2ca495b80ae 0x10a24b4c95b0c0e)) (q (w 0xc24428496b861a 0x1fae3f5839290a3 0x3c42c7496d8612 0x1c924b7c6b70c02) (w 0x11d439f497188ea 0x25c25949738d22 0x25de0d886c692eb 0x1aca4bcc30905f9)))) (q (q (q (w 0x108c21283090362 0x1acc02e8600884b 0x58425484ea92f7 0x168c0e286c282c3) (w 0x34003851c92fb 0x6fc0dc897f8e5a 0x6fc0dc85de9303 0x3400386269307)) (q (w 0x161c17e49858d42 0x44c08881a28b0f 0x261e095800d000e 0x9824c2c0111309) (w 0x444c3498982d6 0x1c0068514930f 0x60c130498b8c1e 0x183c008898a931b))) (q (q (w 0x34008862a9317 0x1e724c7c6bb000e 0x20623cec4490c8e 0x2066219843705ee) (w 0x5340fe821704a5 0x26461cc83bc84a7 0x264e0a9814d0345 0xfea40fc81f08c9)) (q (w 0x207c2314995881e 0xc2c18886fa88c7 0x1c441af85bc903f 0x426580d4932f) (w 0x3563f482fc8003 0xbea265c4070865 0xb6417e499985b2 0x267609f82249337)))))) (q (q (q (q (q (w 0x24ca20dc2f90835 0x92c13a499f82e6 0x125420d84969343 0xd7c07a89088837) (w 0x257c0a181a89347 0xa401781a8934b 0x87c4d4c947134f 0xbd41c349ab8446)) (q (w 0x1e944d6c33d11d6 0x22b24d7c1850932 0x22b6245848d059e 0xc6618c829d0635) (w 0x68a18dc2a3062d 0xe424d8c185030e 0x228c30c49b38612 0x26d6238846d0c2e))) (q (q (w 0x26de0d4804502fd 0x54c0a6811f1326 0x26ee01f80c29373 0x10dc20a814b1315) (w 0x52c13b49bd8862 0x7344804277829a 0x180413b898b082a 0xaba13bc0e701f2)) (q (w 0x1ac17f80190642 0x65c27984c50a4e 0x26f4181860712d2 0x18342fb82b907a2) (w 0xc861d78583025a 0xbfc1608019006d 0x66185806b0726 0x105441c89b50c21)))) (q (q (q (w 0x185c22788ee806f 0x181423684710c32 0xc842fd42c18c1e 0x240413b81ad037a) (w 0x160c16086110782 0xdc16582c3062a 0x126201bc415024a 0x10ca13bc495135a)) (q (w 0x181413b42c1879e 0x23ac2e843218c1e 0x183c302849911df 0xdc30549ad882a) (w 0x11cc2fe4037935a 0x8fc4dac617135b 0xf7442f848f089e 0x26fe1a48222937b))) (q (q (w 0x8d44e0c4750bf9 0x123422e889f0c22 0x26f64de898b08ba 0x126c4e1c41310b1) (w 0x23bc24186050c1e 0x26f4307860507b6 0x181430789c2938b 0x1814307875b0862)) (q (w 0x18424e3c9c5137a 0x23e442c49c988e2 0xc8247cc60f0c0a 0xc8647c842f0592) (w 0x181419089c30865 0x271c4e289bd0c1e 0x23e60f5825e8643 0xf9a4dec3150551))))) (q (q (q (q (w 0x27162438157059e 0x15d21f7c15f07dd 0x186a4e3c2cf058a 0x2c2d849cb881a) (w 0xef409d813703ee 0x61443c898b07a6 0x181419583ff118e 0x126445849cd8732)) (q (w 0x144416f82a30af2 0x181402483f70c1e 0xc9428a43f78732 0xfdc2268579856a) (w 0x186a1fbc3990092 0xbcc15882a9080a 0xe64307860507ee 0x111c22c89cc87ef))) (q (q (w 0xa8c3238323080a 0x272c15444598732 0x183c302800308b2 0x22c24e5c3f70656) (w 0xad42bc8459111a 0xcac1cc860f0c0a 0x186a1fbc9cb07ee 0xac41fb445988ae)) (q (w 0x15e61cc888e87ef 0xaa21fbc3f70c36 0x231a4e5c40907a2 0x115c4e583e7053a) (w 0x79c224864708a6 0x5bc19589511316 0x1814001804902ea 0xe641e181510c1e)))) (q (q (q (w 0x5e20b7c3f70aea 0x20c0f585150286 0x49422c84470892 0x5bc1fb83990786) (w 0x15de2bb851488b3 0x15dc00281f312a1 0xc9422645778786 0x5bc0b48577118f)) (q (w 0x54422c898b02da 0xfdc2ba83990786 0x14540a287d09397 0x112430d844f1396) (w 0x262c0b4816d0aee 0xf0c0a8816f08b2 0x5be1fb85750732 0x115c22481e70fa1))) (q (q (w 0x5442bc840f1316 0xfec1fb85750786 0x5be30d839902de 0xf9a1fbc8eb0935) (w 0x8c413844598596 0x15de11d848e8937 0x804221808303f5 0x272e16c87448af3)) (q (w 0x9ba4e6c201043d 0x1140d149cf8372 0x87c03f81fa808b 0x1140d449d18446) (w 0xbf44538612808b 0x25a41858795032a 0x17ee2fd85830c0e 0x229e0e981cd1315))))))))) (q (q (q (q (q (q (q (q (w 0x274e12582451315 0x2756308816f0c2d 0x16224ebc46d08d6 0x123c40c848b0672) (w 0x15ac09b89868673 0x5c44a34589874e 0x182a4ecc25f04c2 0x1e5e3cb858301f2)) (q (w 0x1a1241bc379106d 0x32a4edc1d3039a 0x118415440cb8112 0xe7e143839e88c3) (w 0x25ba49fc239127d 0x3f449a496f8f2e 0x2466080891893bb 0x177a36bc2830dad))) (q (q (w 0x2944ce45df8022 0xd0e1b28342933b 0x22c21b2c10f0741 0x4340b043a18d96) (w 0x22b640588ac82c3 0x232a1fbc12707ed 0xc03348b186c6 0x12416f406580ca)) (q (w 0x177a033c3f907f6 0xe041a145df8256 0x14be142852e8687 0x2612465c81304dd) (w 0x11a422449858d42 0x4fc31e49df8c8e 0x278e0e2827293c3 0x9ba4f2c7b3071d)))) (q (q (q (w 0xc2c2d349e78462 0x6140bf49e98e02 0x18aa4f5c1a3008a 0xb7a4f6c00f0026) (w 0xeac03342ef85de 0xe9c4f8c2a513df 0xea41d5843293e7 0x27de0a088ac93eb)) (q (w 0x7cc4c781670235 0x88a4f6c9ed03ce 0x11fc1f349f793ee 0x1240bc49f9877a) (w 0xf32024c3fb07f2 0xd0404643b98772 0x166418686f293f7 0x122c100822093fb))) (q (q (w 0x2806008894e93ff 0x1c00680110ac9 0xb641f94a038e62 0x281e0b481a2940b) (w 0x88241ac1d31069 0x7c43ce4a098142 0x283620a84989417 0x283e20a846305b5)) (q (w 0x150a508c18504b9 0x45a1cdc39b0296 0xe9c003800d0022 0x28560f185de9427) (w 0x1bf250bc0110221 0x9ba50cc5a3061a 0x28761258a1b837e 0xa1c1418299083d))))) (q (q (q (q (w 0x287e50a825e883f 0x69a510c1d10396 0xbc1104a238392 0x882512c1f10a86) (w 0x289e0178139142a 0x1192514c4630929 0x224620d8a291122 0x28ae2b582b50781)) (q (w 0x28b601580290445 0xb2616582c9091d 0x28be0f881e308cd 0x28c644881871451) (w 0x882519c1b30b05 0x50410f4a358146 0x88c09d8a14946f 0x241c2bb4a398442))) (q (q (w 0x28ee0b78612920f 0x24162458905091d 0x250c139806d00c5 0x10cc17b840b082a) (w 0x29c0e684370016 0xbc5098251028e 0xf04102814d0436 0xd44247889f0776)) (q (w 0x284a4a1c3cf0692 0x123251ec235047e 0x442d74a3f84a2 0x170c00385c3001a) (w 0x8f409982228b5f 0x4400381128b87 0x290e50989de9483 0x4400680070c69)))) (q (q (q (w 0x10b424546358dee 0x11c43434a45892a 0x178a524c68d148f 0x15640cb4a4b81a2) (w 0x2914137455987da 0x276e10f89da948b 0x276a526c3cf0c3d 0x734095811108e6)) (q (w 0x44006800712fe 0xeb4227845d0bbe 0x9bc0e68823148a 0x276e227848a9047) (w 0x291637982d90e05 0x147411d84730d09 0x1f940068011000e 0x105450983ab0bbe))) (q (q (w 0x293e411824b048a 0x8ec34284750a31 0x294641182450496 0x92c11d84750d09) (w 0x1c3928823048a 0x208c125824514a2 0x29444b8800c94a3 0x914125823b0d0a)) (q (w 0x25c40084a519046 0x92c122868514a2 0x62c52688230476 0x9141258a130476) (w 0x27d44c349719046 0x9144b88801038e 0x68a400c8230496 0x114313497182ba)))))) (q (q (q (q (q (w 0x10cc24282da8c4f 0x293c40081cd1046 0x11cc23a873a9003 0x34438748239492) (w 0x293e23885ea9493 0x3400880070a99 0x44003863a8a9b 0x3442e84a51801a)) (q (w 0x19f252ac5db14a7 0x166252bc6891336 0x5252cc0e901da 0x1c545284015801a) (w 0x296e3ea819494a3 0x3400880070a31 0x444bf47258e4a 0x14c097880292ff))) (q (q (w 0x163435185ff012e 0x1ee417e4a5d8b6a 0x11ac2f847b9832a 0x2986068861294bf) (w 0x298e4d9805d0ed9 0x26521c5c1eb0715 0x27c089499582da 0xf5c47b4a658136)) (q (w 0x299e068870291ef 0x200a534c05d0de5 0x21cc2f24a6b80ba 0x6bc02984b294db) (w 0xeb41d4848894df 0x20fc3ab86c094e3 0x20fe0a981da8eaf 0x6e412e82170345)))) (q (q (q (w 0xa6c1d04a7382ca 0x112a53ac287050a 0x5044d84a7783e2 0x29ee0c3807494f3) (w 0x1e6209ac1350351 0x29f602281a900c2 0x220a53fc1630325 0x10ec4e8435b86b6)) (q (w 0x65400d81309107 0x11fc154401b8326 0x129c272801a8263 0x2a060ba81a689cb) (w 0x12ac541c51f055d 0xb040c28818950b 0x2a260da896a950f 0x24ea545c04f0351))) (q (q (w 0x193c15449b7936e 0x21c4189831506da 0x2a3e0fe87e2951b 0x23aa548c7b704d5) (w 0x2a4e20a84991202 0x109c1c8840111b5 0x141428388110f66 0x2a5604380d891b7)) (q (w 0x123a54bc4070581 0x93c20983dd06da 0x2a6e20788a29533 0x10d440782f90551) (w 0x83610680e4953b 0x9da54fc24504e1 0x104c1544aa19202 0x2a964f2855a9547))))) (q (q (q (q (w 0x65a433c8671071 0x20c0fb4aa7835a 0x46427e82669553 0x99e20384348233) (w 0x4c61cc84550261 0xd8227ec3371539 0xff2298c4dd0a62 0x209a54ec183030e)) (q (w 0x105e21a8437082e 0x105c413c3131379 0x87c02289a8937b 0x26aa4d4c141129a) (w 0xb3c2a449ab808a 0x226a2a4c7d313b6 0xc5441c489b82ae 0x2ab618484289557))) (q (q (w 0xe3a098c40d0261 0xb643dc440d88fa 0xf4418a8436955f 0x11f449884989563) (w 0x140c1f7826b0802 0x13cc3b3857b0f66 0x139c1cb801b09de 0x57c25684d90aa2)) (q (w 0x101c451401b8876 0x139e55588ec87df 0x9041ea836f091d 0x24c62bd83f28aa3) (w 0x2742555c1570865 0x2441114ab38266 0x10ca55ac0e5025a 0x71c44c43398672)))) (q (q (q (w 0x65255bc23b079e 0x1b1c38081af00ae 0x2aee01280c69573 0xe4a416c1af1059) (w 0x4b40c8476d8eda 0x244130822302ba 0x64625a84d701ca 0x1c00681110449)) (q (w 0x2af650a812b0022 0x66255fc0fb0be9 0xff23c5c0e50f16 0xf7419c44118822) (w 0x4d60e081349583 0x17d2208c16d0821 0xf3c3454ac381fa 0x74c5604ac58d0e))) (q (q (w 0x165418485a09583 0x2634137481f903e 0x2b261eb83c0958f 0x1792565c33d145d) (w 0x75421b4acd81fa 0x6ec0d34acf87ba 0x24342d94ad182ca 0x8b42db490d9042)) (q (w 0x174072422d9042 0x70409981a89043 0x4cc43081a895a7 0x4ac0068a4095ab) (w 0x1174123848c9483 0x7e404380e095af 0x1fc0634ad990d6 0x1f4c22d81f9011e))))))) (q (q (q (q (q (q (w 0x2b5c01e824f10be 0x2b6e5388ad70bbe 0x1f9456ec85f1425 0x166c2524adf889e) (w 0x2b8631882a88b37 0x123c22d83db11d6 0x7542ef4ae3891a 0x89c40a4ae5839e)) (q (w 0x2b9e0d785090322 0x2ba63a484070e85 0x88411e82331579 0x2b6656c825e95d7) (w 0x10ca576c4710a31 0x25fa577c3dd03aa 0x29041fd497f8e5a 0x296c1c84af19426))) (q (q (w 0x9841bc815d14b7 0x2a8420b4af38932 0x98416d818308b6 0x2a645774417913a) (w 0xc2446d87869533 0x78412f4aa18362 0x225e0d8889695eb 0x87a57bc4710a39)) (q (w 0x1c0068af98222 0x7c444e8a2895f7 0x2bf63e0825f0bbe 0xa94153838709d9) (w 0x2c06235871c95ff 0x2c0e092811f15f9 0x151e18485471365 0x1d9c2b384290e95)))) (q (q (q (w 0x37440f8757032a 0x12d455c85a6960b 0x22e41a94ab98a52 0x119c2218ab914ca) (w 0xc0c18b82a30532 0x1c0458283db086a 0xdac06e815d12d2 0x1eb42468721078a)) (q (w 0x60c0b5818506d6 0xa8e092826104be 0x23a233c1b10a8d 0x2afc151408f8682) (w 0x207c3ab8a5a8547 0xbd418b475781ba 0x1d5c52dc901086a 0x9840ae818301c2))) (q (q (w 0x299606e8969113a 0x1c84532837901c1 0x2ee15180bb01ce 0x17d2151c30b0f6d) (w 0x1ed43c340bb8176 0x2afc05d47b59366 0x177c52082628177 0xf744788a4084c7)) (q (w 0x25a4130815d160a 0xf141b5848d14e2 0x98a3dbc0dd0f5a 0x29c43db8247049e) (w 0x65a05dc0bb06d6 0x12d426b8815041a 0x1c82106c1af0a12 0xadc1a940bb8176))))) (q (q (q (q (w 0x205655f80ba8f6f 0x1a423abc7790ead 0x2054532c75108de 0x2ae6227889e902b) (w 0x11d423986f90dfa 0x1bec41b8756957f 0x8342b78abf103e 0x19f43598595035e)) (q (w 0x3744b480e70c0e 0xc2c106890e906f 0x167c55c85a2921f 0x2afe487847508e6) (w 0x2c1634186210949 0x2afe06e8abf0ead 0x2c1e2fb860d0949 0x25a412c8b05157e))) (q (q (w 0x195c4c74abf81ba 0xbf416c84170d7e 0xc2c1c8853f0fd2 0x1ad42c786b10eae) (w 0x3744b48a71157e 0xa54239872a8eaf 0xcb415e83610a66 0xbfc1c9827b05c6)) (q (w 0x834294854b05fa 0xde456c42958616 0x2b5c08288370eae 0xd8640a80e706d6) (w 0x2c1448785850b35 0x14ce06e87dd04b2 0x18642c182a31059 0x25a429986010bfa)))) (q (q (q (w 0x75a151c0dd0f86 0x11bc57441d78e0a 0xcb415e81d705b2 0xe4c44b827b05c6) (w 0x152c2b782fd05fe 0x1004185820d0a52 0xcb423785a4865b 0x1f7458283790932)) (q (w 0x25a43e182a30fa2 0xd8406e825901ce 0x2ae438e42a3902a 0xcb623a84730e2e) (w 0xff4127816d1481 0x2914200848f0e32 0xbf421383c505aa 0xcb438d89fd1512))) (q (q (w 0x1c5410685290ade 0x16640d786f300ae 0x374073836b15ae 0xa8c30586810d6e) (w 0x1df4281420d902a 0x83438f882d065b 0x1a042cc8057035e 0x39c15186b70de6)) (q (w 0x3ec2f0420d81ba 0xdac56d825e8547 0xde444e849886c3 0x89c3d683c508ce) (w 0xc4c1c344679542 0x73c22d8533886a 0x166e50682db082a 0x166c2f784670bb9)))))) (q (q (q (q (q (w 0x3ec07382a306c2 0x9aa151c0fb0bca 0xcf4299432d865a 0xd8616d8415141a) (w 0xd82299c46f0be5 0x14cc2ec4361839e 0x83407d82a30a67 0x522106c0dd102a)) (q (w 0xdac458808b1576 0x1eb4050822302a2 0xde41c842a38482 0xedc57183e28b37) (w 0xc9c1a982810f3e 0x7c411181510546 0xdac05087ad020a 0x202c40680bb1412))) (q (q (w 0xd4a05dc20d0482 0x22c43abc3b7064e 0x23c06380390292 0x7c4246822302a2) (w 0x28241b580a10f5a 0x90440680bb01f6 0x11f419640bb841a 0x6bc573854b0726)) (q (w 0x3744b485a70616 0x1c8438087510c36 0x1bf40f88a088efb 0x6bc196846b044e) (w 0x3744b486ff0b2a 0xb8c1bd85308f3f 0xbf41c88393057a 0x2b9c294854b05fe)))) (q (q (q (w 0x169430c87110616 0xaf6374872f0e3e 0x89c0c8854b0819 0x11ac2d14191865a) (w 0x25a442b8191035e 0x10415b419181ba 0xd4c14f808b0062 0x78c2b8882f08ca)) (q (w 0x1060508a090446 0xcb455e84151079 0x104113823d0466 0x6441bc8499092e) (w 0x1f044b480a110ae 0x275c309404181ba 0x9640208b068323 0x103642b8b008083))) (q (q (w 0x1df43cf82bd0082 0x2ec10680e70152 0x10606e8969020a 0x41623588570d85) (w 0x83405d80410d8a 0x17cc42b8a5e8083 0x754403822288cb 0x28545754531847a)) (q (w 0x83405d84648ae3 0x1ab2020c04101f6 0x83638980bb81a2 0xc823beca4b0bb5) (w 0x1e7e0d88615006e 0x1802403c0d10e25 0x20b635a881581a2 0x2332417c0d10b2d))))) (q (q (q (q (w 0x3ec2e84837878a 0x7660aa81d8907b 0x1a7e34f86250949 0x1a72458c13b13a1) (w 0x52c2194a5f94ce 0x99c480894494cf 0x1bc24a2c40707fa 0x177c56f4ab981a2)) (q (w 0xde443582949577 0x201c4948477121e 0x25a455c882f0152 0xd4c0188964852b) (w 0x1234111857902a2 0x2841208a090f5a 0xc606e836b052a 0x88a0ebc35703ad))) (q (q (w 0x75a14ac12d044e 0xd6c1c8876905da 0x75e366830b0f66 0x75c279825b0329) (w 0x3440ebc1af0e22 0x65c14a826a85db 0x2ae4176882e852b 0x25a4073869f0062)) (q (w 0x10452f804101ba 0x3ec020877c85db 0x2a8430a42ed85da 0x1f4c2278227113e) (w 0x11d430884730c2e 0xd4c002896486af 0x1f4c0a8857903f6 0x88c3d6848d1412)))) (q (q (q (w 0xd5c2fe80a10482 0x181c30d836b15ae 0x12e400c435781ba 0x136426285270f66) (w 0x660d7829509e6 0x140c3b387950321 0x11bc2fe80a10032 0x25a40d783570c32)) (q (w 0x17dc07380a90b06 0x374303860b0c1a 0xbb441e804105da 0x6441686928033) (w 0xf3c24740198082 0x9745088a408083 0x64444e85de8323 0xeea12ec7c10323))) (q (q (w 0x2bc2176c2870502 0xd5e2038267039e 0xd6e12e854115e1 0xd541c4890b091d) (w 0x97612e84988713 0xd6a25cc2590949 0xd6e3e0888b15ae 0x37a262c03900dd)) (q (w 0x5b41fd44d9870a 0x60c037482d913a 0x274516800704c2 0x1ce204ec4030072) (w 0x4bc0ad83d707ba 0x2794279412f825a 0x2744c4811a82b7 0x100c39886eb1406)))))))) (q (q (q (q (q (q (q (w 0x230c12e409d901a 0x1c008801484bb 0x20f610085de802b 0x284c0068a4d0a31) (w 0x233a485c0070022 0xdb44dd48cf839e 0x21c06f838311d6 0x23ac06d490f824e)) (q (w 0x10d40ec84309253 0x226410e80c883b3 0x116c154855105a2 0x202c1b6848f091a) (w 0xe0c455436d8482 0x1f4c0a889d09377 0x177c57d49e5891e 0x297e08a8af89423))) (q (q (w 0x1d0a550c0d10e21 0x18cc2524825904a 0x29aa319c2590dea 0x12da37ac20f0422) (w 0x12de25985030426 0x2b6637a8abf84d6 0x1a1256dc05d01e6 0x1a1c562888b08ce)) (q (w 0x1eb43e9868d08e2 0x1a4456b832d044e 0x1741b580f315b6 0xa1c546446781ba) (w 0x1c2438786638cc6 0x2a36538847508e6 0xdac33f870d0b2e 0x1fbc56b890a958b)))) (q (q (q (w 0x10d421b889d07ba 0x227420d4adf94e2 0x1d1c1ad844f1146 0x9721adc74b0e72) (w 0x272a3f7c7ef07ba 0x242c12e82fd0816 0x10cc123824f0606 0x29c43f787ad086e)) (q (w 0xc0c56f424f86d6 0xd6c12783790722 0xdac23a847306b7 0x133429f84d30a4a) (w 0x217c16d86848fdf 0x93c24882c085b7 0x113c34684710d0e 0x1a443458ad705b6))) (q (q (w 0xdac26985250fde 0x149c3d9835a849f 0x11cc109819909e6 0x5741b580dd08ea) (w 0x2a64485435b84c2 0x7e42388013121e 0x2b5c16d844f0d1a 0x1a44345858b0bb2)) (q (w 0x394048825f06b6 0x1741b58a71049e 0x6b40798ac501ba 0x18cc23381af0362) (w 0x5220fcc0dd0032 0x940f883410eae 0x123406480c502a2 0x88c110880d0f5a))))) (q (q (q (q (w 0xdac0fc80a10482 0xd0c15441f98032 0x2ac4273874d0826 0x1bac398879108e6) (w 0x1d442d285330d1e 0x6b40d88749035e 0x1a3c06e86ff15b6 0x4ec39e424f83f2)) (q (w 0x89c2388223013a 0x28442b832d0e9a 0x27607986ff00ba 0x2a4c2b8823d1471) (w 0x11c439e875108ca 0x1bac39888570e9a 0x6c43a481ad0142 0x1bfc02e82bd013a))) (q (q (w 0x6412780a901e6 0x1bf204ec1f901ba 0x2a4c1b041f988d6 0xaf611e8670849f) (w 0xb6e5588aa309cd 0xd6e31086830971 0xd861ad846f0139 0x964235872b0949)) (q (w 0x11ac324446590ae 0x2741b0885708ca 0x1bc40688698813b 0x6c4546870c86c3) (w 0x3740188adb035a 0xdac378869b01e6 0x25941a944658cfe 0x3242bc8151004a)))) (q (q (q (w 0x1eb4504848d0446 0x119405084678482 0x1632232c71106d6 0x1a9a018c0f30062) (w 0x29c435186a90cc6 0x6c40d7803101a2 0x2b6c23a8473035a 0xd8448f836b01ba)) (q (w 0x1d8c00c809d08ca 0xc600c809d08ca 0x119e050836b08cd 0x12e611981e71411) (w 0x119401884670ec5 0x19fa018c09d0032 0x11bc33a446588de 0x15e623284e781a2))) (q (q (w 0xc0c18483570e19 0x6c3b4813b0e16 0x9ac113847d0446 0x13cc3b387b30a06) (w 0x1c1c105825b032a 0x165c38986370e0a 0x3cc02e847703ae 0x11ac387846d0e12)) (q (w 0x6c416d870c8037 0x12e41a1801b035a 0x11b423587090e1e 0x75c2f187130b2e) (w 0x1c1c050847701e6 0x1a6c378805d0d9e 0x6c068869e8037 0x37404e80310af2)))))) (q (q (q (q (q (w 0xd4a018c7210037 0xc4c3b2409d856a 0x12241ea88ea83af 0x222c22785e504ba) (w 0x1c7c38b871d06d6 0x1c54237847508e6 0xc4340869d0da6 0x28bc246425b8036)) (q (w 0x28e44dd82a884bb 0x1c5c11382a30aa2 0x11c419685e50e3e 0x1c5442b871d08d6) (w 0x374379805d0da6 0x26ec1b642a38142 0x2b5c15e822314a2 0x284369836b0482))) (q (q (w 0xb6c206871e85b7 0xc415187970bca 0x6400d825b0d3a 0xaf40eb85308547) (w 0x93c01841d78142 0x1c6c2cc81d70ae2 0xa8c0d681b1035e 0x37400c825b0142)) (q (w 0x6c34e86d30e2a 0x103c16f83fc8063 0xef2127c9bb02da 0x221212dc157029a) (w 0x34401842a3868e 0x200dc01b0e06 0x80424a400180f6 0xf5447740319452)))) (q (q (q (w 0xdac227886b0912 0x11cc3e886110c2e 0x183c302861b08ea 0x11cc4ea407b8bfa) (w 0x24c427742bd88ea 0xb6e0968193072a 0x53c1b689bb1315 0x28240648223011e)) (q (w 0x90456b848d018a 0x23e050860506d6 0x186423588570c2d 0x1ec2ff861b011e) (w 0x123203dc0190036 0x4c28c408f88a6 0x11b430840c5801e 0xfc47643138c32))) (q (q (w 0x14f2038c07114f6 0xcb600680070022 0x191439386e10edd 0x112404187a286af) (w 0x2aa4224436d888e 0x23ac1c3440d888e 0x125424c8901067a 0x3c14185b08a63)) (q (w 0x155c2144551850e 0xe541e2830907e6 0x227c20684890c2a 0x186c227879f15ae) (w 0x184430b815f05b2 0x11d4239836b0c26 0x9642fe87d1057a 0x262a2abc6090c0e))))) (q (q (q (q (w 0x18542c1803703ae 0x183c30281b1035e 0x4ec01b8a1083af 0x1814504822303e6) (w 0x15c625c80a10c1e 0x15c411e80371315 0x15c630b84b90c22 0x15ec1f980d306c9)) (q (w 0x88c096819309de 0x23ea1b2c15f0142 0xeec1a9806f087e 0xaa422c82c3007e) (w 0xd0c4dd80710eca 0xd9411e898b0ba2 0x1ee4027895b00b6 0x75c2b886150612))) (q (q (w 0x1844050860f0c0a 0x184c16c815f08da 0x12e4303860913ae 0x155c30c846b0c2e) (w 0x9642ab84670c36 0x6c00c80dd00f6 0x6400d860a8033 0x57420087828033)) (q (w 0xe541cf83f307da 0x18a435c81188037 0x19a00cc01900b7 0x73c2c7407191c2) (w 0x1ee181830b086a 0x1a4a08cc87905e5 0x110424541d781a2 0x1b0420a807a847b)))) (q (q (q (w 0x60c520407b8612 0x44239851c85e7 0xd0e3428007001a 0xfca1b2c473148d) (w 0x34430d44598ef2 0x155e239868888cf 0x17418489030f71 0x57c16c89b50d16)) (q (w 0x19d433e824d1002 0x155c23584730d1e 0x19fa2abc01901ba 0x1ab22abc55708e6) (w 0x11cc348457188ce 0x283c51845578aae 0x9c412682430e6a 0x11cc2ec457984e6))) (q (q (w 0x155c00c857901fa 0x9841d482f28af3 0x9c412482430c3e 0x17d42ecc0fd04e6) (w 0xe7c2ab85790032 0x292430b45579046 0x18a62ab85798d52 0x155c31485d90be1)) (q (w 0x155e411839f0032 0x1c742ecc4730d01 0x4841f145578aae 0x113c4ed836f081a) (w 0x1e4412688010fa6 0xdbe00c85570ad6 0x181a314ca610d49 0x10b4476466381a2))))))) (q (q (q (q (q (q (w 0x73430f812b07a2 0x10341398249075a 0x19c64ee80fd10e6 0x92449f846f1405) (w 0x19c429946878486 0x64400836f0aae 0x90c3fb8a128ce3 0x272369c2710492)) (q (w 0x112c0f68117013e 0xb743b2804b0646 0x125c24a82f9070e 0x734509817b08ae) (w 0x3f41d3828703a6 0xbd4298409d8da6 0x1a1c20a8499086a 0x404032809d04de))) (q (q (w 0x19c414383a70da6 0xdbc2ab80191002 0x1f4407885a0813b 0x1ecc2b383910852) (w 0x207c0cb84f30ece 0x1eec0e5837912d2 0xf140968147000e 0x6b430f89f9075a)) (q (w 0x934124824306da 0x37400c827104e6 0x27604e836f0aae 0x1f4a0f6c4650e21) (w 0x3f4299824d06d6 0xd4c05b80d888cb 0x26ec47587650562 0x61c24a843f0a66)))) (q (q (q (w 0x9c413986870f76 0x27414383a70abe 0xdbc2ab801908ca 0x5540a583bc813b) (w 0xdbe0788580816f 0x1cd2232c1250835 0x14c61388273131a 0x19c60e981cd04c5)) (q (w 0x296c506473191f2 0x1cc41378735082a 0x15243c847318f82 0x14c4080873104de) (w 0x152600c8557013a 0x106c0ee8441016d 0x9bc2a48ac704be 0x27429881010e62))) (q (q (w 0x125205bc0190aae 0x28cc30a4549913a 0xe443ea81988eaf 0x12640c4837902ba) (w 0x11044fc812d113a 0x1cd43c8825f0a92 0x2dc126824904da 0x4044b48731103e)) (q (w 0x155c06e853101ce 0x6204ec019013a 0xeb42ef40b784e2 0x14c6509879d06da) (w 0x2dc12482430fee 0x2742ab80190abe 0x1a1423a890a8a93 0x9bc3e3845303a6))))) (q (q (q (q (w 0x9344ae824d1016 0x3f429980190aae 0x62229c0190a92 0x57c3a045498abe) (w 0xa7c26c46858d4e 0x112a26cc3e7053a 0x21c1a6846903ee 0x4b406c83c10116)) (q (w 0x1cc63c884b5032e 0x169c07884d50721 0x1f4426c87310a96 0x14c40e5881f12d2) (w 0x9cc0d682710492 0x642a4853313ba 0x274229855701ba 0x13562b885e288a7))) (q (q (w 0x27400c845301fa 0xea418b864a88a7 0x290a150c2a1054a 0x235432943178bbe) (w 0x263400c809d126a 0x2b0c229801904e6 0x1f7a04ec019013a 0x9cc124815513b6)) (q (w 0x228c3ef4453959a 0x24d42298a51030e 0x643908acd04e6 0x27604e86810aae) (w 0x2842229caff0bbd 0x9ba26cc12b0022 0x6404e85318472 0xcc4454811c8a93)))) (q (q (q (w 0xe1c025829b066e 0x125c24a82f905ba 0x282411181e50402 0x5ec50484530142) (w 0x21cc2a481cd03a6 0x222408080650472 0x772025c019013a 0x126208ec121024a)) (q (w 0x61c3d9817b8b36 0x52c0cb81dd09e6 0x39c0508223025a 0x404025881f12d2) (w 0x9bc0d680dd1112 0x12e00c809d0472 0x174216ec1010a19 0x1742ff445386de))) (q (q (w 0x8e4334450d8d32 0x12c46985f48a93 0x19c2025c019013a 0x9bc3e085578806) (w 0xa842ab85308b37 0x27411c82dd0b36 0x772150c04b0032 0x88c0a582dd958e)) (q (w 0xa842a485310142 0x6404e82390096 0x6411c8a6c8097 0x1c2025c04b013a) (w 0x17f204ec4070da6 0x292c2e842a1857a 0x3f4298c5db057b 0x26ba05bc0b70032)))))) (q (q (q (q (q (w 0x284c4a282671202 0x1c4080826d074e 0x90c1248407013a 0x2b0c13940718aa2) (w 0x6402580b700e2 0x2740e68652813b 0x2dc03882430492 0x1e42038c0190096)) (q (w 0x1254231809d8732 0x3f452a81ec8a93 0x6405b824d04e6 0x125417887768aa3) (w 0x290400689328aaf 0x72c50980490756 0x60c2a483fa8093 0x154402481dd030e))) (q (q (w 0x2dc12682490486 0x299403880190096 0x12600c80b7049a 0x90c4fa854104c5) (w 0x2bc2038c26f0492 0x101c24a87c111e2 0x12403881d3039a 0x98a05bc0190096)) (q (w 0x17d21fdca1313e2 0x2de00c8873016e 0x284c49989f11481 0x2dc12183fa8a93) (w 0x12c03881d3039a 0x772038c0490032 0x9c413781010a82 0x1c402480190096)))) (q (q (q (w 0x2dc2a08734816f 0x2de00c804b0092 0x2bcc0ae84010f01 0x207c2fa85ef04c2) (w 0x39c43985e512d2 0x246413781ad04e2 0x12403880b70492 0x1252024c01901ba)) (q (w 0x7342038aff107a 0x2a742ab849880e3 0x135403881dd030e 0x404439804b1412) (w 0x12411c826f04e2 0x15041fd40718032 0x12c0388a0903c6 0x12e00c80490472))) (q (q (w 0x9bc0a580a10445 0x64024804b0472 0x12655086aa8033 0x186a025c78f0d39) (w 0x2de3568071900e 0x40609284570835 0x16da121c15504dd 0x16aa1fdc0f301da)) (q (w 0x16aa2a8c0f301ee 0x155e2de85b501a2 0x166e345846f0e91 0x280a325c8770f61) (w 0x9c40e581d10462 0x18e2334c0ff04e6 0x18e6008800d000e 0x3b42bf81cb0b5d))))) (q (q (q (w 0x276c4e846d381e2 0x40a398c13b07ae 0x1cd613782711442 0x1dde118823715f9) (w 0x1e062e880ed0b51 0x1bfa196c7290659 0x2bf23cbc5bb06be 0x1ddc3be479d8462)) (q (w 0x6439a877c8eef 0x1dde3bb8aff0316 0x125c24a836312a9 0x136422e88bd0f3f) (w 0x9bc08181cb03a2 0x1ddc11d8aff04e2 0x1dde2e8818b0032 0x1e8e3dd80ff103d))) (q (w 0x1e7611b823b0f39 0xe3c1c983790f45 0x1f1e07f89368f47 0x259a3eac82f0b19) (w 0x42e0d981970216 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3062456785699311173638),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,8412526040113757683728),(12,1425561),(13,109417121781592357268709450),(24,1139547061408858291),(27,139104395567134),(32,1121528813870317752),(34,96768768655499),(36,136351925075999),(37,1523808),(45,1572928),(50,11678122127),(51,129758144512204),(56,2064443),(61,76471642419525667053494336),(64,950360688727310483),(71,1121529912375050421),(78,1117026314023100598),(86,47525417885100442990887960881211252750),(91,2064570),(93,138550948093983),(98,126456924520550),(101,65288783476248604570755208),(106,1860030631871332366),(110,1425454),(128,1139544312495554741),(130,864793945074245696),(132,80273610948643),(133,50180649005725504123577879065645924358),(136,873790146729820294),(137,873792345753075846),(138,873796743799586950),(139,124804368777350),(140,601709891823448838970495361158),(141,873793445264703622),(142,1080963428250927248),(149,107214464712872),(151,5050775606442694630595751628365863),(152,5132056293794110810345937164583078),(154,788222853254332551),(163,819750800968704134),(164,1035923583082487942),(173,1364644019581943840),(176,2435231451799701569542),(177,163834346553387),(183,133606435250206),(188,837765199746654346),(189,12987647368346131365920),(190,1053937981860438154),(191,1053944578930204810),(192,1053944579064422538),(200,1067478468563206312),(235,864793389143949343),(236,72846488431838485972091024),(246,16644489306),(251,837769598330101906),(252,16241336398),(253,1089973376486105234),(262,16912957471),(277,864757652734271518),(278,1116998270905163831),(286,9187573050975391776947),(289,128106058154153),(295,9335110950025413501066),(297,1116998273120755879),(301,127008761127081),(302,623997043402050974995499638963),(305,1026923531458674856),(307,1139543212648169648),(315,9335115476167445512386),(326,1121529911972421813),(330,6491118844266153468700924303376398),(336,15772074014),(337,9150666051479402201305),(343,1468229558448218118),(347,126457260597382),(350,1278011),(352,1121528814205984944),(356,136903225057464),(365,68612701957576669935296554),(366,594269556427689981026525053072),(367,13691871370),(374,15571148995),(375,14027415690),(377,1026919682966642856),(393,16644882462),(395,76171477315282263801692328),(396,16107839632),(397,117112015749264),(400,1139547611097038878),(403,133055135768722),(405,1094504467595583690),(406,1080962878159519856),(412,5111783787106126014170596113776812),(417,8929251052458102587560),(427,1080925488857841736),(429,12550848566),(432,12482887711),(434,15436529779),(436,826974777540743342824345894946),(438,9003105606937009922230),(439,702640713216827423),(442,1823994135250657286),(447,32947139744653367101161538),(452,911199131335221672207444549680),(453,1139544311555645621),(459,194621209362531),(461,73450729886136926427553966),(462,16242229475),(463,16242262243),(464,9298276039463033012434),(476,4427691511732970782754),(485,1445708812874612768),(486,1621361843598311496),(497,1080992019110232232),(498,74962293209726508034818248),(499,1117024664621220008),(503,1139547611231822059),(507,76473561164692741804105885),(509,864774697848676383),(513,12550856885),(514,139104530219221),(518,9003105606937009897652),(520,1058458625931436205),(523,76473745654666870199378093),(525,1139544862251368620),(526,76171219020335037466517712),(527,1135039063264878779),(530,111228259463236327041671215),(533,9187577559523492823249),(540,8892393620597372199057),(553,85771571437601),(556,1630405876626767946),(560,76473598022154291630325941),(561,1117027414004564148),(562,1139544862251368629),(563,16912179259),(564,1135043461982617780),(575,127008761258150),(576,1044962120432017577),(589,106115154485408),(590,1751936541212688390),(591,8633913992245169733770),(592,1769950939722170374),(593,12064490416065755627535),(594,6711361570),(595,26039058466),(596,1823994135250616326),(597,1842008533760098310),(598,27448344610),(599,3449143),(600,3023169),(601,19647110820264355939139598),(602,3547439),(603,6510814431904284138174343830298638),(604,133602945179801),(605,3318025),(607,3318029),(608,3350797),(609,3481873),(610,6493974574008512921735),(611,3547409),(612,3547417),(613,1139543212648366256),(614,3383583),(618,16912957596),(619,3547423),(620,8412544060560386654376),(621,26643038242),(622,14499591248083033849922),(623,3187015),(624,27112800290),(625,12550791341),(626,747746615026361894596247896098),(627,837769594369957919),(628,3186987),(630,16980418780),(632,3481903),(634,106114617548960),(636,3383643),(637,1058448728514674830),(638,72846193342493847952310448),(639,3350845),(640,80273610948709),(644,3547457),(645,3219811),(646,102258474082319),(647,134706483585211),(648,8966180598543021744322),(649,14942313105852063088706),(650,80273610948638),(651,15052993570294320398402),(652,1035908187906162790),(654,1089951383434608754),(656,3023183),(658,3481935),(659,3514703),(661,76473745596115677668245698),(662,76473450479740094625972418),(663,9335147005764628537548),(664,1523868),(665,16644489372),(666,29319845736440270149992480),(667,134706483716283),(668,1472722712312168454),(669,127008760471623),(670,1080944184179867760),(672,15772115117),(673,1094477526137757862),(675,34155991763780352463994912),(676,1058444880022667402),(678,1026919682631073948),(679,1121529912375042229),(680,83569393803297),(683,12483493912),(684,267427390867211961919565250574),(687,136902150979737),(690,1116972981198831736),(692,1139544862318485724),(693,15705358563),(696,16912957531),(697,102261024579615),(698,1094503917638443206),(699,1121523865061171383),(700,16241868914),(701,3416427),(702,3383659),(707,1562793056464879630),(708,70730536080009972552138919),(717,136355549462640),(727,810742502202212376),(728,8670987639222433071242),(737,824254950418882710),(746,837771247530205330),(747,136902151168176),(748,12214755424),(751,1026919683100868776),(764,1085489020191482032),(765,6775072594736872621048468771045406),(782,86321931649169),(783,8560329705972183711912),(785,819735405792378934),(787,56221544654215406439940154),(788,128655343566939),(789,864771402066083904),(792,139104395952333),(793,1531982),(794,98967590600782),(796,1026919682631073882),(797,80273610948704),(798,8929061901822569136274),(800,133605831188693),(803,133605831123122),(805,1121523866068074665),(807,9187573055923462799573),(809,138550546104488),(810,1085496716772614289),(811,9335174030111171870889),(814,29319845686869884500361230),(815,1661881594719895584),(817,6107545659),(818,1589832798117167152),(819,121509726724252),(820,9150454355903871328376),(821,106115221397649),(822,136902150955161),(824,8892357570358467264689),(834,8855491099955487432747),(835,1116998822876512409),(847,1523770),(869,16309330130),(873,477899263356943534823896784927),(875,1026942225639629000),(887,138548264124550),(890,23878388113937700028153887),(914,1035926881885814886),(920,626472924033906962516938227881),(922,68915893003520612515414168),(937,783705507583754289),(938,200118431989836),(939,1080943078694838302),(940,12322934001327489499206),(941,1026942225639678146),(942,2629919),(943,1445681871819456526),(944,1117024659184681049),(945,1116994970223075359),(946,1026940025743884441),(947,3383599),(948,12986944725439260139551),(949,2892063),(950,29319698112917294823948302),(951,3689727158896883679266),(952,100617260703894),(953,16107044923),(954,74962256293719262832951494),(955,1139516820879015983),(956,1531947),(957,164715443085365142114872502642318749827106),(958,12483526687),(959,828762948495417479),(960,85772108308513),(961,9335147005764091469994),(962,133603213631658),(963,11806425149669892284448),(964,16308986003),(965,14206428078128464511811598),(966,6443196475),(967,786491),(968,16644882614),(969,11142315338119512449038),(970,91280762353385084899541006),(971,1116976276981882958),(972,8965991420966902775942),(973,129207850967130),(974,1139516821147689143),(975,1139547611298734236),(976,10551974489564368805902),(977,7140034650687936790947787486986272),(978,139104596893867),(979,1139543212648366288),(980,1044962122311065775),(981,559606930624056423382736355374),(982,136904768422041),(983,1139547611231568050),(984,1121523315976634537),(985,3514721),(986,279803768724178326555694850080),(987,8486475166888049688710),(988,24181431311148993462222862),(989,1139531664957218976),(990,1040432131049119914),(991,1445681871819423758),(992,2072805),(993,16644489294),(994,1040432131183337622),(995,106114483200145),(996,9187573042176412975271),(997,1135013221050490926),(998,14315123807345938333762),(999,9334921798841869369497),(1000,16644489246),(1001,1139547611231617208),(1002,102264245313552),(1003,1058448728581857446),(1004,1062978718233223343),(1005,136355683762240),(1006,136352328237120),(1007,16643784759),(1008,16644489312),(1009,132504104665263),(1010,1139547611231699122),(1011,1094504467595583658),(1012,3383631),(1013,29319698112943136232964110),(1014,29319698112943135964528654),(1016,1139547611231748312),(1017,2744607),(1018,1085494517078286505),(1020,1044962120432017583),(1021,1040432130981970062),(1022,15503745190),(1023,12550791307),(1024,139104932995265),(1025,14508844000472858901004302),(1026,139101979517076),(1027,16911917087),(1028,74962293209726508034556072),(1029,16711983288),(1031,132505715417264),(1032,3481969),(1033,1116994424628682904),(1034,105559223697467),(1035,19647110820272602746191886),(1036,9298244509318241452204),(1037,12550873269),(1038,450396248902615046),(1039,131951059804241),(1040,10551893420373096783894),(1041,16242229430),(1042,9150639005139001606187),(1043,8892357580805304238225),(1044,1085497266260017296),(1045,129207784038539),(1046,129207784399021),(1048,139102986346675),(1049,136905506963669),(1050,132504104657065),(1051,70424098393610353373347857),(1052,1085497268072218825),(1053,8560226104488653357120),(1054,1103507265045233832),(1055,8855301948225745174700),(1056,1085497268072095913),(1057,623997044361412295409798979800),(1058,7084382990303103352984),(1059,75264635363109006095352008),(1060,1058442130840731787),(1061,9150454355355659141272),(1062,1094477526070509718),(1063,136902151168160),(1064,34156139369260888915304480),(1065,12987016787981636993041),(1066,128106058088617),(1067,16308986039),(1068,1121521666105114818),(1069,15772115083),(1070,136905573867689),(1071,136905573990569),(1072,824256049930616982),(1073,1094498968359362743),(1074,828762948898046099),(1075,1085497268072161446),(1076,1099011915513651410),(1077,139104933011676),(1078,133055471313042),(1079,34155733486843123370377230),(1080,1121528813870252208),(1081,106115221397657),(1082,1292586425275514912),(1085,136904701657289),(1086,139103993299117),(1087,13577312604388730871887),(1088,1094503914618151051),(1089,6863017558368784269427),(1090,74962256293719262833090758),(1091,623997044324487282064988283088),(1093,1121523315305160857),(1094,76473302905787504613982402),(1095,1139547611231772898),(1096,76473708765688922161709228),(1097,1508768004824694864),(1098,139104597401773),(1099,111225344855148633803726895),(1100,8486331036855090659496),(1101,1040455771153162409),(1102,15906332845),(1103,1121530463808970968),(1104,100957333674368742474727496),(1105,139104933011692),(1106,1139547611231781084),(1107,1085473625149415454),(1109,139102986543277),(1110,9187577558973266985127),(1111,1121529911972389045),(1112,73148535320217816925634729),(1113,1121528814205984976),(1114,240188175867049786649616834577),(1115,1080994218401956027),(1116,1504311682318065678),(1117,96718234826095207838384153),(1118,1121530462130938039),(1119,1139547610493149365),(1120,828762948696940713),(1121,139104932823221),(1122,34156139369251542462447686),(1123,133605830836371),(1124,842273746773524627),(1125,9150454355355390812312),(1126,34155991763778151360233489),(1127,1085496718383227025),(1128,34155991687204313848217632),(1129,106115154288793),(1131,1121515068766740661),(1132,12765628834750780817487),(1133,97025631585535377879203872),(1134,1121523865061089449),(1135,1094481374629412998),(1137,132506655146185),(1138,139104396075228),(1139,1121523315305275561),(1140,1139547609419415733),(1141,9335079443521531822237),(1142,9335115476166841483421),(1145,139104530170037),(1146,2974031),(1147,1121523315305357481),(1148,16308986037),(1149,139104596926637),(1150,1094507216374653129),(1151,139104060121269),(1152,132506990485680),(1154,9298280542513306992820),(1155,623997044361371742119478616244),(1156,34156139337730741036646417),(1158,1116992773347090489),(1160,1094503917571096746),(1161,15089733922307694649350),(1162,14942272563556993196038),(1163,133603213615274),(1165,21207146527),(1166,27448270879),(1168,792729752825897095),(1169,15772115119),(1170,1085463729074946190),(1171,120958494081078),(1172,76472970706749495696400532),(1173,102266795638815),(1174,1085463728604979342),(1175,1044962122311000233),(1177,129207784259722),(1178,106115020095641),(1179,106114483224721),(1180,1121529913046163637),(1181,1040428282691272873),(1182,614091105752709613889171071176),(1184,1657454962584191024),(1185,1121528813869793431),(1187,873796744135131270),(1188,8966135548799832473746),(1189,101166881701952),(1190,1040432681274695830),(1191,7158124910807975280774),(1192,8523413684433464967302),(1193,8523413686082732408966),(1195,139104597213340),(1196,15369437304),(1197,79170139185167),(1199,127008760782983),(1200,8117522254519789093010),(1201,1121528813870399654),(1204,9664061455),(1205,13577312602188029493265),(1206,34155733468823776722681870),(1207,12886081569),(1208,96768768655403),(1209,16913318070),(1210,160949132097932079029763121166),(1211,1135012666797334575),(1212,12322934001327489499150),(1213,105557411618831),(1214,8929021365024385925136),(1215,1089970077414260850),(1216,73147133340642768407642226),(1217,564559297937638673671957897362),(1218,837768498281513018),(1219,8412526042313250930856),(1220,12550774923),(1221,98967590600734),(1222,12550807725),(1223,864790096045736000),(1224,1094503917638443174),(1225,101716571013289),(1226,1139539913509134509),(1227,1116976276981891161),(1228,12322906976431257542726),(1229,12322906976431257542670),(1230,100617260753031),(1231,1058470169796796554),(1232,1121502421899878560),(1233,36574175493945280184918033),(1234,1040455770549117063),(1235,96768768532615),(1236,8523269561548874842287),(1237,7158165463547868733606),(1238,12214755358),(1240,130303873360038),(1241,12987016787981905813536),(1242,16241836062),(1243,579425760714622238660811366566),(1244,1053944579802652841),(1245,139101979648157),(1246,616566985757421325704538464401),(1247,119309361143974),(1248,12214657054),(1249,76473745654671820283650242),(1250,131957033476281),(1251,1094503917571219657),(1252,15435980830),(1254,1103483076057931942),(1255,106115221545133),(1256,8929061902373466046630),(1257,1121502422503882782),(1259,15771574302),(1260,873801143792361606),(1261,1139547611231748280),(1262,106115020071065),(1263,9298276039463032750258),(1264,73146875099735434166681735),(1265,106114617442449),(1266,626472923480504640305651679401),(1267,106115154485424),(1268,138548129570897),(1269,8744810635517526139046),(1270,4929100957977402469016370397888576),(1271,129207986045132),(1273,1925349),(1274,16175112368),(1275,75264635363083714307678358),(1276,9150666051479267508390),(1277,1103480874954039442),(1278,79172421288017),(1279,9187523484988258820246),(1280,4624869764775942602002249773301894),(1281,1116991675178483832),(1282,13355924648408021327914),(1283,1058442681200779430),(1284,101167352135833),(1285,76171477315281164759933111),(1286,139104395952301),(1287,9335169527061702672557),(1289,124806650757288),(1290,8412557571359201657000),(1291,564559297457987292910505246854),(1292,1089950282312196177),(1293,106115221545129),(1294,136902151102633),(1295,1026923531660001448),(1297,1085463728873414798),(1298,1094477526137757831),(1299,68915671629080378624761991),(1301,1053969871388590215),(1302,101167351849095),(1303,9298262511619103187123),(1306,101167352135827),(1307,1040432681274720431),(1308,69823878640316744065187990),(1309,133606165790750),(1310,1121521114201645228),(1311,616567892008974100318041473176),(1312,1026919682631098536),(1314,7181434955),(1316,133048557854751),(1317,10469466143),(1318,75264524642109965081100456),(1319,15436316787),(1320,98967590600800),(1321,10469728315),(1322,12483526747),(1323,100953939833753197487767566),(1324,79167052046361),(1326,4665414768478992427858285438558240),(1327,7158165463545855164550),(1329,279803768724178316658479456278),(1330,16913465526),(1331,1085497268139008167),(1332,52779712503823),(1333,23878056036510077672480790),(1335,19647110815760756311769105),(1336,16711983320),(1337,7121285487299313131693),(1338,138555110088899),(1339,1099011913835569335),(1340,1067480117562171565),(1342,601697498894834647785387901073),(1343,91284894117785883143168038),(1344,1058442681200525451),(1345,1837524727892598790),(1346,30830265051111517839310854),(1347,623997044324487282614945054891),(1348,13577312602188029632529),(1349,96768768655375),(1351,1085473625216540847),(1352,29319845686888028120154144),(1353,76473450448196202784989341),(1354,87971467567251),(1355,9335174030111171993776),(1357,1139547611231772845),(1358,129206173704365),(1359,136902151151776),(1361,76473450488747293545136322),(1362,1634859997224173600),(1363,1360184397399375886),(1365,1085497264984948905),(1366,13577312602189237706800),(1367,264946674421302474197661204494),(1368,1085494517279621265),(1369,73146875104243433854066857),(1370,86444985328445285539766286),(1371,616566985941803192001534238888),(1372,5234974751),(1373,626472924476817989062301679784),(1374,68915671624575129729958038),(1375,160949132097932087276167487502),(1376,5111783787105978287095069350920361),(1379,106115422945453),(1380,1121523314097201318),(1381,9298262516566905512115),(1383,1121528812326428817),(1384,842269349196734606),(1385,824254950418817166),(1386,824254950418858126),(1387,1139547609419391129),(1388,195614173281016867888986054670),(1390,9187577551825501847724),(1392,76473450448210498852290754),(1394,8892357563211104788625),(1398,1035908187906162803),(1399,1121528814205477009),(1400,8707921674059747000488),(1402,1531955),(1403,1089951383434608743),(1407,16980418716),(1409,1139547057717436589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968144,get4 s1968144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ce35380d10e19 0x6cc024846d0215 0x24c04a827b0faa 0x1fa42ab80e505fa) (w 0x152c29f84b509ae 0x643e387a3103e 0x18e2024c05d0316 0x2614068810b8e0e)) (q (w 0x1261b080490c73 0x1f1c20a81cd1051 0x12431c83619376 0x1e8e1af86aa8093) (w 0x1244cb855701a2 0x8c411d82370f3a 0x1ddc0c580190416 0x1f0456384d88093))) (q (q (w 0x135c55a81968f3b 0x207c0bd47ef896a 0x18e20bdc361030e 0xd441dd46398f3a) (w 0x115c1108899073e 0x125c472842d0402 0xd7c2bf47f78932 0xe443cb830b0b4a)) (q (w 0xde43fb480d871e 0x7744008639101a 0x152c0bd818b0032 0x776137827101fe) (w 0x123c24c89410ec1 0xe4c1c8835506f2 0x7740e98155103e 0x25a43f7854b0ade)))) (q (q (q (w 0x9c413780ff035a 0x1ddc0c580190092 0x8c411b86d28093 0x124073827104e6) (w 0x118a024c18b0032 0xb6430884951476 0x24244b6846d0802 0x25a42c187570c2a)) (q (w 0x1f1c1b0835f0c12 0x8ec11b898b0c32 0x642d587770462 0x77602486070316) (w 0x14fc25a87e90bf5 0x1e740c3817b0a96 0x9c407f860f09b2 0x23320bdc26f035a))) (q (q (w 0x1864308835f078e 0xd241a8848f0782 0x52c0aa83618446 0x16ac453861502f6) (w 0x160c13781ad0032 0x13820bdc27101fe 0xbf4173804d097e 0xd7c1c9853f0fd2)) (q (w 0x5ec08e88010c32 0x3fc4b485830616 0x1ddc0ee827104de 0x17dc0c580190b56) (w 0x5ee02486070c1a 0x8c411b81cb1315 0x3d413882730b06 0x1242d5817b01ce))))) (q (q (q (q (w 0x2b2024c18b0032 0x1afa056c4d7098e 0x34416c86930a82 0x14fc3f482fd0d6a) (w 0x21ec23886bc82f7 0x72e361839f0a56 0xe441bc886b10fa 0x95c4dd807b02f6)) (q (w 0xfec35886bb131e 0x1a4a0eec18b0032 0x3443618091109a 0x152c26b846b01ca) (w 0xc0c184883a85cf 0xe4c17386b4897f 0x55c362835f097e 0x16dc11f8153029a))) (q (q (w 0xb9e0c5801907f6 0x1b1435a810503ad 0x1acc17381dd046a 0x416024860112f6) (w 0x21f4362844f0395 0xe4c1bc835f092e 0x26ec03d817b0722 0x1ac435d85b70d66)) (q (w 0x12430083fb12f6 0x1ad203dc18b0032 0x124300840303ae 0x6643bc869282f7) (w 0x88c35a812d01a2 0x12d426b80e50122 0x1af423686c48397 0x12fc1e983dd03af)))) (q (q (q (w 0xc2c360858f03aa 0xfec35983930612 0x1b0a0eec0190c02 0x239c3e986bd08e2) (w 0x7741aa835f0d8a 0x5ec4c781cb0a96 0x25ec2db810500f6 0x64024860107f6)) (q (w 0x8d4474407b8316 0x12403d85dc820b 0x1ee2ce80148093 0x275c4b4899b0c25) (w 0x5ee4c586190f8e 0x72e48881850655 0xb5c24e84bd0099 0x1a5417e8093012a))) (q (q (w 0x34402e80e50c4a 0x1fa42a584d702f6 0x1f1c2c1417b8a7e 0x1f1c4c241dd9316) (w 0xc2c0ee80d10faa 0x1f1c329417b82f6 0xb9e1c9830b0b4e 0x64173817b0aad)) (q (w 0x198c34c417b8316 0x1d420bdc17b05cf 0x16ba195c5cf06be 0x8c43e3866906be) (w 0xcac0bd44bf8476 0x8ec118818b0032 0x18e63d185b482f7 0x1320bdc17b14a9)))))) (q (q (q (q (q (w 0x147c25e82af0516 0xc2c489849d05fe 0x3943ea80cd012a 0x1c4402e87c708da) (w 0x18dc2de86cd0216 0x135c0c580190c12 0x12f629f87e90a96 0x19a608587c70b2d)) (q (w 0xc2c1c984bd0d35 0x27a225ec6f10cd2 0x19a61c986530f8e 0x8c411d817b0979) (w 0x640bd89970bea 0x17420bdc23b0316 0x1b4c2d580f503ba 0x5ec0738273097b))) (q (q (w 0x5ee0c580190462 0x18643ca89d70c51 0x12d40c5895b0fde 0xe4a173c2e70a96) (w 0xcac173862993d2 0x1362173c18b0032 0x202c0e68ab70402 0x1822362c8bd0aee)) (q (w 0x152c4b486d38fde 0xc2c2cb4777835a 0x265c31447958de2 0x3fc073818b0032) (w 0x1b14386479d84e2 0xe4c1c8838906aa 0x6b436987950ade 0x15c43bb879d12d2)))) (q (q (q (w 0x9bc13880e701fe 0x265a0bdc5f502f6 0x641aa857705ce 0x214c3a542e78316) (w 0x100448443898b4e 0x1fbc2c186150bf6 0x1fa425a818b12d2 0xb9c1c4854b0a7e)) (q (w 0x6b40e881d302aa 0x8dc138826f01ce 0x3fc2fa417b82f6 0x734201865285cf) (w 0x5ec13782dd04de 0xb9e13882e70316 0x17d21c4c32b0c51 0x12fc2fa45718cd2))) (q (q (w 0x62c00c83890ae2 0xb9e173823b0462 0x9c407f80190e69 0x1bdc02e87ee897f) (w 0x6b40c584bf0c1e 0x1fbc45344bf84de 0x25a420182dd035a 0xb76137818b097e)) (q (w 0x244235872d1579 0x284c50180e51416 0x7e437f44bf9316 0xc0c45c83c283f3) (w 0x1cda2b8c4351012 0xbf417f82d90766 0x7e42b8881f13f2 0x5740c1839f0332))))) (q (q (q (q (w 0x22742a0821703e2 0x8ec3f4825f04c2 0x12d438984bf024e 0x8ec118853f09ae) (w 0x5ec173854b05ba 0x17425f418392d2 0x135c3e381dd0c6a 0x152c16e823b0462)) (q (w 0x60c034817b05ce 0xd8430a41838bea 0x152c3f785ab0b06 0x62c00c89690712) (w 0x52c0aa8543120e 0x9bc0d681d103a6 0x5ec0c18121046e 0x8c411b84bc82f7))) (q (q (w 0x5ec073827104e6 0x26820bdc18b0032 0x2c20c1c1d101fe 0xc243b04035806a) (w 0x2c61c783910f2e 0x3d607880f50b55 0x3d42c180ed0afd 0x7762f4854c81eb)) (q (w 0x7e637f846d0df1 0xb5416c81cb0d7d 0x37c19f808c85bb 0x5ec36342e781b2) (w 0x49450740498092 0xcfe17a838482f7 0xd86351846d0d55 0xece3a8846d0e7d)))) (q (q (q (w 0x12f605180a5022d 0x1cea195c32b10e9 0x169225fc46b08da 0xc2c2d1454d88d6) (w 0x198c37845718dfa 0x1744b645e98d32 0x1d34238873c8bf7 0x4844584629897e)) (q (w 0x174184876c8c6b 0x1b161d483ba8cd3 0x1b4e3a3846b0e91 0x1d1c37bc4710e71) (w 0x14fc18580d48df3 0x4ac0038a1681ab 0xb642fd4735801a 0x17455c850c8bf7))) (q (q (w 0x23ec20d476181ca 0x1dde23685188edb 0x28523cac0d10d51 0x9bc11082230296) (w 0xf4c40c47978f82 0x1e8e08f81d30f3b 0xdbc2ce89dd0029 0x264432401581e2)) (q (w 0xdbe23585cc8133 0x167609d81550779 0x17123eac17714bd 0xb3402147ef88e2) (w 0x1a1a021c06f00ea 0xf5c325424d849a 0x5ee400817a859b 0x93a325c23513fd))))))) (q (q (q (q (q (q (w 0xe8c1dc424f9312 0xdfe1d2837e8773 0x105a098c3ad0261 0x8fc4f24417824e) (w 0x3be0778a6e8d0f 0x26f2398c23f0e61 0x49c54947f7824e 0x20364008ac09013)) (q (w 0x6a056c0e90159 0x27d419c401b87d2 0x1a1e09086868673 0x13f2398c1210e61) (w 0x73c3fb44fd93ea 0x2036091880c8fef 0xc6a40cc30b05f9 0x107c3ea431b853e))) (q (q (w 0x1f560c28a40883f 0x118624b863108c1 0x1c84318c2690091 0x20be14284469053) (w 0x1f5a41dc2370ca5 0x7bc08a47d78266 0x21960a089f890a7 0x21d60a087fd1351)) (q (w 0x21de3a784710e7d 0x277a43cc4530bc9 0x22260f8856b0806 0x2aca453c8290ce5) (w 0x6fc4d448a98242 0x11b438f48b1846e 0x230444c48b98e2e 0x23060df82749133)))) (q (q (q (w 0x24e04a80930955 0x1ce2466c2371435 0x189a46ac74908da 0x86e05280a30436) (w 0x1d5c304830d155d 0x25a430a86070b06 0x1d5e0f78a348c4f 0x260a470c1651481)) (q (w 0x87c4d481ef03c6 0x17c54048ef8282 0xfec2a8860091e3 0x9840b58a1e91f7) (w 0x97c0f781129207 0x14243c3490784c2 0x197e32f84289213 0x197c2a5847b1211))) (q (q (w 0x1e1a23dc1b10726 0x11e423e84290962 0x3ec060447d8362 0xc8c2254087810e) (w 0xc8e05188c88183 0x17762ee80f30ba1 0x1af635e80f30c21 0x145631580f30a29)) (q (w 0x382464c35d0edd 0x17c51143418682 0x242e23687089213 0xc4a487c497016d) (w 0x4cc0d1491181a2 0x1ffc48349138386 0x20604180809233 0xe12041c0f3131d))))) (q (q (q (q (w 0x3cc35d491f8c82 0x54c47049318c1e 0x302470c1a90356 0x7cc46340c188aa) (w 0xea41d58430918f 0x250616382b6927f 0x1efe3c381b10f7d 0x1dd2362c6c51109)) (q (w 0x18d2442c2970502 0x6b44b849459136 0x217c422844892ab 0x9442474845891a) (w 0x227c3d883cf08be 0xa14009894892b7 0x49c329495d850e 0x19da329c1290246))) (q (q (w 0xc6c19f422d845a 0x16fc52c860a8637 0x3cc35a40f581ea 0x259e07585be92cb) (w 0x25c6344846f0e85 0x1ee24b2c9650c11 0xe9c4f747b980ae 0xa7414f83849307)) (q (w 0x15c06a83909343 0x270430840578616 0x1840f9811281ab 0x247a4dec225135f) (w 0x247e288839905f2 0x27060ea81cf0215 0xcfa2fcc2f50bf1 0x24f219fc8870c9e)))) (q (q (q (w 0x2a742fc493d85ea 0x23c50949cb85e2 0xfe40e981cd04da 0x1eda047c2f90bf2) (w 0x2372136c00500fe 0xc940fb47b787ba 0x175603f85d493ab 0x211a4ebc2411411)) (q (w 0xed4223484794e2 0x25c53149e58912 0x9144ea49e981da 0x22f424684470892) (w 0x27be02e80dc93ab 0x230246cc8d90c25 0x13d450988c18492 0x111a4f8c0fd13ba))) (q (q (w 0x3443e849ff8906 0x48c1d4861e9417 0x242c388461f874e 0x11f623e847a941f) (w 0x1792508c46f0b99 0x34446c45dd8bba 0x285e53c849491b3 0x219450982250882)) (q (w 0x12e405085c30282 0x72455844b98032 0x28860e78582943f 0x16ac1f9835f1549) (w 0xe5406e801902be 0xac41e888e30ff2 0x184c3e888eb05b2 0x183e1bc860f0c32)))))) (q (q (q (q (q (w 0xea4365834d0775 0x3443074a23874e 0x1fa41b4460f8f1a 0xb6418489b30a7e) (w 0x18342fb86130c2a 0xae430780d1075e 0x1e341bc8a2311d6 0x1c452989110cc6)) (q (w 0x183e0e4890086d3 0x16fc25c8a1f0031 0x23ac23680eb0e2e 0x1c7c3f086b70c16) (w 0x1c562ee896f0e2a 0x6450f84b91415 0xc4c07981d69453 0x24c447d88eb1452))) (q (q (w 0xda44b785dd0e2a 0x56c0cc41d780e2 0x4b40af805d132e 0x1fe41e080dd0032) (w 0x26a4080825682b7 0x151c23d81ad01ba 0x12e438689970612 0x56c1e283d107b2)) (q (w 0x7b423687090562 0x18244b285e311d6 0x1c4435a87030e16 0xde40eb87070de2) (w 0x101c480436980e2 0xbe4202838688f7 0x199a2f1c5110732 0xc2430a4667853a)))) (q (q (q (w 0x21fc38647158c0e 0x151440880d10de2 0x177c0ff80c70162 0x94c1e282d1069e) (w 0x15d4434844902a2 0x1004207849108fe 0xe640b788fd0562 0xe0415483790a22)) (q (w 0x1e3c15e83831306 0x284a0b7c07106d2 0x5bc488425388ae 0x14520b7c16f141e) (w 0x3cc189486980be 0x101c3074815902a 0xdb4065840c8c1f 0x14441cc84b90922))) (q (q (w 0x6401f860f102a 0xaa43c7896511f6 0x17741c183811306 0xda40b780e712de) (w 0x255a065c07104b2 0x10144ab416f8662 0x17543d743698ad6 0x27941a94381869e)) (q (w 0xe04227816f0c1f 0x113c1b482590fa6 0x1e1c258842482df 0x1243b988fb06d3) (w 0x68c20080dd0f1e 0x9043d284950eda 0xdb410b81fd0bbe 0xf6c1ea856b0892))))) (q (q (q (q (w 0x29c412c816f11d6 0xf143e9822710be 0x1c4065844f0912 0x178c1f7884682df) (w 0xa821f7c44f0cce 0x100429742a181a2 0x26cc2a2881110fe 0x1e3c15086f10e1a)) (q (w 0xa862278489078a 0x153c15088fb0f1d 0xd4c54d8abb15ae 0xe0c47583db058e) (w 0x217c1c0816f07de 0x113c3e98a710912 0x1c412c83790196 0x5be04b878a8197))) (q (q (w 0xa86203827707c9 0x1fc42084910895 0xf0401780a7028e 0x641e882b106a6) (w 0xf9650581ec828f 0x2c407389e301e9 0x74c0e6825287df 0x101c23d8067092a)) (q (w 0x20441e2887e84a7 0xac42a284010776 0x166c1f785110732 0xde43f087910f86) (w 0x19c248836c884b 0x96421289f110e6 0xe0c4c188eb04a6 0x19ac08e442580e2)))) (q (q (q (w 0x12441b6840d04de 0x10943c885110732 0x260c475825304b2 0x1c0a08ec0710706) (w 0x20244c3436d8c62 0x20d40e389e713ea 0x1096024878c881b 0xf9420680dd04d2)) (q (w 0x11ee03880cb057a 0xe0c4c1825311d5 0x37423d836c84a7 0xf940658071081a) (w 0x128c450436d857a 0xb644cc80d312f2 0x18642fb861308da 0x34418488d904fa))) (q (q (w 0xc7436588eb0572 0x1fa427c88d90ee6 0x198c3c683ef0a7e 0xaf41f288d306f2) (w 0x9f6038836d0196 0x9f41f7c42501b9 0x9f61f280cb04d2 0x2192206c0ff13c5)) (q (w 0x2444212c3991162 0x9a413e83ef08f7 0x9f61b680cb07ca 0x39406680951039) (w 0x103426b859700aa 0xe3407680dd0a96 0x265c2de86310612 0x1bc4381870d0c12)))))))) (q (q (q (q (q (q (q (w 0x9f436687050c6e 0xf9415e88d306da 0xd4a066c0cb06f2 0xed415483310702) (w 0x228c2b582f907aa 0x27541228a13112a 0x1f4c538848910be 0x96406580cd089e)) (q (w 0x178c49e40cb80e2 0xb6c1e040cd8cce 0xb3c16288e3035a 0x187c3ad88eb09fa) (w 0x25c43e1815f05b2 0x14b213ec0dd0f22 0x4341f942db9306 0x34c28584a1072e))) (q (q (w 0x228413c801d0a36 0x14fc3f4857d0eb2 0xb64184886f071a 0x25c43e1859b075e) (w 0x1fe40f640d38f22 0x11b43da870901ba 0xe36486826a86db 0x23ac0eb89c71221)) (q (w 0xd143658071057a 0xdb438641d78196 0x142413581ad09fa 0x16f41c7822f0a96) (w 0x1c4435a870312ca 0x1d9416781d70de2 0x1d6c15e838311d6 0xde41a283470d96)))) (q (q (q (w 0x75e065835500e2 0x33629683830199 0x71c06e804904f9 0x23ac3c68269101e) (w 0xaf403881d70f82 0x10ec069427d8196 0x3743fc891081a7 0xb1413e80d30092)) (q (w 0x1f0447582b9059e 0x32c1aa8379057a 0x1e3403881d704d2 0x12423d80dc81a7) (w 0xaf41c182db023a 0x32c038878d01a6 0x1c22069c1d704d2 0x3b40f6846d02b6))) (q (q (w 0xb3c16285bd0c12 0xaf41c188eb0eca 0x1c0c37883790e16 0x1c4403880cb0e0e) (w 0xb843bd411d81a6 0x1c142f183870e12 0x1bc418483e90c6e 0x242a0adc70306f2)) (q (w 0x1c340ad88eb138e 0x1c1c388811d019a 0xcdc1aa807101a6 0xcdc4ab40cd8196) (w 0x1c4066844f0196 0x4763e088ea81a7 0x3341b3807101a6 0xa6c1c240718196))))) (q (q (q (q (w 0x34430240cb8532 0x176c038c0710d9e 0x34e03886ac819b 0x1854345812f02dd) (w 0xa94443412f8b92 0x268419b8371070a 0x7ac0b285de82b7 0x22d20b7c25f04c2)) (q (w 0x1a7416c81d78616 0x1a6435285ff0b1a 0x24fc20e83d302de 0x9f607383790636) (w 0x237a14cc11f0f39 0x29c419f429b8ffe 0xddc0288000857b 0x14fc3f484f905fa))) (q (q (w 0x616c830b0722 0x6a4022821b1379 0x7240a089a90346 0x17dc000858280a3) (w 0x2482000c6130c06 0x294426421b8286 0x215c53242c5828a 0xbd40ad42db81a6)) (q (w 0xaf419b836b070a 0x24f215ec2db02b7 0x19044d08385054a 0x253a170c2bd0ad6) (w 0x1c008800d00c6 0x17e40e181bd0392 0x34c49c8385054a 0xb8415e856b0c82)))) (q (q (q (w 0x23408380d88637 0x10d412f81f515ca 0xbd415289390032 0xb84069838505f2) (w 0xaf42b586410bea 0x9f427a42bd8636 0x2a3c3d183170f8e 0xcdc225856b0c9e)) (q (w 0xe14198833d0c82 0x1c40e389f50bf2 0x97c0f5831684fb 0x9bc42b881285c3) (w 0x6451182e1039a 0x22243c841cd8f46 0xaf413e80d3039a 0x1fcc3d041cd8bea))) (q (q (w 0xa9433885f884fb 0x19043568939070a 0x1c40e6815b0ad6 0x11fa0adc713057a) (w 0x25b20e6c951005e 0xc243a042bd85b2 0x28ac1eb816e85c3 0xc5e1d3829b0286)) (q (w 0x1ab218dc1371591 0x50c1e14317862e 0xc5c14d833f856a 0xc5e16d80710d5a) (w 0x16ec07b83cb1175 0x1bcc35986fb0cfa 0x1d0445d85c681ef 0xdb650286bf0d12)))))) (q (q (q (q (q (w 0x152c29f85090afa 0x5740738721071e 0xd541ca826105ce 0xbfc16c82e0870f) (w 0xd5407b42e18602 0x1114220860f070e 0x1e2412f80a703d6 0x14dc246438790ae)) (q (w 0xbc1e083d704a2 0xb1415a828d06a6 0xe5e00c80710d5a 0xe5c1dac44504bd) (w 0xdb21cbc0710d5a 0x14242be826102ba 0x23ec1c7854b0a7e 0xe5c1aa80f70e42))) (q (q (w 0x6406e8387058a 0xb6c18b83950d5a 0xde4038815b0bea 0xb644fe87b881ef) (w 0xdb638c871b0b32 0xd4a1c3c9890019 0xf0c422802f0a1e 0x237c35682b5058a)) (q (w 0xa9400c82cd070e 0x2082017c6ad1272 0x1a2c30a85c9012e 0x84e1098a56872f) (w 0xd141a389ff0775 0x3dc3208385005e 0x1c4c03882db062e 0x5ac126884a805f)))) (q (q (q (w 0x9c446f82611036 0xf9c0df885481ef 0xa6c15a81430782 0x25c2bf424d8d5a) (w 0x166c02b8a630b16 0x1f0c16c86270e42 0x3dc07380ff12e2 0x9840ae80190ce6)) (q (w 0x268412686ad10ae 0xbc1bc807102b6 0x204c56340578bea 0xb1400c826102fa) (w 0x93435680570006 0xbc0ad80711342 0x3c40eb40038e26 0x2874511816e80af))) (q (q (w 0x1c6c3a9836c81ef 0x664109882082fb 0x14fc25a84d70fd2 0x25a400083910a96) (w 0x3fc380817d103e 0x5740f582e701ce 0x19b4130878904be 0x3dc42b83790ce6)) (q (w 0x27a430440018d5a 0x215c2de86610cfe 0x1c34381866d01ee 0xc00086f10d36) (w 0x17d40388379005e 0x1ab442b897302b6 0xbc43ec400180e2 0x247c3c8400385f2))))) (q (q (q (q (w 0x27a42e7402f8002 0x1d2c39086910c36 0xa9c1c240f78e02 0xcf453b415b854a) (w 0x215c017417d8662 0x217c0b7402f81a6 0xc1c28859067a 0x217c51f416f82b6)) (q (w 0x75e198833d051a 0x10c41ee88f91425 0xbc41fc841105ea 0x84e0eb838505f2) (w 0x7641fe8aef1481 0xd1420882f9051a 0x84c36b88590eb6 0x56c4d0816f0032))) (q (q (w 0x1c4000802f0d5a 0x216419e884682df 0x7660ad89a1070a 0x6407bc0f701b9) (w 0x1ab40b781d90006 0x247c017807106f2 0x2a7c509416f8002 0xfe4208808f03a6)) (q (w 0x23e17c82f10bf2 0xcf4320828d15b9 0x23e04783850662 0xbe414681d315e1) (w 0x21643ad834509fa 0x23e0ad8541011e 0x23c0ec800301ed 0xde40b780d30cda)))) (q (q (q (w 0x448f802f0bea 0x6c42868194811f 0xfe451e839a81ef 0xbc417c85f91396) (w 0x1d5c20f40038006 0xff42088a3d144a 0xbe4178800307f2 0xbc069817d070a)) (q (w 0x60478001123e 0x12ca001c0710d3d 0x1e62017c055036a 0x178c000408f808a) (w 0x26c43c140d38f22 0xf64080800702ca 0x50c19f8a2b07a2 0x1572080c7c10536))) (q (q (w 0x17400d87a109ae 0x11bc3e882d90b9a 0x238c3f081ed12e2 0x152c26b83968287) (w 0x50c3ef80b10f6a 0x15f400d40b1921a 0x1a2c1c788e30a7e 0x16cc3da82d906be)) (q (w 0x19fc34786810d12 0x6448687c30162 0x23ac3c8810101ba 0x400185330f82) (w 0x4d4003401b86f2 0x1842b58ad10716 0x2c63e0829b0202 0x642a889670c15))))))) (q (q (q (q (q (q (w 0x23ac00d896f0162 0x429980030f82 0xe2c1ec85488037 0x1e4415883990aea) (w 0x23ac00d885b049e 0x429980030f82 0x1db4465401b8fba 0x4043c840b18836)) (q (w 0x1f0429988eb0203 0x203a09ac0010006 0x12540a387d503a6 0x9840f58441088a) (w 0x1e4447187c104be 0x1f0429988eb026a 0x4d600080030036 0xac415181cd06a5))) (q (q (w 0x110c22081010f22 0x23ac09a80b104be 0xc00d87c10a66 0x13d43e740b18002) (w 0x2c407e88730032 0x400d80030a66 0x4063e082a08163 0x4d622083f50929)) (q (w 0xca069c0d30161 0xd141a782d302a2 0x4d40338491088e 0x3fc130831900ca) (w 0x177c42582b30076 0xe0c12f81eb0f32 0x216c12987c111d6 0x2c4069824f1246)))) (q (q (q (w 0x6400080030036 0x6e00180b11246 0x113c4ab833703ad 0x217c27182628077) (w 0xec1b58ad70032 0x6c227800315fe 0xf74218403b8002 0x217c122819080cb)) (q (w 0x1f0417c88590fa6 0x113c001803b092a 0x22da01dc0010036 0x1f0442c848907b6) (w 0x245c5094067889e 0x19c447840f07ea 0x23ac227838310ba 0x6c01d88a30f82))) (q (q (w 0x1562001c0010006 0x100409681ad00ba 0xf04558839501ba 0x238c1e880511072) (w 0x16341b083150562 0x1a7435285ff00ae 0xddc02c85388037 0x1fa427c89791142)) (q (w 0xc244d9853f08da 0x17fc079801b0d4e 0x1a4c35586950c4a 0xae434e86a505b2) (w 0x1a6c34c80cd11d6 0x403883790d42 0x161c1bb401b8006 0x215c001403b85b2))))) (q (q (q (q (w 0x214200dc01b00a3 0x10043538639078a 0x144447e84b90aea 0x1a6400180010562) (w 0x23ac1b080710d3a 0x1a742ff80f3019a 0x403886a10d26 0x6e00188570036)) (q (w 0x3742c6840d0bb5 0x1a742ff804900ae 0x1a64134837905b2 0x1a942f1836080cf) (w 0x6c000869b00ce 0xd82058c0710006 0x3740588253084a 0x19c352869d0092))) (q (q (w 0x413480710d36 0x6e02880030036 0xea028c37106a5 0x1cc184831d009e) (w 0x228c0c386a706a6 0xf6c16382d10596 0x153c24483811576 0x23ac42c885d0fa6)) (q (w 0x15c2c685db0706 0x1a9416c869d0bfe 0x6c227800306f2 0x1a6434d86a10002) (w 0x153c4c2403b80e2 0x2a6c475885910ba 0x176c350844f0706 0x6c00180710076)))) (q (q (q (w 0x600188570002 0x4c431846f0c45 0xa1c1428009001e 0x32c223844f0dd6) (w 0x414382850d2e 0x11cc3a6400180e2 0x11ac347400388de 0x44a004c0030d1a)) (q (w 0x6e112899d0146 0x20ba01dc8010e9d 0x104c1548057850e 0x19e27688a5089e) (w 0x217a038ca5d0ce9 0x9144c340b188a2 0x15407240cb8496 0x34e1dc8428819b))) (q (q (w 0x200a07fc0ff0be1 0x12dc3c34135825a 0x157c00141438362 0x6c437a8142828f) (w 0xc2438e414380ba 0x51c07e85f082b7 0x135c0668616828f 0x2a24468856f0422)) (q (w 0x1bf42d18a19036a 0x1d1c07381470d86 0x82c411836b0082 0x3ec2f8416f8006) (w 0xdac24783c502de 0x138c354416f8006 0xd0c10589b51492 0x222c396816f048e)))))) (q (q (q (q (q (w 0xc1b5820b1046 0xb040d68abe82df 0x89c1cf83430816 0x227c0208a4d040a) (w 0x26d402e81430e8e 0x1cb4445816f0cde 0xdac37e820b1046 0x39c0a386c30006)) (q (w 0x5be3b58390828f 0x1c3c333824f0f29 0x123c4da82470686 0x1cb443d83d5073e) (w 0x1d3c10588231116 0x17c20bec00306d6 0x1b9c396817d11d6 0x37c2f8417d8e9e))) (q (q (w 0x1d3a0a3c17d028e 0x2164154889f08b6 0x2ac4160843705ee 0x12cc2d183cf035a) (w 0x50c02e80ef0e8e 0x208c00186e70e5a 0x8a404b86fd0416 0x5f60a385cb01d6)) (q (w 0x6942f8806d01bd 0xe7c12883f5026e 0x10419e895b08be 0xbdc42c82a9113e) (w 0x287c0e482c1086e 0xc373872d079e 0x5f406e814704d2 0x1b61058823136a)))) (q (q (q (w 0x2140c8c0e10be1 0xe4c2a584c90166 0x1b9c39683550eb6 0x172c0758229012e) (w 0xd644644085828e 0xd641ae8516834b 0x16403b881c839b 0x135c26487a10166)) (q (w 0x2ce04b83930a96 0x172c38e86490349 0x75e39586e5028e 0x204445082e510fd) (w 0xc2429f85450fd2 0xbac44988a083b3 0xf340ec89b305c6 0x12b4184851f0aaa))) (q (q (w 0x1c743a3864901d6 0x11bc37e81470b96 0xd740eb872b08ea 0x2cc0a385cb0e3a) (w 0x1cac03687470612 0x8a437e86490dca 0x1c740a385cb01d6 0x942036c20b136a)) (q (w 0x227c020831b040a 0x10dc17f80850556 0x134c0d683cf0a4a 0xbc06684b30e8e) (w 0x1b42d1857100aa 0x3ac38e817d01ba 0x208c00182690452 0x82c4da80970dfa))))) (q (q (q (q (w 0xa036c1470b96 0x86c021403b8076 0x13c02e80dd12fa 0x3fc36140438b46) (w 0xfac3aa408580da 0x2ce3c583cd10fe 0x25f413a84f50195 0xabc01180b301ba)) (q (w 0x13742a985610a36 0xb8c1ac835d0a26 0xbfc17e89b30726 0x133440885250a7e) (w 0x1c743d080ed09a6 0x23dc042815b0086 0x11d4372872b0e5a 0x1bf4411846f0006))) (q (q (w 0x1d1c0a385cb012e 0x26d403686c30076 0x10a001c5a30416 0x25f40d4813701fe) (w 0x1e84410804f01ba 0xc241c9854b09ae 0xc1aa871d01da 0x25c37e88230b46)) (q (w 0xec3a381470b96 0x82c4da806d0d86 0x145c260804c8007 0x26cc1ac835d05c6) (w 0x1b94395871d0726 0x133429f830d0b96 0x394269852505fa 0x51c2e5809701d2)))) (q (q (q (w 0x1d1c001830d00aa 0x26d403686c30076 0x1232001c6fd0416 0x28d2011c235139a) (w 0x6c4361403b83ca 0x1c74001868d0c62 0x136168848e8087 0x159c1c882eb084d)) (q (w 0x1b63b7830f0a7e 0x12b2042c05d05fd 0x17c2059c6490e56 0x1de435440cb87ee) (w 0x3fe3b380d1032a 0x51e182837d0721 0x3fc29f80b30a2e 0x3cc37e870f00ba))) (q (q (w 0x1b9439586310d86 0x185c38e80030d1a 0x3fe50481028167 0x3cc07284cd00d9) (w 0x8044e7897e80db 0x18c406e89d702b7 0xc346823b0e3a 0x3740ad822082fb)) (q (w 0x1a3411d871d0c62 0xc2437e415b8006 0x39426988110852 0x172c076815b0122) (w 0xf1445e871d02fa 0xc34686c30aee 0x39c41b848a82fb 0x25f44e8884f0402))))))))) (q (q (q (q (q (q (q (q (w 0x26a4477821f035a 0x374373872d0282 0x1b0c11d871d0c62 0x56a0ebc0030d1a) (w 0xd9c1f1848b0692 0x8ec210835503ae 0x75e001868d0d86 0x374051898104dd)) (q (w 0x1a3411d871d0c62 0x4cc0ad41d98006 0x1c7431880dd0446 0x764001868d0476) (w 0x56e001868d117a 0x25f40be80550df9 0x56c09085d7035a 0x1c7431880dd0c2e))) (q (q (w 0x56e001868d0d86 0x3740ad8a1d03ad 0xc34686c30c62 0x23bc3ca415b8e3a) (w 0x18c406e86290e5a 0x185c38786e70e3a 0x56c001868d0d86 0x25fc0dc8a0682fb)) (q (w 0x27e41cf817d0462 0x56c31481411162 0x18c406e86e70842 0x1c74001868d0d86) (w 0x25fc0bd874e82b7 0x18a445889a90462 0x56c3a381c70dce 0xc346863101ba)))) (q (q (q (w 0x71c2eb86c30e3a 0x18c406e815b0e8e 0x1c74001868d0d86 0xa7c1b1826c82b7) (w 0x2c04080630fee 0x9840fd417b8442 0x25fc09f822102f6 0x1a344d481a70266)) (q (w 0x36a0bdc6e70006 0xde424685f113f6 0x41c1c9839106aa 0x1334484853f0ae2) (w 0x28405180e50222 0x185c079817b0122 0x1b9c0ad82690e3a 0x1a340d3804f027e))) (q (q (w 0xb8c3b740db8006 0xe4c1c882ad06b2 0x149429f881905fe 0x3942e584d3099a) (w 0x1b9439580910142 0x1c74001868d0c92 0x17c20bdc6170e76 0x12341b5810701b2)) (q (w 0x5ec110820103fe 0x168c4b785710dfa 0x9a438e81111212 0x4fc37389a902b6) (w 0xc34681a7009e 0x1a3406d803b01b6 0x17e40c8403b8006 0x8040ff848d10b2))))) (q (q (q (q (w 0x1d3a06dc6e70e5a 0x8841a4848d08ba 0x36e001868d01b6 0x1f4136875b0321) (w 0x10d40888a350102 0x25fc3ea81671202 0x4cc09f803b01b6 0xc34689a90e5a)) (q (w 0x28c28e403b8dce 0x1141118a2d01b7 0xc346803b0352 0x1ac05783928077) (w 0x6d401784c30a7e 0x15c437e84d3099a 0x13c02f80e50b46 0x1aa2017c15b0e3a))) (q (q (w 0x69c0b880af9492 0x294051851d005e 0x1c740ad826911f6 0x1a3430b80a10b96) (w 0xec3a380910006 0x5f610088ac82cf 0x1cb4481419183f6 0x2c0c880030d1a)) (q (w 0x1b9c4d482210076 0x1a340b382230266 0x1fcc4bc403b8006 0x4443ab80ae8323) (w 0x59c111813f0076 0x185c37380030d1a 0x2be1a5848e8077 0x1a3406dc0a501b5)))) (q (q (q (w 0xd2c3fc41678006 0x8a0ebc3cf0082 0x7ec1cf83c30696 0xbc3fd817102ea) (w 0x50410f81d70e8e 0x1c740ad861701e6 0x59c05085cb0016 0xbe001868d0122)) (q (w 0x12a425d80770069 0x10a402c83c909c2 0x132440880e5019a 0x1da42a5854509ae) (w 0x123201ac30901e6 0x25fc2f880e1040e 0x151c2d183790376 0x1b41e2815500aa))) (q (q (w 0xd541ac835d091e 0x1924372872b006a 0x185c079803b035a 0x172c37e871d02b6) (w 0xc34680910142 0x5ea01ac02f0e76 0x7242d1857100aa 0x1bf401780350e8e)) (q (w 0x56c30b80f30076 0x24a43a7402f8e3a 0x41c373872d0be2 0x7fc1ed848d06d6) (w 0x6f44bf864b0402 0x8840ad82690392 0xbc01d82230266 0x88a01ac0030d1a)))))) (q (q (q (q (q (w 0xbc110894d02fa 0xd601a80030d1a 0x1cb4005890303f5 0x88c09980350442) (w 0x1b6001868d005e 0xdac063804d11d5 0x36407081070e9e 0x1b4088807d0be2)) (q (w 0x4fc01a897f0376 0xbc11182210266 0x9a4373872d0076 0xbe001868d02b6) (w 0x15e201ac8db04d5 0x8fc11a897f09c6 0xbe001868d005e 0x12ca01dc1531151))) (q (q (w 0x185c47d85cb045e 0x1c744a680910142 0x13c3a6815b04d2 0x5040d181ad0ff6) (w 0xc346802f0c52 0x185c47d84b2809b 0xc34680910142 0x1b60ad82690e3a)) (q (w 0x141c23c87b30725 0x3e4188826b11a2 0x6f40dd87470b46 0x8940a981fd12fe) (w 0x6b4026822700da 0x1c743fd81a3009e 0x18a40a0874d02b6 0x136001868d005e)))) (q (q (q (w 0x17c407088eb0e9d 0x18f41cf807d08fe 0x1d3a036c16502d2 0x17c41fa82b111da) (w 0x226c0ab839f0ff2 0x88c02686e70e5a 0x1a3401786290282 0x1b44bf40778006)) (q (w 0x134373872d00ee 0x504111822503fa 0xc346802f0c52 0x1540e485a280db) (w 0x8bc25988650dfa 0x23ec01d839f035a 0x5d402286170b96 0x24406d80a102e2))) (q (q (w 0x1d340a0804d00da 0xc346802f0c52 0xbe0ad82690e3a 0x1edc21989c30671) (w 0x13608f83dd047e 0x1c74036c0f30c2d 0xd64059407782b6 0xbc337871d06ba)) (q (w 0x19bc02e86fc8167 0x138206dc617005e 0x1c3a07cc72b0c92 0x14fc1c7810786f6) (w 0x24406d80e5099a 0x44603b871d0c2e 0x3e428983070df9 0xe4c1c782e90222))))) (q (q (q (q (w 0x14fc38e86e50e56 0x24406d80e5099a 0x1bf207cc61700ee 0x1c3a088c71d060a) (w 0x1c74088839106fa 0x36c07284cd0a7e 0x69430b80770122 0x1cac05085cb01f2)) (q (w 0xc34686490dca 0x7c40e40778e3a 0x12d4072819700f2 0x8440e401f89ae) (w 0x1bf4410808500f2 0x152c29f84d70fd2 0x1924372872b0726 0x86017866f0e3a))) (q (q (w 0x1e626b83751041 0x254042c0190b95 0x1b9439584e100f2 0x19bc26b88210c92) (w 0x1a3203cc6fd005e 0x36e03b80030446 0x524012802b00e5 0xcd43fb4025805e)) (q (w 0xb4039402b86a6 0x38401582b7004e 0x36c11a848712fe 0xf6c1ee85f1004a) (w 0x1dc001868d0dce 0x10dc0d6887106f2 0xca43b74025835a 0x10d455884130552)))) (q (q (q (w 0xe3c01286290e9e 0x1b9c39680790a96 0xc0c32486e50e56 0x1bf418283070ae2) (w 0x960d6871d0042 0x25fc42c88d70551 0x1b9c39684150826 0xf741ed80030d1a)) (q (w 0x12b40838516804f 0x1cac37286490e3a 0x8437e8305060e 0x7c2a540218e3a) (w 0x1740128021071e 0x1924372872b0dfa 0x86017866f0e3a 0x185a012c859091d))) (q (q (w 0x9c3a740218042 0x18a40d68435086e 0xae0598084804f 0x9e010802f004e) (w 0x212015c02f0055 0x21c4016c74d06be 0xac0d6802f0e3a 0x14a2013c0270042)) (q (w 0x116c44f4073803e 0x1c743a7802d00ef 0x6bc2d1882706aa 0xbc33780210056) (w 0x1cb4373802702b6 0x8d4065897e805b 0x1b9c22d848d0856 0x1d3c001868d0f6e))))))) (q (q (q (q (q (q (w 0xc54413802d0c52 0x9c01581af0b46 0x1b9c396802106aa 0xe017866f02b6) (w 0x86459818710e1 0x205a013c15f0ea9 0x12d414a402b825a 0x152c1c9402d8a12)) (q (w 0x185c059805d003e 0x10c32486e50e56 0x1c7437e83090cde 0xc00c85cb0e8e) (w 0x1c740ad806d005e 0x7fc05e808c8007 0x97c07080df0676 0xc243f640438016))) (q (q (w 0x1e61af838e80db 0x882042c0a50c55 0x5041e140b3847e 0x12602486b68197) (w 0xb7a06dc3210c31 0x1c50040f985e2 0x2344024107801a 0x52620384948223)) (q (w 0x8b20adc3cf05d9 0x195c1cf4167921a 0x5ee1ee87f10f62 0x26aa0beca4f0be1) (w 0xf020d2c23f0266 0xf4c21b41d78556 0x122c22083bc83b3 0x64a0f5c1530296)))) (q (q (q (w 0x142425a826b041e 0x83e02e8ad88327 0x1d7a108c89d0581 0x84e0d8878700ba) (w 0x2a8a116c3090725 0x54c1978433101e 0xf744ed87f10896 0x54c1794245889e)) (q (w 0x24ca123c27304e2 0x1b8c48c424d8732 0x946111824f827e 0x94439489931205) (w 0x2134369425382e2 0x257c3fd4263849e 0x21341cf86f904db 0x98c11f832d02ca))) (q (q (w 0x7bc29e81e304a2 0x894491824f04a6 0x17c0ef424f849e 0x14f2128c0450356) (w 0x93c129c0a3014a 0xfec35b424f8ffe 0xa3653989ce84c7 0x9ec13f83ed0db9)) (q (w 0xa862388002852b 0x99e13381550f4d 0x13ea151c22912e9 0x5ce0b981a70296) (w 0xc02152c6650721 0x25e438042a780ba 0xa44ec42ad8e42 0xb3c12e4029801e))))) (q (q (q (q (w 0x7c448283e3053e 0x6f42ef425d83c6 0x2bdc3fe80c4853f 0x7bc08a821d03e2) (w 0x4560758262818b 0x98e47d85bf0c16 0x972062c0a50189 0x97610e81550786)) (q (w 0xace405811f1205 0xacc2ef83490f6d 0x86440580c503c6 0x2b2c1a08a2e8567) (w 0x5c410e81aa856f 0xa60628029018a 0x3720d5c333064d 0x6404640298052))) (q (q (w 0x123c1f088eb01c2 0xe0c02142b99016 0x106c22d82b910b2 0x3c42d8903023e) (w 0x239c0be40439016 0x7c402183491206 0x202c06281e303de 0xacc014818b0432)) (q (w 0x2414159825c8053 0x10e0f1821903e2 0x21da0bec16b0311 0x10c0be85df07ae) (w 0x123442c834b05f2 0x202c062800f1596 0xe7c0f18219120a 0x232021c1f10052)))) (q (q (q (w 0x37c24680bd0676 0x78c0f782b701c2 0x17d410c80290086 0xd441e140298052) (w 0x31442d80288087 0x2f64bb874a8053 0x31643681ab0919 0x5f641087f3054d)) (q (w 0x1be073806f12dd 0x626563823b1605 0x6260c4828d114d 0x9841fa859d0c51) (w 0x1e5c01480311122 0x177c11b883504de 0x6240f181f10f82 0x78c3e588290063))) (q (q (w 0x78c41d826f0062 0xc612f80310312 0x23fc1008a37097d 0x118a0c4c49508ae) (w 0x125424c81890002 0x1ec4d185ae8313 0x71c0e28239065a 0x1ee4c384d9035a)) (q (w 0x10040d5c81f0549 0x279c0e281ad01ce 0xde40c487e30936 0x78e118821f1062) (w 0x2124027881f0cb9 0x39c0f1861504a6 0x88c04889e7038a 0x1f8c10084650936)))))) (q (q (q (q (q (w 0x8c410f883106f2 0x81c07080fe83c7 0x2d408140ff892e 0x3fc248820901ae) (w 0xde40d540b58442 0x6b407380b51062 0x8c44f381c50fc6 0x1004466807b0936)) (q (w 0x50446a81890756 0x1ec11887e303c6 0x62446684010756 0x191c248896080f7) (w 0x49400584bf0892 0x13d4081840f0ad6 0x6e40c281a700c6 0x15ac46384be816b))) (q (q (w 0x69c05a805f0eee 0x61411c8217027e 0x6e44d88a79081e 0x1ee0c4807b139e) (w 0xc435580d10c31 0x1ee03d871100f6 0x29d44d540b58ea2 0x6fc09982371152)) (q (w 0x37403d846681af 0xc406e807b0d5a 0xcd419d835281ff 0x46c07082b5011a) (w 0x6c52585d503e6 0x26a409286090002 0x5040d1804514ea 0x242c4d482390d36)))) (q (q (q (w 0x6e4235802f14ea 0xbe018807b016a 0xba0c4c1b90bad 0x12c0c5818901fe) (w 0xc4025402f8062 0x79c4fb86288313 0x8844a68a8f0402 0x3fc48541a78462)) (q (w 0x2d60c4818b016a 0x2d41a788af0541 0xd2408241ab834e 0x78c0d5873e83c7) (w 0x69a05ac1a7016a 0x268407041ab8142 0x1fe4011807b07ce 0x6ac08183510692))) (q (q (w 0x28dc0e381c503fe 0x2d40a087fd1352 0x8c40908189034e 0x136205ac23104e2) (w 0x11dc11d8959119a 0x3fc06b810a8207 0x62c018810300f6 0xbe05a8189005e)) (q (w 0xbc06e86310311 0xc605e8428805f 0x108a03dc30d05fd 0x88a05ac2bb057e) (w 0xd2c1e040298052 0x239c1eb813b1472 0x87a06bc23f023e 0x4e411f80298052))))) (q (q (q (q (w 0x40e1d587d481ff 0x452090c44f088d 0x8cc04c41158152 0x3ae07582a28133) (w 0x203209cc7c104ed 0x4ac08341898496 0x4ae1348368820f 0x7aa026c1230099)) (q (w 0x11c1fe41a787a6 0x6ae0b4840b124a 0x88c1df834b11b9 0x71e1eb813b047e) (w 0x9120c4c11f0311 0x64407241238246 0x78e11585fc8323 0x4d20f5c1ad1515))) (q (q (w 0x4d6110821f0122 0x7ce2a489f30019 0x7fe3a282d90e25 0x46e05280a30235) (w 0x1862103c7810bc9 0x5ca03cc60b00f2 0x20c42ef41739056 0x5ce0b9899e8413)) (q (w 0x86621983f51325 0x6f421a82ef07f9 0x6ae20581690356 0x104c3cc80c10551) (w 0xac415a89eb008a 0x1fd409b84330532 0x1a42060c3d30386 0x23ea115c5cf012e)))) (q (q (q (w 0x2da118c0e71096 0x8bc3554237880a 0x3f427a42398b6a 0x8dc0f88a648477) (w 0x8de20286471066 0xf0c4a88137070d 0x29d41d08799069a 0x9160f88a23046e)) (q (w 0x24bc0aa87fd011d 0x299c1de408f826e 0x283420985df07a6 0xaa40b9895284bb) (w 0x8dc4ca811903e6 0xd4a08cc1f11446 0xaa422182b10d8a 0x5ce5118001092e))) (q (q (w 0x1a2433f85fb0d15 0xd7c237867d0bfa 0x25c16c817c83e7 0x186437f87110e86) (w 0x16ca0f9c1f30d1e 0x372134c5cd08de 0xaac13481f30536 0x288c0b9829d0eea)) (q (w 0x9de0fa81f1014e 0x9dc471825d0551 0x288c11b80010232 0x46612281f10462) (w 0xa5c142828100a1 0x7c405382370232 0x120c1a9405183ea 0xa0417680570233)))))))) (q (q (q (q (q (q (w 0x4642234057850a 0x15c4c487988233 0x29c02882cd0bbe 0x1460fa81f11446) (w 0x1bba02bc3870f31 0xb340fa8121070e 0xa1402b40a79446 0x15e51182cd014e)) (q (w 0x1dd2053c7ff0031 0xa5c1408a75141a 0x42ef80a70f32 0x23c02b80511446) (w 0x24ea028c0510032 0xe1a02bc92f02aa 0x1440fa863b1446 0x23c16687e0811f))) (q (q (w 0x452028c1f100a2 0x20842f280f50f8e 0x23e30585bf012e 0x89c11481ad1295) (w 0x12bc2788215032e 0x25c04784d109a6 0x1bcc34085bf00ba 0x20640db408f8c16)) (q (w 0x136c16e84f712f2 0x8a413786b50d72 0x12bc2928215044e 0x134426981ad021a) (w 0x1744108a6b0f16 0x29e04b80ed03c2 0x405380e10bc1 0x449383c3025a)))) (q (q (q (w 0x3842d440a783e2 0x8dc0468001014e 0x4f42ef808f03ea 0xad41e1812d1446) (w 0x14419f801901ba 0x186a028c1e103e2 0x7c402887d110d6 0x2da028c25f0002)) (q (w 0x95a047c0510fca 0xbc3e282210032 0x1740678160814f 0x25e406883f100b2) (w 0x159c13c87e90afa 0x1264200887f118a 0xb64506859b0612 0x1f440f689710f86))) (q (q (w 0x29c39a83c50096 0xd341dd83c302a2 0x23c4ef887d069e 0xeec1e181510e6a) (w 0x288c000844d069a 0x4070408f80a2 0x6411b808d0a62 0xc940fb83c30282)) (q (w 0x236028808f069a 0x27e410e888502e5 0x47c51184150832 0x29e000844f0932) (w 0xf0c24283510445 0xedc2474115877a 0x4641dd413d868e 0x45410e8217027a))))) (q (q (q (q (w 0x10c1114115888e 0x29c2ef825b0276 0x288c11b811508d2 0x29e0468447011e) (w 0x7cc073827511f5 0x15c06e87e104d2 0x18e44b6411582fe 0x126208cc6990d4e)) (q (w 0x56406381150262 0x25742ef83d302aa 0xf0c15583bd089e 0x257423f82a91156) (w 0x55c45585de818f 0xf0c1548347018e 0x8dc000847f077a 0x1f4005895d1446))) (q (q (w 0x144053894900fe 0x31e0468447011e 0x452098c8e315c1 0x640bc82ab049a) (w 0x5440a581370776 0x5ca08ac11f04b6 0x4c408a85df1156 0x8dc000844f018e)) (q (w 0x2c4ae84471446 0x234053894900fe 0x135203fc08f00a2 0x1f403f800101c2) (w 0x23c04680a71292 0x216446e405180a2 0x1edc0a589be80fb 0x52c430407f847e)))) (q (q (q (w 0x23e42b80b6811b 0x29e002800b00c5 0x1c043a581ff0559 0x1444b940c78a4e) (w 0x6407a408f811e 0x4560688a0e81c3 0x4c60478001092d 0x4f600c80a10b85)) (q (w 0x37e07380df0bb9 0xd840acc1150625 0x4028808f10d6 0x5ce0f1861882c3) (w 0x23e047800110d5 0x4c4221825f02c1 0x58443187908263 0x1460988051011e))) (q (q (w 0x31a047c2c114c9 0x7fc0c840c780ba 0x2b1c4e2860f0122 0xf1402e83090062) (w 0x1c3450287408063 0x4b41e0855b0062 0x31c279856d0332 0xc630d870100ba)) (q (w 0x39c47d893701e9 0x23c53287210062 0x15ac00c80dd056a 0x614179816b0226) (w 0x9840ae816d02ca 0x284c1d38395050e 0x125c0f881f5088a 0x97c00080510882)))))) (q (q (q (w 0x1d82047c0b70063 0x181c33e85bb012e 0x1f1c27a80e0818f 0x2e41a940e181ce) (w 0xaa412a80bf0562 0x10fc22a856b04de 0x21ac2078419030e 0x23c3dd8499092e)) (q (w 0xe9c1438001005e 0x35205cc0511426 0x1c607a8071100e 0x1adc05fc0eb0b7d) (w 0x23d417e40d58d02 0x2094502413187da 0x15ec0f6897108de 0x37402e87a1099e))) (q (q (w 0x5ae49581619422 0x7b4273876303d9 0x23c435817f8fa2 0x12620cbc0010062) (w 0x283408c419994f2 0x1a9406e82d900ba 0x1a641b083990332 0x12c435826301a2)) (w 0x1198002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1990877),(1,1982578),(3,1026919682631073927),(4,16644980918),(6,1026919682631073931),(8,1026919682631073939),(10,477896845173195353846318374943),(12,1425561),(13,58639654561377445085495434),(15,8782530966338077492384473463119886),(16,1121528813870252205),(17,1121515066753458342),(18,9187523509178924023992),(19,13429720619805338624043),(20,1121499123901980838),(21,50475051297868320851886094),(22,1072111387911702669827462397966),(23,1581239),(24,133603213607080),(26,626431815611835206380871352352),(27,139104395567134),(29,8929061901823307538601),(32,1121528813870317752),(33,127008760971415),(34,96768768655499),(36,105565397712943),(37,1523808),(38,9187564022882463252649),(40,16309305524),(43,1040455770481967273),(45,1572928),(50,1121528814205796521),(51,76473745663681218024734920),(54,34155733468823776454246414),(55,864787895008952353),(56,623991299897468033851386626095),(57,6794854825180213790837642837090318),(59,9335174030110903435477),(60,12987624771178794827801),(61,12322933991431280402446),(62,75264192587193745604534441),(63,1121528810648772777),(64,116010826260627),(65,58035080944080237218766879),(66,7084373966059203543104),(67,55616380669045303061651592),(70,100617193595030),(71,138554774028456),(73,15089733908563597926423),(76,100617461899411),(78,1117026314023100598),(83,9866182799),(86,1072082975572320985181528924174),(87,1121523863920246935),(88,1121529912375287977),(89,1121496924475957398),(90,1657386792527667271),(91,2064570),(92,133603616260264),(93,138550948093983),(94,1135039060378001455),(95,45942723212982276443070478),(96,601711705507443278376089280681),(98,1121529362283692178),(99,86445059110980106244710432),(101,1040455772025577647),(102,10551893412126692392977),(105,911160140858051893006644412450),(106,58035154640944953802612750),(107,9187519005578155712681),(109,1139543208419590174),(110,1425454),(111,14765522977),(112,106114483200033),(117,2398324453952106733582),(119,2398328957001978265617),(122,10201727009),(123,91280762078642418556985386),(124,14832722058),(127,1121499123834757255),(128,76473708761182573486997698),(129,130304208887976),(130,1139547609419407541),(131,8412526041763293757582),(132,80273610948643),(133,98967590600794),(136,76472380433449438344839314),(137,873792345753075846),(138,136354877366303),(139,124804368777350),(140,42041764554314464974413113737735790623),(141,873798944634888330),(142,1139532215182966941),(144,1139547611231699154),(145,76473745663681216279625897),(149,279807093712985189348247199776),(151,22747295570864065900159205360663762297768324104206),(152,32644945174223510810738702),(154,455617249380524399311005671438),(156,1139540462124204226),(158,12282306713),(161,34155069282441135797829663),(163,12986944727088460570656),(164,139104597450987),(172,16644882491),(173,136905372786883),(176,337598991677426513592342029043951187976223),(177,163834346553387),(179,1116998272919207993),(181,41210814413748353710002689092279197727),(183,1292586425543950368),(185,1116998272918429726),(188,837765199746654346),(189,9335174030110903435433),(190,23879015370789649801011222),(191,16644522166),(192,1053944579064422538),(193,1121502421430018193),(196,1121528811387101353),(200,279803768244540444497489870862),(201,130868618297737561342558240),(203,133602878062760),(204,9335092953769517113517),(210,9187352347652193116329),(211,75264598474125004770779305),(213,132506923163821),(217,131953878499359),(227,1121523315976364201),(229,1094503917571096749),(230,123314123386405014953541657),(235,127558852329543),(236,1085494517749383337),(238,98967590600860),(245,96218407903247),(246,16644489306),(252,16644882510),(253,1089973376486105234),(259,10470228001),(260,9335079442970366541992),(262,16912957471),(263,23878683261842879380979743),(264,9187564043223696801965),(265,279798327561762288056119066655),(268,596758131887767320998675079337),(269,1040428282691068039),(277,1135007171856293911),(278,12987016787981637378080),(284,9150422813657874776121),(285,869290946961055897),(286,9187573050975391776947),(289,128106058154153),(291,1026926829993549984),(295,1080966727188471920),(296,594269253753459172555980325003),(297,1080964526017429616),(305,12886147105),(307,1139543212648169641),(310,8523413676186657964167),(318,12359755408787904864270),(330,199027308986435),(332,9298244509318174343337),(333,1094481374629716102),(335,72846193157825370428661928),(339,12322780866295170981919),(343,1468229558448218118),(350,279806791223248859707182678030),(352,1121528814205984944),(356,136903225057464),(368,827016490425324027076103684110),(377,1026919682966642856),(393,16644882462),(397,1121523314097250473),(401,102816619479187),(405,86749725833339069880991776),(406,1080962878159519856),(412,623997044324478254521815269548),(415,127008761045127),(416,134704940097693),(427,1080925488857841736),(429,12550848566),(432,136354878406714),(434,15436529779),(439,136349643333656),(447,4021867640762111950914),(451,1026923531458642059),(452,106394770402076797124223008),(454,96723215973969593341706272),(459,708174244735713846544371671072),(461,73450729886136926427553966),(462,16242229475),(463,16242262243),(473,16913465574),(474,133605898215611),(476,540489686490611746),(513,12550856885),(523,9335174030108420169901),(540,8892393620597372199057),(553,85771571437601),(556,1630405876626767946),(560,76473450448210498046935221),(574,36574175444396339576037408),(576,1044962120432017577),(590,1751936541212688390),(591,8633913992245169733770),(594,6711361570),(595,26039058466),(597,1842008533760098310),(598,27448344610),(599,3449143),(601,19647110820264355939139598),(602,3547439),(606,124806851911818),(610,6493974574008512921735),(611,3547409),(613,1139543212648366256),(619,3547423),(623,3187015),(626,747746615026361894596247896098),(628,3186987),(630,16980418780),(636,3383643),(639,3350845),(640,80273610948709),(644,3547457),(650,7084207325725359611937),(652,1035908187906162790),(656,3023183),(658,3481935),(661,76473745596115677668245698),(666,29319845736440270149992480),(667,134706483716283),(669,127008760471623),(670,1080944184179867760),(672,15772115117),(673,1094477526137757862),(675,34155991763780352463994912),(678,136349106462736),(683,12483493912),(690,1116972981198831736),(692,1139544862318485724),(693,15705358563),(697,102261024579615),(701,3416427),(702,3383659),(708,70730536080009972552138919),(717,136355549462640),(718,1040455771018895529),(727,810742502202212376),(728,8670987639222433071242),(748,12214755424),(750,12886179873),(751,1026919683100868776),(756,1523790),(782,86321931649169),(788,16644980966),(789,864771402066083904),(793,1531982),(794,8929264565456276480169),(797,80273610948704),(798,8929061901822569136274),(805,1121523862846480534),(809,2064613),(810,1085496716772614289),(815,34155991763778153507848224),(820,279803768576604364068803043350),(834,8855491099955487432747),(835,9335174016363987919017),(862,1035933474257379361),(887,138548264124550),(891,131956831314032),(906,131947905556510),(914,1035926881885814886),(920,9335174024610325127337),(922,1026919682631073959),(939,102816686727315),(940,12322934001327489499206),(941,1026942225639678146),(942,2629919),(944,10552375305533225426966),(945,1116994970223075359),(952,100617260703894),(958,12483526687),(959,828762948495417479),(960,85772108308513),(962,133603213631658),(963,11806425149669892284448),(964,16308986003),(968,16644882614),(969,11142315338119512449038),(973,129207850967130),(975,1139547611298734236),(978,139104596893867),(980,1044962122311065775),(981,559606930624056423382736355374),(982,136904768422041),(985,3514721),(986,279803768724178326555694850080),(987,1121528812863414441),(990,1040432131049119914),(991,34154552733070276633559054),(992,2072805),(993,16644489294),(994,1040432131183337622),(995,106114483200145),(996,9187573042176412975271),(998,14315123807345938333762),(1000,16644489246),(1003,8670811988390934077609),(1005,136355683762240),(1006,136352328237120),(1008,16644489312),(1011,1094504467595583658),(1012,3383631),(1013,29319698112943136232964110),(1015,126454038683672),(1016,1139547611231748312),(1017,2744607),(1018,1085494517078286505),(1020,1044962120432017583),(1021,1040432130981970062),(1023,12550791307),(1031,132505715417264),(1032,3481969),(1036,12322861933837510909966),(1037,12550873269),(1043,8892357580805304238225),(1046,129207784399021),(1054,1103507265045233832),(1055,8855301948225745174700),(1056,1085497268072095913),(1057,623997044361412295409798979800),(1062,1094477526070509718),(1065,7158178974346951868550),(1067,16308986039),(1068,1121521666105114818),(1070,136905573867689),(1071,136905573990569),(1075,1085497268072161446),(1076,475421870977296535680889659425),(1077,139104933011676),(1080,1121528813870252208),(1082,1040432681274704047),(1084,10470162465),(1085,136904701657289),(1086,139103993299117),(1088,1094503914618151051),(1089,6863017558368784269427),(1094,76473302905787504613982402),(1099,111225344855148633803726895),(1100,8486331036855090684078),(1101,1040455771153162409),(1102,15906332845),(1103,1121530463808970968),(1106,1139547611231781084),(1110,9187577558973266985127),(1116,16644882528),(1117,96718234826095207838384153),(1119,1139547610493149365),(1120,869290946692645017),(1121,139104932823221),(1127,1085496718383227025),(1128,34155991687204313848217632),(1130,136355549855856),(1134,1121523865061089449),(1135,1094481374629412998),(1136,68915671633582329186009230),(1137,132506655146185),(1138,139104396075228),(1140,1139547609419415733),(1141,9335079443521531822237),(1144,1058442681200550027),(1145,139104530170037),(1148,16308986037),(1154,9298280542513306992820),(1155,873801144329126022),(1157,15436030042),(1159,16376365242),(1161,1085468127255675049),(1162,14942272563556993196038),(1165,21207146527),(1166,27448270879),(1169,15772115119),(1173,102266795638815),(1174,1085463728604979342),(1178,106115020095641),(1181,1040428282691272873),(1184,128108541304966),(1185,1121528813869793431),(1186,8929264587446643253417),(1187,873796744135131270),(1188,8966135548799832473746),(1190,1040432681274695830),(1194,96218407903275),(1201,1121528813870399654),(1202,105559626563617),(1204,9664061455),(1205,13577312602188029493265),(1206,34155733468823776722681870),(1207,12886081569),(1208,136355146809450),(1209,16913318070),(1213,105557411618831),(1221,98967590600734),(1222,12550807725),(1223,864790096045736000),(1224,1094503917638443174),(1225,101716571013289),(1228,12322906976431257542726),(1229,12322906976431257542670),(1230,100617260753031),(1234,1040455770549117063),(1235,96768768532615),(1237,7158165463547868733606),(1238,12214755358),(1239,4929105909737559610537468450955402),(1241,12987016787981905813536),(1243,579425760714622238660811366566),(1244,1053944579802652841),(1245,139101979648157),(1247,119309361143974),(1248,1085466478122246234),(1252,15435980830),(1257,1121502422503882782),(1260,873801143792361606),(1261,1139547611231748280),(1262,106115020071065),(1264,73146875099735434166681735),(1269,8744810635517526139046),(1270,4929100957977402469016370397888576),(1271,95662813470735),(1281,1116991675178483832),(1282,13355924648408021327914),(1283,1058442681200779430),(1286,139104395952301),(1287,16644882522),(1289,124806650757288),(1290,8412557571359201657000),(1291,9335151506611986882733),(1293,106115221545129),(1294,136902151102633),(1296,1085464828585426960),(1299,68915671629080378624761991),(1301,1053969871388590215),(1302,101167351849095),(1307,1040432681274720431),(1308,69823878640316744065187990),(1309,133606165790750),(1310,1121521114201645228),(1312,1026919682631098536),(1314,7181434955),(1320,98967590600800),(1323,100953939833753197487767566),(1327,7158165463545855164550),(1330,16913465526),(1332,52779712503823),(1340,1067480117562171565),(1342,601697498894834647785387901073),(1343,91284894117785883143168038),(1345,1837524727892598790),(1346,30830265051111517839310854),(1347,623997044324487282614945054891),(1352,29319845686888028120154144),(1354,87971467567251),(1355,9335174030111171993776),(1358,129206173704365),(1359,136902151151776),(1363,1360184397399375886),(1365,1085497264984948905),(1366,13577312602189237706800),(1374,68915671624575129729958038),(1383,1121528812326428817),(1384,842269349196734606),(1385,824254950418817166),(1386,824254950418858126),(1398,1035908187906162803),(1402,1531955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x57c50682130365 0x1e6c0cc870b01ba 0x1ad4388822f1216 0x98c08c86f10d36) (w 0x37208cc00110d6 0x66438a861508fa 0x180430c8313141a 0x12c43582630232)) (q (w 0x57c50241198002 0x181c30485ff1476 0x46608c85568333 0x186c08c87130176) (w 0x124c05b40bb8232 0x453c87c50882 0x23a08cc0a10032 0x2ec08c856b10fa))) (q (q (w 0x284c01880b9032e 0x68a018c0510002 0x2b4c25e8225135e 0x70402882870266) (w 0xfd424c408f8062 0x70402880010346 0x26c04340b98062 0x5344ed8790810f)) (q (w 0x1441cc80b902a2 0xc40e088f1011e 0x23c1cc89728137 0xc40e088f100a2) (w 0xd8c058408f8136 0x18641e388d08137 0x2232058c60102e6 0x113c452809b10ba)))) (q (q (q (w 0x6d430d80b10173 0x18442c187150c2a 0xa1c000860b0c02 0x1441cc8031074e) (w 0x405c40b192de 0xc402883a7050e 0x2ee028809d0173 0x1c4c06889230d59)) (q (w 0x23e04780b10176 0x4cc3eb81530a85 0x87c0aa823c8163 0x47c1438a3d034a) (w 0xe640ac41198266 0x2c408c836100a2 0x1441cc8031011e 0x26ac1fa8aaa811f))) (q (q (w 0x70c14381331226 0xe64018808f0f22 0x86419c40b180a2 0x14414383dd0172) (w 0x2c401881c3023e 0x274028408f811e 0x186c08a83608163 0x132c21983f50f0a)) (q (w 0xcac3b041158732 0x12c099c61b0233 0x88c2a181010122 0x4540a8815707be) (w 0xe6401882870162 0x6413180dd00a2 0x15a409940b1811e 0x2264048804b0882))))) (q (q (q (q (w 0x3741cc808d0736 0x4060a9801904c6 0x186c363822b0965 0x4040b388e504c6) (w 0x2c40d681d512d2 0x6402880310002 0x1c2058c08f01ba 0x754245844104be)) (q (w 0x1441cc81ad02a6 0x1c605c803107ba 0xd4c04880ef0b4d 0xaa442f82c3087e) (w 0x89c413840910b2 0x1c419c84370866 0xe9c143861b0d8e 0x6406e8051023e))) (q (q (w 0xc404d83dd011e 0x132038c0b10172 0xa1c058807100fe 0x1f2026c03100a2) (w 0x1961ee80650812 0x19413383990765 0xe9c018804d0606 0x10c2032c051050e)) (q (w 0x1e42038c43502aa 0x194028839907ba 0x943c8407d8062 0x19403e843702a6) (w 0x13418180710812 0xe6401883a7050e 0x3ac2e7402580a2 0x2fc340404d8d22)))) (q (q (q (w 0x1b1c05e804c80cb 0x6c4032404d8c36 0x19630586b70e36 0x1c02038ca690c15) (w 0x136026861b00ba 0xe6402680b90f21 0x23c00c80dd00a2 0x215c353404d804a)) (q (w 0x1cf203ec70d01a2 0x23443df847d0762 0x1fe18481b100ba 0x4d40f880d10471) (w 0x6c4507807f044e 0x98c0fc805d00fa 0x1441cc88b90092 0x37402680250032))) (q (q (w 0x2e418980b9011e 0x26fa03ec0510732 0x1f2203fc85f115a 0x1104059821f0692) (w 0x47c0288a3d00fe 0xc2446a407f8062 0x98c025811903f2 0x186c04884bd1102)) (q (w 0x23c06e801900fa 0xe64012804d00fe 0x134018877100a2 0xc2423e87508163) (w 0x7c402581f90e96 0x12403e807f0162 0x3741318025009a 0x1441cc808f0032)))))) (q (q (q (q (q (w 0x136220890e804b 0x4ec0008225109a 0xc402880250ad6 0x87c2a1804c80fb) (w 0x1f41a883c102ae 0x15ac01880010276 0x17f2026c051004a 0x1fc4106407d9256)) (q (w 0x5ac1eb83c1068e 0x62c026856b0062 0x1441ca80250096 0x6c40c9855c80ff) (w 0x18542ff819902be 0x1f41ca807f1476 0x1442b5804d04c6 0x1d7445d407f804a))) (q (q (w 0x23e37d85bb018e 0x140c107857d0331 0x16aa058c1b11176 0x4ba058c0b10286) (w 0x1854342816b00ba 0x5340a5814f0162 0x62c018808f00fe 0x98c03e83950096)) (q (w 0x94028856b009a 0x25c16c819080ff 0x25ec047c6c10b6e 0x180435a86b30d7e) (w 0x94025807d00fe 0x123a03fc263009a 0xd1c24740b187ae 0x5fc1eb80b38636)))) (q (q (q (w 0x1fc06e80b99372 0x144012856b0062 0x21c089407f809a 0x86c01e80451276) (w 0x2e400c403d8382 0x942b5803100fe 0x98a03fc04d00a2 0x4dc4b785dd007a)) (q (w 0x25c415e81ec807b 0x21e3e187e10b36 0x1fc0aa8a2b0535 0xc4012856b026e) (w 0xd4a05cc051050e 0x18c15a89a7076a 0x1fc05c80450352 0xc4012856b026e))) (q (q (w 0x29f412f40bd80a2 0x15ac09b807f0382 0x1441438031004a 0xd540278086817f) (w 0x2fc05c80bd0352 0x4dc0268287007a 0x144012856b0062 0x11451588de807b)) (q (w 0xa1c01e815302ae 0x15ac018813700fe 0x1fa01ec051004a 0xd1c42f844104be) (w 0xc4012856b0636 0x2c201ec051007a 0x14243c3838d044e 0x1b417f83550a52))))) (q (q (q (q (w 0xb82036c1b10612 0x21e38683970fe6 0x180433b827d0b6d 0x21c184806d05fe) (w 0x1ad404786be80db 0x295a043c6010cee 0x19fc310868300e6 0xd2039c1b10286)) (q (w 0x17f42d5861b0452 0xc240d88073006b 0x1ce1318065010e 0x28140c68af50429) (w 0x133c268857b095e 0xe5c04b80eb0452 0x1c343a085c90d16 0x9e404380730c2a))) (q (q (w 0x15ac018839500da 0x98c03f8051004a 0xf400c80dd00ca 0x6c40754065809a) (w 0x19f435986fb0b76 0x6402680650c0e 0x1c02032c03d01ba 0xd2036c7c310d6)) (q (w 0x6c4036805d0612 0x1c44bd82630002 0x185402e86fa806b 0x6406e8065006a) (w 0x209a01ac04d007a 0xa6421b849708aa 0xf4c000896903aa 0xe9c01a80c101ba)))) (q (q (q (w 0x94028856b050e 0x14dc24b403d8062 0x144000861b00cb 0x142413587dc80db) (w 0xe2406a40718a96 0xd1c020816700e2 0x54c0a581d50782 0x98c1e98299035a)) (q (w 0x13400c806500e3 0xe9c01a80c10002 0x94028856b050e 0xf601e806d0062) (w 0x203a036c1610fa1 0x48c0bd8067034e 0x12c000806d0136 0x6401e807d072a))) (q (q (w 0xa1c1d380350182 0x1442b5804d0062 0x174038403d804a 0x64026803d0c36) (w 0xe9c01a80c101ba 0x94028856b050e 0x26c3e1403d8062 0x16540ea8437104e)) (q (w 0x16ec04b822901de 0xf4303867d0d66 0xf4c060801901ba 0x942b5804d006a) (w 0xc402883a7050e 0xbc0b587c2804b 0x1c645228130806b 0x374200805d006a))))))) (q (q (q (q (q (q (w 0x1943e8802f0f86 0x3040ec80190606 0x42b582991082 0x74c01783a7072a) (w 0x14414380310312 0xc40c4809d004a 0x940178051050e 0x15ac2c489b6806b)) (q (w 0x92450d403d823e 0x13601280310032 0x19e012802f0175 0x196028800100c9) (w 0x1f4201ec1bf0079 0x21ac2f4804b02d6 0x19c032803d005e 0xc402883950002))) (q (q (w 0x2dc01ec04d004a 0x92c29b848a8097 0x94025856b07ae 0xbc53280510062) (w 0x186a025c03d004a 0x90c2474065807a 0x287406e40678496 0x1d4403383550cd2)) (q (w 0x1cfc04b80ed08da 0x1a443a585cf0e02 0x94017804d006a 0x12c1cc8031007a) (w 0xf4390806500a2 0x23cc05b88f9004b 0xa7a000c001004a 0x277443c40258386)))) (q (q (q (w 0x40c1ff403181ea 0x1dfc52f403587f2 0x94201ec2330132 0x7044c5404b82ea) (w 0x184262404d8376 0x32410180c280a3 0x19e02380f880cb 0x18a2036c205092d)) (q (w 0xbdc43840718002 0xc7c54240738582 0x266c17d8377003a 0x7616c87e909f2) (w 0x7a03ec1490d8d 0x822029c1af00a6 0x55c50a407f89da 0x21e1d48223044a))) (q (q (w 0x197a002c00513c1 0x6f40d1408f8362 0xa04bc13f02ca 0x26e23980998002) (w 0x27639a8a1312c5 0x13c0cf81d705fd 0x2de290896a8163 0x4340878a050c85)) (q (w 0x2ee07d8a948173 0x2a1a05ec1fd0f89 0x52c1e040bf879e 0xd443fc40c182aa) (w 0xff454e81df085a 0x5040d187c5005e 0x11c02f8a371326 0x28c017862b0ff6))))) (q (q (q (q (w 0x5d400d40478f8a 0xbc0a086b1008e 0x1f40254047933a 0x26940ab89ec80fb) (w 0x50401788750346 0x263c0c387e68187 0x79c061815505e6 0xbc35d89910732)) (q (w 0x251a061c0470282 0x7f431e8a2d00fa 0x1ac42ef81e50402 0x30c02381410d76) (w 0x7ea03ec02f1246 0x1f409281bb014e 0x30c01d80470ff6 0x21431e407d9246))) (q (q (w 0x1f40ba82f303ca 0x50401786bb0076 0xee06180471246 0x5a42ef823f0fb5) (w 0xec43a81a303fa 0x50435d80470186 0x1b1a01dc02f0cb2 0x27ac3ed8485092a)) (q (w 0x1ea40a0819d10ea 0xbc32c803b073e 0xd2c08286c6808f 0xec1cf80cb005e) (w 0x33203ec02f0cb2 0x1f43ed408581d2 0x127c179800b0c7a 0x1aec4a280470352)))) (q (q (q (w 0x196401d839f0282 0x16744d34047805e 0x59450a808713b2 0x50435d86b1008e) (w 0x196401d839f0f52 0xbc3ed4047805e 0xbcc022801a80fb 0x50435d86b1046a)) (q (w 0xe7c0238a371136 0x1f401786590076 0x163c05b807a808f 0x18ac02f807b8d66) (w 0x1f423b87ab0146 0x1ea41e283af0416 0xe7c13680cb0556 0x6b43fd804f0076))) (q (q (w 0x19640a080470346 0x1ec360407d805e 0x7f44c780250376 0x6b403e894d0f8a) (w 0x1fec0d18057009e 0x32c1e282ab008e 0x50435d839f0f52 0x4017803b0cb2)) (q (w 0xee1b982fc804b 0x1f32023c0e700e9 0x16ba02bc37b06fa 0x1d60c187c7153e) (w 0x23a203dc3ad1079 0x17c2b2407d90b2 0x6744d2408780c2 0x98431481710226)))))) (q (q (q (q (q (w 0x4491839f0dd6 0x22000c069014e 0x9840d087890646 0x600085a5010e) (w 0x1d407689d304e1 0x39c3c080f501c2 0x704041804c80eb 0x6ec083404d8376)) (q (w 0x5bc06640838382 0x10ec1cf40878616 0x29e21d839c8147 0xa05bc43b1085) (w 0x72c00140c39292 0x32621d8628818f 0x22066c43b0c69 0x215c00140098876))) (q (q (w 0xe090800281ab 0x312070c43b1209 0x10ec00240c58876 0x284c1d483bc800b) (w 0x4a423040e98bbe 0xf6c18a843881d7 0x3b44758a0c81db 0x25ba076c415024e)) (q (w 0x23044c540318062 0x19fc06889ac81df 0x187207cc35b0cea 0x12401240898112) (w 0x227c102809c804b 0x1260e181bd0082 0x332033c0670931 0x76c41f814b0052)))) (q (q (q (w 0x3ee3e08652819b 0x3ec00841018552 0x3607d800c8023 0x2da003c0fb000d) (w 0x3ec42c40b781f6 0x43607d852a8207 0x177a087c0fb0eb5 0x3ec50a411581f6)) (q (w 0x47e07d8a268233 0x2af2090c0fb1471 0x3ec520412381f6 0x4a607d88e0824f) (w 0x209a097c0fb070d 0x3ec083413181f6 0x4ce07d8246820f 0x35a09ac0fb05e5))) (q (q (w 0x3ec04e40d781f6 0x20e07d8082813b 0x12203ec0fb00f9 0x2774077404981f6) (w 0xa2077c0fd0476 0x3ee0928235023e 0x57c07ec2610d29 0x13bc2bd83f302ba)) (q (w 0x3f209bc27f04f6 0x4dc0ca815d0f26 0x4de068860281fb 0x35604d80d50cf1) (w 0x35434a81370d99 0x35423886d881ab 0x1b8454b86ec826f 0x1ba401681ad0362))))) (q (q (q (q (w 0xa9c02e846b0a52 0x3cc06a827b04f2 0x1b4401786af0c06 0x1b2404d8679026e) (w 0x9ec13c817c805b 0xbc357860301e6 0x1b24368809b0cf2 0x3f2016c02d0122)) (q (w 0x19e401786af0362 0x2a9c16040fd8136 0xa544b18401025a 0x1ba425a857b0dc2) (w 0x11ac294852301fa 0x28c36482a700ba 0x9ec13c802d0dba 0xb609b860301aa))) (q (q (w 0x159c1f989550851 0xc2429187e90af6 0x258c37086c90eb2 0x9ec13c846b0dd2) (w 0xf140a086d104fe 0x3541f480a30f52 0xb432d809b0cf2 0x7ac07240fd826e)) (q (w 0x4b628484d704d6 0x13c370892d0b21 0xc043ac8055027f 0x9ec13c85290d92) (w 0x19e40a086030da2 0x4dc016865b0136 0x1d64185813e8287 0x9ec13c82fb0602)))) (q (q (q (w 0x1b841dc8aac827f 0x6a42c881ad125a 0xa24316804f00aa 0x1fa42b383af0c06) (w 0x4dc0a0813f08d6 0x19e4368802d0cb6 0x281a09fc0d50136 0x8fc1358115035a)) (q (w 0x1f144a6822703fa 0x1ba409f80e50122 0x180c07980d508d6 0x504368802f0d5e) (w 0xb432d809b0cf2 0x142407e86dd026e 0xb6364814309ae 0x8fc07040938126))) (q (q (w 0x93c35340d587ae 0x5b408f811281fb 0x94c111411582ee 0x4563ab8177022a) (w 0x186203cc0790b55 0x230c04e411f88d6 0x8443881d5026f 0x50e0a88028827f)) (q (w 0x3241b2823f11ba 0x126412f818500fe 0x1fe1bc873f04c2 0x9845688ad3024d) (w 0x49e027805d01ba 0xc140a3801d0a7d 0xd540e6835d00fe 0xb438487230c7e)))))))) (q (q (q (q (q (q (q (w 0xc0c21a873880ff 0x12ac03f87eb12da 0x6400b82d90b8a 0x20b40b288530e6e) (w 0x4bc09a889d04be 0x18fc36d872504c2 0x100c38b8709014e 0xd8c0884017805a)) (q (w 0x54424780e10206 0x4f411f80290eae 0x27ba03fc4030db6 0x1c94130801702ca) (w 0x1a8c2f5840300fe 0x1c5c35e80d1019e 0xd9401786110e12 0x8d400840178192))) (q (q (w 0x5dc08a853d047e 0x3a203fc6e302da 0x3fc07d82250a82 0x1bdc3458145014a) (w 0x982052c09908e6 0x29404d868b00fe 0x1bec4cd874080ff 0x29601687cc8137)) (q (w 0x2452074c02d0939 0xb41bf40fb805a 0x7e016801e81ff 0x72088c02d0399) (w 0xb4029401d805a 0xb6016805680a7 0x9202bc0cf01d1 0x3c40434025805e)))) (q (q (q (w 0x192c11a80ae810f 0x1860308868815f 0x33e34980f30bfd 0x11e4b78061008d) (w 0x30a01aca130069 0x30e0898285022e 0x19ec06585b10301 0xa0c140811708e6)) (q (w 0x31c0bc40e98226 0x3a406180cb0302 0x44c1418281022e 0x140408484a48187) (w 0x2bb4061c0c304b2 0x1bac00186ee818f 0xa1408b80c708da 0x4c08980c30a32))) (q (q (w 0x186a001c01b133a 0x1c52009c3790932 0x4c1c883030042 0x1ecc11a898b030e) (w 0x11ac28386110c32 0x182c113826b08e2 0x6e0d6802f0c02 0x181c1858a210e29)) (q (w 0x2bc56a81068187 0x3343fc80b106a2 0x26b43088619005e 0x151c238846b078a) (w 0x181c04c86150e2a 0x14fc3f481ad0c16 0x3841a4864a815f 0x186406d8041079e))))) (q (q (q (q (w 0x264238846b0c22 0xbc300826b044e 0x142405789ad035a 0x2262057c0990a96) (w 0x6c020848d00f6 0x75400c8079135a 0xc2c38a85830392 0x2bc1c7839106aa)) (q (w 0x6e30586070132 0x4941e7803701c1 0x26640c78a7e80f3 0xa2c15f802705fe) (w 0x129c2b184e901a6 0x17dc30684e5095a 0x253406e4027884e 0xf142478349004e))) (q (q (w 0x186403c86150a8e 0x264238846b0c22 0x152c25a86070c12 0x1514408853f0fd2) (w 0x89c105860b0722 0x9c1358024804f 0x142423889ad0c22 0x6c06183910a96)) (q (w 0x6e0d6860b0132 0x272203cc1870025 0x52c0aa83510782 0x1ee04c898b011a) (w 0x1e403d88c3023d 0x6c30d83790132 0x1f200dc099135a 0x8d403cc8c30706)))) (q (q (q (w 0x17444d6846b0c32 0x184203dc0990c0a 0xd2411184710276 0x50c343407d8132) (w 0x47c11f807d091e 0x1ec4c589ad0132 0x1004009407b8132 0x20443d984271366)) (q (w 0x1f630585050a0e 0x2be051887b0219 0x4c1bc840f0832 0x186403e826b004e) (w 0x26b4238846b0c22 0x1ec01b86150e2a 0x182c30386050132 0x180401789ac8027))) (q (q (w 0x4e04c8013004f 0xef2013c0270131 0x5a43d280a3090a 0x21d411f82351316) (w 0x184430c87bd0282 0x37423889ad08d6 0x9c04c86150362 0x36a009c01b0026)) (q (w 0x4c04c803708d6 0x40c02040138c36 0x1e200dc15b00e6 0x554059402780da) (w 0x2f44a6403782a6 0x10e0a0804300db 0xa039c04b0979 0x5040b281710232)))))) (q (q (q (q (q (w 0x7a412f40038f7a 0x1f608e80ea80f7 0x21d44a6803700e5 0x504051802f147a) (w 0x12a01bc099014e 0x25341a884bd0182 0x504051802f10ea 0x46a025c099014e)) (q (w 0x26411188830ffe 0x18cc2f44073824a 0x220c1a48022814f 0x2b3c01387248047) (w 0x4fc36d85eb141a 0x1f405188e28163 0x76203ec09911ca 0x1f4059ca0303aa))) (q (q (w 0x1bac2f980c9141a 0x26423584710162 0x2b3c325809c8163 0x1d441e780211286) (w 0x11ac23880b10e7e 0x26ec05740b18132 0x1cc2057c09910fa 0x9c19640bd81ae)) (q (w 0x17bc3a580af017a 0x11ac37187490dee 0x1f404e40278132 0x169c2cf8a0d017a) (w 0x2c42a685930b02 0x2a41c78379004e 0x272013c09908e2 0x844a1864b011a)))) (q (q (q (w 0x5a010c871079e 0xde4058407d88e2 0x1aac21e8458811b 0x1d0c16c80d10a6a) (w 0x100c35540b188d6 0x195405980c181a2 0x842d2808d0162 0x11ac05480a70026)) (q (w 0x24c541408d8132 0x1fc07282e1012a 0x11c40d98403024e 0x1d243228013014e) (w 0x2c62d0809908d6 0x1fa42be807d011a 0x9c2a5853f09ae 0x29c04c8303060e))) (q (q (w 0x49c03f809a804f 0x29c00981b30806 0x26423587490b42 0x1fe1c9853f0fd2) (w 0x227c03b80b70681 0x840ad813106c6 0xf4c24040778132 0xb543a18541006a)) (q (w 0xbfc17e899b0556 0x1dc06086ab024e 0xd600980d1014e 0x2fa03bc0bd01a9) (w 0x9844c6841702da 0x16342018077013a 0x5c01a854d0b26 0x11c4053801301a2))))) (q (q (q (q (w 0x2a401ac09908d6 0x2361c9853f0fd2 0x1dc09181cf0421 0x17cc1e789430c96) (w 0x1f423580a90efa 0x160404c8013014e 0x9e013807f011a 0x100c0978145120d)) (q (w 0x1b7c35281c70786 0xf0203ec0a30e86 0x48c090813b02ae 0xda03fc4030a82) (w 0x3741fc83fd02d2 0x58c05a80f70802 0x3ec28f84eb055e 0x1fc31286ab0126))) (q (q (w 0x25416a82ab00fa 0x25b417f899b0122 0x264235847101ca 0xc24210802f00b6) (w 0x204429f87e9096a 0x8b42a584d70a8a 0xde00980d1014e 0x6ec041804b0085)) (q (w 0x50409681a9044e 0x13c02e80e301ba 0xbc02d8013006e 0x29c116854b0842) (w 0x1dc09a80028087 0x174201826101ba 0x153406880370b1a 0x29c04c80130086)))) (q (q (q (w 0x11c40538027002e 0x2ac03540038132 0xf3c12b402784d6 0x1fd44a6806d0ff2) (w 0x6bc0da80dd01fa 0xbfc04882ab004e 0x142426387e9010e 0x5c2a5853f06e6)) (q (w 0x1541c987eb01a2 0x29c00980030616 0x16c04c84710152 0x1fd45094003805e) (w 0xad419f8005012e 0x1b40d4804500c6 0x24406e80fd0282 0x3440d681af002e))) (q (q (w 0x11c426b80ad010a 0x1a4017805b0132 0x1600980a700aa 0x2064013c3730721) (w 0xc2c02a85290a96 0x2b40da8004806f 0x4c1858055006e 0xc017805b014e)) (q (w 0x44427f8264800b 0x137c052403786fa 0xbfc17e82af05ae 0xdc1c8853f0fd2) (w 0x135c06880e5012a 0xde184835d06b2 0x14a42a5802705f9 0x442013c309006e))))))) (q (q (q (q (q (q (w 0x34a01bc37d123a 0x9ac113848f0c9a 0x15141e285091022 0xdc1c885470a96) (w 0xde184835d06aa 0x6b40d48141002d 0x13c02e80dd006e 0x9e2358471004e)) (q (w 0xb61ae80570059 0x39426985250075 0x29c0168059012a 0x4da016c0030026) (w 0x18fc32680bd01da 0x194432285850ba6 0x11c41bc802d0c5e 0xc013800508d6))) (q (q (w 0x4c053802f00b6 0x135c058402d8132 0xde29f87e90a96 0x10411a88cf03b9) (w 0x17cc2f683cf0f6e 0x7401b80350b02 0xd5423584710152 0xc013800506ba)) (q (w 0x4c053802f00b6 0xe4429f87e90132 0x233c04e401d805a 0xf3c3db8041046a) (w 0x19142c2864d0172 0x141aa846b003a 0xbc02d8003004e 0x15f404c8013014e)))) (q (q (q (w 0x5c01683910a7e 0x1604c8471014e 0x44427f891b0025 0xc0538005060a) (w 0xe04c847301f2 0x225c1ac835d01fd 0x152c2b7822d0722 0xc2402e81b1003e)) (q (w 0x1fec03383fc800b 0x103c00280dd02d2 0x1214039400587d2 0x5e0a087a9142e) (w 0x15bc17f853b0851 0x1740d8801f0a52 0x14051801701ba 0x1c4431b86cf0026))) (q (q (w 0x11c4384802508d6 0x26423980030cfe 0x372002c0a70612 0xd241e2894d011e) (w 0x8d408288bf06aa 0x29c18480050216 0x11cc33f80bd004a 0xc38884710e12)) (q (w 0x152a002c09908d6 0xe442cb80dd00a6 0xde408789c10092 0x42c20a84990582) (w 0x250c1e783030c96 0x2f4002870d0042 0x18dc36780a90026 0x1c24012846b0e22))))) (q (q (q (q (w 0x11cc001867f08e2 0xa401140058132 0x7604c8141129a 0xe00180050e25) (w 0x4400680070a01 0x11743cf400580ee 0x8d4399810500f2 0x1a0c235872f0daa)) (q (w 0x1e04c84730006 0x40c006c9bb0bcd 0x1cbc00380050daa 0x1a0c238872308d6) (w 0x4604c800308e6 0xf5422d800d0201 0x1b54008848f091a 0x11ac3978007000a))) (q (q (w 0x11cc34184710e46 0x219a006c0990006 0xb0409c81ad0056 0x4ac1ab8021082a) (w 0x2a4053801300ba 0xa441d286d50746 0x140128293051e 0x1c8c235872f000e)) (q (w 0xc239868308e2 0x4600682270132 0x1ef418481ad11a1 0x28c0d581690e4e) (w 0x89c00880dd002e 0x1b541d180a7001a 0x1cbc0038005004a 0x1a0c238872308d6)))) (q (q (q (w 0x1ccc04c800308e6 0x90400e40038006 0xde405740058032 0x152c03c83910b5e) (w 0xc240d8801f0b52 0xc2dc85ad0b82 0x1e00980a700ba 0x6c164842f0271)) (q (w 0x2f400385c90042 0x9400e80dd0b9e 0x1e00180050b72 0xb041bc81ad1521) (w 0x8420a83030932 0x8d42d78227004a 0x140018007047e 0xf543fc80dc801b))) (q (q (w 0xde408e87b50562 0x16e401280a7015e 0x8fc11a85af044e 0xc00685c9000e) (w 0x1400185a9000a 0x1e00180050b9e 0x25041a980810189 0x9043bf87ad06d6)) (q (w 0x1c3f780190142 0x1c4003c0030132 0x1c443b18012801b 0x4a2008c09908d6) (w 0x1b423580110002 0x2640068141129a 0xdbc0508019000e 0x60018099000e)))))) (q (q (q (q (w 0x404c847301f1 0x1c0c2b980128003 0xad41e140038002 0x5b431d80a3028a) (w 0x1dc5288261025e 0x7bc238871f0e2e 0x100c04c825f08d6 0x2642ec80030002)) (q (w 0x206c34e40018002 0x744528827101a2 0x3d43e382730c16 0xe0738263040e) (w 0x1c5c34080050e3d 0xc238847308d6 0xe04c80010e06 0x160dd81b912dd))) (q (q (w 0x1ec0998a950bb9 0x1e00080e704c2 0x25bc28a804d00a1 0x982006c01901ce) (w 0x46073800d0266 0xd1c019819b00dd 0x27c01c806504c2 0xc449a80610a2a)) (q (w 0xc00080e70022 0x643ff80070032 0x114c00a80ee800f 0x230413981c5000a) (w 0x224026400581ce 0x64002896f0bba 0x2592008c0010006 0x6400280cf01a2)))) (q (q (w 0x1e0008003000e 0x64302803d1359 0x32003c099000e 0x25bc2ee80070176) (w 0x40018019000a 0xfc0458100800f 0x1bc06c80df05ea 0x3c005805f008e)) (q (w 0x17744b78011000e 0xc00080e7000a 0xbc00440058032 0x413180750132) (w 0x50006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h59 h62 h95 h107 h111 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have good : Claims4 f s1968144 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u82 Z1323 82),Z2753,(R Z3966 u79 79)⟩,⟨(R u65 Z447 65),(R u98 (R u65 Z1689 65) 98),(R Z3097 u64 64),(R Z4041 u112 112)⟩,⟨Z820,(R (R Z1984 u47 47) u55 55),Z3613,(R (R Z4113 u62 62) u103 103)⟩,⟨Z1075,Z2374,(R Z3896 u14 14),Z1075⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1390 u95 95) u123 123),Z2859,Z3983⟩,⟨(R u107 Z548 107),(R u98 Z1737 98),Z3319,Z4058⟩,⟨(R u82 Z907 82),(R Z2088 u43 43),Z3680,(R (R Z4140 u62 62) u112 112)⟩,⟨Z1167,(R u34 (R u18 Z2551 18) 34),Z3914,Z1167⟩⟩,⟨⟨(R Z190 u66 66),Z1430,Z2947,Z4006⟩,⟨Z612,(R u34 Z1814 34),Z3380,Z4075⟩,⟨Z961,(R u98 Z2163 98),Z3759,Z4158⟩,⟨Z1214,(R (R Z2645 u119 119) u123 123),Z3932,Z1214⟩⟩,⟨⟨Z332,(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),Z3010,(R Z4024 u109 109)⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z1905,Z3495,Z4095⟩,⟨(R (R Z1044 u5 5) u22 22),(R Z2247 u43 43),Z3816,(R (R Z1044 u5 5) u22 22)⟩,⟨Z1235,Z2693,(R (R Z3949 u14 14) u103 103),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1337 u94 94),Z2782,(R (R Z3971 u79 79) u109 109)⟩,⟨Z497,(R u34 Z1714 34),(R (R Z3118 u123 123) u128 128),Z4045⟩,⟨Z830,Z2019,Z3619,(R Z4127 u109 109)⟩,⟨(R (R Z1126 u70 70) u94 94),Z2446,Z3900,(R (R Z1126 u70 70) u94 94)⟩⟩,⟨⟨(R u65 Z125 65),Z1400,(R (R Z2884 u55 55) u64 64),Z3987⟩,⟨Z565,(R u98 (R Z1745 u66 66) 98),Z3325,Z4062⟩,⟨(R u82 Z914 82),Z2117,Z3688,Z4146⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 (R u82 Z2583 82) 98),(R Z3918 u14 14),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1437,(R (R Z2960 u123 123) u125 125),Z4011⟩,⟨Z616,(R u98 Z1836 98),Z3439,(R Z4079 u103 103)⟩,⟨Z966,(R u111 (R u107 Z2203 107) 111),Z3763,Z4163⟩,⟨Z1218,Z2653,Z3936,Z1218⟩⟩,⟨⟨Z353,Z1606,Z3017,Z4028⟩,⟨Z782,(R u34 Z1916 34),Z3517,Z4099⟩,⟨Z1053,(R u107 Z2258 107),Z3829,Z1053⟩,⟨Z1267,Z2700,(R Z3954 u14 14),Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u59 Z1351 59),Z2789,(R Z3975 u79 79)⟩,⟨Z512,(R u34 Z1724 34),Z3220,(R Z4049 u62 62)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2031,Z3635,(R Z4131 u109 109)⟩,⟨(R Z1150 u31 31),(R (R Z2459 u47 47) u64 64),Z3904,(R Z1150 u31 31)⟩⟩,⟨⟨(R u65 Z130 65),Z1421,(R (R Z2906 u119 119) u128 128),Z3992⟩,⟨Z587,(R u107 Z1780 107),Z3335,Z4066⟩,⟨(R Z941 u20 20),(R u98 Z2148 98),Z3726,Z4150⟩,⟨Z1191,(R u59 Z2603 59),Z3922,Z1191⟩⟩,⟨⟨Z307,Z1441,Z2994,(R Z4015 u62 62)⟩,⟨(R u13 Z634 13),(R u98 Z1841 98),Z3463,(R Z4085 u112 112)⟩,⟨(R u82 Z1000 82),(R u111 (R u107 Z2214 107) 111),Z3774,(R Z4167 u62 62)⟩,⟨Z1225,Z2679,(R (R Z3940 u14 14) u79 79),Z1225⟩⟩,⟨⟨(R Z401 u70 70),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u63 (R u59 Z3029 59) 63),Z4032⟩,⟨Z786,(R u98 Z1936 98),Z3540,(R (R Z4104 u103 103) u109 109)⟩,⟨Z1063,(R Z2275 u112 112),Z3854,Z1063⟩,⟨Z1274,(R (R Z2724 u55 55) u61 61),(R Z3958 u14 14),Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1370,Z2799,(R Z3979 u79 79)⟩,⟨Z541,(R u98 Z1731 98),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4053 u103 103)⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R (R Z2061 u103 103) u112 112),Z3642,(R Z4136 u112 112)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2525,(R Z3909 u112 112),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z172,Z1426,(R Z2911 u128 128),(R Z3998 u109 109)⟩,⟨Z597,Z1799,Z3352,Z4071⟩,⟨Z951,(R u98 Z2157 98),Z3739,Z4154⟩,⟨Z1210,Z2636,Z3927,Z1210⟩⟩,⟨⟨Z318,Z1447,Z3001,Z4019⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z1866,Z3488,Z4091⟩,⟨(R u82 Z1012 82),Z2236,Z3803,(R u82 Z1012 82)⟩,⟨Z1229,Z2683,(R Z3944 u14 14),Z1229⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R u34 (R u1 Z1663 1) 34),(R u59 Z3079 59),Z4036⟩,⟨Z797,(R u98 Z1948 98),Z3575,(R Z4108 u103 103)⟩,⟨Z1070,Z2329,Z3868,Z1070⟩,⟨Z1285,(R (R Z2747 u119 119) u125 125),(R Z3962 u79 79),Z1285⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1328 82),(R (R Z2778 u22 22) u62 62),(R Z3967 u79 79)⟩,⟨(R u65 Z452 65),(R u98 (R u65 Z1692 65) 98),Z3111,Z4042⟩,⟨(R (R Z825 u79 79) u112 112),Z2011,Z3614,(R (R Z4124 u109 109) u112 112)⟩,⟨(R u82 Z1103 82),Z2375,(R Z3897 u79 79),(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1392 u95 95) u123 123),(R (R Z2880 u55 55) u64 64),Z3984⟩,⟨(R u107 Z554 107),(R u98 Z1739 98),Z3320,Z4059⟩,⟨(R u82 Z909 82),(R u107 Z2093 107),Z3682,Z4141⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),Z3915,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z191 u66 66),Z1432,Z2948,Z4007⟩,⟨Z613,(R u98 Z1826 98),Z3395,Z4076⟩,⟨Z962,Z2166,Z3760,Z4160⟩,⟨Z1215,(R (R Z2646 u119 119) u123 123),Z3933,Z1215⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R Z1499 u77 77) u95 95) u125 125),Z3013,(R Z4025 u112 112)⟩,⟨(R u13 Z735 13),(R u34 Z1910 34),Z3496,Z4096⟩,⟨(R (R Z1048 u5 5) u22 22),(R u107 Z2252 107),Z3817,(R (R Z1048 u5 5) u22 22)⟩,⟨Z1262,Z2696,(R (R Z3951 u14 14) u109 109),Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1341,Z2783,(R (R Z3972 u79 79) u112 112)⟩,⟨Z498,(R u34 Z1719 34),(R (R Z3119 u123 123) u128 128),Z4046⟩,⟨(R u18 (R u1 Z833 1) 18),Z2020,Z3620,(R Z4128 u109 109)⟩,⟨Z1129,Z2450,Z3901,Z1129⟩⟩,⟨⟨(R u65 Z126 65),Z1401,Z2897,Z3988⟩,⟨Z573,Z1746,Z3327,Z4063⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2125 34),Z3697,Z4147⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 (R u82 Z2586 82) 98),(R Z3919 u79 79),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z1438,(R (R Z2961 u123 123) u125 125),Z4012⟩,⟨Z617,(R u98 Z1837 98),Z3446,(R Z4080 u103 103)⟩,⟨(R u82 Z997 82),(R u107 Z2205 107),Z3764,(R Z4164 u62 62)⟩,⟨Z1222,Z2664,Z3937,Z1222⟩⟩,⟨⟨Z378,(R (R Z1631 u31 31) u64 64),(R u63 (R u59 Z3019 59) 63),Z4029⟩,⟨Z783,(R u34 Z1922 34),Z3524,Z4100⟩,⟨Z1057,(R u107 Z2259 107),Z3830,Z1057⟩,⟨Z1268,Z2710,(R Z3955 u14 14),Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u59 Z1361 59),Z2793,(R Z3976 u79 79)⟩,⟨Z513,(R u34 Z1726 34),(R (R Z3224 u125 125) u128 128),Z4050⟩,⟨(R u82 (R u65 Z862 65) 82),Z2053,Z3637,(R (R Z4132 u62 62) u109 109)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2460 u47 47) u64 64),Z3905,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z139,Z1423,(R (R Z2907 u119 119) u128 128),(R Z3993 u103 103)⟩,⟨Z588,(R u107 Z1781 107),Z3337,(R Z4067 u103 103)⟩,⟨Z948,(R u98 Z2151 98),Z3729,(R Z4151 u62 62)⟩,⟨Z1192,(R u59 Z2614 59),Z3923,Z1192⟩⟩,⟨⟨Z308,Z1442,Z2995,(R Z4016 u62 62)⟩,⟨(R u13 Z637 13),Z1850,Z3464,(R Z4086 u112 112)⟩,⟨(R u82 Z1007 82),(R (R u107 Z2220 107) u123 123),Z3799,(R u82 Z1007 82)⟩,⟨Z1226,Z2680,(R Z3941 u14 14),Z1226⟩⟩,⟨⟨(R Z402 u70 70),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u63 (R u59 Z3031 59) 63),(R Z4033 u62 62)⟩,⟨Z787,(R u98 Z1937 98),Z3542,(R (R Z4105 u103 103) u112 112)⟩,⟨Z1064,(R u13 Z2285 13),Z3860,Z1064⟩,⟨Z1277,(R (R Z2726 u55 55) u61 61),(R Z3959 u14 14),Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1375,Z2802,(R (R Z3980 u62 62) u79 79)⟩,⟨(R u107 Z542 107),(R u98 Z1732 98),(R (R Z3229 u94 94) u128 128),(R Z4055 u109 109)⟩,⟨(R u82 Z902 82),(R (R Z2062 u103 103) u112 112),Z3644,(R Z4137 u112 112)⟩,⟨Z1156,Z2537,Z3910,Z1156⟩⟩,⟨⟨Z177,Z1427,Z2912,(R Z4000 u112 112)⟩,⟨Z603,(R u34 Z1800 34),Z3357,Z4072⟩,⟨Z952,(R u98 Z2158 98),Z3745,Z4155⟩,⟨Z1211,(R (R Z2641 u119 119) u123 123),(R Z3928 u103 103),Z1211⟩⟩,⟨⟨Z319,(R u30 (R u13 Z1455 13) 30),Z3003,Z4020⟩,⟨(R (R Z719 u70 70) u77 77),Z1888,Z3489,Z4092⟩,⟨Z1021,Z2240,Z3808,Z1021⟩,⟨Z1230,Z2690,(R Z3945 u14 14),Z1230⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),(R u34 (R u1 Z1666 1) 34),(R u59 Z3080 59),Z4037⟩,⟨Z814,(R (R Z1979 u47 47) u55 55),Z3601,(R Z4110 u103 103)⟩,⟨Z1071,Z2330,Z3875,Z1071⟩,⟨Z1286,(R (R Z2748 u119 119) u125 125),(R Z3963 u79 79),Z1286⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1329 82),(R (R Z2779 u22 22) u62 62),(R Z3968 u79 79)⟩,⟨Z459,(R u98 (R u65 Z1694 65) 98),Z3112,Z4043⟩,⟨(R (R Z827 u79 79) u112 112),Z2013,Z3617,(R Z4125 u109 109)⟩,⟨(R u82 Z1109 82),(R (R Z2376 u109 109) u112 112),Z3898,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1393 u95 95) u123 123),(R (R Z2881 u55 55) u64 64),Z3985⟩,⟨(R u107 Z558 107),(R u98 Z1740 98),Z3322,Z4060⟩,⟨(R u82 Z910 82),(R u107 Z2106 107),Z3684,Z4142⟩,⟨(R Z1178 u119 119),(R u34 (R u18 Z2560 18) 34),Z3916,(R Z1178 u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1433,Z2958,Z4009⟩,⟨Z614,(R u98 Z1827 98),Z3397,Z4077⟩,⟨Z963,(R u111 (R u107 Z2197 107) 111),Z3761,(R Z4161 u62 62)⟩,⟨Z1216,Z2647,Z3934,Z1216⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z3015,Z4026⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1911 34),Z3498,Z4097⟩,⟨Z1051,(R u107 Z2253 107),Z3823,Z1051⟩,⟨Z1264,Z2697,(R (R Z3952 u14 14) u112 112),Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1349,Z2787,(R Z3973 u79 79)⟩,⟨(R Z509 u66 66),(R u34 Z1720 34),(R (R Z3120 u123 123) u128 128),Z4047⟩,⟨(R u18 (R u1 Z836 1) 18),Z2021,Z3632,(R Z4129 u109 109)⟩,⟨Z1130,(R (R Z2456 u47 47) u64 64),Z3902,Z1130⟩⟩,⟨⟨(R u65 Z127 65),Z1404,Z2898,Z3989⟩,⟨Z574,Z1752,Z3328,(R Z4064 u62 62)⟩,⟨Z917,(R u34 Z2128 34),Z3703,Z4148⟩,⟨Z1182,(R u98 (R u82 Z2587 82) 98),Z3920,Z1182⟩⟩,⟨⟨(R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22),Z1439,(R (R Z2964 u123 123) u125 125),Z4013⟩,⟨(R u13 Z630 13),(R u98 Z1838 98),Z3460,(R Z4083 u109 109)⟩,⟨(R u82 Z998 82),(R u111 (R u107 Z2207 107) 111),Z3767,Z4165⟩,⟨Z1223,(R Z2671 u20 20),Z3938,Z1223⟩⟩,⟨⟨Z388,Z1649,(R u63 (R u59 Z3023 59) 63),Z4030⟩,⟨Z784,(R u34 (R u6 Z1923 6) 34),Z3536,(R Z4101 u62 62)⟩,⟨Z1058,Z2265,Z3831,Z1058⟩,⟨Z1271,(R (R Z2721 u55 55) u61 61),(R Z3956 u14 14),Z1271⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1362 u31 31),Z2794,(R Z3977 u79 79)⟩,⟨Z517,(R u34 (R Z1729 u2 2) 34),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4051⟩,⟨(R u82 (R u65 Z864 65) 82),Z2056,Z3639,(R Z4134 u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2488,(R Z3906 u103 103),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z164 u2 2) u20 20),Z1424,(R (R Z2909 u119 119) u128 128),(R Z3994 u103 103)⟩,⟨Z592,(R u107 Z1792 107),Z3339,(R Z4069 u109 109)⟩,⟨Z949,(R u98 Z2152 98),Z3733,(R Z4152 u62 62)⟩,⟨Z1202,Z2623,Z3924,Z1202⟩⟩,⟨⟨Z309,Z1444,Z2997,Z4017⟩,⟨(R (R u13 (R Z639 u5 5) 13) u14 14),Z1852,Z3465,Z4089⟩,⟨(R u82 Z1009 82),Z2223,Z3800,(R u82 Z1009 82)⟩,⟨Z1227,Z2681,(R Z3942 u14 14),Z1227⟩⟩,⟨⟨(R Z403 u70 70),(R (R Z1657 u95 95) u128 128),(R u63 (R u59 Z3036 59) 63),Z4034⟩,⟨Z795,(R u98 Z1942 98),Z3543,(R Z4106 u103 103)⟩,⟨Z1065,(R u13 Z2294 13),Z3861,Z1065⟩,⟨Z1280,Z2733,(R (R Z3960 u14 14) u62 62),Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1381,Z2804,Z3981⟩,⟨Z546,(R u98 Z1735 98),Z3317,(R Z4056 u112 112)⟩,⟨(R u82 Z903 82),Z2064,Z3649,(R Z4138 u112 112)⟩,⟨Z1158,Z2538,Z3911,Z1158⟩⟩,⟨⟨Z184,Z1428,(R u59 Z2926 59),Z4003⟩,⟨Z604,(R u34 Z1801 34),Z3372,Z4073⟩,⟨Z953,(R u98 Z2160 98),Z3756,Z4156⟩,⟨Z1212,(R (R Z2642 u119 119) u123 123),(R Z3930 u109 109),Z1212⟩⟩,⟨⟨Z320,(R (R (R Z1495 u94 94) u95 95) u125 125),Z3004,Z4021⟩,⟨(R (R Z720 u77 77) u94 94),(R (R Z1899 u103 103) u109 109),Z3491,Z4093⟩,⟨Z1023,Z2241,Z3809,Z1023⟩,⟨Z1231,Z2691,(R Z3946 u14 14),Z1231⟩⟩,⟨⟨(R u65 Z440 65),(R u34 (R u1 Z1668 1) 34),(R u59 Z3081 59),(R Z4038 u103 103)⟩,⟨Z815,(R (R Z1982 u47 47) u55 55),Z3602,(R Z4111 u103 103)⟩,⟨Z1072,Z2331,Z3881,Z1072⟩,⟨(R u82 Z1316 82),(R (R Z2750 u119 119) u125 125),(R Z3964 u79 79),(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1334 82),Z2781,(R (R Z3969 u79 79) u103 103)⟩,⟨Z486,(R u98 (R u65 Z1695 65) 98),Z3117,Z4044⟩,⟨(R (R Z828 u79 79) u112 112),Z2016,Z3618,(R Z4126 u109 109)⟩,⟨(R u82 Z1115 82),(R (R Z2377 u109 109) u112 112),Z3899,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1394,(R (R Z2883 u55 55) u64 64),Z3986⟩,⟨(R Z559 u79 79),(R u98 Z1742 98),Z3323,Z4061⟩,⟨(R u82 Z912 82),(R Z2115 u109 109),Z3686,Z4145⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 (R u82 Z2577 82) 98),(R Z3917 u62 62),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1436,(R (R Z2959 u123 123) u125 125),Z4010⟩,⟨Z615,(R u98 Z1828 98),Z3399,(R Z4078 u62 62)⟩,⟨Z964,(R u111 (R u107 Z2201 107) 111),Z3762,Z4162⟩,⟨Z1217,Z2652,Z3935,Z1217⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),Z3016,Z4027⟩,⟨Z777,(R u34 (R u6 Z1912 6) 34),Z3500,Z4098⟩,⟨Z1052,(R u107 Z2257 107),Z3826,Z1052⟩,⟨Z1265,Z2699,(R Z3953 u14 14),Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u59 Z1350 59),Z2788,(R Z3974 u79 79)⟩,⟨(R Z510 u66 66),(R u34 Z1721 34),(R (R Z3122 u123 123) u128 128),Z4048⟩,⟨(R u18 (R u1 Z840 1) 18),Z2025,Z3633,(R Z4130 u109 109)⟩,⟨Z1141,(R (R Z2458 u47 47) u64 64),Z3903,Z1141⟩⟩,⟨⟨(R u65 Z128 65),Z1413,Z2901,Z3990⟩,⟨Z585,(R Z1770 u43 43),Z3333,Z4065⟩,⟨Z935,(R u98 Z2145 98),Z3706,Z4149⟩,⟨Z1190,Z2594,Z3921,Z1190⟩⟩,⟨⟨Z300,Z1440,Z2992,Z4014⟩,⟨(R u13 Z631 13),(R u98 Z1839 98),Z3462,(R Z4084 u109 109)⟩,⟨(R u82 Z999 82),(R u111 (R u107 Z2209 107) 111),Z3773,(R Z4166 u62 62)⟩,⟨Z1224,Z2678,(R Z3939 u62 62),Z1224⟩⟩,⟨⟨(R Z400 u70 70),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u63 (R u59 Z3025 59) 63),Z4031⟩,⟨Z785,(R u98 Z1932 98),Z3538,(R Z4102 u62 62)⟩,⟨Z1059,Z2269,Z3832,Z1059⟩,⟨Z1273,(R (R Z2722 u55 55) u61 61),(R Z3957 u14 14),Z1273⟩⟩⟩,⟨⟨⟨Z88,Z1369,Z2795,(R Z3978 u79 79)⟩,⟨Z518,(R u98 Z1730 98),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4052⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2059 u103 103) u112 112),Z3641,(R Z4135 u112 112)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2512,(R Z3908 u109 109),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),Z1425,(R (R Z2910 u119 119) u128 128),(R Z3997 u109 109)⟩,⟨Z594,(R Z1795 u103 103),Z3341,(R Z4070 u112 112)⟩,⟨Z950,(R u98 Z2154 98),Z3735,Z4153⟩,⟨(R (R Z1208 u20 20) u22 22),Z2630,Z3925,(R (R Z1208 u20 20) u22 22)⟩⟩,⟨⟨Z310,Z1446,Z2998,Z4018⟩,⟨Z710,Z1854,Z3467,Z4090⟩,⟨(R u82 Z1011 82),Z2235,Z3801,(R u82 Z1011 82)⟩,⟨Z1228,Z2682,(R Z3943 u14 14),Z1228⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R (R Z1658 u94 94) u128 128),Z3071,Z4035⟩,⟨Z796,(R u98 Z1943 98),Z3547,(R Z4107 u103 103)⟩,⟨Z1069,(R (R Z2297 u47 47) u61 61),Z3866,Z1069⟩,⟨Z1282,Z2736,(R Z3961 u79 79),Z1282⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1389 u95 95) u123 123),Z2805,Z3982⟩,⟨(R u107 Z547 107),(R u98 Z1736 98),Z3318,Z4057⟩,⟨(R u82 Z906 82),Z2083,Z3651,(R Z4139 u112 112)⟩,⟨Z1161,Z2539,Z3912,Z1161⟩⟩,⟨⟨Z185,Z1429,Z2946,Z4005⟩,⟨Z610,(R u34 Z1802 34),Z3378,Z4074⟩,⟨Z960,(R u98 Z2161 98),Z3758,(R Z4157 u62 62)⟩,⟨Z1213,(R Z2644 u123 123),(R Z3931 u112 112),Z1213⟩⟩,⟨⟨Z329,(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z3007,(R Z4022 u103 103)⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R (R Z1900 u103 103) u109 109),Z3493,Z4094⟩,⟨Z1038,Z2242,Z3813,Z1038⟩,⟨Z1234,Z2692,(R Z3948 u14 14),Z1234⟩⟩,⟨⟨(R u65 Z446 65),(R u34 (R u1 Z1669 1) 34),Z3091,(R Z4040 u109 109)⟩,⟨Z817,(R (R Z1983 u47 47) u55 55),Z3604,(R Z4112 u103 103)⟩,⟨Z1074,(R (R Z2354 u14 14) u62 62),Z3895,Z1074⟩,⟨(R u82 Z1322 82),(R (R Z2752 u119 119) u125 125),(R Z3965 u79 79),(R u82 Z1322 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
