import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2551750 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1396146674501828630) (lf 925775) (lf 15704809578)) (node (lf 10182981059645284720658) (lf 1441187618913452080) (lf 3187075) (lf 639043)) (node (lf 35736342749209) (lf 1712209) (lf 3359055) (lf 133057014022256)) (node (lf 7315234859) (lf 68725718605901) (lf 10201096216) (lf 7315234859))) (node (node (lf 11208351879) (lf 66524816023577) (lf 132506990739664) (lf 11677728814)) (node (lf 84628054252200188107210760) (lf 811075) (lf 3375389) (lf 16643981390)) (node (lf 1466531) (lf 1089988771796639890) (lf 3318163) (lf 1466531)) (node (lf 3154436111) (lf 106993846205060452603936802) (lf 102265050841116) (lf 3154436111))) (node (node (lf 13624500363) (lf 103916399648939) (lf 2007157) (lf 12214640694)) (node (lf 32437673615371) (lf 5973352521) (lf 3309867) (lf 131956025983066)) (node (lf 100617059360903) (lf 1777753) (lf 3244397) (lf 100617059360903)) (node (lf 16174686383) (lf 6913024071) (lf 12214255646) (lf 16174686383))) (node (node (lf 1204243) (lf 68723839311917) (lf 1892567) (lf 128655343566906)) (node (lf 121508719763613) (lf 7315529805) (lf 3350935) (lf 16108003440)) (node (lf 12416589993) (lf 51133398212635) (lf 3187075) (lf 12416589993)) (node (lf 133603213631667) (lf 130307900334251) (lf 11678277678) (lf 133603213631667)))) (node (node (node (lf 1335435) (lf 12282388647) (lf 876591) (lf 16241680498)) (node (lf 117108525703317) (lf 106115557171377) (lf 3326211) (lf 15704342595)) (node (lf 53330676293661) (lf 16174948557) (lf 3293523) (lf 16241361010)) (node (lf 12684992683) (lf 68725987057741) (lf 10201333784) (lf 12684992683))) (node (node (lf 10268778631) (lf 106115288703129) (lf 132506722107568) (lf 128654538260526)) (node (lf 101715094446217) (lf 1679561) (lf 3440927) (lf 14362124374)) (node (lf 1417379) (lf 6241820693) (lf 3490145) (lf 1417379)) (node (lf 96768768655502) (lf 827491) (lf 117658213859356) (lf 96768768655502))) (node (node (lf 43432789794823) (lf 103366643826842) (lf 68727329415253) (lf 131953610063926)) (node (lf 120407060603027) (lf 7047028745) (lf 3359031) (lf 827488)) (node (lf 8486322021408760414342) (lf 66526426882121) (lf 3285391) (lf 8486322021408760414342)) (node (lf 132504104607913) (lf 15638257831) (lf 639006) (lf 132504104607913))) (node (node (lf 1812127763) (lf 106115557187757) (lf 66528305946681) (lf 12483264570)) (node (lf 8117288054694580748428) (lf 14027432139) (lf 3506497) (lf 16644874360)) (node (lf 90068884478223274941366282) (lf 1558295504352788506) (lf 3416479) (lf 90068884478223274941366282)) (node (lf 1482805) (lf 129758144315562) (lf 12483584058) (lf 1482805)))) (node (node (node (lf 2617319431) (lf 66524279136309) (lf 13503521123394619293742) (lf 1335420)) (node (lf 47832447000599) (lf 106115490054320) (lf 3547567) (lf 14630469710)) (node (lf 12953329821) (lf 63228026200147) (lf 3424599) (lf 12953329821)) (node (lf 12684992653) (lf 121510733455517) (lf 131951596797976) (lf 12684992653))) (node (node (lf 1812062219) (lf 136902151184537) (lf 1666395641519816754) (lf 11677958190)) (node (lf 7969822190145161576596) (lf 47834058006599) (lf 3195173) (lf 131955757547606)) (node (lf 1876141) (lf 14832836821) (lf 3195235) (lf 1876141)) (node (lf 11216124826914795126824) (lf 1876195) (lf 126454307012636) (lf 11216124826914795126824))) (node (node (lf 11745222791) (lf 35738222026805) (lf 1117027413064843444) (lf 105565599039546)) (node (lf 120409073868947) (lf 14564270217) (lf 3522871) (lf 16107044960)) (node (lf 7046766631) (lf 66526963769369) (lf 3424627) (lf 7046766631)) (node (lf 63225610002451) (lf 66528037642343) (lf 1875998) (lf 63225610002451))) (node (node (lf 12013707411) (lf 106115557138589) (lf 1693419987324829752) (lf 119859653066816)) (node (lf 1288047087694594070) (lf 15906513101) (lf 3195205) (lf 131956831289446)) (node (lf 102816082649227) (lf 120960977551514) (lf 3383707) (lf 102816082649227)) (node (lf 12416622771) (lf 68726792233005) (lf 14362001443) (lf 12416622771)))) (node (node (node (lf 2617434119) (lf 66524279136297) (lf 7584194609) (lf 11677491246)) (node (lf 963853893275631750) (lf 869298094524989600) (lf 3277077) (lf 15435874382)) (node (lf 417827) (lf 102157552558725185994768402) (lf 3391835) (lf 417827)) (node (lf 26941189316623) (lf 1585320401323098192) (lf 10469228572) (lf 26941189316623))) (node (node (lf 11476787339) (lf 1414163272303001642) (lf 16443662515) (lf 12214452278)) (node (lf 32437673631771) (lf 117661167575174) (lf 3162407) (lf 14630518874)) (node (lf 88859811084653856798556166) (lf 1540279456911474758) (lf 3228009) (lf 88859811084653856798556166)) (node (lf 11879702697) (lf 1892455) (lf 136349911810076) (lf 11879702697))) (node (node (lf 14027202721) (lf 33539064438813) (lf 2039991) (lf 119859250413626)) (node (lf 33537319477275) (lf 129207314768011) (lf 3473723) (lf 15435874405)) (node (lf 11879653543) (lf 119311441666201) (lf 3424633) (lf 11879653543)) (node (lf 102816619602099) (lf 132506789404841) (lf 16241279006) (lf 102816619602099))) (node (node (lf 14161207443) (lf 864795044384964764) (lf 1711436585663037500) (lf 131954281152576)) (node (lf 1318945) (lf 5302214727) (lf 3342661) (lf 131957099724906)) (node (lf 8633913990596238000266) (lf 53332555817037) (lf 95667712540696) (lf 8633913990596238000266)) (node (lf 16443220149) (lf 1067481769849749676) (lf 786467) (lf 16443220149))))) (node (node (node (node (lf 1204359) (lf 1396146674501730326) (lf 925743) (lf 16107044899)) (node (lf 10182981059645553156114) (lf 1441187618913452064) (lf 3195139) (lf 14362001475)) (node (lf 53328528793625) (lf 53331750412365) (lf 3440975) (lf 136355548954736)) (node (lf 7315267629) (lf 68725718605853) (lf 10201186328) (lf 7315267629))) (node (node (lf 13355835527) (lf 106115288719541) (lf 132506990739632) (lf 11677769774)) (node (lf 101715094462613) (lf 630857) (lf 3490077) (lf 1015886)) (node (lf 1859747) (lf 6241820755) (lf 3375457) (lf 1859747)) (node (lf 97318524510375) (lf 133606435250403) (lf 105563585773596) (lf 97318524510375))) (node (node (lf 11611119757) (lf 103916399583387) (lf 68727597867123) (lf 15369420854)) (node (lf 50029859659787) (lf 7047094345) (lf 3211569) (lf 133055537627226)) (node (lf 127005875364007) (lf 66526426882133) (lf 3309933) (lf 127005875364007)) (node (lf 12953460909) (lf 6912794663) (lf 12482723870) (lf 12953460909))) (node (node (lf 1543675923) (lf 68723839311901) (lf 1892535) (lf 131953878499386)) (node (lf 103914386137229) (lf 5436448781) (lf 3375425) (lf 16241279077)) (node (lf 15637815465) (lf 1558296054712647754) (lf 3219847) (lf 15637815465)) (node (lf 133603213598867) (lf 130307900137643) (lf 12214255651) (lf 133603213598867)))) (node (node (node (lf 1335443) (lf 828762948696850582) (lf 843855) (lf 16643981347)) (node (lf 1237015) (lf 106115557171361) (lf 3350935) (lf 16107044931)) (node (lf 53330676293657) (lf 16174948553) (lf 3342675) (lf 16644014200)) (node (lf 15906218155) (lf 53332555702301) (lf 15369175064) (lf 15906218155))) (node (node (lf 11342651529) (lf 136902151184565) (lf 1990771) (lf 131953073193006)) (node (lf 119309428007061) (lf 1745101) (lf 3490079) (lf 15369683030)) (node (lf 1482915) (lf 7852433429) (lf 3514795) (lf 1482915)) (node (lf 96218677297294) (lf 860261) (lf 119857237147676) (lf 96218677297294))) (node (node (lf 43433863667727) (lf 103366643761306) (lf 68727329415221) (lf 133053121708086)) (node (lf 102814874558603) (lf 14564335817) (lf 3408183) (lf 1876064)) (node (lf 1384489) (lf 66526426882073) (lf 3482023) (lf 1384489)) (node (lf 16174817457) (lf 15504007335) (lf 14362001438) (lf 16174817457))) (node (node (lf 3422773267) (lf 106115557187741) (lf 1693419988130267224) (lf 12885450816)) (node (lf 8117414157133615939732) (lf 14832738507) (lf 3522881) (lf 1015909)) (node (lf 102816082665643) (lf 121510733373595) (lf 3441021) (lf 102816082665643)) (node (lf 4094074931) (lf 129207784521898) (lf 12886237248) (lf 4094074931)))) (node (node (node (lf 1543626759) (lf 35737953558569) (lf 1974385) (lf 100067235512366)) (node (lf 30238650327059) (lf 106115490054304) (lf 3383707) (lf 786510)) (node (lf 12953329817) (lf 63228026216531) (lf 3490135) (lf 12953329817)) (node (lf 15906349229) (lf 121510733389981) (lf 133051108442136) (lf 15906349229))) (node (node (lf 2885902347) (lf 9150418326558640242840) (lf 1666395641519685682) (lf 102266795671606)) (node (lf 7969822190145161576584) (lf 43435608825863) (lf 3227941) (lf 133055269191766)) (node (lf 1026919682631073954) (lf 16443482325) (lf 3309923) (lf 1026919682631073954)) (node (lf 106114751783085) (lf 1908965) (lf 128653330300956) (lf 106114751783085))) (node (node (lf 14027071631) (lf 35738222026797) (lf 2040051) (lf 12482797626)) (node (lf 120409073868939) (lf 1663051) (lf 3359035) (lf 16241279072)) (node (lf 3825606697) (lf 136903762043093) (lf 3252619) (lf 3825606697)) (node (lf 92484965266054652776169490) (lf 108807456308923179341512744) (lf 15435874334) (lf 92484965266054652776169490))) (node (node (lf 14161191059) (lf 106115557073053) (lf 16712016089) (lf 12885688384)) (node (lf 1288047087694594062) (lf 5436465227) (lf 3227973) (lf 133056342933606)) (node (lf 129205167055019) (lf 120410617757850) (lf 85772107743256) (lf 129205167055019)) (node (lf 12685058227) (lf 110016382146554406048989228) (lf 14362632278) (lf 12685058227)))) (node (node (node (lf 4764917767) (lf 66524279136281) (lf 7584161873) (lf 11677581358)) (node (lf 1253401) (lf 581699) (lf 3375385) (lf 15704342606)) (node (lf 811043) (lf 120410819158163) (lf 3440987) (lf 811043)) (node (lf 3288719375) (lf 1585320401323098144) (lf 10940022812) (lf 3288719375))) (node (node (lf 13624270987) (lf 1414163272303001626) (lf 16309313747) (lf 117659958689846)) (node (lf 50029859676187) (lf 1646665) (lf 3211559) (lf 14630559834)) (node (lf 100617059377319) (lf 1540279456911474710) (lf 3309929) (lf 100617059377319)) (node (lf 132503030849705) (lf 7047274595) (lf 10469998620) (lf 132503030849705))) (node (node (lf 792721504878035080) (lf 68723570860077) (lf 1990887) (lf 12483035194)) (node (lf 51129505521691) (lf 119860459298954) (lf 3506491) (lf 15436914790)) (node (lf 12416524455) (lf 136903762026649) (lf 3449251) (lf 12416524455)) (node (lf 102816485367955) (lf 9150634525732254580904) (lf 16643981342) (lf 102816485367955))) (node (node (lf 12013756563) (lf 1581121) (lf 1711436585662906428) (lf 133053792796736)) (node (lf 18144022470681) (lf 5302214671) (lf 3211591) (lf 133056611369066)) (node (lf 1417261) (lf 68725987057755) (lf 100065759117336) (lf 1417261)) (node (lf 1499191) (lf 1080994217999302828) (lf 1335392) (lf 1499191))))) (node (node (node (node (lf 1335431) (lf 1396146124410372118) (lf 876647) (lf 16107462768)) (node (lf 86321931657363) (lf 1441187618913386528) (lf 3227907) (lf 786499)) (node (lf 53330676293663) (lf 53331750412361) (lf 3457359) (lf 16107143280)) (node (lf 7315365933) (lf 68725987057749) (lf 117657945423896) (lf 7315365933))) (node (node (lf 11208417415) (lf 106115288719529) (lf 1085497268139327664) (lf 15369355310)) (node (lf 101715094462601) (lf 696397) (lf 3359007) (lf 119861129461846)) (node (lf 10773348927599370633250) (lf 6241853525) (lf 3408225) (lf 10773348927599370633250)) (node (lf 96768768688294) (lf 1089997568963535010) (lf 10469531676) (lf 96768768688294))) (node (node (lf 1171471) (lf 846779546229620890) (lf 66528306159701) (lf 126456051843126)) (node (lf 50031738740763) (lf 5436416009) (lf 3162419) (lf 136354072559706)) (node (lf 127005338427527) (lf 66526963769431) (lf 3342701) (lf 127005338427527)) (node (lf 132504104607917) (lf 128108608643239) (lf 12885426206) (lf 132504104607917))) (node (node (lf 1812111379) (lf 95507501207548606221221916) (lf 1761463) (lf 133053390143546)) (node (lf 121508719730829) (lf 7315628109) (lf 3408193) (lf 16242221170)) (node (lf 15637881001) (lf 1558296054712647706) (lf 3375485) (lf 15637881001)) (node (lf 8929061901273753084066) (lf 129758144512202) (lf 12215148598) (lf 8929061901273753084066)))) (node (node (node (lf 89070240874630) (lf 1515577) (lf 843823) (lf 16644333688)) (node (lf 30238650343447) (lf 106115557105825) (lf 3449251) (lf 16241279043)) (node (lf 10805813401) (lf 1728595) (lf 3359063) (lf 10805813401)) (node (lf 12685025453) (lf 68725987057693) (lf 126454038577176) (lf 12685025453))) (node (node (lf 13490135177) (lf 106115288604825) (lf 64329148424243) (lf 133052584837166)) (node (lf 6789122479188201341064) (lf 125358554317000) (lf 3522847) (lf 126458199326806)) (node (lf 1417385) (lf 14564368595) (lf 3539297) (lf 1417385)) (node (lf 1450033) (lf 893029) (lf 10469769244) (lf 1450033))) (node (node (lf 9961593105863866925062) (lf 102816283967642) (lf 68727597867093) (lf 136351656640566)) (node (lf 120407060603019) (lf 15638077641) (lf 3424567) (lf 15435874400)) (node (lf 3288670247) (lf 66526963769429) (lf 3359091) (lf 3288670247)) (node (lf 1466419) (lf 1044962122311188646) (lf 14630469662) (lf 1466419))) (node (node (lf 5570256915) (lf 103916399665309) (lf 1693419988130267192) (lf 12885540928)) (node (lf 8117414157133615890572) (lf 15906480331) (lf 3547567) (lf 1876092)) (node (lf 129204361732267) (lf 120960977617098) (lf 3506557) (lf 129204361732267)) (node (lf 7852171315) (lf 1941613) (lf 639011) (lf 7852171315)))) (node (node (node (lf 2617368583) (lf 35737953558553) (lf 7584194665) (lf 102266258800686)) (node (lf 30238650327047) (lf 106115489988768) (lf 3244303) (lf 827470)) (node (lf 319523) (lf 63227757748243) (lf 3539287) (lf 319523)) (node (lf 1433647) (lf 53332555800609) (lf 136349643374616) (lf 1433647))) (node (node (lf 5033385995) (lf 1531963) (lf 1666395090623021106) (lf 105565330604086)) (node (lf 7969822190145161560200) (lf 56630687948871) (lf 3309861) (lf 136353804124246)) (node (lf 1368103) (lf 1761367) (lf 3342691) (lf 1368103)) (node (lf 132503030849709) (lf 1941733) (lf 131951865233436) (lf 132503030849709))) (node (node (lf 14027202701) (lf 35738222026781) (lf 2040039) (lf 12482887738)) (node (lf 981870491076804746) (lf 99740291179273090748661770) (lf 3391803) (lf 16643981408)) (node (lf 7046832169) (lf 119311441764505) (lf 3375481) (lf 7046832169)) (node (lf 92487031301390908245950482) (lf 136905372803303) (lf 15704342558) (lf 92487031301390908245950482))) (node (node (lf 10403111059) (lf 864795044787683500) (lf 1121530463204868280) (lf 126456722931776)) (node (lf 1288047087694561294) (lf 5436465223) (lf 3260741) (lf 136354877866086)) (node (lf 129204361715851) (lf 1810525) (lf 10200793112) (lf 129204361715851)) (node (lf 12685090997) (lf 132507057873101) (lf 14630469667) (lf 12685090997)))) (node (node (node (lf 4765048839) (lf 66524816023605) (lf 132507057856689) (lf 117659421818926)) (node (lf 31338296188951) (lf 614467) (lf 3490073) (lf 16107044942)) (node (lf 1368227) (lf 120410953375891) (lf 3539291) (lf 1368227)) (node (lf 3154468903) (lf 1585320401323032608) (lf 95667980976156) (lf 3154468903))) (node (node (lf 11476885643) (lf 1414163272302936090) (lf 16309313715) (lf 119858981978166)) (node (lf 50031738724379) (lf 5436416071) (lf 3309863) (lf 126458467762266)) (node (lf 96218610196615) (lf 1540279456911376406) (lf 3342697) (lf 96218610196615)) (node (lf 12953460911) (lf 7047274567) (lf 1335326) (lf 12953460911))) (node (node (lf 936845490254889096) (lf 68723570860061) (lf 1990871) (lf 12483076154)) (node (lf 85837127663781805736280084) (lf 128656552321162) (lf 3522875) (lf 15705350250)) (node (lf 11342766217) (lf 136903761928345) (lf 3506553) (lf 11342766217)) (node (lf 133603213615283) (lf 1925227) (lf 1015838) (lf 133603213615283))) (node (node (lf 14161240211) (lf 35738222010417) (lf 1711436585126035516) (lf 136352327729216)) (node (lf 35736342749213) (lf 5302181903) (lf 3342663) (lf 136355146301546)) (node (lf 3288703019) (lf 53332555816989) (lf 102264782405656) (lf 3288703019)) (node (lf 31339772796951) (lf 925803) (lf 15435874339) (lf 31339772796951))))) (node (node (node (node (lf 1204363) (lf 12416639155) (lf 876623) (lf 16241279011)) (node (lf 99516339658901) (lf 1441187618644951072) (lf 3293443) (lf 15435874371)) (node (lf 53328528777241) (lf 62128917192783) (lf 3277139) (lf 136355683172466)) (node (lf 7315234829) (lf 53332555767837) (lf 119856968712216) (lf 7315234829))) (node (node (lf 13356032135) (lf 106115288719513) (lf 132506990543024) (lf 126455514972206)) (node (lf 119309428007063) (lf 11953940565911115726914) (lf 3408159) (lf 14362083414)) (node (lf 1384611) (lf 7852466261) (lf 3440993) (lf 1384611)) (node (lf 96768768688270) (lf 1089999767986790562) (lf 10469621788) (lf 96768768688270))) (node (node (lf 43432789794827) (lf 103366643826858) (lf 66528306159669) (lf 128655075131446)) (node (lf 102814874558611) (lf 7047159881) (lf 3309875) (lf 14630748250)) (node (lf 8486285992611741450374) (lf 53332287348761) (lf 3211631) (lf 8486285992611741450374)) (node (lf 12953460905) (lf 15638257863) (lf 548894) (lf 12953460905))) (node (node (lf 3422724115) (lf 106115557187765) (lf 2039929) (lf 136351925076026)) (node (lf 6936696433977169445004) (lf 7315496973) (lf 3440961) (lf 16643981413)) (node (lf 1400875) (lf 1558296054712582170) (lf 3391869) (lf 1400875)) (node (lf 8929043885775664726162) (lf 129758144512170) (lf 12482723875) (lf 8929043885775664726162)))) (node (node (node (lf 1006706695) (lf 35737953558581) (lf 647215) (lf 1015843)) (node (lf 47830836387863) (lf 869298094524989600) (lf 3514795) (lf 14362001486)) (node (lf 106113677893785) (lf 63227757764691) (lf 3408215) (lf 106113677893785)) (node (lf 15906250925) (lf 105180088500219139439820828) (lf 128653061865496) (lf 15906250925))) (node (node (lf 1006739467) (lf 136902151184553) (lf 1666395641519816786) (lf 136351119769646)) (node (lf 7969714099905612644488) (lf 1630279) (lf 3178789) (lf 128657222615126)) (node (lf 1482921) (lf 14832804051) (lf 3162467) (lf 1482921)) (node (lf 35737416622121) (lf 958565) (lf 15369207836) (lf 35737416622121))) (node (node (lf 11745222795) (lf 1548349) (lf 68727597867061) (lf 12214829110)) (node (lf 120409073885339) (lf 15638143177) (lf 3506487) (lf 15704342624)) (node (lf 3825541159) (lf 66526963769417) (lf 3391859) (lf 3825541159)) (node (lf 63225878470707) (lf 1908841) (lf 786462) (lf 63225878470707))) (node (node (lf 5570453523) (lf 103916399599773) (lf 1693419988130136120) (lf 117660629778496)) (node (lf 18144022421519) (lf 14832771277) (lf 3178821) (lf 128658296356966)) (node (lf 129205167038635) (lf 120960977617050) (lf 3539325) (lf 129205167038635)) (node (lf 4094107701) (lf 68727060930667) (lf 1335374) (lf 4094107701)))) (node (node (node (lf 4764852231) (lf 66524816023607) (lf 7584194641) (lf 105564793733166)) (node (lf 47832447049751) (lf 106115221553312) (lf 3178773) (lf 1876046)) (node (lf 352291) (lf 63228026183699) (lf 3359067) (lf 352291)) (node (lf 3288719403) (lf 53332555735073) (lf 10201563160) (lf 3288719403))) (node (node (lf 10403045515) (lf 33539064487963) (lf 16443662547) (lf 12214362166)) (node (lf 1269787) (lf 98531217785703672605851654) (lf 3326245) (lf 14362312790)) (node (lf 30239724199943) (lf 47834326425623) (lf 3211625) (lf 30239724199943)) (node (lf 106114751783081) (lf 2007269) (lf 133051376877596) (lf 106114751783081))) (node (node (lf 14027202697) (lf 68723839311931) (lf 2040023) (lf 117660227125306)) (node (lf 1286173) (lf 129207314784459) (lf 3440955) (lf 1015904)) (node (lf 7046897705) (lf 136903762043081) (lf 3408249) (lf 7046897705)) (node (lf 92487031319405306755432466) (lf 132506789404873) (lf 16107044894) (lf 92487031319405306755432466))) (node (node (lf 12013723795) (lf 851282596235411612) (lf 1711436585663037532) (lf 128655746220096)) (node (lf 1288046537603203086) (lf 5436465167) (lf 3293509) (lf 15436054630)) (node (lf 129205167022219) (lf 53332555817045) (lf 10939990040) (lf 129205167022219)) (node (lf 12416622741) (lf 132507057873069) (lf 14631067738) (lf 12416622741)))) (node (node (node (lf 10134610055) (lf 66524816023593) (lf 132507057660081) (lf 119858445107246)) (node (lf 84628054252200188107210772) (lf 680003) (lf 3522841) (lf 16241279054)) (node (lf 1400995) (lf 133605361344659) (lf 3244381) (lf 1400995)) (node (lf 3154468879) (lf 1585320401054597152) (lf 100066027552796) (lf 3154468879))) (node (node (lf 13624369291) (lf 1414162721943142426) (lf 1099011914909499570) (lf 12214599734)) (node (lf 32437673615379) (lf 7047028807) (lf 3244331) (lf 128657491050586)) (node (lf 127005338443943) (lf 1540278906820018198) (lf 3178861) (lf 127005338443943)) (node (lf 132504104607919) (lf 7047274535) (lf 11677319198) (lf 132504104607919))) (node (node (lf 936845490254872712) (lf 68723839311925) (lf 1990839) (lf 126456320278586)) (node (lf 85837127663781805736280076) (lf 6241787981) (lf 3244349) (lf 16107044965)) (node (lf 15637749927) (lf 1794139) (lf 3539321) (lf 15637749927)) (node (lf 102816619585683) (lf 130307900334283) (lf 11677319203) (lf 102816619585683))) (node (node (lf 14161436819) (lf 35738222010401) (lf 3162371) (lf 12885917760)) (node (lf 53328528793629) (lf 12322785372643846045710) (lf 3342667) (lf 15704490090)) (node (lf 4094009387) (lf 68725718605909) (lf 105563317338136) (lf 4094009387)) (node (lf 1396146674501828646) (lf 925799) (lf 15436374118) (lf 1396146674501828646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c361ff84010d31 0x189a387c2cb0559 0x18aa388c6f10806 0x1c4638883ff081a) (w 0x138c389c5710949 0x13aa38bc0f10e2b 0x123c27444eb8922 0x156238cc4ab050e)) (q (w 0x1c76273871b8ab6 0xab238fc0c50cb5 0x156c293435986b2 0xe7a391c5590e43) (w 0xf442354725820a 0x1c9e389852287a3 0x11ba394c5710aa9 0x134a2acc48d0ab2))) (q (q (w 0x1ca426444d38ae2 0x12b624884ac8e53 0x170a395c1730355 0x1bc2396c5bf02e6) (w 0x3ca397c3fd080a 0x78c0064731818a 0x158426247338242 0x4940ea84af098b)) (q (w 0x1cd610b81fe83ab 0xfa2140c2570501 0x23407a47378076 0x134c27147398206) (w 0x95c14182390e77 0x154c279473d820a 0xe3e1c782a70a3e 0x13d228fc2290265)))) (q (q (q (w 0x149239fc4990a92 0x323a0c5670ad2 0x124c2b247438be6 0x14a629585288927) (w 0x152c282474589d2 0x152e0e482968a0b 0x1292246c48d0999 0x15a427244938926)) (q (w 0x133614284a58ace 0x148c28bc5710a2d 0x13562b484d48e8f 0x17dc0064749894e) (w 0x1d2e308800c8bef 0x322f5c5eb0019 0x17a400645fb8bf6 0xa9c39f80808bd3))) (q (q (w 0xa9c24584f88103 0x8b428f473f896e 0xd561aa83588a3f 0x13221acc1430349) (w 0x1c7423744c98ae2 0x1d3e26484e28e9b 0x14423a8c48f099d 0x1d5625487538ab6)) (q (w 0x15c42864757867a 0x12a23acc5550a1b 0x1d44102475b891a 0x1794006475d8956) (w 0x1d7e0d982948bcb 0x19bc31d82170d69 0x18ec1a2864c8ec3 0x143429147638c7e))))) (q (q (q (q (w 0x159e2b485668ecb 0x1b52247c48f0955 0x12ae31f8673042e 0x187413381b70265) (w 0x63432b86ab0be6 0x1aac2f981328ecf 0x1da627782a68be7 0x184637686110265)) (q (w 0x1dae2eb84010b91 0x1db633c84010cd9 0x122e092848b096d 0x69225bc7450509) (w 0x6fc148476f82e6 0x14062b885008ee3 0xa523b9c5690a31 0x1d5c07a4775838a))) (q (q (w 0x175c1fe85d48eef 0x174c20585c88ef3 0x172420385d48ef7 0x95c12a85ba8efb) (w 0x1dfe207866c84ab 0x1c6407a47818c2e 0x1e0e2f0800c8e33 0x1e16347840b0d59)) (q (w 0x1ae22f7c5ef0019 0x51a3c3c5ad0176 0xb341ed4147823a 0x1be2166c4270846) (w 0x6a23c4c40507fe 0x16c23c5c13b036e 0x1e3632f85d30172 0x1e3e13381d9048d)))) (q (q (q (w 0xb2e16582cf0851 0xb3e37c84090c55 0xb3c20183fd0c51 0x18741a2862e859f) (w 0x188420486ce8f23 0x1b5c1c186b88f27 0x156c2a847958b5a 0x15322adc4d70aa3)) (q (w 0x1294141454d8ae2 0x1e5e2b484ca8ae3 0xed41fc47998a9e 0x118422e86f287f3) (w 0x1ab422d86b28f37 0x159c2ab479b8f36 0x1e7e2b0847e8f3b 0x11ba222c44508dd))) (q (q (w 0x110c2ed47a186a2 0x153e2b4854e8f47 0x1ad23d2c54d0aa9 0x1ab23d3c6f508c2) (w 0x1e9e3d3845508ae 0x23d1c7a30bb9 0x15aa23fc48108fe 0x110c21944818ab2)) (q (w 0x80c39484708ab3 0x1eae39d823c8f53 0x4bc0e482770521 0x85c30b47ad825a) (w 0x124426e47af8c26 0x1a3c22b86a08923 0x1e8610d87a089bb 0x1ec609183b10749)))))) (q (q (q (q (q (w 0x11da3d9c4d30ac9 0xfc1f547b5871a 0xec1f5403f807a 0x9c0d447b78072) (w 0x1ee60b981a6804f 0x10d23ddc2170b89 0x3441b747bd839e 0x6240c681a68f7f)) (q (w 0x1f0e0e7823a8f83 0x10823e2c2250521 0x110c35147c787da 0x1f2e19882ac8f93) (w 0x1084213816307b5 0x1e5e3cb851882c7 0x323e6c34b08dd 0x7d414a45778aee))) (q (q (w 0x1e7c27747cf852e 0x1142277c2a70002 0x49c00641f983f2 0x7860f0824c824f) (w 0xe6a228c73f0249 0x61c22844b7896e 0x87410f832b05ce 0x37406f847b08fa)) (q (w 0x138c25085650506 0xdcc175836e830f 0xbae04780f085cf 0xe92228c569094d) (w 0x8021d2c45d08c2 0xc4c0e783650f2e 0x98c05d81868943 0x1d6c07a418781fa)))) (q (q (q (w 0x98c14145698402 0x1d363a682828e7f 0xe7a3cbc1c90845 0x3c23cfc33d0eca) (w 0x43c14947d1818a 0x114622885188fa7 0x3c228cc727073d 0xd1c3ab47d58172)) (q (w 0xe6a3ebc2eb011e 0x13fa3a3c3650e8e 0x416a848909c2 0x13fe200862a85ab) (w 0x186c3ecc40b0c4d 0x1d463a885128fb7 0x185a3eec75b0401 0x1c841cd47df8396))) (q (q (w 0x1d5407a45118a22 0x15c05647218676 0x146628c80f080af 0x1d5e04b875701e1) (w 0x18c23f0c305073d 0x5640a347e386f6 0x13e627c82a68fcb 0x144a252c4a508f9)) (q (w 0x147c14b45138a56 0x14b4275873e8a3f 0x134627684d08fcf 0xe6a3f4c2570c2d) (w 0x97411d47e78fce 0x1f6e22d87da8fd7 0x1fb61ce872701e5 0x3c23f7c1050b7d))))) (q (q (q (q (w 0x72c28f47f1812e 0x41408186170af2 0x147e31285e101f2 0x178629387530675) (w 0xa9a279c4f3054d 0x4143ef44f789ee 0x1fce06983728fbf 0x8023fac08f0b7d)) (q (w 0x93c14847f7812e 0x1fee1e7846a8ff3 0xe9a3fec3d50841 0x4840f343a78246) (w 0x5e608f817883cf 0x7920a4c11d0291 0xed41fd41e58242 0xf6e1d983da87f7))) (q (q (w 0xe920fcc33303f1 0x45c0b443338246 0xe961d583d282d3 0x74a0ebc11903ad) (w 0xeb41f941d38232 0xc6614f831887a7 0xada09cc1150271 0x46c1d042b78536)) (q (w 0x75608c81d48237 0x214ec29d05a9 0x122400042d5890e 0xfce24180008743) (w 0x492000c4850001 0x12c40924483895e 0x121e2598124890b 0xa9a092c4b50249)))) (q (q (q (w 0x13d4153448989e2 0x10462a38410854f 0x128a24ec52b0939 0x13b424f44a38a56) (w 0x12be2b0852e893f 0x14c2258c5610971 0x158c1f944b38ac6 0x12162b1848487e7)) (q (w 0x14e2244c5630911 0x154c00044b58aa6 0x121e2a984868003 0xa9a25cc55309e5) (w 0x148428442a78a92 0xb5629082d489db 0xe82278c52109ed 0x47400643a189c2))) (q (q (w 0x4ae095800c823b 0x32091c1230019 0x484006411f823e 0x4a6094800c8243) (w 0x32270c5bd0019 0x182400644f38bfe 0x13de302800c89eb 0x32284c59b0019)) (q (w 0x180400645218c1a 0x160028132801b 0x4ca004c0090265 0xa8408d400b8016) (w 0xec41d3411b8752 0x7e61db81f88267 0x13c21d3c1030fad 0x1faa1a1c3490686))))))) (q (q (q (q (q (q (w 0x1409040bd817a 0xb5426343498012 0xede130848a8753 0x1e0a249c49308f9) (w 0x14ae004800b000a 0x1852297c20d0ff1 0xa0c2ce8257019e 0x133423d45318e7e)) (q (w 0x1336221838304c6 0x150a29cc0210239 0xe922a1c3d309e2 0x152624285478a6e) (w 0xf0619c83c1085d 0xa522a9c56708f1 0xdba2b0c1c504d2 0xfdc2114563816e))) (q (q (w 0x11ac1e784208b37 0x14aa2dec51b0e36 0xbd41cc452b8c4a 0x1dcc3a985250672) (w 0x1d9419c45ff8a36 0xd8c17982f90732 0x55c1d245ff8bfe 0x18163ef85be8c03)) (q (w 0xf4a2ffc3130bfd 0x182623b847b030a 0x11ac23b83cf0f8d 0x147e28f85be8c1b) (w 0x102c31384610f21 0x1d960e582948e7f 0xc440ab84890a8d 0x1c6c1b1846b08de)))) (q (q (q (w 0x151e2b2856b0a2e 0x16f425c831106c5 0x11dc30483ed0a82 0xbcc18283030a8e) (w 0x110c203840b0602 0xe9415186088623 0x7bc245853d0a8a 0x11ac237818502ae)) (q (w 0x159c38d847708f6 0x15161cc85250a4e 0x188c31884430622 0x18ac31785df0c32) (w 0x1cfc203840b0802 0x11843ec43118fc6 0x16f63ed862c8a8f 0x1f623b9c1cb0851))) (q (q (w 0xc442de478388b6 0x1f4c3fa85788623 0x3be07785be8b7b 0xa623e9c0f70b7d) (w 0xbb416e42998c0a 0x1f8e1c286308faf 0x1806235860108dd 0x95c14381fd03a5)) (q (w 0x7ac0d681cb0c2e 0x16f43f481d28fd7 0x7ac127820d03fa 0x14c4124861483fb) (w 0xa52298c24f04ae 0x14c430b86158222 0x1fac12781cd03fa 0xe5c19c833d062a))))) (q (q (q (q (w 0x7f61c6859d05ea 0x7f4298c51f073d 0x159c294843108f2 0x1574275850d0a9a) (w 0x18042af85550aae 0x14dc29984c70236 0x1864311848909e2 0xfb422183890826)) (q (w 0x7f6203862907ee 0x1ebe2de84630f5d 0x11e4237824f041a 0x149429385670e36) (w 0xfb43c8861d0c5e 0xcf41fb87910a62 0x185a298c7910c3a 0x3e4106827f0532))) (q (q (w 0x11e41cf846f049e 0x14342b385270aaa 0xac4298850f0ea6 0x18741f681fd060a) (w 0x18bc31684430f22 0x116c318838d0b3a 0x189c20386290c3e 0x10c20fec3110816)) (q (w 0x13ac2a682850fd6 0x46c30b855f0aaa 0x14cc26381cb08d6 0x13c41e781ad062a) (w 0x10842138339067a 0xc0417a8305072e 0xe2420386190c46 0x3bc17f427f8886)))) (q (q (q (w 0x8dc3e940ef867a 0xbf419b87ef04ca 0x7ac1b682d301de 0x147c0bd83d308f2) (w 0x10c4217839f061a 0x14042a685670a52 0x15542ab855d095a 0x14cc300811b0abe)) (q (w 0x13c429b84df0a82 0x186431184890972 0x5ee22184070826 0x83430e824f0f5d) (w 0x18bc221879108de 0x16f4138852a846f 0xa1430b8797038a 0x83421181ad046e))) (q (q (w 0x1c6c235846f079e 0xe7c296852709d6 0x18bc22187910c3a 0x15e40448056846f) (w 0x83404e84210846 0x1c6c235846f079e 0xb5c07782ad0a06 0x8dc07c836d05a6)) (q (w 0xce419e830d0116 0x9fc0bd82bb0562 0x1e4430e83750c4a 0x18bc31684430712) (w 0x116c318838d0b3a 0x189c20386290c3e 0x15e0fe83110816 0x27624485370c01)))))) (q (q (q (q (q (w 0x108c1808605073d 0x155423583cf0842 0x15c3a9850d0a4e 0x18b4318844303fa) (w 0x189c3c8862f08b6 0x15e27f87e30816 0x10c4217806f0631 0xfd416b83e480df)) (q (w 0x15e2a3805681df 0x15042ab85670c11 0x27622184b9013a 0x182430084b50a81) (w 0x14342b3855502f7 0x27418783390a1e 0x102c17a83050606 0x110c2a28443080e))) (q (q (w 0x188c31884070816 0x187431785df0c32 0x18b204ec0570802 0x5ea04ec09d0f06) (w 0x149429385670e36 0x1814214417b8886 0x109a0fec46b079e 0x11dc2df83ed0fbe)) (q (w 0xe6c0fe85570ace 0xc04182830302f6 0x1ba0bdc4430c56 0x150408d8609054a) (w 0x120c24384ed095e 0x6140ab81ef024a 0x11ec23b846b08de 0x149c2a685670e36)))) (q (q (q (w 0x5ec1cc85230a4a 0xcd42ef86230886 0x102c20387db0c5a 0x15c200862f0c62) (w 0xe6a02bc311013a 0x55e23d809d8e82 0x4e202bc73f00ad 0x17841cd417b897a)) (q (w 0x92c0f981e6830b 0x1f419041fd849a 0xe0c0c3423786e2 0x9a40b7824a830f) (w 0x159c38d860c84cb 0xa6616e837084ff 0xab202bc0570c41 0xa5a152c3930722))) (q (q (w 0x12fc0b442b18396 0x1d0423e4311890e 0x9741c9c39d066f 0xd4c1564397871a) (w 0x115402b435386ae 0xd741ad82ac80af 0xc342b187f086af 0x15e02b87d886b7)) (q (w 0xbbe19882ef0e1d 0xa0a11bc23706d9 0x95c142433184ae 0x92c03d81e686bb) (w 0x23c3cf43d3848e 0x95c25b44878206 0x12e62b8847a896b 0xe6423b83010f8d))))) (q (q (q (q (w 0x12fe1bd85230aca 0xada263c2690521 0xe8414e84fd0546 0xd9400d803500d2) (w 0xd619d833906c6 0x1a60d884850985 0xada0d8c44108e9 0x6e19d83390036)) (q (w 0x110c235841508ed 0xd61898034853b 0x149a151c7fb097d 0xe6c13fc52504fe) (w 0xa8e2aa82a286cb 0xa8c286854d0781 0xa721e0c3130886 0x149429385670e36))) (q (q (w 0x110c23d429d8732 0x11d6391839a8883 0x11aa25fc48909f5 0x105c20d84770f3a) (w 0x80214ec443053a 0x25c07a4417885a 0x137e04b87d08987 0x932276c3d90f2d)) (q (w 0x145c01a44fd83c6 0x13fe1cd85230a1a 0xce2281c3130675 0x110c3a6451f8626) (w 0x15e02b861a8a57 0xe6a298c08d0ad1 0xe340ab4337866e 0x15160e182948a83)))) (q (q (q (w 0x11ea2a3c09d08ed 0x101c31c44818902 0x15c616c85638c8e 0x92a25ac37b0969) (w 0x4142e0457982e2 0x16f61c687e68b3b 0x177e131838d096d 0x69a2f0c1730499)) (q (w 0x12941ae460582ce 0x18362078638894b 0x186e05f80c10741 0x87610e825f0505) (w 0x188e12b87ab06b9 0x189612581f30499 0x190c00580090bc9 0xe041bf84be8c4f))) (q (q (w 0x145c28680350036 0xdec31f401b8626 0x184c0e082ca806b 0x18e42008649081e) (w 0x110c1bd836486ff 0xe06002862686cb 0x108225fc1c10851 0x17fc31c447388e6)) (q (w 0xd4c31f863b06f6 0x190c327847307ea 0x11ce32585630682 0xdec1e085ff0035) (w 0x18d200dc4430546 0xd542bd810b0ee6 0xf3c161801b0c76 0xe642b5871b08d6)))))))) (q (q (q (q (q (q (q (w 0xdec1b2827f08ee 0x19042f186370c86 0x193c31f84430682 0x158c1ee83ed07ea) (w 0x72c31a401b8c96 0xc5c0f581d304ae 0x131408d842f0862 0xb84304853f095e)) (q (w 0x11dc23d863f0732 0x15342b38529006a 0x11ac2aa85570aba 0x158c1ee83410886) (w 0x10841e7864b0826 0x6c0b183b9084e 0xdfc32184730c9a 0x102c31c401b8c9e))) (q (q (w 0x184c0e08426806b 0xf240d24163881e 0xcb41b683e303a7 0x107423b82ad06ea) (w 0x159c0b183ed07ea 0x190c221846b0aae 0x102c322837f0682 0x12fc1e7840f0c26)) (q (w 0x193c325840f0c26 0x19342b1801b0c7a 0x18e4205864508aa 0xd601a86448037) (w 0xd20b1c15f0349 0x18e200dc01b08b6 0x6c0f5c6490802 0x9fe02881a88037)))) (q (q (q (w 0x100432483090035 0x11842ff863a8547 0xd041bd845b0c96 0x18fc327840b0c8a) (w 0x6c177836d0c7a 0xdfc15182ad065a 0x3fc1cb43178c86 0x324068859f0c66)) (q (w 0xf340a285e50b82 0x15c421183ed07be 0x3fc2cf43658382 0x17042f280f30192) (w 0x157c0228051095a 0xf3c1e4846b0352 0x1154326844306ca 0xdbc05b81c10ae2))) (q (q (w 0x1004324840b0c8a 0xd0431f840f0c26 0x192c18b832d0602 0x193c205864508b6) (w 0xbbc1bf82a3055a 0x69a00dc6430036 0x100432483658382 0xec207861302ea)) (q (w 0xc5c151801b05b6 0xa8e0b9824a8037 0x69a00dc01b0c71 0x6c2b14317836a) (w 0xe5e0fa80ac8037 0x1ff21e0c08f0eed 0x102c32283f50612 0x101c32384010c92))))) (q (q (q (q (w 0x121c2e043df8c72 0x18ec25f863f0602 0xf7c1ab83530af6 0xabc1a0864307aa) (w 0x192420586450036 0x18e420786130802 0x100425f8648855f 0xd4e31c840f0c26)) (q (w 0xd5415c8023004d 0x110c23782210af6 0x6c1a0845b0c96 0xabc326840b0c8a) (w 0x184c0e0864306fe 0x18e42008649081e 0x193c1a087250e46 0x3e414a40238602))) (q (q (w 0x14a423c839f049e 0x9e2ab855d0ace 0x93c1cf874108f1 0x83414b829101f2) (w 0x108c1f6802708de 0x192c22180230c6a 0x102c322834108b6 0xc0432782af0c9a)) (q (w 0x103c30983530382 0x170431c84010c92 0x9e12b852a8047 0x191400d83c70045) (w 0x109a00dc6390816 0x191c200864907ea 0x103c30981c1080e 0x6c18484010c92)))) (q (q (q (w 0x18fc31c84010c92 0x8e0ee82468037 0xfac1f382ed05b5 0xd063218380855f) (w 0xd4e2e081030c7d 0x71c1aac22d052d 0x9c4114829286ff 0x9cc13883408703)) (q (w 0xf7e0af8148878f 0x6921fac71b07a1 0x1ec1234421827e 0x8b41a044738496) (w 0x2ec07944af8452 0x14fe0e78430897f 0x9e2217c7a5085d 0x15c60c6855783e6))) (q (q (w 0x7f203bc0770241 0x4740d545ff82e2 0x156c2194609823e 0x10ce0e784328ab7) (w 0xdc2313c1cf03fd 0x18a63f98321065e 0x1202315c79d08f1 0xfaa240c44306a2)) (q (w 0xcea176c3e705da 0x40c2e5462f812e 0x172405c85a68c63 0x100434946478caa) (w 0xe6a391c6d10e1f 0xfdc1f3473f871a 0x1e0e04b85688eef 0x1b94004800509e9)))))) (q (q (q (q (q (w 0x6dc0d980048f23 0x47c08e81a48f2f 0x223cec009000a 0x174400247a58ba2) (w 0x1eac3d284e08f57 0x1eae1a287468f4b 0x69c0d280370a71 0x1e723d7c4730a73)) (q (w 0x1ebc125479d8016 0x174400587a48f5f 0x18ae315846c8ba3 0x108c21482f107f1) (w 0x11d623a846e85e3 0x6920fac1f5048d 0x1eaa3d2c16102b6 0x1f0412547ab8626))) (q (q (w 0x7c40fa47c182d6 0xdec1be85ba83eb 0xdcc17382dc8f8f 0x1f4e1bd874685bb) (w 0x1f1c2d5838d0d8d 0x1f263e4869e8f8f 0x140a3ecc2b50c71 0x13c0d345118a22)) (q (w 0x5cc15747db82e2 0x1f7e0b983ea855f 0x9a413387a50f39 0x1e563e387948fc7) (w 0x13823f3c22f052d 0x17423f4c051009e 0x1dda3f5c1bb036a 0x3341b847ef82da)))) (q (q (q (w 0xe40bc40cd85b2 0x56c09687a50352 0xf54211403982c2 0x1fd618582ac87ab) (w 0x17223fcc37b0b99 0x1ff62df87fb881e 0x1ffe1a2834b0b11 0x1ffc2ca83470da9)) (q (w 0x1a9c1a885848b2b 0xa5a3ffc5950d6a 0x9c42e84801837a 0x8ac2e8480384e6) (w 0x116c2ec4805845e 0xdd41b78794900f 0x192420186129013 0xd02309c1cb037a))) (q (q (w 0xcca1a0c1c3038e 0x89c25743338762 0xe060878380895f 0xd221bfc11306fd) (w 0xd1c24343498016 0x177e08485de890f 0x1322ffc0070bfd 0x16ea000c001092a)) (q (w 0xdba026c6d701fe 0x62c0bc449586ea 0xfe20bcc3e30082 0xba416d42a98552) (w 0xecc1da842285d3 0x1a8c15a86f68767 0x50c09d82cc87f3 0xaa615483da9017))))) (q (q (q (q (w 0xfea1edc25d0881 0x1822406c3e705da 0x1e5c00486098016 0x13ca407c1b3036e) (w 0x6cc3cb80090016 0x19d41118797836e 0x2c29048118db6 0x204e37480050012)) (q (w 0x1b4c35c85030d4d 0x1acc22186b6902b 0x20660298428902f 0x69240dc1730f5d) (w 0x99c3ce481d82da 0x72c148481f84d2 0x1f160e487c49043 0x1ba437284430dd9))) (q (q (w 0x1d2c22187908dd3 0x14004800b0a42 0x2c09145218dd2 0xec61d880050012) (w 0x131a374c1d90691 0x110c38044c78366 0x110c32646ed8e0a 0x99c0e385d09047)) (q (w 0x1714149829704d2 0x1fca412c0f90212 0xad42e447f385b2 0x92c13786e8856b) (w 0x7641224827849a 0x1440d5424584da 0x1fae3f581a49053 0xf9a122c0cb0489)))) (q (q (q (w 0x6a20c7c80d031e 0xaa4178482b8382 0x20b618684948553 0x1d061cd87410881) (w 0x16fc417c1b70841 0x175c3bc84030e5a 0x209411685748e5b 0x17441358599020e)) (q (w 0x174a3bcc26904ce 0x1cb62eb872d07fe 0x16fc2ea81730fd5 0xf642e9840d080a) (w 0xc041c945bf82be 0x16fc211842907da 0x8d43bc872d0392 0x9a413385d1049e))) (q (q (w 0x16642ee85cf071a 0x34429c439384d6 0x1cb60b9882e8b7f 0x86c1a580910f51) (w 0x1ea60e782008ef3 0x1e960fa87a50761 0x162c004800b0aed 0x8fa2bbc58b000a)) (q (w 0xdb405b830d0ab6 0x14006455b86e2 0x162e36e800b0012 0x1b760058005023d) (w 0x2c00480050bdd 0x102437747eb8d2e 0x2e42d54825881a 0xecc3ce45ab818a))))))) (q (q (q (q (q (q (w 0x4d40b381a49063 0x25c04685849067 0x2c00285fa906b 0x23c31d45fb8012) (w 0x17ea41ac8350af6 0x1427945fb8d96 0x1b2e36d80090016 0x80a3c8c00b0f21)) (q (w 0x25c3ae4837812e 0x20e620786928ebb 0xc4c21946218c42 0x20ee0de82948867) (w 0x19bc35381050b95 0x20fe1c284f0907b 0x1eba1dbc25f076d 0xe1427c48418326))) (q (q (w 0xb641f548438712 0x211e200868e908b 0xd3c3f048498d62 0x20fe1c4883e8fc3) (w 0x1874425c40f0d1d 0x213e203868e909b 0x122a428c0190271 0x1d0a108c2190422)) (q (w 0x205c29f4219818e 0x5d40d3448b8d66 0x214e42786ae8a7f 0x215635784050d59) (w 0x17ca42bc45b0f09 0x14d242cc1bb036a 0x122c00c811b0c36 0x153439a87a90476)))) (q (q (q (w 0x17c434184c909a6 0x122e35981cf04ae 0xb1c17284190a85 0x110423c8183064a) (w 0x1594140846f08da 0x205c24584e30aaa 0x1aa434186b50ec2 0x18ec359866f04ae)) (q (w 0xc6618c84348833 0x1e141dc84550831 0x195c42785cb10ae 0x8f402286048833) (w 0x8b42f9448b81e6 0xe0414a829704e6 0x56c2f94605821e 0xa5414b87cf04e6))) (q (q (w 0x56e02281a90222 0x122a42dc1bd0c29 0x2122245c4ad0922 0x18c0404849837e) (w 0xb04224844b05c2 0x11ec23e80dd01e2 0x128c247839d0736 0x122c26d852d0ade)) (q (w 0x16a405c838d0476 0x1aa4341809b0c0a 0x1ce40ad85a88103 0x20cc102415b8faa) (w 0x12a426a848d0472 0x161441a815b094e 0x1a9c31d81cf0102 0x20635986571092))))) (q (q (q (q (w 0x93c12e885b0b51 0x17ca040c6570102 0x18141c081b70366 0x215c04085ca82b7) (w 0x56c2c240818832 0x56e07f81030b52 0xb8611e874901ed 0x172c040815b0d4d)) (q (w 0xe0c35240818832 0x106604a847e82b7 0x18c00982c109dd 0x11ec171802f0656) (w 0x3cc078839b073a 0x14a42b280df01ba 0x136c26984a3091e 0x97405c838d0476))) (q (q (w 0x7cc0f887708027 0x18e01083de805f 0x1f0a06ec4b10905 0x1ada06fc4e309a6) (w 0x1062040c84d0102 0x8ac14942c18126 0xf7e1bd847a85c7 0x49408d84470861)) (q (w 0x20d42e541258a66 0x20423187848833 0xc2618487f4888f 0x692224c40d0d59) (w 0xc2c214444b9016 0x110c2dd448387ae 0x101c350448b8b6e 0x1e2437744a38dfa)))) (q (q (q (w 0x85c14144b18e5e 0x1bec203869e8c0b 0xea61d481d68c77 0x1cbe385837b0d89) (w 0x323c4c16b05e1 0x169a006c4f3080a 0x1bf23fac057081e 0xa7c19f46fd880a)) (q (w 0x6a402b480b8536 0x11409a81991093 0x1ac1d44199835a 0x69402b406b8232) (w 0xea620480568233 0x1f7604b87dd0fe1 0x15a426c45b0ef5 0xbdc1cf48578f82))) (q (q (w 0x20a60b9882890b7 0xf560c9818d07a9 0x9e242ec40f00ad 0x101c33b485f83b2) (w 0x101c1fe869c90c3 0x103c206869890c7 0x103c201869c90cb 0x15d2434c05710cf)) (q (w 0x21ae19a88350122 0x130a36ec0090db9 0x1b943c8486d8eaa 0x1041f187d68dcb) (w 0x1bf637e86f48f23 0x3523ebc7f90bb9 0xe1c27c40d5806e 0x65c14243878716)))))) (q (q (q (q (q (w 0x1c4c26a84e3047a 0x217432a4197894e 0x66c0cf86228717 0x95c06281970e62) (w 0xebc1d5846a832f 0xa1c3a788368c47 0x86606582188e63 0xb3e38883a3059d)) (q (w 0x1a8a1d1c0c50c65 0x101c367471186f6 0x20de13685f28ff3 0x217631c82170d41) (w 0x24002800b0a11 0x1400584f690df 0x64c17848718012 0x64407448738846))) (q (q (w 0x103430b419184ea 0x185e07f85a284eb 0x168243ac1930845 0x1342ee487781fe) (w 0x15161348544809b 0x1f5243cc1130561 0xb64093487b81fe 0x414081857e824f)) (q (w 0x41408585748aff 0x40c07f85728217 0x15d408385988ae7 0x1b8443845738ae6) (w 0x1b14062866690e3 0x15f41a8866690fb 0x160c32382ea90ff 0x220e1c685b89103)))) (q (q (q (w 0x22162d3838d0d45 0x221e0e181cb10e1 0x1f9a441c8830e15 0x152a444c1c70222) (w 0x118c34c454b844a 0x70c13986149117 0x103c206888a8c2b 0xac608882b09117)) (q (w 0x1f42446c1110ec9 0x13fa447c5030eaa 0x17f434386f306f6 0x1a5a448c6bd0dee) (w 0x5dc1f54893881e 0x225e1ec82f0912b 0x196244cc12d0392 0x16862d0889b8176))) (q (q (w 0xe3444ec25d0e81 0x16be2d7886e913f 0x21be2c883470d61 0x21d60e288750529) (w 0x21aa3bac2730ee9 0x71c443486b83f6 0x1e5e36d8796910f 0x150a166c3b30599)) (q (w 0x3fc00943ad875a 0x150e08485bc8027 0xf9c12383b50691 0xfbc3da45bd8f1e) (w 0x21c430885210b5e 0xaac14c478f8b16 0xa6616e8321065e 0x1c0c35886ed0f99))))) (q (q (q (q (w 0x102c34943218b22 0xad615a85d2865f 0x204a103c207048d 0x2032376c26904ce) (w 0xcbc36647b58326 0x228609d876e865f 0x196a2dec1730b79 0x1a7232bc657068a)) (q (w 0x1bc638686f10816 0x6cc40d470d88c6 0x5cc40648a38b7a 0xf4436548a584d2) (w 0xd2c23c856b0e36 0x1844438857707de 0x9a42c585f30a42 0x81a1e8c24f04ce))) (q (q (w 0xb341d9879d0316 0x15c41081bf0446 0x81e38687c51116 0x89c1f7c77100ad) (w 0x2204205878c8aef 0x1e142af84ad01e6 0x1bf43ff84710efa 0x3e40298429079e)) (q (w 0x1bca308c045037e 0x1bda37dc6fb080a 0x184237ec6ff080a 0x62c1fb81a70222) (w 0x88c16683b30f3a 0x15c3b881bf041a 0x1c342bb87c5040e 0x1bf20c5c4631116)))) (q (q (q (w 0x1e407a88090926 0x82c1f6808b0132 0xe4c1208243084e 0x694022805300a2) (w 0x207c450813b0f16 0x3e444580570766 0xa34145824f0e1a 0x44c231818b04d6)) (q (w 0x26615482cc8117 0xcda103c40b0d45 0x90636a870b1106 0x11f423c838d0915) (w 0x102c1e0858c8553 0x22041cf82f705ea 0x15bc2b684ad0a52 0xcbc3bd87850552))) (q (q (w 0xe9a19bc3ed01f2 0x165c33480b907f2 0x1b5c35b85bb0bba 0xb341f68241066e) (w 0x1ffc146824f01f2 0x62c145808b0f5a 0x44c23181110e1a 0x1ec42de84b08117)) (q (w 0x1bb20c5c1b3036e 0x6dc0c588a507a2 0x2294258418b8f62 0x62e3d8818b052a) (w 0x1e5c2b5834507e9 0x17ec3c788130a42 0x99c452876710e2 0xa5c14984c7036e))))))))) (q (q (q (q (q (q (q (q (w 0x15c3d8818b044e 0x10142c5418b846a 0x5840d988111146 0x9ac14982950446) (w 0x9ec23187b10316 0x58644580570116 0x88c40883ff10e1 0x62e0d981b704f6)) (q (w 0x64c3d883e70961 0x9dc0c483590312 0x88e0de87cf052a 0x9c443883ff0f2d) (w 0x6dc111818b0526 0x1e720c5c4630366 0x21c423183ff0db6 0xa5414b8273044a))) (q (q (w 0x584111818b0f9e 0x586045888b00ae 0x15c0df87cf1061 0x624225418b8a96) (w 0x71414a80570326 0x22c0b0818b0262 0x6f402b408b9116 0x1b5c1a286b68263)) (q (w 0x22e22f808a82c3 0x197a0c5c2730ebd 0x16ca0c9c661080a 0x1afa0e2c5b1080a) (w 0x16b2111c6bd080a 0xdec35e40fb81f6 0x97405c823a844b 0x22e232808a844f)))) (q (q (q (w 0xf6a11ac82500ad 0x101c34c42418706 0x102c377425d880a 0x1bda12ec25d0d36) (w 0xd143684207840e 0x199a145c7030d62 0x6dc14b42cd8cae 0xcde027853e836f)) (q (w 0x17121acc11f1019 0x175a085c57f0216 0x2741ef43a7820a 0xdf4288409d86f6) (w 0x9240ef811e87a3 0xdd40c243db8496 0x6161b98371061a 0x111a1b9c6170b89))) (q (q (w 0x21121efc34508ca 0x77c126417582ea 0x4142cc43f582e6 0x1722084c3730212) (w 0x174a1b9c66d020a 0x13821fcc675020a 0x176a1ffc5eb020a 0x1ddc42f444b820a)) (q (w 0x124e0bb824d0496 0x12c633a84050ced 0xdf405d87ab10a9 0x22c24986fb038a) (w 0x1a6205dc45f0f62 0xd8c17c869b080a 0x148c28685170a3e 0x1bf21b1c3130736))))) (q (q (q (q (w 0x21541a2836306f6 0xdf622f83638df6 0x69a202c86500ad 0xed400484050376) (w 0xf9c3db8777048a 0x1bc405d837d02ee 0x2ee22f87b10ef6 0x5de35e840b0d21)) (q (w 0x13c1b240bb8176 0x2ee23280ba809f 0x102435683451121 0x15c232840d081e) (w 0x2660d18098848b 0xfd40b981210499 0x2ec12283630243 0x103437b41a388ca))) (q (q (w 0x68e22f81a2848b 0xdf635e840d0c3d 0x48411143b58346 0x2ee0d180bb076a) (w 0x65e37b81970ba5 0x110c0d1c2570139 0x197a204c6f7076b 0x15c2068675032e)) (q (w 0x13d41da874a832f 0x11aa1dac5eb0bd2 0x1c6c28f8493877a 0xe6c29185270a1a) (w 0x1994334844306f6 0x19b2263c3450cbe 0x102c35187c90346 0x111c26383450347)))) (q (q (q (w 0x19d2270c0bb0116 0x131c1a284e10812 0x2ee05d808b088e 0x1026379840b0d3d) (w 0x68c37b40bb8176 0x2ee23280ba8347 0x19d4270c40b0cd9 0x2ee22f80ba8a3f)) (q (w 0x14860dd813b0349 0x5da29fc40d00ad 0x1c31440bb8176 0x15e41ed454b8082) (w 0x15e604584b08aef 0x4842cbc2d90c51 0x119413a85bb87ea 0x22c33a80bb0af2))) (q (q (w 0x93410481aa84eb 0x1c314803b0082 0x82c09d80988077 0x14ac126820d02d6) (w 0x3437d81df00f2 0x93c378827506de 0x1bea020c0bb0aee 0x1041ba81570886)) (q (w 0xec37e8577049e 0x92a01dc0bb046a 0x165a020c3db0a96 0x10342794099800e) (w 0x57c3f284228277 0x1e41f1820b028e 0x8341ba836f06e2 0x934221852b02ae)))))) (q (q (q (q (q (w 0x1034379414783be 0x91402b813b028e 0x15c020824f0132 0x2ec378803b0b76) (w 0x215201dc46504ea 0x10601d834508ca 0x15c23283450891 0x5cc422403b8076)) (q (w 0x1ec4020803b0242 0xdd42a3403b8176 0x1061f2837107da 0x26632f840b0ca9) (w 0x143438d84930671 0x2c209dc4e309ce 0xd740d682cb021a 0x1cc22382ad0276))) (q (q (w 0x17bc18e80790636 0x102c44286970b06 0x10bc3004073861a 0x20fc299853b0236) (w 0x13cc18d82ad0576 0x1cc34386d90db6 0x1d042218413061a 0x88424a809904ae)) (q (w 0x95c3a0852b041a 0x110c02082d90132 0x1ec420480ef07ba 0xec103851f04ba) (w 0xf7c04586f10176 0x88a01dc45f0076 0x17da020c46506c6 0x34c0064073876a)))) (q (q (q (w 0xe342d140bb81a2 0x13c02b413b8cfe 0x55e01e8825028f 0x71422182550a81) (w 0x1bec37e81930962 0x2ec0ab800d0192 0x22c02080bb07be 0x1f4a006c03b0de2)) (q (w 0x1d2c3a180418626 0x1ab205dc5f709ea 0x1a1c35e86f309fe 0x55e206840f0bfa) (w 0x93c1b382a90d8d 0xf9c23982d307da 0x55c02b817307d6 0x148c29285170ace))) (q (q (w 0x2ec06387c70736 0x1ec401f83dd016e 0x1c4c02284be8177 0x6b40c38173034e) (w 0x103426685cb00ae 0x17c434186a90b52 0x86433786ad0d66 0x5841a2834f0d4a)) (q (w 0x3404584650176 0xd143a040bb8076 0x1d0c131838d02af 0x119427a874b0bd6) (w 0x2ec06780d10a12 0x1ec401d808b007e 0x65c1be40bb801a 0xf4027808b0176))))) (q (q (q (q (w 0x19fa01ec03b0de2 0x752020c67b0082 0x8ec11e821f02fa 0x14b427584910506) (w 0xe6c3a083af089e 0x12d412b837b013a 0x2dc26380410346 0x7ec0bb844700c2)) (q (w 0x22c05d803d00e6 0x2ec1ef84650076 0x13cc20585ee807b 0x168c09d889c8083) (w 0x13e328867b0cfe 0x169a039c2630a81 0x1ce03985b10816 0x12440ea817d0479))) (q (q (w 0x1994296821f0026 0x150c34686070bb2 0x110c131873f0bbe 0x1cc1d7848b089e) (w 0x184064804f040e 0x1ec401f80b70082 0x3405d803d07be 0x117c01d808b03f6)) (q (w 0x3427083f8801b 0x4143bd403b8116 0x1efa006c00d0076 0x21ac20c403b863a) (w 0x10639487a8807b 0x12e2027c12906b1 0x13a030c2630886 0x1f3c119404f8246)))) (q (q (q (w 0x218c20086f880e7 0x2ee1b98692813b 0x4a636781050ced 0x1a6a0afc1050ce1) (w 0x17320c3c09d10c6 0x4a42ea415f82be 0x1bfc20386a28253 0x65e13882e28327)) (q (w 0x68e32a84070cc1 0x19b20e2c1c90fcd 0x101c34841d590c2 0x57c35c42098d7e) (w 0x8661e3888c82bf 0x7143ba81970bf5 0x71604e869a832f 0x87e36084010d21))) (q (q (w 0x1a4a110c4010e09 0x8b40db42238ff2 0x16b407e85ce836f 0x120a084c1090ce6) (w 0x3e441d42338382 0x9160968896846b 0x9fa12ac1050b85 0x47c29c4275828a)) (q (w 0x196a13fc0cb018e 0x48a12ac65104aa 0x6e421042a9818e 0xaa606582a88577) (w 0x17a08fc171023d 0x93c3d742cb81c2 0xb661438283035a 0x18fa171c44b0da9))))))) (q (q (q (q (q (q (w 0x1c642e443598b3a 0x1f2435043638cda 0x9043d980bc86e7 0x8ec3d98440817b) (w 0xbec17987ec8483 0x3cc17b839c85e7 0x147428b84ad0a46 0x15a179c2f306ce)) (q (w 0xf42e04367834e 0x6fc02b403d906a 0xcfe3aa833e86fb 0x1e720a4c0210291) (w 0x69a115c22f0456 0x1a7a031c1a500c6 0xde41ce422f860e 0x33c41343078606))) (q (q (w 0xed608285d8875f 0x1b6191806d09dd 0x196194806509dd 0x1b92194c40f0d3d) (w 0x100434f43db8452 0x8b41ed43df8e02 0x3a417780b487b7 0xf6c15883de81d3)) (q (w 0x2bc177805e87b7 0xf6c3ba83de87c7 0xca6194862c87b7 0x3e407f83db0b6d) (w 0xed62ec83b50cf6 0xed42c981030bb1 0xf6e02a80ec876b 0x18ba1dac3b50da5)))) (q (q (q (w 0xcfc07b435b86b6 0x73c05c87dc87cb 0x10be3a8833c8833 0xda2224c1bb00ad) (w 0x14304444b88a2 0x1cac02b40098012 0x11ce42e866c88a3 0x122e1a5808f0675)) (q (w 0x6fc3d787e3052d 0x103c30e449382e6 0xf142cd85f2892b 0x5cc42c81a50842) (w 0x161408386a6878b 0x1a9a083c5a9045a 0xa4c11485850c62 0xa4e22380f904ce))) (q (q (w 0xa5414b826b020d 0x151414985f3038e 0x41e41e80f9088e 0x1eba149c26f106d) (w 0x12c60b582690366 0x9a613382690be5 0x5260d381490349 0x15220f3c07f03cd)) (q (w 0xee43d344b582aa 0x9a43b0862a897f 0xf3c20e87af049e 0x119c42386b10102) (w 0xdac3df44c787da 0x1d0c16d85e100fa 0x1ebc01087b703e6 0xfac20f87b90ede))))) (q (q (q (q (w 0x1f60b983e705da 0x16a401f80cf055d 0x11e412782630546 0x1d8414384e50ace) (w 0x41c0d681bf0cde 0x5cc1f383ed08ce 0x6b642386b10102 0x17cc263807d0851)) (q (w 0x5cc1f381ad0842 0x211c35880810fde 0x108c42082f080fb 0x1adc03e8852835b) (w 0x1f63c284bf102e 0xbc642381c10d61 0x178425c85bf02b5 0x7cc33787610b52))) (q (q (w 0x1ebc12782690526 0x41c35b881705e2 0xf1422a86b5025e 0x5cc42386b10f62) (w 0x1254040807d0266 0x10343cd407d8d1e 0x5220adc07d0856 0x5cc42386b10382)) (q (w 0x56c02b884f0d5e 0x9a603e845b0102 0x5cc13481bb02c5 0x56c02b884f0d5e) (w 0x58e42386b10102 0x56e178815b0c39 0x9e20d6c7890359 0x1d0c249824d018e)))) (q (q (q (w 0x4f4029812f0e66 0x1aac22d83370292 0x108c1fb881b0852 0x6b40b981a7034a) (w 0x1ac40ad807d02c6 0x204425861d108e 0x206114877080fb 0x18bc3d484690865)) (q (w 0x1d4c28e84d1012e 0x56e189851b0aa2 0x4ce22d81330799 0xa0a0b1c24f05c1) (w 0x41436842698e2e 0x1bfc1c185b28527 0x199c10b865085c3 0x19f407e85b885e3))) (q (q (w 0xdae2bf867281fb 0x10dc12481f906dd 0x89a0fcc4530872 0x6ec21042278e92) (w 0xcf43a887a8878b 0x10361a5809107d7 0x107e3d4874f0661 0x1caa219c2fd0679)) (q (w 0x10de0b981a702b2 0x1f2a03dc07b01a9 0x35605680b105a2 0x130a02cc05907b5) (w 0xd22168c097067e 0x14840d283db836a 0x40c2c641d983b2 0xdaa21cc5d30d9a)))))) (q (q (q (q (q (w 0x42c2c485cf0202 0xdae43786d08217 0xf9a234c7d70b9d 0x100432a449582e6) (w 0xd1439f44bf8cc6 0xf341f08132898f 0x13b409f83d90842 0xd1c048833c8267)) (q (w 0x89e11387d4879b 0xe6a1ecc2430b7d 0x8b414743e1868a 0xc420e3c113038e) (w 0xeac25a4311822e 0x103610d840c896b 0xc5a036c29f00d9 0xc5e0b683f70e6e))) (q (q (w 0x12006c4670019 0x10fa002c22d0452 0xd1423a41f983f2 0x13363dd85c0887f) (w 0x11d2270c74507c1 0x16ac44d44ef8436 0x22e22c808a89e7 0x3ee2b980fb0b11)) (q (w 0x3e41fc81b70871 0xba41f444398d9a 0x5b418b81b5084e 0x63c0d342e987ee) (w 0x6460c880ea862f 0x19521f4c10f0315 0xfde2e48691018a 0x19f227ac16d0291)))) (q (q (q (w 0x13342ed42e385c6 0xbc6178863289ff 0x192433c82170e05 0x145e20087028a13) (w 0x1a4228dc2170661 0x6ec1ed451d8e22 0x1a8420586f48377 0x129612b84a487b7)) (q (w 0x1c22259c4b30a6d 0x8f411f8257039e 0x14de0bc8422847b 0x150632280970ba5) (w 0xcec19c862f0fb2 0xc4215ac339056a 0x8ec11c803302fa 0x42c13585728673))) (q (q (w 0xb941c745438b9e 0x3e414a810a871f 0x6f408545438a86 0x15cc2e745438a86) (w 0x2f60e780bc8a8f 0x2ba2a4c40b0b05 0x91a059c0b303ee 0x168203dc24b00f6)) (q (w 0x1d5424541f78b56 0x1ea429787c28917 0x12a424684a709aa 0xe8e1d1863c8a5f) (w 0x1c922a5c5170d41 0x12a43a9833d05ea 0x1922b9c7130a46 0x1ccc2f04577858a))))) (q (q (q (q (w 0x8e13380228af3 0x98e37b82630b61 0x15fe2ec85190da5 0x1f42149c2930bad) (w 0xa8a2c2c3310e2a 0x169a2abc5e10aae 0x1ed41f34593880e 0x9c4139800a8b2f)) (q (w 0xa36146881e8b37 0x203c18b80230f61 0x8e0b987b9037e 0x1e7218bc4550291) (w 0xa5c3e7856102ca 0x63c40d41658766 0x20a22cbc1730b2e 0x9ac446459d828a))) (q (q (w 0x1e6c1a287068b43 0x9400f872a8b53 0x16ae10d8202804b 0x16de04b84630c95) (w 0x15fa2ddc1c10651 0x11542d4457f8b6e 0x43c0db45a98772 0x5040a1800c8b6f)) (q (w 0xc8c24484108b7b 0xaf417a822f05be 0xcf419d839f07c2 0x12a438987530a46) (w 0xca40ca86e30d1a 0x1c02117c79b076a 0x1a7c3c884010846 0x199406286c3030a)))) (q (q (q (w 0x6a40d387b90792 0x8bc3f880f5008a 0x1e6c383864b012e 0xca422a84630b52) (w 0x18ec1ee85d9076a 0x1d5a117c4090772 0x1e6c325857f05ea 0x17641da84630b52)) (q (w 0x10241dc822f016e 0x1b4c1ef85bb0d3e 0xc8e20e8062845f 0x36606d80d90881) (w 0x36e31388330471 0xca60e784d10922 0x1da21dac45b045d 0x8ba1bbc37706f2))) (q (q (w 0x15242c643df88ba 0x164404886488813 0x162404888148823 0x108e29780f0883b) (w 0x16e222dc09700f9 0x594439445d8172 0xfc1514165852a 0x15fe20086a08a5f)) (q (w 0x7a423e818300d1 0x54c38582790706 0x159c27182d9050a 0xba412784a70e26) (w 0x16fc40d80f30d8a 0x1c0c1b281c1008a 0x1b9c33e80fd0afe 0x16e40b981950c16)))))))) (q (q (q (q (q (q (q (w 0xf6a0cac0b70bb6 0x6f440d86ed0e5a 0x1f044094195832a 0x7a60b98625086e) (w 0x3f435a875d0985 0x50c32685db08c2 0x63413781a5026a 0x92c1ed88130dda)) (q (w 0x5cc12681cd0c4a 0xf6a07ec1e9008a 0x3f60b980fd0576 0x1440e0827f0329) (w 0x3f6251854b01fa 0x130a0a1c4fd045d 0x148c256850d0866 0x15a0cac0970a5a))) (q (q (w 0x1f3c3f541e98bc2 0x31412b823a8577 0xbb406782da85b3 0x1ec413187df0a5e) (w 0x91c15181bb03ba 0x5cc36d824f1036 0x19142a0820484c7 0x17841fa8785039a)) (q (w 0xb6c08e83d90076 0x69401087b7026a 0xdd40e0881b0f72 0xbb410383ed08fa) (w 0x133c3d884950fbe 0x1bbc13181730ada 0x103c02b86f1080e 0xf642bc403b8816)))) (q (q (q (w 0x1f7c17687b705b6 0x6943dc80211036 0x10f42f0426382e6 0x101c20586ef04c6) (w 0x522131c40f00ae 0x9e409782db88be 0x206c13d826304fe 0x5cc0d287b90042)) (q (w 0x15c203840b0dde 0x4b416d4021881e 0x102c37781730042 0xec2078057080e) (w 0x1bc420780570382 0x73c10783388043 0xdec103403b82a6 0xbdc3cf412f85e6))) (q (q (w 0xd1c2b980f505fa 0x6d440e408f811e 0x9fe0e0805684c7 0x8ba16dc45f045d) (w 0x77411742e988a6 0xbb6399822e83bb 0x8ba19cc43b045d 0x10ac0f2431f863e)) (q (w 0x78e0f1822e83cb 0x8da1fac42b0f61 0x10ac2ff42378856 0x10ee426822e8867) (w 0xc82167c2cf045d 0x10ac1b943218856 0x7860f0822e86e7 0x7f214cc42b0531))))) (q (q (q (q (w 0x7e411741fd8856 0x8f6215823c83f3 0x8ba1e9c42b07a5 0x10ac0f3422f8af2) (w 0x1076215841c83cf 0x1820b2c1bf02c9 0x164c1704061842e 0x3fc2ea42e18706)) (q (w 0xc4c245442b8b66 0x3fc2e042eb85d6 0x11041c78478887b 0x10f431f438f8886) (w 0x184c31a443d8b3e 0xd6431a445386b2 0x21c245c34108bf 0x3e4229805c89fb))) (q (q (w 0x38c147845e80bb 0x2d2071c43d01f2 0x3e407184538036 0x9c41a0405580aa) (w 0x2d4177805908be 0x13f421e80f90c86 0x3e402e805500b6 0xc240f54059887a)) (q (w 0x190c21e808900bb 0x1d400f85e485df 0x3a4056801f806e 0x3e4321805505de) (w 0x114a01bc059087a 0x38c02f405581f2 0x122c02a803701f2 0xde21e8055010e)))) (q (q (q (w 0xd041e383e301d9 0x3e43218229045a 0x10c05580a7087a 0xdc21e845f095e) (w 0x10c257845e80ab 0x39a02cc037087a 0xd041e3805b003e 0x10f407c8229045a)) (q (w 0xdc02c845f0146 0xd0402e805e803f 0x2cc04483590c6a 0x15402c801f015e) (w 0x7e21e80f90c86 0x12ba01bc3c708bd 0xdc21e40558c2a 0xa3a015c01f0056))) (q (q (w 0xd6431a80a50c26 0xde00f802b01f2 0x18d400d80550161 0x3e421e803706b2) (w 0x2a41a0828e8037 0x6c21e80f9010e 0x7c01583590c6a 0x6c1a9857a8037)) (q (w 0x4b40b581488037 0x11b438e8282803f 0x11cc350866d0057 0xae10b802a806f) (w 0x121412d83f108f9 0x7415b84fb0912 0x7fa02ac151057e 0x2d202cc20110a2)))))) (q (q (q (q (q (w 0x1742002c0050052 0x102c3224029836e 0x180202ec3b500b7 0x190441f88230a76) (w 0x79202fc64d0c6e 0x73c06d407583e6 0x88c1a284a2810f 0x167409182ae8147)) (q (w 0x14a41cd841c814b 0x1cbc36a40a98a26 0x2be17081928157 0x1a5a058c4e10c09) (w 0x15a059c6e10802 0x224c02b40db892a 0x38c0e083b281c7 0x1d6423840b38166))) (q (q (w 0x31422540e38676 0x58438540e78fa2 0x170c081857c81d3 0x18f4073863281db) (w 0x54641d80568247 0x58605983e90f39 0x11b4238844301d1 0xaac16b823681d3)) (q (w 0x8de05982ac83e7 0xa92005c0b30015 0x2cc1ab425b8166 0xa9605983488507) (w 0x1ba2155c0b30f39 0x2cc40f42ad8166 0xafe05986dc856f 0xf8a16bc0b30611)))) (q (q (q (w 0x2cc00442e18166 0x8ae059822a8013 0x124a177c0b3075d 0x2cc06a43098166) (w 0x76605981d881ab 0xa320ddc0b30375 0x2cc2cd428d8166 0x8e05980228683)) (q (w 0x16aa002c0b30009 0x15dc05040918122 0xa2059c2df013e 0xa608783e90702) (w 0x1a021a4c40f0d01 0x6dc0b04353880e 0x5821abc381037e 0x3aa0b0c5b70702))) (q (q (w 0x194a1acc25b0192 0x12b40e087d50f72 0xb4440580450a2a 0xebe14f829b012e) (w 0x3fc1d784610d05 0x1a141a986890b4a 0x5860df8160875f 0x40c33583570b01)) (q (w 0x1ef21abc0f9020a 0xed4329829f0542 0x1142a781c10f72 0x25c40582d10a1e) (w 0xebc1ab84610d06 0x1a2414f829b0d0a 0xd2430c429b86a6 0x1a0214dc5c70536))))) (q (q (q (q (w 0xa6c14fc6870816 0xa6c200868a8537 0x118c14f429b8d02 0xe6214dc29b0c6e) (w 0x34408e429f86ea 0x4860a081750242 0x5d602380c301e5 0x10dc3e086250011)) (q (w 0x4b427a42a182e6 0xd261a2839e85a3 0xf321a9c347073d 0xd5e254875305ea) (w 0xe661cf81950ed5 0x1fc402280b70541 0x1d6c07843af8986 0xa4c33c43b38402))) (q (q (w 0x9bc0b783d2878f 0x1c1400986d082df 0x16d42eb86df0c06 0x3440648663039e) (w 0x1b42009c6490536 0xf4e2da85d701fe 0x4a1f1c3b50de1 0x4e1f186f108c6)) (q (w 0xf8e2eb81030da1 0x8a4116861510e1 0xb40428111016a 0x21c402182e0816b) (w 0x8a411680a7110e 0x221c14b40438222 0xb405a80430702 0x152021c111010a)))) (q (q (q (w 0x24419e84710786 0x134428685670e36 0x149c0ca844d089e 0x10fc29685230a4a) (w 0x180c1f1821b07c2 0x175c04b83750dbe 0x10c2c840558536 0xdbc12d870500aa)) (q (w 0x1c0c331831f0026 0xf7c14586d10d62 0x15639383e08087 0x10c2da83d30faa) (w 0x4c1b783750da2 0x25c3818663063e 0x10e1ef86b10bae 0x41405882570e09))) (q (q (w 0x175c36880430cf2 0xc7c009836f06ea 0x1c0c1ef86b10cc6 0x10e16d864905d2) (w 0xbb40fc85e1059d 0x4c18f80430006 0x4c00382dd000e 0x14f41d24043863e)) (q (w 0x2d6394846e814f 0x414358808f0b21 0x89c2da408f8da2 0x89a086c0f9021a) (w 0xb41ac85b507a6 0x1c40e6810d015a 0x175c001800700ee 0x7c42eb80970e0a))))))) (q (q (q (q (q (q (w 0x1c34324807503ca 0x1d635880430cc6 0x80426485550641 0x1bc422a87030436) (w 0x73432484110b22 0x1c3403a86b10086 0x2b623086f080eb 0x5cc434407580ea)) (q (w 0x1fc00382dd021b 0x1cb41fa41118026 0xfec088886907ce 0x76c021826510e2) (w 0x1fc00382dd05ce 0xc5c38141118026 0x9e42b88061025a 0x1c1432483750b6a))) (q (q (w 0x23c2eb40618cf2 0x5bc07087a501aa 0xb9c151859700c2 0x10c43486790526) (w 0x77c0ed87bf00e2 0x2b408882dd0d3a 0x1c03b807f00ea 0xb7408680130006)) (q (w 0x1d4009807f000e 0x27443381e88007 0x234080841e800f 0x1c34e4061842a) (w 0x1ce2001c0030026 0x19241cc835705ee 0xdac08186790116 0x175c34e8591011e)))) (q (q (q (w 0x8da003c6d10d62 0x96c1b781f30636 0x1d622a828a80e3 0xbdc1cc40778de2) (w 0x25c2b9810501ea 0xbdc436833c811f 0x25c1cc809d85ea 0x8b4114887081ab)) (q (w 0xf4c087829681c3 0x6f40d2816d01c2 0x1dc047867901aa 0x1ac42eb869d026a) (w 0x15c0c380070da2 0xa7c1b7400790ce 0xcec19e830d05ea 0x144c294807500ef))) (q (q (w 0x1bc40038205099e 0x1a7400981cf012e 0x1b4435885d70cc6 0x1922001c0430006) (w 0xe05680030e1a 0x1e30287150985 0xb52009c29b0685 0xa6c1d040438536)) (q (w 0x23e14d82a680eb 0x1da2056c29b09e1 0xa6c27c40e18536 0x43614d847e8203) (w 0x186a088c29b07e5 0xa6c1d6412d8536 0x5be14d883e82db 0xb020e6c29b1085))))) (q (q (q (q (w 0xa6c1c341df8536 0x1ae14d806a83cb 0x2032c29b00c9 0xa6c1bb40018536) (w 0x7e614d838e83e3 0x19e2059c29b0165 0x35c2794215874e 0x89e07d854681af)) (q (w 0x2a210cc08b0431 0xcfc3f840a9866a 0x86c0594265812e 0x74408680e08517) (w 0x11ba0e8c201088a 0x20aa149c217082e 0x102c323429b80a2 0xcc11d429f8f1a))) (q (q (w 0x37c14240338472 0xcec416839a81bf 0x138c274850d0a52 0x3c1bc80648477) (w 0x27c1cd839f058a 0x133c24e85290142 0x14c410083b30062 0x2ca032c08d0206)) (q (w 0xe6c1cf800f0186 0x14a405080f10e72 0x234081849d091e 0xde42168746801f) (w 0x43404781d70186 0x20c24b8499098a 0xb2400880670656 0x7b408180a1013e)))) (q (q (q (w 0xb0c0e8806a80cf 0xe7c061801506f2 0x14b407887390736 0x19c24d849f0e26) (w 0x1e84238820303da 0x194007855d099e 0x3e1a88103011a 0x19620584610b19)) (q (w 0xdd423481790ab5 0x176c24084ed0f46 0x93c1a085dd041a 0x73c44682b108aa) (w 0x59c21d876b0ef6 0x6f40d481a50fd2 0x223409f880280cf 0x6c033876b0ef6))) (q (q (w 0x150c11380ed0116 0x1ff4081809b0216 0x100427b40678206 0x7241aa406b8bde) (w 0x8e40ce80568107 0x70419b83fe8137 0x103c02b8401042a 0x8540e082750176)) (q (w 0x2ec207840100ae 0x1774082867e813f 0x43604683b28167 0x1474103840b0449) (w 0xdec110851c827f 0x86c08641c9843e 0x4bc35e410d839e 0x1cec302412f8816)))))) (q (q (q (q (q (w 0x77c0f841d18f86 0x123c29481750fc2 0x5d61bd860f0dd6 0x694106813503fd) (w 0x8fc12781670522 0x73c26784db0f86 0x21fc277857c834b 0x77c07a41d78cce)) (q (w 0xc1c1ce80e105ee 0x11b2070c48f0a52 0x13a42ae8287096a 0x21dc2e140e181c2) (w 0x19c032858283bf 0x7b6135881a80cb 0x46c16384b30749 0x11b4237870f0776))) (q (q (w 0x13242a785550862 0x110c0e787a90996 0x1b5410d86d707be 0xf742c4814b1112) (w 0x88c0de81ed0cb6 0x65c03982b08297 0x2340a587230116 0x3e411385cf037a)) (q (w 0x1942c4808b0036 0x162a032c0650c42 0x72c443818f07fa 0xaac29f4073857e) (w 0xdfc365861500e6 0x11841c083330c2a 0x3fc2fd407380ca 0x1c8a0a5c5af0ba2)))) (q (q (q (w 0x63e07f80f90eca 0x3e40c7883b0fe9 0x20ec3fe418f80e6 0x26a0c7c0f9031e) (w 0x13442488627010e 0x10ec0e784410ade 0x151402681df071a 0x8c4144814b0bb6)) (q (w 0x6c07c820d045a 0x63c12780650116 0x13603985990b9e 0x13407c81c3052d) (w 0x1341c98276809b 0xcba026c18f00e6 0x11842d8408788c2 0x21c07f85a70816))) (q (q (w 0x21e2026c073009a 0x196032804d0452 0x13602680f90f9d 0x1cc032840307a5) (w 0x13602681bd00ae 0x1b5a032c3f90d99 0x19c41c40738166 0x26e20380ba810f)) (q (w 0x2ec205846100c9 0x27c0ea404d809a 0x2ec2058064813f 0x2ce20780ba80cb) (w 0x63e2c781030ba9 0x9c4139837f0b15 0x72c0e241978252 0x4a40cb80f9051e))))) (q (q (q (q (w 0x8a430a858a8387 0x4a40cb81c70386 0x1b20c7c42b031e 0x18bc1cf82bd002e) (w 0x1e0c018809707d6 0x133c29485130fba 0xf02018c1cf0fee 0x6541a982f505ee)) (q (w 0x70e0e78204832f 0x15a0e2c1b500ad 0x5ac02b41c78962 0x39c17c826482d7) (w 0x1b143508313018a 0x7b628186c481cf 0x3a013c0270bb9 0x3141d581230bce))) (q (q (w 0xf4417580e306c2 0xc2007c3130a22 0x14a4054835305be 0x18f432c87a9099e) (w 0x3e00785f50d76 0xc61de83c30ef1 0x80c1cd80110515 0x127c26885230142)) (q (w 0x121c28a850d0182 0x15a008c3cd0eae 0xa8402b40a1875e 0x65442d80f481c7) (w 0xa4c19d41238ae6 0x7c638d848d0ea6 0x6ce04581b305a1 0xea0ffc71f0d71)))) (q (q (q (w 0x8063d4803b84fa 0xb3432a81230ca1 0x3040004123812e 0x2741a44001817e) (w 0x7c40f64203832a 0x8041ae41ed8ea6 0x7c627584d10922 0x70a04dc09b0251)) (q (w 0x25c4474129812e 0x7e0da801e8387 0x39e04b80e70ccd 0x6d60db81bd0555) (w 0x137a0c4c1890555 0x17431c405580aa 0x37402c405d812e 0x86010851e81bb))) (q (q (w 0x1f0a0dbc6230dcd 0x19f4326870b04ae 0x1b5405582f28403 0xd3c1a680e08157) (w 0x11d412f82610186 0x110c1bd84b905e6 0x199c31982f10cd2 0x196c32e85e70ca2)) (q (w 0x372061c4130772 0x133c1438627029a 0x94c128817509d2 0x73c10b81d10766) (w 0xdec30786eb0c9e 0x376062840f05e6 0x18fc070c25703a1 0x37606280dd0dae)))))))))) (q (w 0x19fc0bac37b05e5 0x31405580dd0ce6 0x2ae1dc84630186 0xda417d82f907c9) (w 0x118c00d809702b6 0x9541718313018a 0x2ae055804d020e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193136479481612232877441933318),(1,131956093378672),(2,65289115477109534427873415),(3,299607786041985620508739362830),(4,810744151738220686),(5,98967590600851),(6,1035928528602734689),(7,163143958738434756716927394128416786034158370822496278),(8,90552084902863351710459217417332447690902122260537366),(9,14942407690241203429452),(13,12214255649),(15,8892366574258851537069),(16,1927667097238200399),(17,8671005648673207345294),(18,1058448728514551943),(19,299616249371295670502372409374),(20,869290945887281182),(21,36574286156377732552253472),(23,1085473625216540847),(24,4464575984432851640345),(25,1414163272303001611),(26,15436529718),(27,614076294640027436117242904608),(28,1053944579802652841),(29,52174531574135881825906638357912756270),(30,117659959230487),(31,129207784136843),(32,13909362977973501091862),(33,1823976541990764550),(38,1761313),(39,1080993112984207494),(42,2454411750218125035474440857845791),(43,1425454),(44,767611684168065468537604784168),(45,126456051654710),(46,819717810182938647),(47,4192877687674215211631825992392432482469347382),(48,37783174906860529969782809),(49,8597218666330316988586),(50,15436611617),(51,6509830169),(52,277328793864097632646026559522),(53,131951194357894),(54,2028471242300489109506482273075206),(55,916177787583101432530488442964),(56,581898015048859899945064489075),(57,12885917729),(58,1841990940500246534),(59,7140254997666629847310661516386326),(61,8043627195683057139855),(62,14362787926),(64,8892199941622327533721),(65,1085473624411078809),(67,3154386969),(69,1581239),(71,1805998431794724936),(72,11437526309087280939033),(76,15436562490),(77,15705047073),(78,217903744039531901117022855190),(79,8523260533453126893601),(80,708172733762614003680923615263),(81,136355146047575),(82,71032915280009052676046986),(83,15053047625036465766440),(84,8701693507767119348545638724198432),(85,41210956502041063803992331512852373535),(86,1824012830304206920),(87,128653330194523),(88,299610809352780439751368302624),(89,12885286945),(90,1400686012351053880),(93,12885540897),(94,37783396492986988307603485),(102,1058466873409249419),(106,594240538555127000283929116703),(107,981886975428763675),(108,114852565094406978030247963),(109,1062978719843835950),(110,30242391360425917962383786033325277215),(111,284745856294081232413839851546),(112,309521584070432314625576140826),(113,1058448727105191982),(115,5030577379782221039558510847983647),(116,113648177592672550789120056),(118,837753100084658209),(119,1085496717980950733),(125,85772107784223),(126,1116995523670302840),(128,1837523629186318408),(131,14362001441),(132,12886179873),(133,12886147105),(134,299616248301339463385859964953),(136,1769933346462318598),(140,96768433111086),(141,194620672491619),(142,91819019944070),(143,842269349062525062),(144,71032730817071915745009831),(145,41210408780412767232747044755116130335),(146,549957784193497929607120731413282958934050),(147,8670956114573656211590),(148,93695994163116321102151711),(149,99515601338502),(150,15089702383366206349318),(151,69521277845149911622082586),(152,12953460782),(153,72846303919362302492926121),(156,10847144907794660253702),(157,864776896872423488),(159,126458467721309),(161,842266599142613106),(163,132502560792622),(164,8486322025807343861928),(165,810742502202245153),(168,106115489857582),(171,309521584070576447957741568032),(175,119859653066785),(176,1085473624813707417),(177,57123921881760154756759566),(178,8892384591956231446688),(180,10994736874783114616842),(181,102815948431406),(182,33853944816845430664527916),(183,14942425704640249831496),(186,37782510941178460310331418),(187,15436824666),(188,130305752514731),(189,14905428604010761609222),(194,542278793642921171429886263318),(195,1966314),(196,6973680004563905896616),(197,869290946961080477),(199,128649974784033),(200,544751652587908354480348020884),(201,1917052),(202,106690950599804599530684447),(203,240186967199484578607015387161),(204,3288653839),(209,15704997946),(210,1059735010793124028277760385050),(214,8892384613396708196527),(216,1121523865061097589),(217,1058472369222705325),(218,7121253956603625078937),(219,206724829847640),(221,1085466478256726191),(225,284753715345052498620269723679),(226,132503030833198),(227,106115422855214),(228,131956025860189),(230,15053106169082507141192),(232,299616248522722925113529073690),(233,1049465718582927530),(234,15705047104),(235,5030498141343689653481935330533408),(236,72844680538322124993282214),(238,102816485367922),(239,837755299107913761),(240,842273747041992818),(241,102816350888050),(242,15052993577442286829597),(243,950359589014364275),(244,1058448728715903022),(245,16107618358),(246,8539508527287539113596986302324758),(248,589389831027239135962893374267281216110614),(249,8670960626972396986483),(250,102816753819818),(251,981886983817388059),(252,517249969361716922252418954640481151582236),(254,6899902032168378056819),(255,981886979790856219),(256,777501305156404365060546715674),(257,2454411749009051605876224420995094),(259,1884284),(260,15705260122),(264,123617129618052973334986786),(266,1080969471202172961),(268,1085473624343945270),(270,11806479223652350337056),(271,16107913306),(273,1917024),(275,10470228001),(277,9187347845152077373612),(279,71031291772857637833588850),(281,132506654941359),(282,106115489980449),(283,14228750536),(285,794823699591872109683300106262),(286,94904919883651758474739738),(288,309521584070553912365539541018),(290,1085496168560328873),(298,105565598990369),(301,121510733349021),(302,1917158),(305,1085496714558021798),(308,19647258430245742634549270),(314,127005405601927),(319,16174686254),(320,11806479192865622130736),(321,136903761952921),(326,7121294495597542572193),(332,70730241085215083955568755),(333,132502896558215),(334,37783396492999085485949016),(335,126456320720923),(337,1058449279075868826),(338,98968060395688),(340,1022419930287661190),(341,810744701695393960),(342,842273747646120104),(343,8670987648018593210506),(344,132504104665245),(346,12618608874393092939858),(347,7121294495597609738408),(349,7121235940555579719758),(351,98967590625448),(357,66800826230520022209495176),(358,1117010367815032890),(363,16174973137),(364,94905288935630121780789279),(365,1499250),(366,1053962723422060682),(369,136352327729185),(372,2039922),(375,8080516178031825715357),(377,29319845736435318991872026),(388,8892389095555858817184),(392,262473513392659557448776220682),(396,7505328435577908255056601729613842),(401,72846525437937515333279914),(404,1072109273214080734491128037431),(407,1884256),(408,11806479192865622130720),(411,129204428857483),(412,15235440754),(420,12987052816778589241376),(429,6937292252650342671580691286982687),(430,11806479192865622065184),(433,58031317285805668635426830),(434,132502896590990),(435,96768432914478),(441,136347294523470),(446,132504104607790),(447,12953395353),(448,106115020071065),(453,12483674170),(459,57128423418805974448898184),(465,8043618185727237677083),(466,13282160193960348811304),(468,1425515),(472,124806650757288),(473,16926990841650492131721238),(474,1892466),(475,123617277192009961460531234),(482,1085494515534741673),(483,131954281152545),(490,1121528813870096557),(492,8080525187430506422427),(493,16644882552),(495,1761394),(496,12987052816778924843040),(501,284752808613717738307371589654),(503,1085473625686343726),(506,15436898419),(507,119859250315291),(514,1884334),(516,15436283928),(518,36574249186331140179812377),(524,284752505349182113926925770781),(527,309519768837001462063827255318),(528,1040428282691272873),(529,3914940843157395123115444261830678),(535,1400667868462891030),(537,6899902034917157068915),(540,1035924132904878113),(541,933918),(543,36574286124867380379582496),(544,14020088512500852293692),(547,14362820694),(548,132503030800430),(552,1058448727910498350),(557,963870379506655255),(558,9150287688076464742427),(564,14630494238),(569,1116998272918601785),(577,132506654941360),(578,14499591230488700059682),(582,3449143),(583,3514655),(592,2332704912893443004169322554933270),(593,16644915320),(594,37782916774043986778521632),(597,1116998272918749241),(603,29319845722916825407553568),(604,37783211921949166198521888),(607,16107651130),(609,10551929453568162258958),(611,106390084357094681826557981),(612,3383607),(614,864791192133902366),(617,3383611),(618,3416379),(622,8053768270),(623,86441553801713007995387935),(629,3547457),(639,1116998272918429726),(640,3383631),(641,12618090910408166268950),(642,3481935),(644,9150666030035837517881),(646,3383639),(649,3514711),(651,136355548954703),(652,29319698112917294823981078),(653,96718677800160054364004384),(654,119853277749326),(655,15436611648),(656,1085468127255675049),(660,3514721),(661,309521584070535900715876286496),(667,8892375590254467743915),(668,792729753094414482),(674,106115422855328),(676,10201391128),(677,16644964472),(678,3383667),(680,3449203),(681,1878069771875745852),(683,71031476294353117611524250),(684,13651153631026661179442),(688,1085473625619144864),(689,15704965174),(691,3416445),(692,16926990841650492131688462),(706,309512515282083774287235506198),(714,136349643120727),(715,1080993118353318063),(718,1058472918575865991),(720,132504104689821),(734,824254950284402785),(735,8080516174183870578843),(759,80273610948686),(770,11806461178467179749408),(774,12214255663),(786,102816485294234),(787,11437499272096421175334),(888,1966310),(905,3383583),(909,3449209),(912,26599578134303431016497166),(913,1966176),(920,215421213946507966182341214239),(922,11437526296992653131814),(926,309514328670813196232205615135),(928,309521584070576447957808676896),(932,2580767),(934,36574286084320138514333728),(937,3449175),(939,26599578080272879938953242),(945,1117010367546597430),(949,1966110),(950,16107700288),(953,132506722107585),(954,1085473624679514269),(957,1884190),(958,1916958),(959,12885426223),(960,12886327360),(963,981870487116439579),(969,15704899680),(970,14631010397),(972,3039543),(976,13872496542762679066649),(977,136347294523422),(978,8375664084311025746090),(980,11437499272096421175318),(987,129207784038539),(988,1058448728581857422),(991,990912328639144083),(993,11585073225236054728730),(998,13872496542762007986201),(999,106115020226720),(1005,102816149790859),(1008,12987052816778052313120),(1013,98967590600782),(1015,1085496717980590253),(1016,10551929453568162258970),(1017,1058466323049701515),(1019,11437373169657520209951),(1021,385054),(1023,136353804386393),(1024,106115221545120),(1026,1121502422503882782),(1027,15503081502),(1036,1085495065357590671),(1037,1058449279075877039),(1047,1040437628540108969),(1052,786479),(1060,96768164479022),(1067,842268248410013742),(1070,1116992768381034553),(1074,1884207),(1075,1966127),(1081,1085496168627544240),(1082,1085495066498539680),(1084,132504104665241),(1085,10551974491763392094230),(1086,9150566947541339070491),(1098,1058470170803527819),(1100,1085496168560468137),(1103,309521584070576445756839034909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2551750,get4 s2551750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2551750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x30e32d8123088d 0x193a055c0ab0769 0x111a091c63f02ea 0x7e20adc09707be) (w 0x159c06b812d039a 0x2540e882c7064a 0xac3a684b909ca 0x110c28d841f04ae)) (q (w 0x118c31e82170d8e 0x1b1432c86bb0bea 0x2ac338815f076a 0x18e428d86a28157) (w 0x35e33686550d42 0x18e20afc3450385 0x1a8c12b846303a2 0x19b432a83f70d42))) (q (q (w 0x56c2c241758156 0x1a8c231863908e6 0x5d4055866d0caa 0x2ac05d80ab0d22) (w 0xee406e85168157 0x38435140dd8156 0x31406e86a10c72 0x87c0558463097e)) (q (w 0x2ac1e340dd8156 0x100405d417581ba 0x2ac3b6817501ba 0xe241ce40ab876a) (w 0x46c03740dd8606 0xe940b7853a80df 0x5a402184c082eb 0x1620e1c09502d3)))) (q (q (q (w 0x16625e81250f32 0xc94163856703f1 0x5540ba412589ca 0x14ac25c802b069e) (w 0x118406141758886 0xbfa061c4630c66 0x5bc02483050566 0x10d408d85330086)) (q (w 0xdbc1b8830d05a6 0x5b20fcc3dd06ea 0xe741938181060a 0x7e425b847b094a) (w 0x159c294823901ba 0x2fc26985010a9a 0x139427480b70182 0xf741ae80df09c6))) (q (q (w 0x11f206fc257039e 0x15442b2818303f2 0x135c26980690a0a 0x54c01d820f09b2) (w 0x2dc12b81cf07ba 0x70a0b6c0bf0182 0x5b439e841f02fa 0x73c1ee80c1017e)) (q (w 0x46c18c416d81be 0xe7429a850b070a 0x12417b809300ea 0x3cc07887f1008e) (w 0x135c24785290aa2 0xd7c0b6820109b6 0x1c2c30586e707ba 0x1a84207864d039e))))) (q (q (q (q (w 0x14cc283806e8093 0x17c0b7808f068a 0x110406e87e1070a 0x15342b3871b0a52) (w 0x138c27284e709d2 0xf82037c4430c82 0x1184223876300be 0x15ac294871b0fc2)) (q (w 0x1a40c184790ada 0x8741ae833102a6 0x193c12b844300de 0xd7c1dc86410bc6) (w 0x1184223405f87ba 0x138c26487f700df 0x23e10b81cf050e 0x13242aa846101d1))) (q (q (w 0x1a40aa814d0c4e 0x85c209825304a2 0x16206ec6eb0c1e 0x640a6817d0086) (w 0x134c39a87a90472 0x37430284e30992 0xf741dc80c1017e 0x1bac3078217039e)) (q (w 0x8f402381688033 0x132c24784d501e6 0x1a40a68627099e 0x94c1288093012a) (w 0x23c00c81d10766 0x104c1ee860f0dd6 0x73200cc217039e 0x2541a783ab00ea)))) (q (q (q (w 0x12e406080bf022e 0x1cf420f852b0056 0x10e12b844301c2 0x17c0e782170032) (w 0x118c0618049081e 0x661dc80ab0826 0x15641a7838900d9 0x14ac25c80c1012a)) (q (w 0x95c070841f0a9a 0xdcc35184e3039e 0x17b406b863908e6 0xee402480190d2a) (w 0x2ac23180c30826 0x12e405c81248033 0x38428d852b0056 0x18fc25582570886))) (q (q (w 0x6436486d50dae 0x2ac1af84630186 0x5d2023c4bf0033 0x142438280df04ae) (w 0x145c30186df0c92 0x2ac1dc84630802 0x154a024c0470032 0x35c01b84e5082a)) (q (w 0xdcc351825708c6 0x11c00c80490d3a 0x661da80190e46 0xd143a080b10c9d) (w 0xd1404b8202808f 0x118c31a8461088e 0x6433686730cfa 0x16417280128033)))))) (q (q (q (q (q (w 0x8e423c846f02fa 0x110c14081550882 0x155403980e904ae 0x132426a856709c6) (w 0x73c3fb840f0996 0x2ec231801b0956 0x95408383dd0772 0x1b242fc804d05c6)) (q (w 0x4e1da8019020a 0x15b4286852900ed 0x10941f684770aca 0x27c3c080c90382) (w 0xc2c231801b012e 0x19fc10a844307ae 0xd141ba825b0802 0x19b402681070ce6))) (q (q (w 0x1e401683968093 0xdbc038819101d6 0x3e404f80c9010a 0x124339810b009a) (w 0x64009867d0212 0x64a009c3b50156 0x158c0e782170086 0x128c11181a308c6)) (q (w 0x754009809b0026 0x8440f240198026 0x148c3e183e104b2 0x129c38982bd09aa) (w 0x106443d87570a32 0xb604b83450172 0xa6a00cc0190769 0x35a006c00d0b7a)))) (q (q (q (w 0x13ac223846500b6 0x1d042b78217068a 0xf6c22184410972 0x10e04c820704ae) (w 0x15c006c00d065d 0x85c0ba404990ca 0x1b642fe864501be 0x1cd202cc2570816)) (q (w 0x138c0e783bf0992 0x35c34c8639006e 0x10c09f804900b2 0xf6c197844304ae) (w 0x104c00c8099040e 0xdc00c86f0806f 0x6428f801904ba 0x10e0288056806f))) (q (q (w 0x11ca024c0190131 0x81a028c21700b6 0x2dc11d40598032 0x17e01b83de80b7) (w 0x111c05882db0c71 0xdc09f82f300be 0x31402c83db04ae 0xcbc024801902ee)) (q (w 0x16c134405f8032 0xf7c223805d068a 0xcbc00680510662 0x16402f83db04ae) (w 0x101400c80370092 0x147c00c86f10032 0x414197400d8032 0x6428f800d0032))))) (q (q (q (q (w 0x660968100801b 0x7416f80ad02f5 0xe7c1cd830f057a 0xde39081b7067a) (w 0xaf416f8019047d 0xe7c1f0819d026e 0x1d4c2918129067a 0x1c4c18784d5091a)) (q (w 0x130c39084a70952 0x661a281cf012e 0x133c247851306b5 0x72c241820504b6) (w 0xd142d380190342 0x1a840168097039e 0x219c34a85ed0c72 0x167a00cc08b081e))) (q (q (w 0x4cc10c864f113e 0x6fc11982750572 0x22c326876303d6 0x4a40a78036805b) (w 0x1c6c24687530a46 0x130c2b484a90e26 0x81201bc1cf012e 0x5600a8017085e)) (q (w 0x106c38d837308d5 0x43f885190952 0x5406a85ed0d3a 0x25c0e783b9006e) (w 0xf2429b81848003 0x108c0d481a7016e 0x152a00ac097037e 0xdc02280150002)))) (q (q (q (w 0x600c80570772 0x6fc0b0845d0845 0xd1435084010e06 0xb404b80010b2a) (w 0x6223801900ae 0x65404b809d073d 0x432a8633059a 0x18fa000c4470116)) (q (w 0x5fc24240158116 0x304019823f03de 0x53c09c84bb0222 0x4a419e8115003a) (w 0x1c6c2468753036e 0x129c254831509aa 0x25c26187210ad2 0x83443c4017839e))) (q (q (w 0xbf420683eb0b12 0x5c34986d50e46 0x16b200bc839012e 0x108c05c859502c2) (w 0x15c00b8723037e 0x111c00a80971072 0x10b438d87cc802b 0x130c39085690952)) (q (w 0x196a00bc21b012e 0x11841dc8001002a 0x86c0074001876a 0x3141a281610b0e) (w 0x6fc211887d03ee 0x1e82007c0970116 0x56221821b0082 0xe043ba80830fd5))))))) (q (q (q (q (q (q (w 0x67c11f4019821e 0x1a440af806e803b 0x103c32a86390d42 0xb6000808b00ae) (w 0x18e431e83a30245 0xa7435140378116 0x152c0e482f30d3a 0x106000821f018a)) (q (w 0x104037834501cd 0x10625f8001006e 0x401b800f00dd 0x7da007c02d0082) (w 0x110c17981d702c2 0x196432a866906f6 0xdc020800f0cce 0x3e1da8001005a))) (q (q (w 0x2f42d6402d8e46 0x15c2c481610dae 0x7fc36a840f021a 0x22c349863f0d72) (w 0x196c016800f0002 0x622a83b5001e 0x6d2007c0f91001 0xb607c818b0702)) (q (w 0xc20085a70b06 0x6f413a833700d6 0x1c8c0c380ff0206 0xe43380570002) (w 0x144c25083950a05 0x41c00781a5041a 0x314045801b009a 0x1c8c10f81bd097e)))) (q (q (q (w 0x25c001886700ae 0x134083808b0036 0x63c3c940038002 0x9cc00240378752) (w 0xdbc07585ef065a 0x33402680f900e2 0x7407b40058112 0x133c265848f09aa)) (q (w 0x6840b1828e803b 0x1ea4094820d033a 0x1405b801d803a 0x120c12d81f3046e) (w 0x160c07f81cb0b4e 0x25c07c80870d26 0x6c0e7804d020e 0xdc02b840f0116))) (q (q (w 0x72002c0010006 0x134083809701f2 0xfdc045801b039e 0x15c20780050396) (w 0x16e2002c0010006 0xf5413983cf01d2 0x59c41782ab10ea 0x13543e182390172)) (q (w 0x1ea419484cb0abe 0xa543e7820d049e 0x73c00281bf001e 0x22c00d809701f2) (w 0xc000804d020e 0x3b4016838a8007 0x4001865b03be 0xe3788001876a))))) (q (q (q (q (w 0x1022002c00104b9 0x6e000829f02c2 0x541ed401d811a 0x6c158822b040e) (w 0xc0df801d053e 0x1600080050366 0x1a542f680310021 0xd1c10d81970d32)) (q (w 0x111c000801b07b6 0x140ad82e907be 0x21e420440058006 0x1234313820d0002) (w 0x59c09a823f09ae 0x3cc02281a70352 0x108c0d2808d091e 0x1400181bf039e))) (q (q (w 0xdb40bc80628023 0xdd418684270852 0xd241f082b50602 0x404583db068a) (w 0xf7c22382e9037e 0xf6c09f80548037 0x12a43a9801b02ee 0x111c3f887130a46)) (q (w 0x1400882e907be 0xd2002c0030002 0x16002808b0002 0x1600280010809) (w 0x14008c001065d 0xe40c48148800b 0x6fc00782950f9e 0xdc07c80010116)))) (q (q (q (w 0x152200dc0050006 0x1f3c1558439045a 0x3e40df800f0366 0x14081801b080a) (w 0xe00880010006 0x600180010131 0xf400a40038ef6 0x166402b80290aea)) (q (w 0xd142ee889f081e 0x22c2e185c90bb6 0x118422a84470002 0x1600085cf0006) (w 0x1600280010875 0x46350851d07c1 0x404580050b81 0x560b98056800b))) (q (q (w 0x15a00dc14100ad 0x4f402b401d828a 0xc60d58056805b 0x15a01bc17100ad) (w 0x74c02b40398372 0x1062198056807b 0x15a024c42100ad 0xabc02b40518a72)) (q (w 0x1663f7805680ab 0x15a02dc36500ad 0x1e9402b405d856e 0x1a62df805680bf) (w 0x15a017c02f00ad 0x8d402b406b8a42 0x18e031805680db 0x15a004c00900ad)))))) (q (q (q (q (q (w 0x20402b406f8546 0x1ce184805680e3 0x15a03ac81b00ad 0xf1402b4077835a) (w 0x2061ec805680f3 0x15a041c7b900ad 0x1f6c02b408583b2 0x2260dd8056810f)) (q (w 0x15a046c28d00ad 0x165c02b408f845e 0x8e01180568127 0x15a04ac55700ad) (w 0xc8c02b4025804a 0x27e2ce8056813b 0x15a055c0fd00ad 0x98c02b40ad8652))) (q (q (w 0x2e608f80568163 0x15a00fc01f00ad 0x59402b40a5814a 0xa601480568177) (w 0x15a05ec12100ad 0xa6c02b40bf905e 0x3e00780568183 0x902026c04d020d)) (q (w 0x17742b780d9071a 0x93c01480ad0b32 0x19c09881510aea 0x1b2014c1cf01f2) (w 0x8c4402822704e6 0x3c10680290bb6 0x1400085c30b9e 0x43fd8003076a)))) (q (q (q (w 0x6000808b0b82 0xe000800d0ef5 0x1623c809d0361 0x3e26f874905b1) (w 0xc441f381810009 0xf74019823902ce 0x4a40cc835c800b 0x123c24684e30986)) (q (w 0xa626d84d709a6 0x7c4141856f0009 0xf740fd86950b06 0x95c0e783f501de) (w 0x107c1078213041a 0x1b6401d80de800b 0x8e408b80050816 0x95c20983dd0052))) (q (q (w 0x1f404b841f00c2 0x7ec0e7820708ae 0x264197851f0ef6 0x19437880030002) (w 0x428f40058002 0x3c09784dc8053 0x1dec0bb8207018a 0x2640e78029065e)) (q (w 0x194002800308ce 0x219400182e90002 0x14009876a800b 0xd14013400f8002) (w 0x9c230807c804f 0x17140fd85db099a 0x2b42af40278b9e 0x17743d1825708de))))) (q (q (q (q (w 0x9c026834504fe 0x7ec2ed84cd0b9e 0x1400985c30b8a 0x1722007c00f0002) (w 0x103c00080050026 0x40098807001e 0x1154002400f800a 0x3e12e8005801e)) (q (w 0x1df2009c3b7014d 0x1154000800d000a 0x118c2e04005801e 0xc0028001001a) (w 0x116400280348003 0x600084550002 0x93402081e705b9 0x2001c0010c4a))) (q (q (w 0x774000400583b6 0x3e1338000801b 0x2013c26d0001 0x34c0004015802a) (w 0xce06880008053 0x201dc0cf0001 0x31c000404d8196 0x186123800080af)) (q (w 0x2032c24b0001 0x93400040678492 0x2660b5800080db 0x201bc0370001) (w 0x9bc00040a783c6 0x30e1218000815b 0x2062c5610001 0x50c00040c78f7e)))) (q (q (q (w 0x10602080008193 0x202ac0550001 0x215c00040cb88a2 0x33e0fa8000819b) (w 0x2068c2ad0001 0x17400040d38fe6 0x17e02f800080bb 0x2034c0690001)) (q (w 0xaa400040d58a8a 0x36644a800081af 0x206ec1e10001 0x7a4000406f80de) (w 0x386177800081bf 0x2039c0730001 0x1d400040db81b6 0x1de03b800080eb))) (q (q (w 0x2073c1c70001 0x20c00040818102 0x21604280008107 0x2075c1fd0001) (w 0x1ec0004087810e 0x3b62d0800080f7 0x2046c08d0001 0x24c000408f811e)) (q (w 0x8e01180008127 0x204ac0950001 0x27c0004025804a 0x3be3128000813f) (w 0x2055c0ab0001 0x7c00040b98172 0x2960528000803f 0x205dc0bb0001)))))))) (q (q (q (q (q (q (w 0x38c00040bd817a 0x286050800081c7 0x972000c0210001 0x9fc0404021802a) (w 0xb2a040c06100da 0x3963b9827901ca 0x14c1c880730129 0x4640ae80e505ae)) (q (w 0x1fc044800b018e 0x38c03780eb01de 0x25613f806880ff 0x36c04e808100fe) (w 0x84378801f07ea 0x34c19c80d880ff 0x144016808f024e 0x29c04482a50232))) (q (q (w 0x7c03f8081001a 0x7e12e80210de2 0x37404283f50179 0x82a010c01501be) (w 0x33c09580250036 0x714068806104f2 0x84014803300d2 0x22c00a806b01c2)) (q (w 0x6e00f86f104ba 0x15200fc03f00a9 0x861fa801f0082 0x8c03980631031) (w 0x42011c01506fa 0x1c4c24785230002 0x841ef807d0142 0x1bc43bd8023006a)))) (q (q (q (w 0x84174832f0036 0x35c04740018036 0x51c02d80550086 0x8401180010212) (w 0x974378801b002a 0x7c3db80e28003 0xb6c00d83f500aa 0x22000c25d0002)) (q (w 0x3341b3803102b2 0x37c0c3400981de 0x6e00a81868023 0x3bc07580e70015) (w 0x462010c001017e 0x1bc005818d0796 0x6c04980eb01de 0xe4024400b8002))) (q (q (w 0x6c000800b0047 0x21c08e400b830e 0x3240008119003a 0x2c00d8065031a) (w 0x9401182a4804b 0x6c0058011001a 0xbc033400b8002 0x226405d82bf011a)) (q (w 0x5404c800b0002 0x19cc29184c6801b 0x1c389867f0b46 0x1e8c01540078986) (w 0x11405580070b8a 0x21cc1e783c91092 0x4ec0ab4011849e 0x1d02012c67f0ce6))))) (q (q (q (q (w 0x167c3b1863f071a 0x9a2015c64d0c9e 0x9402382170f0e 0x912012c0970f2a) (w 0x118414c402d8892 0xbe00a80370002 0x93c015827f0021 0x5401682bf004e)) (q (w 0xbc18e807d0132 0xdc005800105ba 0x1102008c015001a 0x159c1048193015e) (w 0x128c0ea860509ca 0x93c00880270ac6 0xb415f800d00ce 0x264000800b002a))) (q (q (w 0x2e400e80c0801b 0xb415f80050023 0x3404c80010016 0x2ec04d4005802a) (w 0x54002800d81f2 0xf2c02c40058016 0x37c07782a50162 0x14000800b00f2)) (q (w 0x1f4012802a803b 0x16641c184b8804b 0x13fc2e685dd0f46 0x1403640278b8a) (w 0x860028020805f 0x2b401384610049 0x2412782a50156 0xc03c806501de)))) (q (q (q (w 0xbc00080050042 0x74006800b003a 0xe00083b50016 0xc00080330021) (w 0x118400040058036 0x1e54054855c8013 0x3b42b187ff01d2 0x1c403b820d079e)) (q (w 0xc061837d07de 0x400d802d057e 0x2403e84a30132 0x7b2005c015000a) (w 0x1fc404b84a90146 0x10fc2e7400d8ac6 0x110c00684ff08d2 0x360ea84a30326))) (q (q (w 0x14004807d0016 0x1600a8003016e 0x2ec08480570021 0x400d800501f2) (w 0x41da80150006 0x15c026804e800b 0xa4019804e8017 0x46000809f0006)) (q (w 0x3e073800f0761 0x11405580070055 0x241e5807d0062 0x7c127800f004e) (w 0x14011800b0022 0x32a003c0010006 0x2c003807b0796 0x4400f80050002)))))) (q (q (q (q (w 0x61c000809f0006 0x1c04a8002800f 0x94013400b800a 0x20c02e824f0156) (w 0x7c06b807900ea 0x14003800b08c2 0x1c13f80010006 0x1dca008c001013e)) (q (w 0xd9c01e80bb00a6 0x4004807d001a 0x1c0028003016e 0x1c13f800b0022) (w 0x3c098828e800f 0x2fc073809300be 0x292004c0f90002 0x401d8057009a))) (q (q (w 0x1400180090212 0x2ea004c187000e 0x15c028400b80e6 0x24005810904fe) (w 0x14001800701f2 0x42318001076a 0x2194000c00108aa 0x11bc16380128007)) (q (w 0x138c2aa860508da 0x2002c443042e 0xd2c00b400790ce 0x169c26386928013) (w 0x1c4c2c185230032 0x118403e84c30012 0x1dfc20786a30d42 0xc00384550002)))) (q (q (q (w 0x1c4c0d780048013 0x1a5413d80f506c6 0x118422d40058bda 0x1a8c42e86a1000a) (w 0x422a8009081e 0x1c20980030772 0xa002c0010ff6 0x11cc398400988aa)) (q (w 0x86c05a400b8cda 0xaea006c0910696 0x160c089837f018a 0x1f400581cb001a) (w 0x1c0d0819b08c2 0x12c00483730d42 0x1fec00080050006 0x183400040058002))) (q (q (w 0x44328463000a 0x263fd8000800b 0x2e07c80d50295 0x2a006c77f0001) (w 0x3ec0e5837f0f9e 0x1400680ed01f2 0x9ec0594007800e 0x240028001000e)) (w 0x3076a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  intro h55 h59 h72 h79 h95 h97 h103 h112 h123 h126
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2551750 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1364 u31 31) u59 59),(R u63 (R u55 Z2814 55) 63),Z4008⟩,⟨(R Z483 u2 2),(R (R Z1628 u31 31) u64 64),Z3318,(R Z4079 u103 103)⟩,⟨Z783,Z2011,Z3680,Z4162⟩,⟨(R u18 Z1083 18),Z2337,Z3926,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1413,(R (R Z2906 u119 119) u128 128),(R Z4025 u112 112)⟩,⟨Z590,(R u34 (R u1 Z1669 1) 34),Z3451,(R Z4112 u103 103)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2114 u97 97),Z3756,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u55 Z1148 55),Z2511,Z3945,(R u55 Z1148 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1478,Z2965,Z4042⟩,⟨Z632,(R u34 Z1810 34),Z3524,Z4129⟩,⟨Z960,Z2223,Z3813,Z960⟩,⟨(R u72 Z1218 72),(R u55 Z2606 55),(R Z3964 u79 79),(R u72 Z1218 72)⟩⟩,⟨⟨Z406,Z1515,(R u127 (R u123 Z3061 123) 127),Z4060⟩,⟨Z713,(R u34 Z1917 34),Z3613,Z4146⟩,⟨(R u82 Z1007 82),Z2285,Z3866,(R u82 Z1007 82)⟩,⟨Z1274,Z2733,Z3982,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u123 Z1382 123),(R u63 (R u55 Z2821 55) 63),Z4012⟩,⟨Z498,Z1643,Z3327,Z4093⟩,⟨Z793,(R u72 Z2053 72),Z3704,(R Z4166 u126 126)⟩,⟨(R u82 Z1107 82),Z2343,(R Z3931 u112 112),(R u82 Z1107 82)⟩⟩,⟨⟨(R u72 Z172 72),Z1432,(R (R Z2910 u119 119) u128 128),Z4029⟩,⟨Z605,(R u98 Z1735 98),Z3463,Z4116⟩,⟨(R u82 Z902 82),(R u34 Z2135 34),Z3762,(R u82 Z902 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),Z3950,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z318,(R (R Z1496 u95 95) u125 125),Z2971,Z4046⟩,⟨Z651,(R u34 Z1815 34),Z3572,(R Z4133 u112 112)⟩,⟨Z967,Z2231,Z3823,Z967⟩,⟨Z1226,(R u123 Z2629 123),(R (R Z3969 u79 79) u103 103),Z1226⟩⟩,⟨⟨(R u1 Z417 1),Z1528,Z3087,(R Z4064 u126 126)⟩,⟨Z719,(R u98 Z1932 98),Z3618,Z4150⟩,⟨Z1046,(R (R Z2302 u47 47) u61 61),Z3875,Z1046⟩,⟨Z1288,(R (R Z2750 u119 119) u125 125),Z3986,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1398,(R u55 Z2829 55),(R Z4016 u126 126)⟩,⟨Z522,(R (R Z1654 u95 95) u128 128),Z3339,(R Z4104 u103 103)⟩,⟨(R u72 Z817 72),Z2070,Z3719,(R u72 Z817 72)⟩,⟨(R u82 Z1119 82),Z2362,Z3936,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1439,(R (R Z2934 u59 59) u61 61),(R Z4033 u126 126)⟩,⟨Z614,Z1751,Z3489,Z4120⟩,⟨(R u82 Z912 82),(R u98 Z2154 98),Z3767,(R u82 Z912 82)⟩,⟨(R Z1205 u8 8),(R u98 (R u82 Z2577 82) 98),Z3955,(R Z1205 u8 8)⟩⟩,⟨⟨(R u72 Z332 72),Z1501,(R Z3017 u126 126),Z4050⟩,⟨Z663,(R u98 Z1840 98),Z3579,(R Z4137 u112 112)⟩,⟨(R u18 Z974 18),Z2242,Z3837,(R u18 Z974 18)⟩,⟨Z1251,Z2652,(R Z3974 u79 79),Z1251⟩⟩,⟨⟨(R u65 Z440 65),Z1538,(R (R Z3096 u59 59) u64 64),Z4069⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1943 98),Z3633,Z4154⟩,⟨Z1063,(R (R Z2326 u111 111) u125 125),Z3881,Z1063⟩,⟨(R u82 Z1316 82),Z2773,Z3995,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1403,(R u55 Z2863 55),Z4020⟩,⟨(R Z560 u79 79),(R Z1658 u128 128),Z3417,(R Z4108 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2086,Z3735,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1135,(R (R Z2456 u47 47) u64 64),(R Z3940 u79 79),Z1135⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1469 u31 31) u61 61),(R u123 Z2942 123),(R Z4038 u103 103)⟩,⟨Z621,(R (R Z1794 u97 97) u103 103),Z3498,(R Z4124 u112 112)⟩,⟨Z940,(R (R Z2191 u47 47) u59 59),Z3795,Z940⟩,⟨(R u72 Z1214 72),Z2594,Z3959,(R u72 Z1214 72)⟩⟩,⟨⟨(R u72 Z399 72),Z1508,(R u127 (R u123 Z3051 123) 127),Z4055⟩,⟨Z674,Z1898,Z3594,Z4141⟩,⟨(R u82 Z997 82),Z2258,Z3860,(R u82 Z997 82)⟩,⟨Z1262,Z2680,(R Z3978 u79 79),Z1262⟩⟩,⟨⟨(R u65 Z447 65),(R Z1552 u126 126),(R (R Z3199 u61 61) u64 64),Z4075⟩,⟨Z777,(R u55 Z1970 55),Z3641,Z4158⟩,⟨Z1074,Z2331,Z3922,Z1074⟩,⟨(R u82 Z1332 82),(R Z2804 u126 126),(R Z3999 u112 112),(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1366 u31 31) u59 59),(R u63 (R u55 Z2815 55) 63),Z4009⟩,⟨(R Z484 u2 2),(R (R Z1629 u31 31) u64 64),Z3319,Z4081⟩,⟨Z784,Z2013,Z3683,Z4163⟩,⟨(R u18 Z1089 18),Z2339,(R Z3928 u103 103),(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1421,(R (R Z2907 u119 119) u128 128),Z4026⟩,⟨Z594,(R u34 Z1719 34),Z3456,(R (R Z4113 u103 103) u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2122 34),Z3758,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1156,Z2525,Z3946,Z1156⟩⟩,⟨⟨(R u72 Z287 72),Z1481,Z2966,Z4043⟩,⟨Z633,(R u34 Z1811 34),Z3546,Z4130⟩,⟨Z961,Z2226,Z3816,Z961⟩,⟨(R u72 Z1222 72),(R u55 Z2613 55),(R Z3965 u79 79),(R u72 Z1222 72)⟩⟩,⟨⟨(R u1 Z408 1),Z1516,(R u127 (R u123 Z3062 123) 127),Z4061⟩,⟨Z714,(R u34 Z1918 34),Z3614,Z4147⟩,⟨(R u82 Z1009 82),(R (R Z2297 u47 47) u61 61),Z3868,(R u82 Z1009 82)⟩,⟨Z1280,Z2736,Z3983,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1388 u95 95),(R u63 (R u55 Z2823 55) 63),Z4013⟩,⟨Z512,Z1644,Z3328,Z4095⟩,⟨Z796,(R u72 Z2056 72),Z3706,(R Z4167 u126 126)⟩,⟨(R u82 Z1109 82),Z2344,Z3933,(R u82 Z1109 82)⟩⟩,⟨⟨(R u72 Z184 72),Z1433,Z2912,Z4030⟩,⟨Z607,(R u98 Z1739 98),Z3465,Z4117⟩,⟨(R u82 Z903 82),(R u34 Z2137 34),Z3763,(R u82 Z903 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),Z3951,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z320,(R (R Z1497 u95 95) u125 125),Z2972,Z4047⟩,⟨Z652,(R u98 Z1836 98),Z3574,(R Z4134 u112 112)⟩,⟨Z970,Z2233,Z3830,Z970⟩,⟨(R u72 Z1228 72),(R u123 Z2635 123),(R Z3970 u79 79),(R u72 Z1228 72)⟩⟩,⟨⟨(R u1 Z423 1),Z1529,(R (R Z3092 u59 59) u64 64),Z4065⟩,⟨Z720,(R u98 Z1936 98),Z3619,(R Z4151 u126 126)⟩,⟨Z1051,Z2311,Z3876,Z1051⟩,⟨(R u18 Z1293 18),(R (R Z2752 u119 119) u125 125),Z3988,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1399,Z2859,Z4017⟩,⟨Z524,(R (R Z1655 u95 95) u128 128),Z3341,(R (R Z4105 u103 103) u112 112)⟩,⟨(R u72 Z820 72),Z2076,Z3722,(R u72 Z820 72)⟩,⟨(R u82 Z1120 82),Z2364,Z3937,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1444,(R (R Z2935 u59 59) u61 61),Z4034⟩,⟨Z616,Z1753,Z3491,Z4121⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2160 98),Z3773,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1210,(R u98 (R u82 Z2583 82) 98),Z3956,Z1210⟩⟩,⟨⟨(R u72 Z388 72),Z1502,(R u127 (R u123 Z3045 123) 127),Z4051⟩,⟨Z664,Z1852,Z3589,(R Z4138 u112 112)⟩,⟨(R u18 Z981 18),Z2252,Z3854,(R u18 Z981 18)⟩,⟨Z1256,Z2670,(R Z3975 u79 79),Z1256⟩⟩,⟨⟨(R u65 Z441 65),Z1540,(R u123 Z3105 123),(R Z4070 u112 112)⟩,⟨(R (R Z748 u31 31) u47 47),(R u55 Z1961 55),Z3635,Z4155⟩,⟨Z1064,(R (R Z2328 u111 111) u125 125),Z3918,Z1064⟩,⟨(R u82 Z1319 82),Z2776,Z3996,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1404,(R u55 Z2865 55),(R Z4022 u103 103)⟩,⟨Z565,(R u34 (R u1 Z1663 1) 34),Z3432,(R Z4109 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2097,Z3737,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u55 Z1139 55),(R (R Z2458 u47 47) u64 64),Z3942,(R u55 Z1139 55)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1470 u31 31) u61 61),(R u123 Z2952 123),Z4039⟩,⟨Z622,Z1799,Z3500,Z4125⟩,⟨Z948,(R (R Z2193 u47 47) u59 59),Z3799,Z948⟩,⟨Z1215,(R u55 Z2595 55),(R Z3960 u126 126),Z1215⟩⟩,⟨⟨(R u72 Z400 72),Z1509,(R u127 (R u123 Z3055 123) 127),(R Z4056 u112 112)⟩,⟨Z675,(R (R Z1900 u97 97) u103 103),Z3595,Z4142⟩,⟨(R u82 Z998 82),Z2265,Z3861,(R u82 Z998 82)⟩,⟨Z1267,Z2697,(R Z3979 u79 79),Z1267⟩⟩,⟨⟨(R u65 Z449 65),Z1606,(R (R Z3200 u61 61) u64 64),Z4076⟩,⟨Z778,(R u55 Z1974 55),Z3644,Z4159⟩,⟨Z1076,Z2332,Z3923,Z1076⟩,⟨Z1341,(R Z2805 u126 126),(R Z4000 u112 112),Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1367 u31 31) u59 59),(R u63 (R u55 Z2817 55) 63),Z4010⟩,⟨Z486,(R (R Z1630 u31 31) u64 64),Z3321,(R Z4085 u112 112)⟩,⟨Z787,Z2016,Z3684,(R Z4164 u126 126)⟩,⟨(R u18 Z1094 18),Z2341,Z3929,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1425,(R Z2908 u119 119),Z4027⟩,⟨Z599,(R u34 Z1723 34),Z3460,Z4114⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2128 34),Z3759,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2538 u97 97),Z3947,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R Z1494 u95 95),Z2968,Z4044⟩,⟨Z634,(R u34 Z1812 34),Z3553,Z4131⟩,⟨Z962,Z2229,Z3817,Z962⟩,⟨Z1223,Z2624,(R Z3966 u79 79),Z1223⟩⟩,⟨⟨(R u1 Z411 1),Z1521,(R u127 (R u123 Z3063 123) 127),Z4062⟩,⟨Z717,(R u34 Z1922 34),Z3615,Z4148⟩,⟨(R u82 Z1011 82),(R (R Z2299 u47 47) u61 61),Z3873,(R u82 Z1011 82)⟩,⟨Z1283,(R (R Z2747 u119 119) u125 125),Z3984,Z1283⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1394,(R u63 (R u55 Z2824 55) 63),Z4014⟩,⟨Z518,Z1646,Z3333,Z4097⟩,⟨(R u72 Z814 72),Z2064,Z3716,(R u72 Z814 72)⟩,⟨(R u82 Z1113 82),Z2345,Z3934,(R u82 Z1113 82)⟩⟩,⟨⟨(R u72 Z185 72),Z1437,Z2922,Z4031⟩,⟨Z612,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3467,Z4118⟩,⟨(R u82 Z906 82),(R u98 Z2145 98),Z3764,(R u82 Z906 82)⟩,⟨Z1182,(R u34 (R u18 Z2560 18) 34),(R Z3952 u112 112),Z1182⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z1499 u95 95) u125 125),Z2977,Z4048⟩,⟨Z653,(R u98 Z1837 98),Z3575,(R Z4135 u112 112)⟩,⟨(R u18 Z971 18),Z2235,Z3833,(R u18 Z971 18)⟩,⟨Z1235,(R Z2643 u119 119),(R Z3971 u79 79),Z1235⟩⟩,⟨⟨(R u1 Z424 1),Z1532,(R (R Z3093 u59 59) u64 64),(R Z4067 u103 103)⟩,⟨Z723,(R u98 Z1937 98),Z3620,(R Z4152 u126 126)⟩,⟨Z1053,(R (R Z2323 u111 111) u125 125),Z3878,Z1053⟩,⟨(R u18 Z1297 18),Z2753,(R Z3993 u103 103),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1400,(R u55 Z2860 55),Z4018⟩,⟨Z529,(R (R Z1656 u95 95) u128 128),Z3385,(R Z4106 u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2080,Z3724,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1129,Z2448,Z3938,Z1129⟩⟩,⟨⟨(R u1 Z212 1),Z1447,(R (R Z2938 u59 59) u61 61),Z4035⟩,⟨Z617,Z1763,Z3495,Z4122⟩,⟨Z917,Z2170,Z3774,Z917⟩,⟨Z1212,(R u98 (R u82 Z2586 82) 98),Z3957,Z1212⟩⟩,⟨⟨(R u72 Z395 72),Z1503,(R u127 (R u123 Z3049 123) 127),(R Z4053 u103 103)⟩,⟨(R Z666 u79 79),Z1875,Z3591,(R Z4139 u112 112)⟩,⟨(R u18 Z983 18),Z2253,Z3858,(R u18 Z983 18)⟩,⟨Z1259,Z2678,(R Z3976 u79 79),Z1259⟩⟩,⟨⟨(R u65 Z443 65),(R Z1548 u126 126),(R Z3123 u128 128),Z4073⟩,⟨(R (R Z749 u31 31) u47 47),(R u55 Z1964 55),Z3637,Z4156⟩,⟨Z1065,Z2329,(R Z3919 u79 79),Z1065⟩,⟨(R u82 Z1325 82),Z2782,Z3997,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1407,Z2898,Z4023⟩,⟨Z571,(R u34 (R u1 Z1666 1) 34),Z3437,(R Z4110 u103 103)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2103,Z3741,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u55 Z1142 55),(R (R Z2459 u47 47) u64 64),Z3943,(R u55 Z1142 55)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1471 u31 31) u61 61),(R u123 Z2953 123),Z4040⟩,⟨Z628,(R u34 Z1800 34),Z3505,Z4127⟩,⟨Z949,(R (R Z2195 u47 47) u59 59),Z3800,Z949⟩,⟨(R u72 Z1216 72),(R u55 Z2600 55),(R Z3962 u79 79),(R u72 Z1216 72)⟩⟩,⟨⟨(R u72 Z404 72),Z1510,(R u127 (R u123 Z3056 123) 127),Z4057⟩,⟨Z694,(R (R Z1901 u97 97) u103 103),Z3596,Z4144⟩,⟨(R u82 Z999 82),Z2269,Z3863,(R u82 Z999 82)⟩,⟨Z1268,Z2700,(R (R Z3980 u79 79) u126 126),Z1268⟩⟩,⟨⟨(R u65 Z450 65),Z1617,(R (R Z3201 u61 61) u64 64),Z4077⟩,⟨Z780,(R u55 Z1977 55),Z3651,Z4160⟩,⟨(R u18 Z1077 18),Z2333,Z3924,(R u18 Z1077 18)⟩,⟨Z1344,(R u63 (R u55 Z2808 55) 63),Z4005,Z1344⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u123 Z1371 123),(R u63 (R u55 Z2820 55) 63),Z4011⟩,⟨Z497,(R (R Z1631 u31 31) u64 64),Z3325,Z4091⟩,⟨Z790,Z2019,Z3703,Z4165⟩,⟨(R u18 Z1095 18),Z2342,Z3930,(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1426,(R (R Z2909 u119 119) u128 128),Z4028⟩,⟨Z601,(R u34 (R Z1729 u2 2) 34),Z3462,(R Z4115 u112 112)⟩,⟨(R u82 Z901 82),(R u34 Z2131 34),Z3760,(R u82 Z901 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2539 u97 97),(R Z3949 u103 103),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z315,(R (R Z1495 u95 95) u125 125),Z2969,Z4045⟩,⟨Z650,(R u34 Z1813 34),Z3560,(R Z4132 u126 126)⟩,⟨Z966,Z2230,Z3820,Z966⟩,⟨(R u72 Z1225 72),(R u123 Z2628 123),(R Z3967 u79 79),(R u72 Z1225 72)⟩⟩,⟨⟨(R u1 Z414 1),Z1527,Z3071,Z4063⟩,⟨Z718,(R u34 Z1924 34),Z3616,Z4149⟩,⟨Z1023,(R (R Z2300 u47 47) u61 61),Z3874,Z1023⟩,⟨Z1285,(R (R Z2748 u119 119) u125 125),Z3985,Z1285⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1395,(R u63 (R u55 Z2826 55) 63),(R Z4015 u126 126)⟩,⟨Z519,(R Z1653 u95 95),Z3337,(R Z4103 u103 103)⟩,⟨Z815,Z2067,Z3718,Z815⟩,⟨(R u82 Z1115 82),Z2351,Z3935,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z195 1),Z1438,(R (R Z2933 u59 59) u61 61),Z4032⟩,⟨Z613,Z1746,Z3488,Z4119⟩,⟨(R u82 Z907 82),(R u98 Z2148 98),Z3765,(R u82 Z907 82)⟩,⟨Z1187,(R u34 (R u18 Z2561 18) 34),Z3954,Z1187⟩⟩,⟨⟨(R u72 Z329 72),Z1500,Z2978,(R Z4049 u126 126)⟩,⟨Z654,(R u98 Z1839 98),Z3578,(R Z4136 u112 112)⟩,⟨(R u18 Z972 18),Z2240,Z3835,(R u18 Z972 18)⟩,⟨Z1248,Z2647,(R (R Z3972 u79 79) u112 112),Z1248⟩⟩,⟨⟨(R u1 Z426 1),Z1534,(R (R Z3094 u59 59) u64 64),Z4068⟩,⟨Z729,(R u98 Z1942 98),Z3632,Z4153⟩,⟨Z1058,(R (R Z2325 u111 111) u125 125),Z3879,Z1058⟩,⟨(R u18 Z1299 18),Z2755,(R Z3994 u103 103),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1401,(R u55 Z2862 55),Z4019⟩,⟨Z531,(R (R Z1657 u95 95) u128 128),Z3412,(R Z4107 u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2083,Z3733,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u55 Z1133 55),Z2450,(R Z3939 u126 126),(R u55 Z1133 55)⟩⟩,⟨⟨(R u65 Z231 65),Z1453,(R u123 Z2941 123),Z4036⟩,⟨Z618,Z1769,Z3496,(R Z4123 u126 126)⟩,⟨Z934,Z2185,Z3794,Z934⟩,⟨Z1213,(R u98 (R u82 Z2587 82) 98),Z3958,Z1213⟩⟩,⟨⟨(R u72 Z398 72),Z1504,(R u127 (R u123 Z3050 123) 127),Z4054⟩,⟨Z671,Z1886,Z3593,(R (R Z4140 u112 112) u126 126)⟩,⟨(R u18 Z985 18),Z2257,Z3859,(R u18 Z985 18)⟩,⟨Z1260,Z2679,(R Z3977 u79 79),Z1260⟩⟩,⟨⟨(R u65 Z446 65),(R Z1551 u126 126),(R (R Z3198 u61 61) u64 64),Z4074⟩,⟨(R (R Z750 u31 31) u47 47),(R u55 Z1968 55),Z3639,(R Z4157 u126 126)⟩,⟨Z1069,Z2330,Z3921,Z1069⟩,⟨(R u82 Z1328 82),Z2783,Z3998,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1412,Z2901,Z4024⟩,⟨Z588,(R u34 (R u1 Z1668 1) 34),Z3439,(R Z4111 u103 103)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2109,Z3745,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u55 Z1145 55),(R (R Z2460 u47 47) u64 64),Z3944,(R u55 Z1145 55)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1473 u31 31) u61 61),(R Z2963 u125 125),(R Z4041 u112 112)⟩,⟨Z630,(R u34 Z1802 34),Z3521,Z4128⟩,⟨Z950,(R (R Z2196 u47 47) u59 59),Z3810,Z950⟩,⟨Z1217,(R u55 Z2601 55),(R Z3963 u79 79),Z1217⟩⟩,⟨⟨(R u72 Z405 72),Z1513,(R u127 (R u123 Z3057 123) 127),Z4059⟩,⟨Z695,(R u34 Z1916 34),Z3601,Z4145⟩,⟨(R u82 Z1000 82),Z2276,Z3864,(R u82 Z1000 82)⟩,⟨Z1273,Z2732,Z3981,Z1273⟩⟩,⟨⟨(R u65 Z452 65),Z1618,Z3317,(R Z4078 u126 126)⟩,⟨Z781,(R Z1980 u47 47),Z3670,(R Z4161 u126 126)⟩,⟨(R u18 Z1081 18),Z2335,Z3925,(R u18 Z1081 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 (R u55 Z2811 55) 63),Z4006,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
