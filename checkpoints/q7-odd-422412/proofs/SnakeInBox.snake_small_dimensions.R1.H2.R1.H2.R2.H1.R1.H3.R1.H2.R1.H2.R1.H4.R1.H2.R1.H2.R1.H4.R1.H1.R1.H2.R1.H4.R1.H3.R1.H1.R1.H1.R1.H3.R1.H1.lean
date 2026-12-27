import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s1428847 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1572966) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 91277957880799342247591950) (lf 53332287348821) (lf 3178789)) (node (node (lf 82209907429036952849055752) (lf 16912449638) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 66524279021593) (lf 9298167940976408625308) (lf 3514795)) (node (lf 120409073885339) (lf 1728707) (lf 130307900137643) (lf 95667175669776)) (node (lf 123708011454609) (lf 14027415695) (lf 139104664330421) (lf 131951999451166))) (node (node (node (lf 11208417415) (lf 15705071722) (lf 11208417415) (lf 11208417415)) (lf 62125695688721) (lf 1794139) (lf 3309875)) (node (lf 29139004497941) (lf 11584834533905444192282) (lf 123709890896033) (lf 3441003)) (node (lf 121508719763613) (lf 56630687899719) (lf 139104396091627) (lf 10200834072)) (node (lf 1482921) (lf 16174948557) (lf 14020102025498287898684) (lf 15033720928))) (node (node (node (lf 2885804043) (lf 933974) (lf 2885804043) (lf 2885804043)) (lf 1466419) (lf 1810525) (lf 3227973)) (node (lf 10671546503) (lf 68723570745373) (lf 958565) (lf 3391859)) (node (lf 87971601760398) (lf 14564335817) (lf 62129856946281) (lf 10201530392)) (node (lf 3825606697) (lf 63228026216531) (lf 8658067553) (lf 11677646894))) (node (node (node (lf 87420906365063) (lf 131956428636256) (lf 87420906365063) (lf 87420906365063)) (lf 16443154611) (lf 123709890978005) (lf 3424599)) (node (lf 1269787) (lf 4228243487) (lf 62129454243881) (lf 3391869)) (node (lf 123705863954589) (lf 1679437) (lf 64329148555315) (lf 10469965852)) (node (lf 58827831861259) (lf 14832836821) (lf 3547567) (lf 123157785346106)))) (node (node (node (node (lf 1105927) (lf 1572984) (lf 1105927) (lf 1105927)) (lf 97318524510375) (lf 53332287348761) (lf 3309861)) (node (node (lf 114909770817673) (lf 138554169589866) (lf 114909770817673) (lf 114909770817673)) (lf 12953526441) (lf 6376087639) (lf 3309923)) (node (lf 119859250954395) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 9664380944)) (node (lf 319523) (lf 13960265870) (lf 66528306077785) (lf 11677319203))) (node (node (node (lf 13745036271623) (lf 1597554) (lf 13745036271623) (lf 13745036271623)) (lf 97318524493969) (lf 12765570287955625000986) (lf 3359035)) (node (lf 116560313417877) (lf 102816351084699) (lf 123709823844512) (lf 3244397)) (node (lf 18144022454295) (lf 13490512007) (lf 1135039063399416036) (lf 12886147096)) (node (lf 1368103) (lf 16175079633) (lf 139104597409980) (lf 15704809578))) (node (node (node (lf 24740957921293) (lf 14630559834) (lf 24740957921293) (lf 24740957921293)) (lf 11289920812058490978322) (lf 53332555816989) (lf 3211591)) (node (lf 31337759301641) (lf 139101174472891) (lf 2007269) (lf 3178869)) (node (lf 18144022470673) (lf 14564270217) (lf 62129722695729) (lf 95667980976156)) (node (lf 15637749927) (lf 102158438020455122562727954) (lf 3162371) (lf 15369355310))) (node (node (node (lf 10671497359) (lf 1876070) (lf 10671497359) (lf 10671497359)) (lf 16443220149) (lf 139103053766869) (lf 3359067)) (node (lf 50029859676187) (lf 106115557105825) (lf 66528037642281) (lf 3506557)) (node (lf 106113677910161) (lf 7315529805) (lf 1666395641519816754) (lf 95668115193886)) (node (lf 128654538793122) (lf 14832803989) (lf 3490065) (lf 128655343566906)))) (node (node (node (node (lf 4765048839) (lf 14630469699) (lf 4765048839) (lf 4765048839)) (lf 96768768688270) (lf 66526963769429) (lf 3309867)) (node (node (lf 3422724115) (lf 983154) (lf 3422724115) (lf 3422724115)) (lf 106115288604825) (lf 53332555800609) (lf 3424615)) (node (lf 85835946946058649289785356) (lf 1679561) (lf 62129722712141) (lf 9664512016)) (node (lf 1368227) (lf 53331750395921) (lf 13872528070710125068344) (lf 1572899))) (node (node (node (lf 92918464454791) (lf 16913031292) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849681) (lf 121510733373595) (lf 3506491)) (node (lf 17044108140551) (lf 103366643761306) (lf 63229100089443) (lf 3375473)) (node (lf 86441664369572614550798350) (lf 7047028807) (lf 7584211051) (lf 119856968712216)) (node (lf 11745435815) (lf 123709085556881) (lf 1056863) (lf 983075))) (node (node (node (lf 13691486349) (lf 131956025983066) (lf 13691486349) (lf 13691486349)) (lf 3825639475) (lf 68725718605853) (lf 3342667)) (node (lf 84628054252200188107210772) (lf 106115557138589) (lf 61029808365639) (lf 3424633)) (node (lf 53328528793617) (lf 58829979607051) (lf 111225898279995991730552880) (lf 10469687324)) (node (lf 15637881001) (lf 6241820755) (lf 3260675) (lf 11677876270))) (node (node (node (lf 11745222791) (lf 983141) (lf 11745222791) (lf 11745222791)) (lf 1515699) (lf 123709890928797) (lf 3490139)) (node (lf 50029725442059) (lf 106115489988768) (lf 128108407095464) (lf 3441023)) (node (lf 106113677893785) (lf 14832738507) (lf 68727597867123) (lf 13087522846)) (node (lf 7315267629) (lf 52232775721031) (lf 3375389) (lf 138550948364346)))) (node (node (node (node (lf 13355786375) (lf 1876035) (lf 13355786375) (lf 13355786375)) (lf 26941189365777) (lf 66526426767385) (lf 3506479)) (node (lf 3422773267) (lf 32439015923739) (lf 106390194929471084095471648) (lf 3309929)) (node (lf 121506840682651) (lf 1876173) (lf 68727060930637) (lf 9664659472)) (node (lf 434221) (lf 62127843385361) (lf 68727329366109) (lf 1335382))) (node (node (node (lf 900812294115631238) (lf 1876054) (lf 900812294115631238) (lf 900812294115631238)) (lf 132504104607889) (lf 120960977617050) (lf 3350935)) (node (lf 47830836371463) (lf 33539064438813) (lf 1876069) (lf 3482023)) (node (lf 88521357615247) (lf 14027399367) (lf 7449960495) (lf 10201382936)) (node (lf 783718705347707014) (lf 8855446076609772716176) (lf 778303) (lf 102266258800686))) (node (node (node (lf 25839664226311) (lf 15033213024) (lf 25839664226311) (lf 25839664226311)) (lf 7852204085) (lf 53332555702301) (lf 3342675)) (node (lf 7969822190145161576596) (lf 864795044787683484) (lf 13208364209366475784230) (lf 3539321)) (node (lf 53328528744465) (lf 15772262603) (lf 132506990739632) (lf 10469818396)) (node (lf 58827026571307) (lf 14564368595) (lf 3416479) (lf 12482797626))) (node (node (node (lf 26939175854093) (lf 15704342630) (lf 26939175854093) (lf 26939175854093)) (lf 1368215) (lf 139103053717661) (lf 3408225)) (node (lf 50031738740763) (lf 680003) (lf 13355938164705535475786) (lf 83572547584016)) (node (lf 123708011454621) (lf 15906513101) (lf 68727329415221) (lf 10604027934)) (node (lf 26941189349415) (lf 12617996333166656897046) (lf 3440927) (lf 14631305306))))) (node (node (node (node (node (lf 1335431) (lf 15705047146) (lf 1335431) (lf 1335431)) (lf 91277957943850287122169870) (lf 66526426882133) (lf 3195173)) (node (node (lf 97316511015049) (lf 131957099724906) (lf 97316511015049) (lf 97316511015049)) (lf 1405154423310975000) (lf 6510338139) (lf 3539297)) (node (lf 120409073901723) (lf 1859779) (lf 129207851638955) (lf 102264245534736)) (node (lf 7084274890716363292816) (lf 13624729743) (lf 138554908639444) (lf 10604134430))) (node (node (node (lf 13355901063) (lf 16107044931) (lf 13355901063) (lf 13355901063)) (lf 62125695672337) (lf 51133398278219) (lf 3326259)) (node (lf 117108525703317) (lf 103916399648939) (lf 123709622460577) (lf 3457387)) (node (lf 121508719730837) (lf 56630687883271) (lf 132507057873101) (lf 10939990040)) (node (lf 1876137) (lf 14027432081) (lf 139104664527037) (lf 1876003))) (node (node (node (lf 5033385995) (lf 983126) (lf 5033385995) (lf 5033385995)) (lf 63225878454323) (lf 53332555817045) (lf 3293509)) (node (lf 86871620378758) (lf 11658617006051033448476) (lf 1876195) (lf 3424627)) (node (lf 87421510402190) (lf 15638077641) (lf 62129856946257) (lf 138548666662936)) (node (lf 7046897705) (lf 63227757748243) (lf 8658034801) (lf 119858445107246))) (node (node (node (lf 96216999387271) (lf 15033319520) (lf 96216999387271) (lf 96216999387271)) (lf 12685090997) (lf 123709890977997) (lf 3473751)) (node (lf 17044376608787) (lf 1432179320012783646) (lf 66527500755017) (lf 3416479)) (node (lf 88521357598865) (lf 5436448843) (lf 64329148424243) (lf 138548935098396)) (node (lf 90068884532266470469812234) (lf 16443449557) (lf 3383707) (lf 12483076154)))) (node (node (node (node (lf 1543626759) (lf 16913006716) (lf 1543626759) (lf 1543626759)) (lf 97318524510351) (lf 66526426882121) (lf 3326245)) (node (node (lf 114910844690577) (lf 16107061360) (lf 114910844690577) (lf 114910844690577)) (lf 12953526425) (lf 6376087583) (lf 3342691)) (node (lf 1286173) (lf 1646787) (lf 129207784521898) (lf 119856431841296)) (node (lf 352291) (lf 13557612686) (lf 66528306077753) (lf 11678277678))) (node (node (node (lf 22541666230281) (lf 983107) (lf 22541666230281) (lf 22541666230281)) (lf 132503030849705) (lf 12765570287955624935450) (lf 3391803)) (node (lf 1237015) (lf 846779546229620890) (lf 123709823778976) (lf 3309933)) (node (lf 17044242358287) (lf 109964519030918) (lf 1080994218402152652) (lf 10201096216)) (node (lf 56628003282983) (lf 15101206673) (lf 139104597278908) (lf 16107044899))) (node (node (node (lf 42333143965709) (lf 15369715802) (lf 42333143965709) (lf 42333143965709)) (lf 12550840499) (lf 68725718605909) (lf 3342663)) (node (lf 48929945346057) (lf 103916399665309) (lf 61029942616163) (lf 3252619)) (node (lf 53328528793629) (lf 15638012041) (lf 111225898279995991999184976) (lf 102265050841116)) (node (lf 12416589993) (lf 14228807874) (lf 3187075) (lf 11677777966))) (node (node (node (lf 11745239183) (lf 15705350250) (lf 11745239183) (lf 11745239183)) (lf 9002857885867424759956) (lf 139103053766861) (lf 3391835)) (node (lf 32437539397651) (lf 106115288670369) (lf 108807456308923179341512744) (lf 3359103)) (node (lf 123705863954577) (lf 7315628109) (lf 1666395641519685682) (lf 102265185058846)) (node (lf 128655344099490) (lf 52232775721043) (lf 3522833) (lf 131953878499386)))) (node (node (node (node (lf 9597689991) (lf 14631329882) (lf 9597689991) (lf 9597689991)) (lf 96768768655502) (lf 66526426865689) (lf 3359023)) (node (node (lf 1812127763) (lf 16912449650) (lf 1812127763) (lf 1812127763)) (lf 1531963) (lf 53332555735073) (lf 3457383)) (node (lf 85837127537679366701088780) (lf 1745097) (lf 62129722712109) (lf 128652524994576)) (node (lf 1400995) (lf 62127843418129) (lf 13872528070709319761976) (lf 1573027))) (node (node (node (lf 92919001325703) (lf 14630469718) (lf 92919001325703) (lf 92919001325703)) (lf 106114751733905) (lf 120410684874907) (lf 3522875)) (node (lf 47830836387863) (lf 102816283967642) (lf 106993846205060452603936802) (lf 3408241)) (node (lf 86441664369572614550765582) (lf 4899528713) (lf 7584211047) (lf 123155503644696)) (node (lf 96218610196615) (lf 132506252353737) (lf 1056831) (lf 1335416))) (node (node (node (lf 1171471) (lf 14630666330) (lf 1171471) (lf 1171471)) (lf 7852171315) (lf 68725987057749) (lf 3211601)) (node (lf 84628054252200188107210760) (lf 139101174472885) (lf 13208364209916567371846) (lf 3449251)) (node (lf 18143888220177) (lf 12175256454401242972170) (lf 132507057856721) (lf 119857237147676)) (node (lf 15637749897) (lf 6241853525) (lf 3293443) (lf 11677925422))) (node (node (node (lf 11745353871) (lf 1876088) (lf 11745353871) (lf 11745353871)) (lf 1515687) (lf 139103322218701) (lf 3539291)) (node (lf 50031738724379) (lf 106115221553312) (lf 1925227) (lf 3473791)) (node (lf 123705863938201) (lf 15906480331) (lf 66528306159701) (lf 10603905054)) (node (lf 7315365933) (lf 48934106488855) (lf 3522845) (lf 1572931)))) (node (node (node (node (lf 10134610055) (lf 1876163) (lf 10134610055) (lf 10134610055)) (lf 62125695688749) (lf 123709622493337) (lf 3522863)) (node (lf 5570256915) (lf 11584834534455804051498) (lf 106390194929471083827036192) (lf 3342697)) (node (lf 103914386186389) (lf 1876181) (lf 68727060930605) (lf 138548129792016)) (node (lf 10773348927599370633250) (lf 62128917192721) (lf 14020102025498824900700) (lf 14630469667))) (node (node (node (lf 900812294652559497) (lf 835670) (lf 900812294652559497) (lf 900812294652559497)) (lf 864788446912512144) (lf 120960977551514) (lf 3547567)) (node (lf 87421443301511) (lf 68723570860077) (lf 827491) (lf 3506545)) (node (lf 88521357582479) (lf 14564270279) (lf 7449927727) (lf 128653061865496)) (node (lf 1384489) (lf 1728595) (lf 1720445433782452286) (lf 12886327342))) (node (node (node (lf 25840603766799) (lf 15369764960) (lf 25840603766799) (lf 25840603766799)) (lf 12416622771) (lf 68725987057693) (lf 3375445)) (node (lf 7969822186296669536392) (lf 1135011022429913244) (lf 1908841) (lf 3187075)) (node (lf 88521357631641) (lf 129207314784459) (lf 132506990543024) (lf 128653330300956)) (node (lf 32438747488267) (lf 14832804051) (lf 3449251) (lf 13087752250))) (node (node (node (lf 82208726765350394861289480) (lf 16107044966) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 101167016493206) (lf 139103053652125) (lf 3440993)) (node (lf 85232590957988797898440714) (lf 811075) (lf 13355938164705535475754) (lf 85771570872336)) (node (lf 106113677861009) (lf 15906611405) (lf 68727597867093) (lf 15369224222)) (node (lf 26941189316623) (lf 12617996333166656798742) (lf 3473695) (lf 15033958496))))) (node (node (node (node (node (lf 1597575) (lf 16107700336) (lf 1597575) (lf 1597575)) (lf 91277957943850287122137102) (lf 53332287348809) (lf 3227941)) (node (node (lf 97317584773263) (lf 15704408170) (lf 97317584773263) (lf 97317584773263)) (lf 12953526453) (lf 6510338135) (lf 3162467)) (node (lf 102265185861787) (lf 630857) (lf 129758144512202) (lf 12886081552)) (node (lf 8264866511433774596240) (lf 13960298694) (lf 138554908639412) (lf 10604183582))) (node (node (node (lf 13356032135) (lf 16107724912) (lf 13356032135) (lf 13356032135)) (lf 62125695639569) (lf 51133398278171) (lf 3211577)) (node (lf 116558702772373) (lf 103916399648923) (lf 123709823844560) (lf 3506539)) (node (lf 8117414155484147122316) (lf 12027664485213765386246) (lf 139104127639757) (lf 95667712540696)) (node (lf 1876149) (lf 15101206729) (lf 139104127525053) (lf 835619))) (node (node (node (lf 5033517067) (lf 16912449622) (lf 5033517067) (lf 5033517067)) (lf 63225878437907) (lf 53332555817037) (lf 3342661)) (node (lf 1253401) (lf 106115557187765) (lf 1908965) (lf 3473779)) (node (lf 1318945) (lf 14027399305) (lf 62129856913489) (lf 86871887822876)) (node (lf 11879653543) (lf 63228026183699) (lf 8658034785) (lf 123156980039726))) (node (node (node (lf 9731956871) (lf 15033368672) (lf 9731956871) (lf 9731956871)) (lf 16443187381) (lf 139103322218715) (lf 3490135)) (node (lf 17044376608779) (lf 106115557171377) (lf 66527500754985) (lf 3441021)) (node (lf 106113677910169) (lf 7315497035) (lf 63228563054643) (lf 10603487262)) (node (lf 129205167055019) (lf 14564368533) (lf 3244301) (lf 15369453626)))) (node (node (node (node (lf 4764852231) (lf 704579) (lf 4764852231) (lf 4764852231)) (lf 792729753094504590) (lf 48934106505241) (lf 3211559)) (node (node (lf 6493974569610265067656) (lf 16107110512) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12416524441) (lf 6376054815) (lf 3359079)) (node (lf 33537051025421) (lf 1679555) (lf 1941613) (lf 123154966773776)) (node (lf 417827) (lf 1712209) (lf 13872528070710125199448) (lf 12482723875))) (node (node (node (lf 40133852274697) (lf 1597560) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783057) (lf 12765570287405265141786) (lf 3440955)) (node (lf 17044108140563) (lf 103366643826858) (lf 123709555343520) (lf 3211631)) (node (lf 86441664234464075638292494) (lf 1646665) (lf 1135037413930598604) (lf 13087473688)) (node (lf 56628003266567) (lf 16174948497) (lf 139104060407996) (lf 16107462768))) (node (node (node (lf 9887797121270329483274) (lf 14630568026) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 102266662445218) (lf 68725718605901) (lf 3162443)) (node (lf 48932092846103) (lf 139100906021045) (lf 57731273482311) (lf 3375481)) (node (lf 18144022437905) (lf 1663051) (lf 111225898279995991999184944) (lf 12886179868)) (node (lf 11879653513) (lf 1744981) (lf 3195139) (lf 128654538260526))) (node (node (node (lf 96217938911367) (lf 16108003440) (lf 96217938911367) (lf 96217938911367)) (lf 12416606375) (lf 139103053766813) (lf 3440987)) (node (lf 50029725442067) (lf 106115490054320) (lf 108807751488355205353373736) (lf 3383707)) (node (lf 123708011454623) (lf 7315496973) (lf 1666395090623021106) (lf 12886196254)) (node (lf 3288703019) (lf 48934106587207) (lf 3522841) (lf 12483182650)))) (node (node (node (node (lf 10134560903) (lf 15033172035) (lf 10134560903) (lf 10134560903)) (lf 96218677297294) (lf 66526963769417) (lf 3408175)) (node (node (lf 3422740499) (lf 16912449656) (lf 3422740499) (lf 3422740499)) (lf 33539064487963) (lf 106390194929471084095537232) (lf 3178857)) (node (lf 85837127663781805736280076) (lf 1876169) (lf 68726792478797) (lf 131951059927056)) (node (lf 1466531) (lf 62128917192777) (lf 2072701) (lf 1597603))) (node (node (node (lf 92919001391241) (lf 15033172054) (lf 92919001391241) (lf 92919001391241)) (lf 132504104607913) (lf 120960977617098) (lf 3277117)) (node (lf 47830433718279) (lf 1548349) (lf 106994141370980030466244642) (lf 3441009)) (node (lf 86441664369572064459407374) (lf 5973352521) (lf 7584210991) (lf 10201374744)) (node (lf 11342766215) (lf 123709085524113) (lf 909407) (lf 16912449571))) (node (node (node (lf 17043571204107) (lf 14630715482) (lf 17043571204107) (lf 17043571204107)) (lf 4094107701) (lf 53332555767837) (lf 3162451)) (node (lf 6789122479188201341064) (lf 139101174472861) (lf 13208364209916567371814) (lf 3473785)) (node (lf 53328528777241) (lf 12175328511995280900106) (lf 132507057660081) (lf 123155772080156)) (node (lf 8560118009301034123400) (lf 7852499029) (lf 3326211) (lf 138550143057966))) (node (node (node (lf 783713206245908614) (lf 16912449637) (lf 783713206245908614) (lf 783713206245908614)) (lf 1515671) (lf 123709890863261) (lf 3318163)) (node (lf 32437673615371) (lf 581699) (lf 59930565173323) (lf 3506559)) (node (lf 106113677893777) (lf 13758980237) (lf 66528306159669) (lf 119857371365406)) (node (lf 7315234829) (lf 47834326425623) (lf 3359007) (lf 1597632)))) (node (node (node (node (lf 11208351879) (lf 835651) (lf 11208351879) (lf 11208351879)) (lf 26941189333009) (lf 123709622395033) (lf 3162419)) (node (lf 5570453523) (lf 11584834534455804051482) (lf 106390194929469984315408416) (lf 3359083)) (node (lf 121506572230805) (lf 1026937276964864194) (lf 110016382146554406048989228) (lf 85772107743256)) (node (lf 1384611) (lf 12396716473473078755400) (lf 14020102025498824900668) (lf 14631067738))) (node (node (node (lf 2885787659) (lf 15704342614) (lf 2885787659) (lf 2885787659)) (lf 1080961229026295952) (lf 990912328639266970) (lf 3178821)) (node (lf 10671562903) (lf 68723570860061) (lf 860261) (lf 3539313)) (node (lf 87971601793174) (lf 15638012103) (lf 13503521126143666995246) (lf 131951596797976)) (node (lf 3825541159) (lf 63227757764691) (lf 8658067577) (lf 11677491246))) (node (node (node (lf 25840603750411) (lf 15033221216) (lf 25840603750411) (lf 25840603750411)) (lf 12685058227) (lf 68725718556701) (lf 3359063)) (node (lf 7969822190145161576584) (lf 4228341807) (lf 66528037642343) (lf 3219847)) (node (lf 88521357631633) (lf 15772377291) (lf 132506722107568) (lf 131951865233436)) (node (lf 58827831894059) (lf 16443416787) (lf 3482023) (lf 12482953274))) (node (node (node (lf 82209907356971112272592904) (lf 933990) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1515577) (lf 8265136760400524181660) (lf 3473761)) (node (lf 102815008792731) (lf 1630403) (lf 13355938164705535279146) (lf 86871082516496)) (node (lf 123705863905425) (lf 15906480269) (lf 68727597867061) (lf 10604036126)) (node (lf 34637770743847) (lf 12617996332616565440534) (lf 3490079) (lf 1572965))))) (node (node (node (node (node (lf 13020446854) (lf 1572978) (lf 13020446854) (lf 13020446854)) (lf 91277957943849737030778894) (lf 66526963769431) (lf 3260709)) (node (node (lf 114910844559503) (lf 15704457322) (lf 114910844559503) (lf 114910844559503)) (lf 12416622745) (lf 6510338079) (lf 3195235)) (node (lf 119857371906203) (lf 696397) (lf 129758144512170) (lf 13087408144)) (node (lf 8265006124671490523280) (lf 13960298638) (lf 134705476960436) (lf 138549069316126))) (node (node (node (lf 7305658333200028598407) (lf 933955) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783081) (lf 12765570287955625001034) (lf 3326265)) (node (lf 116560313385109) (lf 103916399583387) (lf 1013430876934635680) (lf 3539307)) (node (lf 1302559) (lf 12027736542807803314182) (lf 139104396091597) (lf 102264782405656)) (node (lf 125356406538402) (lf 16174948553) (lf 139104597410012) (lf 1335398))) (node (node (node (lf 15944059559947) (lf 123159932829786) (lf 15944059559947) (lf 15944059559947)) (lf 11289668610479358230546) (lf 68725987057755) (lf 3162439)) (node (lf 31337759301653) (lf 106115557187741) (lf 1941733) (lf 3506547)) (node (lf 18144022470681) (lf 15638143177) (lf 62129722695761) (lf 10940022812)) (node (lf 12416524455) (lf 102157552558725185994768402) (lf 8657969249) (lf 11677769774))) (node (node (node (lf 96217938927759) (lf 138553498501216) (lf 96217938927759) (lf 96217938927759)) (lf 12685058197) (lf 123709890977949) (lf 3539287)) (node (lf 32437673631771) (lf 106115557171361) (lf 66528037642313) (lf 3473789)) (node (lf 123705863954585) (lf 6241787981) (lf 1666395641519816786) (lf 10940039198)) (node (lf 102266259726498) (lf 16443482325) (lf 3375377) (lf 12483084346)))) (node (node (node (node (lf 4764917767) (lf 1597526) (lf 4764917767) (lf 4764917767)) (lf 96768768688294) (lf 66526426882073) (lf 3244331)) (node (node (lf 7674638247921714299016) (lf 138554572243056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106115288703129) (lf 1843297) (lf 3408231)) (node (lf 51131384569877) (lf 1745091) (lf 68727060930667) (lf 15369109520)) (node (lf 811043) (lf 62128917192781) (lf 13872528070710125199416) (lf 12483584058))) (node (node (node (lf 84122371432583) (lf 16912449603) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607919) (lf 121510733439131) (lf 3473723)) (node (lf 47830433718291) (lf 103366643826842) (lf 1013430876934635680) (lf 3285391)) (node (lf 86441664369572614550798358) (lf 5436416071) (lf 1135039063399366860) (lf 10201251864)) (node (lf 10846892702916925472774) (lf 132506252353741) (lf 1056879) (lf 1335410))) (node (node (node (lf 13691388045) (lf 128657491050586) (lf 13691388045) (lf 13691388045)) (lf 1482805) (lf 51133398229021) (lf 3260747)) (node (lf 31337759285257) (lf 139100906021021) (lf 57731273482279) (lf 3408249)) (node (lf 53328528793625) (lf 58829979623499) (lf 111225898279995991998988336) (lf 13087506460)) (node (lf 15637815465) (lf 5973385299) (lf 3227907) (lf 131953073193006))) (node (node (node (lf 10671480967) (lf 1876082) (lf 10671480967) (lf 10671480967)) (lf 12416606359) (lf 139103322218709) (lf 3473755)) (node (lf 32437539397643) (lf 106115490054304) (lf 132506789159081) (lf 3408255)) (node (lf 88521223381137) (lf 14027432139) (lf 2007157) (lf 10603749406)) (node (lf 4094042157) (lf 48934106587159) (lf 3244315) (lf 12483231802)))) (node (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 66526963769369) (lf 3457327)) (node (lf 5570224147) (lf 34638576115755) (lf 106390194929471084095537184) (lf 3211625)) (node (lf 103914654638235) (lf 1745101) (lf 68726792478765) (lf 9664610320)) (node (lf 1859747) (lf 53331750363153) (lf 70926889361469) (lf 704547))) (node (node (node (lf 900803498022609030) (lf 827478) (lf 900803498022609030) (lf 900803498022609030)) (lf 132503030800529) (lf 990912328639266970) (lf 3162431)) (node (lf 47830836371475) (lf 68723570860085) (lf 125359560868002) (lf 3457393)) (node (lf 88521357615255) (lf 7047094345) (lf 7449960551) (lf 15369175064)) (node (lf 11745419399) (lf 132506252353681) (lf 909375) (lf 16912769148))) (node (node (node (lf 25839664226315) (lf 138553095848026) (lf 25839664226315) (lf 25839664226315)) (lf 3825639445) (lf 68725987057741) (lf 3293523)) (node (lf 7969714099905612644488) (lf 139100905971869) (lf 13208364209916567142438) (lf 3506553)) (node (lf 53328528777233) (lf 14698520779) (lf 132506990739664) (lf 15369207836)) (node (lf 1400875) (lf 102762974726248130400632852) (lf 3350935) (lf 12886425658))) (node (node (node (lf 1187857) (lf 16913309820) (lf 1187857) (lf 1187857)) (lf 1466519) (lf 139103322218653) (lf 3375457)) (node (lf 50029859659787) (lf 614467) (lf 59930565173291) (lf 3539327)) (node (lf 123705863938193) (lf 14832771277) (lf 68727329415253) (lf 123155906297886)) (node (lf 1433647) (lf 12617996333166656897094) (lf 3408159) (lf 1572950)))) (node (node (node (node (lf 13355835527) (lf 1597542) (lf 13355835527) (lf 13355835527)) (lf 62125695688745) (lf 119311240331416) (lf 3277107)) (node (lf 15944596496403) (lf 11584834534455803985946) (lf 123709890961569) (lf 3391851)) (node (lf 121508719730843) (lf 1630279) (lf 110016824868412175078228012) (lf 86871619387416)) (node (lf 1482915) (lf 15101206733) (lf 14020102025498824769596) (lf 15033172003))) (node (node (node (lf 1812062219) (lf 16107044950) (lf 1812062219) (lf 1812062219)) (lf 1080969475564830864) (lf 120410617757850) (lf 3195205)) (node (lf 10268893319) (lf 68723570810909) (lf 893029) (lf 3359091)) (node (lf 87971601793166) (lf 13490512009) (lf 1974385) (lf 10201481240)) (node (lf 7046766631) (lf 63227623530515) (lf 8658067569) (lf 13087653934))) (node (node (node (lf 25840603750407) (lf 128657893703776) (lf 25840603750407) (lf 25840603750407)) (lf 12148170901) (lf 68725718491165) (lf 3408215)) (node (lf 7969822190145161560200) (lf 4228341791) (lf 62129454243913) (lf 3375485)) (node (lf 106113677910173) (lf 1053962173263995074) (lf 64329148555347) (lf 10469916700)) (node (lf 58827026554891) (lf 14295916693) (lf 3514795) (lf 119859250413626))) (node (node (node (lf 82209907429036952849072136) (lf 983142) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 66524279119897) (lf 9298154428528259072156) (lf 3490145)) (node (lf 120407194837147) (lf 1663171) (lf 13355938164155175485482) (lf 10939924496)) (node (lf 123708011454617) (lf 14027415751) (lf 112434676557187076642734132) (lf 128653464518686)) (node (lf 91277957943850287122169894) (lf 1777753) (lf 3522847) (lf 1876160))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225e38682210f89 0x226638282210f75 0x226e17a82fb09a5 0x22760c4818f09a9) (w 0xe1a44fc3410639 0x1542450c38b0672 0x14d43e548a39132 0x14ec3e748a590f6)) (q (w 0x80a452c8a50a66 0x1bb434648a780b6 0x17d637685f49153 0x22ae42e84dd10c9) (w 0x1cf2456c4170e71 0x22be4468861082e 0x21721d1c3a3070d 0x1b42456c87f115a))) (q (q (w 0x1b4c35a48b18da6 0x22d62a888b38da2 0x1b3245bc6ed0c25 0x1b4c33d48b98bea) (w 0x126c45ec6d11177 0x1632460c591117f 0x17d433b48c389ba 0x178c37585ba918b)) (q (w 0x232637686ea918f 0x126c465c5bb0cee 0x233e45486cc919b 0x19dc468c6ed0c51) (w 0x21ec1cd871091a7 0x235e1cd86fc91ab 0x1364349c5dd0d25 0x232646486cc91b3)))) (q (q (q (w 0xd7421a48db8b76 0x237e1b7889e91bb 0x1bb435848e18712 0x1544375c6eb11c7) (w 0x177c36b48e58b76 0x23a62f085fe91cf 0x147c32086cb0d51 0x1a042f4451f8612)) (q (w 0x19060f282148bd3 0x1ac2475c8b51185 0x11243ae48ed916e 0x1bd42dd48ef90a2) (w 0x16ec2f086f691e3 0x1ae42fd45ff8bfe 0xc7c1c548f38c2e 0x23de18f838891eb))) (q (q (w 0x1c447cc0bb0281 0xe6c0ac849a91f7 0x23fe16e87ba91fb 0x21ea480c4070fed) (w 0x20ca481c5310a6e 0x211a482c483090a 0x241648288350912 0xe2a483c0f90261)) (q (w 0x137445148e191c2 0x24260ee82029147 0x502485c195000d 0x1b6c30e490d82d6) (w 0x243e19e84f08c3b 0x87e10f84e90a99 0x1532346c8e30d19 0x1374488c5931166))))) (q (q (q (q (w 0x244e29b85bd0a1e 0x50248ac8f30261 0x5cc3fd491782da 0x1194405491982e2) (w 0x155a48dc7f90ff6 0x5fc254491d8a42 0x12ac1ec88de923f 0x248621d84390952)) (q (w 0x248e40582c70fe1 0x1f5a492c28f034d 0x248e49182d5059e 0x249e37086e30cf1) (w 0x4fa494c3a90959 0x1e64003492b80e6 0x20c4003492d901e 0xb543c3492f8f6e))) (q (q (w 0x1a0433f49318eda 0x24d611a82f29267 0x126249bc3b30959 0x24e6243812d118a) (w 0x19a249dc4890ee9 0x24f633b86698dda 0x17dc49fc6e30c55 0x1f8416788669283)) (q (w 0x1f6c3c780069287 0x204c3ce80068f1f 0x251633486de8f3b 0x1fd44a3c793000d) (w 0x1e8440b80069293 0xc242eb86449297 0xe9418e494d8c16 0x12b4239846f129f)))) (q (q (q (w 0x118c4a749518952 0x1bc637885ba929f 0xc74239839f0955 0x254e4a8841d0836) (w 0x2556239846f0639 0x10ea492c2911249 0x185a4abc46b06ae 0x121449646178bba)) (q (w 0x1cc3e249599296 0x1fec24287f692b7 0x257e1cf831c92bb 0x123442249618ffe) (w 0x12343fb49638f0e 0xc0421a49658eda 0x239c2c8496785fe 0x131c26485a691cf))) (q (q (w 0x25ae369866092d3 0x25be1fd896d8bf2 0x1b3432ec6ed0cb9 0x25ce2c883fb12e3) (w 0xc742c383790b4d 0x25de16f876c92eb 0x25e614580bd01a9 0x199230dc5e10c35)) (q (w 0x11ac18e48e791ce 0x25ee32e867688d7 0x17f24bec6e30dc1 0x19fc24c45fd8bbe) (w 0x89c0d345df8bbe 0x20e43cc87c1058a 0x1edc0d3497f8fba 0x25a449047b790ee)))))) (q (q (q (q (q (w 0x260e03982109303 0x26163db82270fa9 0x261e41c8799034d 0x16a24c4c63d0611) (w 0x182a4c5c4c70992 0x1dda2ebc19b0bae 0x25e2305c48d090a 0x40c0a1498d82ca)) (q (w 0x1f8424287dc931f 0x264e081879c9323 0x50a4cac1e5041d 0x8bc176499780e6) (w 0x266e493849c9333 0x197c4cec6e30cd5 0x1e1a4d0c429133f 0x16f440449a38b7a))) (q (q (w 0x269e1d4888e934b 0x21924d4c5c31011 0x1e124d5c5c10b7a 0x21924d6c7770b8a) (w 0x20224d7c5c30b8e 0x2a24d8c7fb0b8a 0x48e13383e90246 0x26ce3b4848d0f81)) (q (w 0xcaa4dac0750711 0x123441c49b785fa 0xdc418e49b98ef6 0x26ee255838505fe) (w 0x20924dec96f0265 0x26ea4dfc81f0a66 0x48c25449c1873e 0xb7c3dc49c381be)))) (q (q (q (w 0xb743b549c58ed2 0x2a24e2c9c505c2 0x4f41f282670236 0xbbc05e89791386) (w 0x1dca4bcc28b02fe 0x122c419493b9276 0x203a49dc93b091a 0x21324e1c771091a)) (q (w 0x1a4e3c87d0782 0xb843dd49c98ee2 0x137426b49cb8eda 0x273e3be8781139b) (w 0x27463c2848d1085 0x13744e7868d0aa1 0x1a363be87810a66 0x273e3c587bf000d))) (q (q (w 0x4761f4811d0151 0x182c41a84870ee5 0x1e0c258877e87d3 0x97e12f80a893a7) (w 0x211a346c68d0f09 0x21fa4eac75501d2 0x6e24ebc85d0b8a 0xd0c27841b98322)) (q (w 0x220a4ecc55b0ab2 0x84a4edc5370a66 0x1d624eec1b1044e 0x277e3f3877d01ce) (w 0x4ca37ac6810de9 0x171444649e18bfe 0xab24d7c9af10c2 0x279616289e38496))))) (q (q (q (q (w 0x279e1a083470ab9 0x1ada4f4c36f0771 0x27ae2a886b78bba 0x27b644185390f9d) (w 0x27b429a85310f99 0x1f0420387d293db 0x219c228884693df 0xde429749f18eaa)) (q (w 0xc5c1dc49f3898e 0x9cc10949f58626 0x1a724fcc21713ef 0x27f636689fb8dda) (w 0x1a4ffc8b30b25 0x2572500c1410176 0x1ccc5008a0382ca 0x1e844328817081e))) (q (q (w 0x2816305848500e6 0x9f442e89f91225 0x12140398865140a 0x9d40a049f98c16) (w 0x9d407f8142940b 0x27dc1178231030e 0x217c4fc8861140a 0x2414242807310ce)) (q (w 0x1cc5028a030c16 0x77414f49f78c16 0x1f843aa89f9857a 0x16e4070810301fe) (w 0x281c13a8142940f 0x15c44314a098c52 0x28242f186cd0b22 0x16c45018733081e)))) (q (q (q (w 0x2194482860b04fa 0x27dc3e2885f10ce 0x27de3058a05090a 0x280e1a683bb087d) (w 0x27dc504c06f12b1 0x1b4c361460b8c16 0x238e471869c93ef 0x283627d8a0b8a9a)) (q (w 0x20d235fc6ed0d7d 0x238c27d46ed8c16 0x2846037892c941f 0x1ac2509c06f000d) (w 0x3fc2404a158d7e 0xc341878967087e 0xb6a50bc2ff0602 0x1b342c94a1984c6))) (q (q (w 0x287647184fc9437 0x176c3724a1f8a9e 0xaf4368c6d10b3e 0x28862b889910b22) (w 0x288e1f4860b1421 0xe22500c1651401 0x131c2964a25871a 0x15742ac83a1144f)) (q (w 0x40c22d8a209453 0x9d40a187511082 0x288c13e85b102be 0xfa430586ed12ba) (w 0x105c1f48a23140a 0x98c15746ed8dda 0x25f43674a0584b6 0x182c376872e9443))))))) (q (q (q (q (q (q (w 0x1bb43cc8a008ddb 0xfa44ae860b142e 0x182c42289051446 0x23d2305c60b1086) (w 0x1b6c2e446ed869a 0x66c00086011447 0x28b62b985909457 0x1e12517c06f1295)) (q (w 0x1b8c3604a318ae2 0x28d635f86cc9467 0x28441f44a378ad2 0x28bc1f44a39890a) (w 0x1b8c3474a399472 0xf9405446c18d82 0x35406e82c507cb 0xd2401c4a3b85de))) (q (q (w 0x28c651887868693 0x28f60d4824104f5 0x17262e585c90001 0x1a2e5c339136d) (w 0x57c09f4a3f8182 0x1a7427d4a4181fe 0x28fc0a1469d8bc6 0xfa450b87991487)) (q (w 0x1aca522ca39120a 0x7ac1084a4792fa 0x1f04117855c9493 0x7741c6883f09b6) (w 0xa7c24e88c30b1a 0x176431486790d9e 0x167c36f86e10bc6 0x210c41d8571082e)))) (q (q (q (w 0x40c4c882bd1082 0x116c0aa8a4501c2 0x2114500872f0ea2 0x16c441a883d0f32) (w 0xfa45208a170b72 0x252a522ca39120a 0x7ac08181430042 0xfa448282130422)) (q (w 0x22ac2a64a4b8f42 0x168437085d90d66 0x85c11788610a1e 0x217c2da85b11496) (w 0x12041e584389497 0xe2c1c4835713ea 0x40c0a1894b0046 0xbb43f08169045e))) (q (q (w 0x219c15a82bd05de 0x293650b8a410eaa 0x27d4527c0230711 0x50c21c83cb1296) (w 0x29463d081eb0206 0x5a41098215045e 0x252c0a1813f0042 0x29560f5821494a7)) (q (w 0x6dc10a4a578042 0x5a41178a5114b3 0x294c0818a570282 0x241452584411296) (w 0x29241f484850f42 0x292c2208a530206 0x1e84433860b149a 0xfa45228485142e))))) (q (q (q (q (w 0x1722524ca39120a 0x66c0888601013e 0x86410e807900ae 0x16e42da81ff040e) (w 0x8760d4827a80f3 0x17642f8861500f2 0x774127825d0bc6 0x1f8416d86290c56)) (q (w 0x3840818a07026e 0x20543cf83e9120a 0x12143aa886710b2 0x15aa03cc145056a) (w 0x1e45214a4b8ae2 0x1f143998a4110be 0x28044a580091492 0x28e44828a170f42))) (q (q (w 0xbcc0b4870d05da 0x291424283e90c16 0x7fc51e856880f3 0x17642ed86150d86) (w 0x1f84315862d03ba 0x15c42588103140e 0x2194431885d0286 0x24142dc85b50182)) (q (w 0x252c03c821707d2 0x29243e2885f10ce 0x182c52284851472 0xe2c2e5838680f3) (w 0x176e37186148b97 0x93413d460b8c56 0x281e1ed84808d87 0x85203cc07912b9)))) (q (q (q (w 0x28e652a81910326 0x28f611a82db05d9 0x7743e94a458342 0x40c21c4a498fde) (w 0x29461d3831c949b 0x14122f0c5e10c65 0xf6c1e5463386ba 0xd74081843f0876)) (q (w 0x1e4482880f0fba 0x27ca529c3e9090a 0xe1c109895d045e 0x79c4968073036e) (w 0x12dc2828a530526 0x285c1ae88390326 0x1e4482848507d2 0xd7425b850a94a7))) (q (q (w 0x121403c88390f32 0x294e1f48a1714a6 0x29560cb84c3096d 0x502468c8d10dbd) (w 0x116c2cd4a5780de 0x294e529890494b7 0x29760eb850d0a0d 0x84a52fc50d0b39)) (q (w 0x29860f389f30aaa 0xe1c2858505004a 0x29541ae806f0716 0x294c3d0881700f2) (w 0xd741c54a63920a 0x142c530850494cb 0x40c531894a94c3 0x298e1f4890514a6)))))) (q (q (q (q (q (w 0xf6c52988170795 0x2414531843f0876 0x1e603c890506ba 0x164a529c35d1209) (w 0x141a531c49d117a 0x15bc2d34a678a42 0x13741cd855094d3 0x27fe4ff855094d7)) (q (w 0x210a536c5210b4d 0xf2a537c865090a 0x29c621f843b08d2 0xe2c1c383290771) (w 0x29c409c800714e7 0x12dc28285210a4a 0x1e440b87a110b6 0x24b253ac16914a6))) (q (q (w 0x1494538813914e6 0x203c25b85050a42 0x12140b488390f32 0x294c03c895d14ea) (w 0x29ce0f3850a94e3 0x284e0c98a130281 0x10d4235c46908d5 0xfa4538890494eb)) (q (w 0x2566011895894e3 0x294c1f481410716 0x294e1f48a0914e2 0x1e02538c3e30b0d) (w 0x9842d54a77845e 0x159c2868a6894f3 0x29ee2b785aa94d3 0x18bc53ec6b90d45)))) (q (q (q (w 0x16b413485a694ff 0x2a0e0e282109503 0x2a1627e8a7f053d 0x1a7a543c50d0b4d) (w 0x29fc27d4a898dc6 0x1f0453fc1dd053e 0xad42868a390962 0x16ac2d380251076)) (q (w 0x40c1ee892d1322 0x10d421d83cb01c2 0x20f441c884108d6 0x294c03c85b90b6a) (w 0xce417e890507d2 0x29fa545c38b070e 0x28e442e87c50962 0x169c01282b50a1a))) (q (q (w 0xf7400389910b56 0x10ec1e580e10206 0x217c2358863086a 0x2a2c24287a110b6) (w 0xe2c1c382fd0672 0x294c03c85b90b6a 0x157253fc90507d2 0x21844ae827b05d6)) (q (w 0xa8426d88ab0482 0x1774347862f09a6 0x13fc34f86a30bb2 0xd342dc85b50962) (w 0x38442e814114fe 0x217c51c87c503ba 0x50c081899114a6 0x94431890507d2))))) (q (q (q (q (w 0x1c18f837f12b2 0x256653f82ff0f42 0xb2429583ad030d 0xf742d585a71286) (w 0x50c21c80bb0796 0x16541498103027e 0x384521418790b6 0x1a8c2ee862f053e)) (q (w 0x8443e281dd09fa 0x14340f5852b0aaa 0x16d42d585a7056a 0xbfc1f480790b72) (w 0x241453f8357069a 0x294c42f885b0f42 0x250e4c889590712 0xbb2545c3dd0795))) (q (q (w 0x69c4ae8a8d8512 0x1e8403c85a30aaa 0x28fc01345a390b6 0x8d42ac81c903a6) (w 0x168c2d681a705b2 0x2a2c21c80ff10b6 0xe240c389430b02 0xd5c3d0800712b2)) (q (w 0xfa44828a7f05fe 0x74e242807914a6 0xc40b482330119 0xd5c02881a705b2) (w 0x1e841f4800710b6 0x23653f82ff120a 0xee4046852b0b59 0x216c189858103a6)))) (q (q (q (w 0x250c545843901fe 0x1c4ac8389030e 0x1e452983570f42 0x241453f82ff090a) (w 0xd5c295408d87d2 0x294c42d890514fe 0x16b4134858683a7 0x23418e83a703a6)) (q (w 0x25641c481871286 0xbfc1f48079000e 0x1e844828a7f06ae 0x236529848510b6) (w 0x290a0c3c3a70711 0x12143d0808d0862 0x29fc17f890507d2 0x74e2aa852a811b))) (q (q (w 0xbfc1f481031485 0x2343cc890514fe 0x1e8625884fe8b47 0x29fc17f8a3f07d1) (w 0x16b24a1c08d0f32 0x13f415a89598a1a 0x18ac2dc85b5053e 0x74c5404a438d3e)) (q (w 0x940d98389034e 0x7743e08a390422 0x1e6441c883d03ae 0xb9c0da86c2951f) (w 0x5043cc82d9130e 0x169c134814301fe 0x177435184fd0a1a 0x16d415a829f0c5e)))))))) (q (q (q (q (q (q (q (w 0x1e640038a8f0b72 0x2414218835705fe 0xfa44a1814301c2 0x23441e85a31322) (w 0x1e453f834d14a6 0x940e983888d87 0x164413e827b05da 0x1cbc5378839082e)) (q (w 0xa84120895d1402 0x13f435185dd0c5e 0x16b42d5850d0ade 0x290c2ec86cf0d86) (w 0x3842188007151e 0x168c4c889430286 0x23441a883d0f32 0x29fc17f834d06ae))) (q (q (w 0x16e42da85b1120a 0x1e61f48a5300f2 0x80a046c5e10535 0x176c34f45a391da) (w 0x16d427f82030bb7 0x14342ab469f8b72 0xbfc180843e8d87 0x195636d86548f33)) (q (w 0x23b61cd84dd14c5 0x1932482c56f0b21 0xd4c31e864d8db6 0x282403c49438612) (w 0x5b409e407987d2 0x253e230894e87d3 0x12924c8c4a9095a 0x1cc4e74a018752)))) (q (q (q (w 0x294e0a08a0980de 0x16aa47cc06f11f1 0xcf40ea4a638592 0x103c2c9433f867e) (w 0x29fe28785a094df 0x2522547c0251291 0x2a4e1c58a9180de 0x1fe44b2835d151e)) (q (w 0x2592547c7f70912 0x940034a939526 0x2a563fa87931526 0x290c2a7850f1015) (w 0x18542f185d90d62 0x22640ee81ff0c26 0x16e42da85b10f76 0xe341d48805036e))) (q (q (w 0x2a3c40181a90712 0x10c40708025069a 0x40c3eb816b152a 0x1fdc24487f90286) (w 0x25944ae80210282 0x290e2d6880a8c27 0x1e4c3fa8613000d 0x50a309c9651522)) (q (w 0x143c2a74a8f8866 0x1a463698690952b 0x1b4e3fa83a512c1 0xc724b0c4630639) (w 0x1cc1c34a9787c2 0x202c2878a1e9533 0x226429582d90b5a 0xea401d88050342))))) (q (q (q (q (w 0xe24013838d074a 0x184c3ff85b50b62 0x1f5c40187bb03ba 0x156c0e784f0943f) (w 0x143c4028a9b8aae 0x177435184fd0a1a 0x16d415e829f0c5e 0x2a1254ec7ff0b72)) (q (w 0x169c2d5850d056a 0x12941f18a9d1016 0x287c194837f063a 0x200c51c87bb03ba) (w 0x1d341ae83570fae 0x1c218810302d6 0x5840b387f901c2 0x259424481430282))) (q (q (w 0x16e42da80790fee 0x184c3c987ff0fea 0x12243fb4a1f869a 0xea42ad4a9d8ff2) (w 0x2a8619d831c953f 0x287e50f8a9112c9 0x2a440a14a939526 0x1fd419480069547)) (q (w 0x133c27d4aa58f26 0x1854351854d03fe 0x178c2ec85dd0d62 0xa7c314862b0c5e) (w 0x16d42d882bd0a1e 0x25822ecc1dd0b72 0x1b8c32f45dd88c2 0x18a644c85d88bc7)))) (q (q (q (w 0xe1a315c40f0b21 0x18be4b28a1f1522 0x200c51c86290f75 0x184c3c9859514c2) (w 0x84a314c7d701c2 0x14ac0d08a73047e 0x202c2d385ab05b2 0x200452a88050c52)) (q (w 0xe7c1d583a907ba 0x3fc3698a910e9a 0x10d421d89650206 0x184c3c987ff0fea) (w 0x184e54e862f143e 0xddc18e84611539 0x1fd431783390c26 0x184e4ae8a930ffe))) (q (q (w 0x28fa314ca6909f1 0x184c317c7930fea 0xe944af461392ca 0x1e4e039838a8da7) (w 0x24b24aec3a90709 0x1a4afc79d0912 0xbc2391c72d0e46 0x18f2396c2f304c6)) (q (w 0x18f618480011446 0xc720cec19d000d 0xddc25449658766 0xc5c20f8a1f895a) (w 0x25340cd4a238622 0x12ac1a084a8929b 0x29861f185a6947f 0x29a63e084890f85)))))) (q (q (q (q (q (w 0x126a19fc33f0655 0x1a0435d4a738736 0x2a761ae83849527 0x1f52553c4650b55) (w 0x2cc0974aa98b56 0x1b8c2fb4aab891a 0x6041d884aa955b 0x16ec4648590955f)) (q (w 0x125a558c5711193 0x267437748cb9196 0x111c2dd84271567 0x34a55ac4830b82) (w 0xa7a55bc02b0502 0x2ae60738aab1282 0x14b255dc2610b0d 0x40c157452d86f6))) (q (q (w 0x13fc14c856c957b 0x2afe11a85588533 0x2b06298850f09f1 0x2b0e1fd897b0935) (w 0x2b1607c82df025d 0x19aa563c17105dd 0x106c18e466b955a 0xebc4b24aad883a)) (q (w 0x25962968556875f 0x109c35186b90cdd 0x9a415646a389fe 0x231424d46b984c2) (w 0x2b26073812e918b 0x22fc2c94acb85be 0x1c7245fc4dd082e 0x10aa566c6f90292)))) (q (q (q (w 0x2a0c10a4acf888e 0xe2400e89b49507 0x10a449e849695a3 0x175431c8650927b) (w 0x1412569c00106aa 0x2a4c33f4ad58a4a 0x137c1ca854a8cff 0x2b5e07f813e9527)) (q (w 0x125a56cc4490e91 0x4ca330c6611176 0x4ba45dc3f912da 0x25bc09748c5918a) (w 0x25be20b849692db 0xbba56dc1c50371 0x1bd43324add85aa 0x1bbc2dd46f58b76))) (q (q (w 0x2b8622d88ca95bf 0x11243ea82cf0e91 0x111c5548ae3888e 0x2b9622388ca9553) (w 0x2b1a554c4411551 0x1b8c3774ae7858e 0x166c371c5bb0dc2 0x2ba632283088ddf)) (q (w 0x178e37085e307f5 0x254a370c6df0b39 0x1a043324aeb82fe 0x2bb601b81d48ccb) (w 0xa84577c5e10ded 0x24941794af18b76 0x2bce0b389ca924b 0x137446188b30a95))))) (q (q (q (q (w 0x2bd63e587cf114a 0x1da257bc38d0a95 0x7c1c24af981d2 0xaf414e4afb870e) (w 0x15740e882f295fb 0xea457d41d1846a 0x23e60b388f895ff 0xcaa580c23505d9)) (q (w 0x1a195c38515f6 0x2c0e3df878b15f6 0x2714582c16d0f75 0x2c2646d88c2960f) (w 0x2c2e1bd83790949 0x16ea586caab0ed1 0x5fc3dd46eb8dd6 0x272c16489c4961f))) (q (q (w 0x2c4e26e84d29623 0x1c0439282391249 0x5140a8814f0f76 0xfe23c5c7c90f16) (w 0x2c5633d892592d6 0x2c5e2a58a470b35 0xcaa58cc01d0711 0xd641954b1b869a)) (q (w 0x2c7e18e86d3163b 0x2c861ad84630869 0xc22591c0f90855 0x5b450f46438c86) (w 0x147e0f8851e943f 0x13b2592c8bd0b19 0x6fe26984d9037e 0x16ea338c6810ce1)))) (q (q (q (w 0x2294584468195de 0x2bca577c7cb0f9e 0x3040a04af382fe 0x2c9e340829c9613) (w 0x1f2c3e788a51625 0x237423087c49653 0x29a63e08a69090a 0xc22595c5a70fa9)) (q (w 0x10a2322c6450a32 0x12b2559c5bb1566 0x2372596c4ab07c2 0xb1c1574b2f88c2) (w 0xdbc2554b3181fa 0x1e45348b1e9667 0x1632534c7bf0f92 0x6044e54b3589b6))) (q (q (w 0x2ce60d484d4966f 0x295259dc97107ed 0x6541264a558606 0x9362648582832b) (w 0x79a2c1c4c90b0d 0x64c0f541e78326 0x7a60c981e883d7 0x243a1e5c3010795)) (q (w 0x13242c24587898a 0xd7e17f835e8b0b 0x237a295c4c70a55 0x131c29748df85fe) (w 0x14a626385288a5f 0x2a2a278c4c509e1 0x1324538490f8602 0x12de0cb84b694e3))))))) (q (q (q (q (q (q (w 0x230a545c4c91575 0x12f427548c38b86 0xd5617b835489d7 0x78a1a9c2f706a5) (w 0x12f427641e38316 0x15fe260857e89db 0x91a124c18d0491 0x6240d74247831a)) (q (w 0x147625f851c835f 0xf1a1e4c2f90791 0xbd419343c785f2 0xc9617a8324864f) (w 0x12d2259c18f0965 0x131c0e944b5831e 0x2aee2458ac483a7 0x23f2562c483159d))) (q (q (w 0x170c10f48fd8b8e 0x29ce2e38a72843f 0x2b4a19fc2fd067d 0x14cc4514acf85ee) (w 0x1d9e3b389c89147 0x2ae24e4c4851585 0x120c5724ab985be 0x231624388c49587)) (q (w 0x270249ec4831279 0x171445f49c18622 0x25d64b48974917f 0x23b2569c14d1575) (w 0x174c00048ed8b8e 0x17562ea80008ba7 0x22e6c5cd0001 0x174400045cf8b9e)))) (q (q (q (w 0x1746300819a8003 0x66a300c6030335 0x181c0cd46038c0a 0x66e304819a8c0b) (w 0xc22171c63705c5 0x196c1eb43098c7e 0x14f6356853c87af 0x16ea303c6f70b75)) (q (w 0x18ec2f545bb8de6 0x17b631d85ec8bd7 0x1a122f9c63b0be5 0x1b6c32346098db6) (w 0xb8e36d82e28c6f 0x173231dc6dd0d0d 0x1b7430045cd8dba 0xc2636e83088c03))) (q (q (w 0x180a2e7c6cb0b9d 0x1abc32746038d96 0x635780008c7f 0x195a302c6af0c09) (w 0x19d42e946478cea 0x190e33a86428ba7 0x189a311c6390c45 0x18e42ea46278c72)) (q (w 0x6460c880068bab 0x1a0cfc19f000d 0x64c0034197832e 0x18e63d380068327) (w 0x1a327c7af000d 0x1d1c00346578f5a 0x19d63d980068cb7 0x1a342c7a9000d))))) (q (q (q (q (w 0xc0d340078dfe 0x69e3ca81a68007 0x12d2259c2fb0965 0x12ec25944b585f6) (w 0x12d625d84b48967 0x12da343c1c90b0d 0xf7454544b78606 0x65e18181968d5b)) (q (w 0x74a0d3c81b034d 0x207c31c41d386f2 0x193e414864e8c73 0x196a32bc8250cad) (w 0x20b433a465b8e9e 0x1a1641086848ceb 0x87a003c707000d 0xb744fc421f8a6a))) (q (q (w 0x1b2e2e188a28d5f 0x2b0a36dc1471571 0xc644e046dd8b82 0x102c20186428de7) (w 0x1bfe18f83848def 0x273a383cb3b1185 0x289c54d47478182 0x1e9e0798afc8f2b)) (q (w 0x1eea3d4c0031215 0x110425547ad82f2 0x1ece19a894c8f5f 0x253240dca211185) (w 0x1882271c4e309ca 0x41c15744e58c8e 0x207e0f482b28c8f 0x1882410c6eb0a9d)))) (q (q (q (w 0x59c20f48a38ba6 0x27e61648aa69383 0xcaa545cb050ed1 0x298c3ea4ab986ae) (w 0x2b962938a9a9587 0x1da257ec0e1027d 0xd7c1c24b3b8262 0x2cde0b58b36967b)) (q (w 0x16ea59fca270aad 0x1f3c4f68ac114fa 0x10d43e14b418f9a 0x2e405b85d49687) (w 0x267456f4b458266 0xec40bb84aa968f 0x291c2ce4b4988ea 0x2d363d684aa9697))) (q (q (w 0xa3c5a7c003139d 0x2d463e482ef0522 0x1d245a9c0e91555 0x5140bf81790e4a) (w 0x2d5e504876896ab 0x24962fc840f1249 0x20825acc2c90b59 0xeec21c48218a1e)) (q (w 0x2aac5adc3f901c2 0x2d7e1d484aa96bb 0x4be47885fd025d 0x167c10b82b505e1) (w 0x19a435b86df0aa2 0x2bf4215466f8cde 0x2bf6282834d0702 0x1f0c57e8af90855)))))) (q (q (q (q (q (w 0x19bc5348505069a 0x11c43a483db13e6 0x143c3e684a114aa 0x11841c688a5162e) (w 0x11bc3ea87cf0882 0x1eec3df87c9063a 0x1f442b887cf09ba 0x1f2418e846f0faa)) (q (w 0x1c92237c7cb0f7e 0xea4237466f8516 0x25f4347446f8fa6 0x2be6286859a94d3) (w 0xfe257ec9450851 0x2cc5b0c429133e 0x1f045b1c3c1081e 0x5fc3b4872501d2))) (q (q (w 0x1d2425687d102da 0x110423087c308e2 0x1f2418e83e10fa6 0x2d963dd846f0f7e) (w 0x2d942458a8b0959 0x11843e183e108de 0x11be3df87c9063a 0x1f025b2c6df0b3d)) (q (w 0x19ac2144b678782 0x1da439280e91556 0x2da60a2816d02fe 0x167a5b5c50d0ab5) (w 0x2db615e80f315fa 0x109c2b384f50b35 0x2c3c39244f592fa 0x2da43dd4b6f881e)))) (q (q (q (w 0x2dc61af832a96d3 0x167c3d385630851 0x2dce0748b628ac7 0x2d3a5bac0b3025d) (w 0xbc42d582650396 0x1f244e58b1105de 0x2de635b86ca96ef 0x14125bdc3dd0b55)) (q (w 0x9f41764b7d8a5e 0x15442c98b11042e 0x114435b86cd0faa 0xfe45b186630cba) (w 0x5b43b480b301d2 0x1d245798725081e 0x13743dd83c10f5a 0x5b45aa876896ff))) (q (q (w 0x1f2c5bf87c09703 0x2cc4924b7f8b6e 0x5b43b483c116aa 0x1f04492c17f0e4a) (w 0xe345bf87bb16ab 0x1f4c23784a50952 0x2bd25bfc7cf0fa2 0x6425c1c5710a1e)) (q (w 0x245c3b44b85803a 0xfe41c080ab0166 0x1b343e6865d0a0a 0x1f2c57a88c30a1e) (w 0x16542b889f3096e 0x2e1e1c687cf0f92 0x2ac1a68a130a15 0x197433483f9085a))))) (q (q (q (q (w 0x3cc26e854b0d62 0x12dc3a487b90f96 0x14ac16a82c90a1a 0x1f545bb85ab0b4e) (w 0x1f3c3e487bf170e 0x1eec2db838d0782 0x25405a8a2a96ef 0xfe4274804503da)) (q (w 0x152c14f829d085a 0x24fc4ce86650a9e 0x231c56f88f10d62 0x1d243dc80f3114a) (w 0x1ef43e382d50592 0x1f542ba87cf0f12 0xad41e08aef0ae2 0x16ac2d3850d0f76))) (q (q (w 0x2ddc57785710faa 0x1f4c2378b2d071a 0x106c39283e307fe 0x1f2418e8b7f0f82) (w 0x2b0a5bbc7d10f7e 0x1da40748b6308a2 0x1b442c84ac382da 0x2c1c56187ba8da3)) (q (w 0x1eea561c7ad0e92 0x2ddc5618b87924a 0x106c1f187c10e4a 0x1efc3e4831d16fe) (w 0x2b0e3e887d308de 0x103c059814d1175 0x2dfe2378a0096ef 0x2e26561846f16bd)))) (q (q (q (w 0x1d243b4845116e5 0x1c943dd817902da 0x190c3554b7395e6 0x2dc2355c1f30a3a) (w 0x2dcc3ea85a70a42 0xf8c21087d108de 0xc745bf87c10946 0x159a5b8c7bf0f92)) (q (w 0x2e1a5b9c3f709a2 0x2b0c5c487c116e2 0x1f3a561c7d10fa6 0x143457a4b719706) (w 0x2c4455385ad0ade 0x1f340818b710faa 0x2dfe1c688dd0872 0x2bd43e6850d0c65))) (q (q (w 0x1f242b884b716e2 0x2bcc392840f071a 0x18ce1ae843a896f 0x169c58881030a56) (w 0xf7425b87d5154e 0x12943e0840f16fe 0x12a45838af30e4a 0x1efc3e4831d0fa2)) (q (w 0x2dc43e644b788de 0x50257ac38d11ba 0x2cbc295406180c2 0x12ac57a87d50b4e) (w 0xf641f183ff0fa2 0x1efc3e4831d096e 0x27f45604af588de 0x27f62b884b11186))))))))) (q (q (q (q (q (q (q (q (w 0x1f4446e87cd0f96 0x10d41a687cf0fa6 0x2dc44fc87d496e3 0xf8c3dd8af5160e) (w 0xc7425b83ff07b2 0x1f4c23787bf0f92 0x23da25bcac30f86 0x4b447bc3fb00a6)) (q (w 0x1a9c35088e912d6 0x1f3428684b109f2 0x1da405988dd1536 0x2d7c0a284a302da) (w 0x1c941a680e10f76 0x106c3e084350872 0x1f2c50083ff07b2 0x1f2418e85b7096e))) (q (q (w 0x1f0c3e8846f0f7e 0x2aac54544b79586 0x181c4748b0f0e4a 0x10e446e80e113da) (w 0x27b437849f9828a 0x2aac070843b06ba 0xfe4333896b11d2 0x2c3c3928a8b0166)) (q (w 0x1f045b789f90776 0x27e623784a9028a 0x1f4a545c4331605 0x12dc56187c313f2) (w 0x2bba4fcc46f1402 0x51c0974af58ae2 0xe342554b0f8166 0x2dc60a68aaa96df)))) (q (q (q (w 0x2dc43b48747122d 0x12ac1d583810e02 0x27b430387bb11d2 0x10d421c80e111ba) (w 0x23a40b68b0c8e8f 0x23744f686070f76 0x10e40708747028a 0x2c3629b87ca8e8f)) (q (w 0x5b43a48769161e 0x12ac3e687bb02f2 0x3843a383a911ba 0x106c3e084390e4a) (w 0x1f0c25b89f907b2 0x1efc3e4831d1586 0x30448b446f88de 0x273c50489b30f76))) (q (q (w 0x2db2237c46f1366 0x14644a644b788a2 0x85c2a847478a36 0x27e613e858b05e6) (w 0x164a561c23d05e5 0x27e635886cd13f2 0x1632587c32115d1 0xbba4fcc6cd13f2)) (q (w 0x192c1934b6d856a 0x14ac2d34b7f8baa 0x2e261ae8b7c9707 0x158e22880f30ac5) (w 0x2e2e07484510851 0x2cae2b785711655 0x160a5c6c2690b59 0xa2c563426984d2))))) (q (q (q (q (w 0x8f25c8c2c7171f 0x25e414582f3039a 0x2e5626d85569727 0x9a62d382690b59) (w 0x2e5e0bc81611395 0x2d3a5ccc28b05dd 0x2b8c2d64b4f8f92 0x70c2754ae38882)) (q (w 0x2e6e25884f889d7 0xc725cec5d50c95 0x2d3a23cc47908f6 0x11ee16982f30522) (w 0x9a4530c3e114c1 0xa6614c842c973f 0x13a42a881c10b1d 0x2e8e287859a9743))) (q (q (w 0x14725d2cb510f75 0x136c361451d8d52 0x1e2e3c587688d53 0xb545d3c23905e1) (w 0x5543dd87010e92 0x15a25d4c14502b2 0xa3c5a74bab8966 0xce42ab4bad8522)) (q (w 0xd0c2ac4baf867a 0x8e42ae43438ab6 0x1c9405987689763 0x2ece1778ac702be) (w 0xfdc1fd80970791 0x8e423d8b50812f 0x5140ab87bb0e02 0x9a21e4cba90e4a)))) (q (q (q (w 0x164223dc5a707ba 0x2d3a275c58d09d6 0xbbc17982d30466 0x55c3dd8701176b) (w 0xb545d94bb7828a 0x159c04e83c69767 0xd6c2824bb98ad2 0x19bc3dd4bbb8a46)) (q (w 0x147a337c155176e 0x13742a5855106d6 0x147e2eb869a86d7 0x1a6e2cf8927092d) (w 0x16325d1c5711745 0xb241584bb792e2 0x2c5658a8496977b 0x24725dfc101055d))) (q (q (w 0x2c825e0c341068e 0x12aa590c3170796 0x2cc4f04bc3875e 0x12b41ff8af4978b) (w 0x103c57a4bc78faa 0x2f1c3dd817f0e4a 0x48c06f4bc78faa 0x12cc2b3412385de)) (q (w 0x2f2e05480de9793 0x14ba5e6c23905e5 0x23c25e7c50506f6 0x166427c45df8bbe) (w 0x10ec1dd834d0ace 0x116c3a480ff0872 0x2f4e49385a097a3 0x2f5622d82bd0932)))))) (q (q (q (q (q (w 0x18a25ebc053027d 0x10e421d83bb069a 0x2f6629185048c53 0x227e1f08377113d) (w 0x4ca5edc3cb0869 0x2b5203fc07f0196 0x2cc4e440cb86b6 0x27dc2b349c9829e)) (q (w 0xc5c2374ad58de2 0xb5c5a74bdd8626 0x7841e285d485af 0x2b8c57487b90532) (w 0x1ef43e384450886 0x13e428684ff0f12 0xa661c6855c83c3 0x16a25efc9f70de1))) (q (q (w 0x24cc24d4be18a1a 0x2f961bb831c97c7 0x12542cd838d0d85 0x1b0e22386770dbe) (w 0x12d625a86090ba1 0x158a37fc34d0dfd 0x1bfc2134563857a 0x2f9e32e866907ee)) (q (w 0x2e245e7831717b5 0x23741ec8bda97d3 0x38409e876897d7 0xfe421480ab0252) (w 0x2fb60a286650ce2 0x1c0407f8069027d 0x5540ac87690e92 0x250a5f7c145029e)))) (q (q (q (w 0xcec1954943808a 0xf6446e4bf1870a 0x23c45f688ca97e7 0x14c5048b3a97db) (w 0x2fd61ab8bda9677 0xc9a5f6c3c117d9 0x1754567864b060a 0x10a400780430126)) (q (w 0xc161fc83f7084e 0xd52325c065139d 0x1412326c9890c9a 0x94c2bf4bf794aa) (w 0x23722bfc5670ada 0xe1a5fcc3e707ba 0xc5c5fa4bfb8c96 0xe6c0ab849897fb))) (q (q (w 0x4c40728b4497ff 0xe6c5fd87009803 0x2fa61ae8be897f7 0xc9a601c67f0a9d) (w 0xc9e1fc83f7001e 0x15c42c685410b35 0xc7429282688a83 0xc161e083048a4b)) (q (w 0x1b0e3668b350d85 0x1b0c32e86bf16e5 0x2f2259ac3c10ae2 0x1b0c29e86bf0c76) (w 0xf0429f8571166a 0x2cd61a68bf68a7b 0x15025b9c3e117e5 0x19ec463897d1162))))) (q (q (q (q (w 0x150624a86770cf2 0x10ea5e4c35917b1 0x2f661ae88dd1516 0x3841fb8b3b11e9) (w 0xd7446e843b0776 0x167c15a8ba491eb 0x2fce2b8859e974b 0x13ea602c8bd092d)) (q (w 0x66c289854d03da 0x164c26a8643037a 0xe541c785730aea 0x1f1c3e78aef09ba) (w 0x1ac425887890f7a 0x1bc434888c70d9a 0x1f2c29b8adf1512 0x1926184864883db))) (q (q (w 0x1f52577c2d3169d 0x5ec5da4af995f2 0xd741c68bfa976b 0x2fb433b87c3092a) (w 0x28842c64bed918e 0x150c2a2859b17f7 0x2f9a2a0c5710a82 0x22945f64c078782)) (q (w 0x27bc3e087d10f9e 0x2be42ab4bed8f8a 0x16341c684db123a 0x19dc36686df092a) (w 0x14341ae8bf695f3 0x13cc29e859b0f86 0x14f63e8867912fa 0x30262358bf914d9)))) (q (q (q (w 0xf0418284cb0acd 0xe9c18e8c090f86 0x14f43ea891d0742 0x19ec458858d09b6) (w 0x1e243de87c90f7e 0x1afc334865d09e6 0x1e2a29ec7d115f2 0xc7c1fd80ab14a6)) (q (w 0x5143e1835d070a 0x125c24a838d180e 0x2be432e88c70a7a 0x2cd4213453d8fa2) (w 0x2c0a3c5c6690782 0x1f0c1ae846b074e 0x1f243df86770f16 0x1d223c5c5210fa2))) (q (q (w 0x156c0e782d70792 0x125c24a838d123a 0x148453685a90f16 0x14f42b785710faa) (w 0x1f043e887d317da 0x2ed216bc7c513de 0x7b424a43c9975a 0x1f344f688c70cee)) (q (w 0x19dc58688c683db 0x1e2e0a28ba48a7b 0x136c59f896517f9 0x1e2c37288b10b1a) (w 0x15c43e48bef0e4a 0x1b0a3c5c7d10faa 0x1e2c3e183c117ce 0x14f424b8495071a))))))) (q (q (q (q (q (q (w 0x7b43e687d50ae2 0x2bba361c7d10f82 0x14f43e641d183a2 0x1eec0e88b508a7b) (w 0x5145d4838d0e4a 0x1b0c29e8497092a 0x1f4c3e882d703da 0x1f2a0e8c7c513de)) (q (w 0xd341c341ed9186 0x14f60ba82ee85af 0xe8a361c371152d 0xdcc2ab43a386b2) (w 0x29461d08a508f17 0x2c72529c235169d 0x2642e44a978622 0x2f04530831c95f3))) (q (q (w 0xdcc5134b1d8a42 0x1e2e3c58b3e966b 0xe2a59acb351535 0xb545a84ba5869a) (w 0x5140ab87bb0e92 0xc125a8cba90e4a 0x125c33b865d0cd2 0x2ea62868504860b)) (q (w 0x24125d6c61f048d 0x2a4c4a1490584fa 0x2d0454486b709f6 0x1f1c2588adf0b76) (w 0x1f3c28789ed0f7a 0x136c59f49438f9a 0xe1c18f835709a6 0x29545f44a938712)))) (q (q (q (w 0x2d044a187ca9683 0x1f0c22b8453176b 0x1f443e281d1088e 0x197447a4be78faa) (w 0x126c341867711d2 0x11045ec838d0f8a 0x1f044f788f583a2 0x1f140e884470f86)) (q (w 0x172419b898897db 0x2e41fa804109a6 0x10e4070812f0262 0x15a42b3809d0776) (w 0xd3427f84f90b32 0x1a4424d838d1606 0x19dc2fe8a891466 0x231c4788adf0de2))) (q (q (w 0x1f1c3e584b10a6e 0x114c22087890f7a 0x74422387c308ae 0x2fb43e087cd0f8a) (w 0x2be2020c7d10faa 0x15b44f0812f007e 0x6fc1f683f30646 0x2b7c3788a330d22)) (q (w 0x1a643e584b10a6e 0x101c20289890c86 0x2fb43e687c10082 0x1ef43e38be70a7e) (w 0x74422b84530f12 0x1063ea87d10f8a 0x2b7c5448a3317a1 0xd743e684b10a6e))))) (q (q (q (q (w 0x116c3a480ff0876 0x74422387c30882 0x1043b487cb0f8a 0x141a020c7d50fa2) (w 0x148457181bf83ce 0x2b8e592849a8d33 0x1b1a57cc39509ce 0x192c1c44b038cca)) (q (w 0xfdc1c68701063e 0x19dc332849b14e6 0x1f3c45288c711e2 0x7440208a550d32) (w 0x1f443e083c10f8a 0x149c1344b258f86 0xd442ea4bd1862e 0xc8404a8ae903c2))) (q (q (w 0xfe41fb856d001e 0x19943388a891466 0x14dc25888f115be 0x1f1c59287cd0f96) (w 0x111402087890f7a 0xf043e281d10886 0x27bc3e187d10f82 0x38459d41e18f8a)) (q (w 0x151c2ab87ce8887 0x143418f84d309b6 0x110c27c838d0712 0x17f454486910936) (w 0x23c456f86f10cee 0x1f3429b84b1118e 0x10d421c88dd069a 0x7840e884410f8a)))) (q (q (q (w 0x2a2a221c7d10f96 0x28cc24d8629071a 0x231c56f86771512 0x11163e685370962) (w 0x11140f088f50f81 0x74422087c50886 0x1f443e581e10082 0x7861bc831c8083)) (q (w 0x1041bcc9ef0f89 0x110e18b852a8083 0xd5c4ab8a8b0869 0x29cc33f8550888b) (w 0xca41c448f58736 0x1da45048a409517 0x2a4a592c1510f76 0x14dc37886910c96))) (q (q (w 0x1f343e589430962 0x115c229844117b2 0x1d2459287010fa2 0x1f5422387c308b6) (w 0x250e3e2804103a2 0x1c044a183ad1769 0x115c2298041164a 0x116c3a484470f86)) (q (w 0x1f443e281d10faa 0x2a4e59287009287 0x10b2592c3c107f1 0x2cee1c3834d16ce) (w 0x1f045dac3c107ed 0x15425f3c389063e 0x30263e98bed89ba 0x1eec16a82f1042e)))))) (q (q (q (q (q (w 0x1f2c45288c70d62 0x250c0208493028a 0x7443e184490e92 0x1f32249c7cf0f8a) (w 0x1f2c52a85370d32 0x12445f3896b0de2 0x1f0c24983ad0fa2 0x1f1402081d11286)) (q (w 0x124c5a887010c96 0x7464a187c50082 0x2fbc39283c90f75 0x1f14020894303a2) (w 0x74433787491526 0x1064a180410f8a 0x267421383c10fa1 0x1da405981330bee))) (q (q (w 0x2bd43e841d18f82 0xd1c3e987bb1762 0x12b45a483ff08de 0x1efc3e48bdd0da6) (w 0xf2602081770faa 0x124605983c11175 0x1045ee86d31699 0x742249c7bf0f92)) (q (w 0x1c943e184411412 0xe240298467155a 0x12b419d8385069a 0x1b4c249847508de) (w 0x1efc3e4804117ba 0x7440a68b5683a3 0x2ab419d87250712 0x1f245ee86d3095a)))) (q (q (q (w 0x11bc1e487010f7e 0x1eb4020849308ea 0x2e2c5ab41d18082 0xf045da865f133a) (w 0xdc418f83870f82 0x12ac1ff847f0de6 0x1045ee86d3095a 0x1f543e187bf0f92)) (q (w 0x2da21e4c1d10e92 0x124e02087c10782 0x1d243ea87c308a2 0x1f4a0e8c3c903a2) (w 0x1045ee86d3178e 0xf263e087bf0f92 0x1f541ff8af50fa5 0xcec54e8b3e8c97))) (q (q (w 0x2f74369846f068e 0x2ae2337c7bf0f92 0x192c33786998622 0x1f240208bdd0da6) (w 0x1d2325c1d10f7e 0xcf42ae8085160a 0xd7457d8385070e 0x1efc3e48bdd0da6)) (q (w 0x159c1f6858c8cdf 0x1a444fb88b109a6 0x136c29b84b10de2 0x19bc3e689650f96) (w 0xf243e087d30ae2 0x12b4252846308de 0x2f7436981d10c96 0x1f543df87c90082))))) (q (q (q (q (w 0x255429241d18fa2 0x1f4c5c384aa8793 0x1045ee86d30f82 0x2b7a1f6c7bf0f92) (w 0x1104213899d114a 0xe141e0834d07da 0x1b4c1e4833b0f82 0x7443df87c917ba)) (q (w 0x2cea1e4c7d10082 0x1f240208bdd0da6 0x270425543ed8f7e 0x2f7436981d112aa) (w 0x149602087bf0f92 0x3a4098805307d9 0x1eb43a485250ed2 0x1b4c4aa84ab028a))) (q (q (w 0x7443df87c917ba 0x19c430388e90082 0xcec59e43ed91e2 0x27b41f683110a4b) (w 0x1045ee86d30792 0x1f443e187bf0f92 0x24940be823a8793 0x155c0e787c1083e)) (q (w 0x255429384ab0ab6 0x1f245ee86d308de 0x1f4c02081d10f7e 0x2f0459e43ed8fa2) (w 0xfb4325c3110676 0x1045ee86d30792 0x1f0c0e887bf0f92 0x12b424987c28793)))) (q (q (q (w 0x11dc3a487d10882 0x2f7436983c9094a 0x74402087bf0f92 0x2cc58689e08793) (w 0x2f643e681450ed2 0x14c55687250f82 0x1114237833b0712 0xf2423284ab094a)) (q (w 0x1f245ee86d303a2 0x12ac58280410f7e 0x1b4c0e883c908ca 0x1043df87c917ba) (w 0x74657782ee8083 0x1f4a1e4c5e1053d 0xe1a1f6c0410b8a 0x1f4a03acafb00ea))) (q (q (w 0x124e02087d50b7a 0x12ac3e18b550fa1 0x1eec2e187cf0752 0xfb43e280410fa6) (w 0x1f3c1d4864b12aa 0x1f243df87d30b86 0x124c1f687c50082 0x10ac37f83fa8cdf)) (q (w 0x17dc2fc899d12d6 0x1f042078b810166 0x5b4392876901d2 0x1d243e987bb02fe) (w 0x1f0c252844108ee 0x124c3e4866f12a2 0x124e1f687c50f7e 0xea43e785c30fa5)))))))) (q (q (q (q (q (q (q (w 0xfb43e280410926 0x10e4164810487db 0xc741f183d9154e 0x1114255817902da) (w 0x1f243df84650752 0x124e0828438888b 0x2a9c0f4890f0d72 0x279c11a82e9169e)) (q (w 0x2f640b68179088a 0x1f3c23283a90956 0x170c3e287d50f76 0x1043e985c50b7a) (w 0x1194500444587da 0x1f143ea87cf0cdf 0x1f4c2e285bd0b86 0x10602083ed088a))) (q (q (w 0xfb60af82c71389 0x111622d8bd3092d 0x1f4235cc2c5169d 0x300c53946f38ae2) (w 0x116c34d46ff8736 0x116c0ab869a8f5b 0x22ee160894c8d37 0xe3c1ca84e90af6)) (q (w 0x153c2a6859b0b42 0x19f433c86b712fa 0x2d3c22d824f092e 0x1c0411981750e92) (w 0x1e243de87c70dfe 0x85c02085b70b66 0x22c40f64925828a 0x23ae26e88ea83db)))) (q (q (q (w 0x8cc380839b0f96 0x16dc2d982d1169e 0x7b43724943842e 0x250c3a4845b0b3e) (w 0xad402085b30ae2 0xb0c2cf41ed8fa2 0x18143a3863508a6 0x22c42c88ba104fe)) (q (w 0x19e433d86b712fa 0xe6c53982df0cfa 0x57c38087250ed2 0x1f1c085817502e2) (w 0x146c2db87890f7a 0x16cc0a2857115f2 0xefc12342c38082 0x187425985670ad2))) (q (q (w 0x1d1c2eb85d10d16 0xafc15e84e9077f 0x22c42cf858d1186 0x19e433d86bf12fa) (w 0x1d2422d84970cee 0x1f1c2b88af90586 0x1042d987890f7a 0xb0e28d850f028a)) (q (w 0x18760e58285169d 0x98c31ac289169d 0x16cc2b886d08d17 0x270603481409287) (w 0x18d2549c9430fa1 0x15ec3a34635850a 0xdd40274ab98afa 0x13a427383be809f))))) (q (q (q (q (w 0x230c16082bf057a 0x167c5d1859b0b1a 0x19dc35f85b30ae2 0x19ec458867912fa) (w 0x18241288baa86eb 0x139c28789890e8e 0x230c2ce845308ae 0x15c42cf85910b1a)) (q (w 0x25f433b86bf0b66 0xefe33d88b10cf2 0x16cc2b882c30b35 0xa042c946098082) (w 0x1f4a57ac5b309d2 0x7b617782f303da 0x5040e680831585 0x27bc0f64af981ba))) (q (q (w 0x18243e841ed8f9e 0x125c33c897d0fa6 0x1f3c02081450b66 0x18263ea87c503da) (w 0x167a4f7c0f30851 0x13a42c48747057e 0x1adc4be85510a9e 0xe6c24c867d0cf2)) (q (w 0x2b1c0bd87490e02 0x104420a84170e4a 0x1f1c17682170fa6 0x16dc2d987890f7a) (w 0x16822c4c1450082 0x19e44be859f1572 0xe6c35c84990376 0x5ec0b28701138a)))) (q (q (q (w 0x1f4c20a84170e4a 0x1f1c3048589056a 0x1042d987890f7a 0x1f140f681450f9e) (w 0xb0c49245898faa 0xbb43e887d3082e 0x1d240b883ed0e4a 0x1040f6858908b6)) (q (w 0x18d43e287d50f9e 0xb0e2878a0c83db 0x1d1a2c4c2bd0b41 0x2a52304c4e709d2) (w 0x11c418e49258a62 0x112449e447188ea 0x2ed41e089a088eb 0x28361ae8bea9343))) (q (q (w 0x83a4b0c3e112c1 0x2cc4de4a9583d6 0x2c16458858c937b 0x2c361f083d90871) (w 0xd7a59dc0730711 0x267c1fb436f86de 0xeac255499f885a 0x8cc14882f2969b)) (q (w 0xb4414782ee96a3 0xe241b88aa0851f 0x2d245564aa1870e 0x2d5616882ee9693) (w 0xcaa5abc06b0425 0x233c26b4b69867a 0x22c446144d78b26 0x2e060b482f2919f)))))) (q (q (q (q (q (w 0x2e1e074848b0261 0x1d125d0c3dd0b05 0x234453f4bab82ae 0x10e2468c2bd0d5e) (w 0x266c53f4bc188d6 0x1b042b3499b8736 0x13fc4718550978f 0x28d42b348e389ba)) (q (w 0x7e427d4a359186 0x1a4c53e854d09aa 0x7e62da85b10d6e 0x168e49281dd0b45) (w 0x10fc21d83db17c9 0xdbe1b7838897a7 0x145c2ce4bd98f26 0x2f9e0db8a3897cb))) (q (q (w 0x8525f5c0c11259 0x1e4a5f7c1930322 0x2c22601c2fd05fe 0x79c2854b0980de) (w 0x176e2ed84fc9817 0xe2c1c3833917a5 0x6b40d58a2a8673 0x249433f849c8357)) (q (w 0x16a41bd847c893b 0x291c2a84c0d8b56 0xbd43248324981f 0x30461bb83b88c93) (w 0x7fa609ca330ad5 0x12ec5154c158c36 0x2a2434744bb85f6 0x173c2f2804c8d1f)))) (q (q (q (w 0x13fc501856c809b 0x230a2f2ca891466 0x3044a54a038ade 0x306629585a8982f) (w 0xf2a510ca210b39 0xca40c343db87b6 0x2cfc19e8388830f 0x2dec5e04c1b874e)) (q (w 0x2dee3cc831308d2 0xe7260ec3a7136d 0x184a1cec3090ca6 0x5b43094653922e) (w 0x24ec060895e983f 0x504037879c92bf 0x3086244893b12be 0x149644f852512a9))) (q (q (w 0x24ec03c8c1f1841 0x29be2d88a6e9843 0x1672611c33d136d 0x9740ca4c258a1e) (w 0x30a619d89b6984f 0x11e02380491455 0x142a024c4b10ad1 0x1c12615c50706e6)) (q (w 0x30b63fd876d02a2 0x1fac3c080e70eb9 0x30c622d8496985f 0x30ae615852f0a0d) (w 0x1f42046c08d0c0d 0xc3274c3385c2 0x89c0014c3590de 0x30e611387a8986f))))) (q (q (q (q (w 0x30ee3f280030f1d 0xc0c98191041d 0x101c49e4c3d834e 0x8445c2820e987f) (w 0x31061e0893c970b 0x310e3bd80030ecd 0x16b42d483e70b05 0x28de51b858e988b)) (q (w 0x311e2d98a210b1d 0x31263ff80031291 0x311a625c0711291 0x3122623c50f09ba) (w 0x31361458287051a 0x12da627c06d1291 0x1642628c3c10ae2 0x1cc0dc4c05980a))) (q (q (w 0x23fc3eb4c53803a 0x31561438c4891ff 0x12da62bc1b71291 0x71c10744b78782) (w 0x58c03041c78396 0x316613882ac82c7 0x30fa62dc8a909a9 0x1d8a61fc5b30782)) (q (w 0x50262ec4470892 0x5543a54c5f82ce 0x16cc23a4c618e4e 0x31961d7855c98c7) (w 0x319e0ac839b117d 0x1c043e587c50f9e 0x1d2a634c7d30e4a 0x1a635c7e10892)))) (q (q (q (w 0xac2636c06d00ce 0x116c42b4c6f8206 0x221262ecc5d0ea6 0x15c438b4c718ae2) (w 0x16cc6024c738e36 0x11444a14c058b72 0x1d243ea87d30fa2 0x2d862dc8b6098eb)) (q (w 0x2c52330c6611649 0x35258ac5b90b66 0x2ec01980dd07ca 0xf9616282ee8067) (w 0x11fa63bc37b0a55 0x27c263cc3110626 0x31e451f49f198ba 0x31ee287877e98bb))) (q (q (w 0x31de2d48c770b55 0xffc254426584ca 0x7945144c7d8882 0xe3457d4c7f841e) (w 0x105c0ac86fe9903 0xec41da831c9907 0x6c01082128763 0x32161158c42876b)) (q (w 0xddc4aa846b08f9 0x1eca23cc3e708f2 0x7bc0e0825506ce 0x15342ce859b0a96) (w 0x10643a341ef8b7e 0x15423d9c28104fe 0x13742a64c878a6a 0x94404a82469913))))))) (q (q (q (q (q (q (w 0x323616482ec9917 0x29b62908b8d14d9 0x11e62d484790b59 0x15a25c6c3af0949) (w 0x1dfc4e9853717be 0x14842d44bdf8f06 0x25dc1698998991f 0x32463b58285138a)) (q (w 0x10e2649c1b70ecd 0x2f1c2694c958202 0x325e0ee84fa978f 0x1d9a64cc35d070d) (w 0xd741c58c9b80e2 0x327e528855a993b 0x26ac43385c51129 0x32860b684ac9357))) (q (q (w 0x236625888d90b75 0x1c9a651cc4d01b1 0x1f02652c7ef081e 0x1c943e98ca7881e) (w 0x32ae03989169953 0x103c43288090f0a 0x1cc0a04cad8812 0x32a416f8cad0e3e)) (q (w 0x2fac6554cad85ba 0x1dcc4218417106a 0x19d2655c72f0fee 0x1e140b68cad0182) (w 0x102420788651012 0xb7c16e8ca91956 0x32c60608722995f 0x101c399816d195a)))) (q (q (q (w 0x32bc38f87290e82 0xb7465482df1956 0x32b61e089ee9957 0x304657cc0317dd) (w 0x103c33a4cb3922e 0x1cc6594cb58e46 0x32de20787729967 0x1b406081b7004d)) (q (w 0x101c20787329973 0x1d0420488649977 0x105c3974cbd9976 0x32f44218cbf906a) (w 0x330e14482f29983 0x18bc0a04cc5844e 0x1572664cc4f198f 0x10243b94ccb8752))) (q (q (w 0x29a653484d4999b 0x2d3a667c1b11885 0xbbc1798267039a 0x59405e8ca301ba) (w 0x334662683ff11fe 0x1fec480c9011011 0x46c18980a899a7 0x37409e82670072)) (q (w 0x8b447d80bd1946 0x59417782f3044e 0xa4c1ff8cd119a6 0x2a66558c4d05ba) (w 0x8b408dc3450071 0x33461798123044e 0x334e05e8c4f18bd 0x334c2568cd10951))))) (q (q (q (q (w 0x23ee0b38c4d11f6 0xc741a2c3450959 0x1f245ee8a1f12f2 0x59c47d88ff0f7e) (w 0x16cc14983ff0152 0xe2054ccab05ba 0x328c06f80bf068a 0x89c1168c4304ce)) (q (w 0x31340bf82ef05e6 0x1dcc2038784868b 0xd1450fc77711f7 0xb7c3b68cab07fe) (w 0x2a614980a9138a 0x24da1a2c2d11885 0x310a651c311155a 0x2c0c2b64cab846a))) (q (q (w 0x306a581c3c1164a 0xd7c4504c1b8622 0x300c0c84cd18622 0x335648582ae99a7) (w 0x236a66bc2c705dd 0x8f246dc8c30a66 0x17521d7c3af0762 0xc7266ccae900ba)) (q (w 0x14e44844cdb8b02 0x14b6263852c9213 0x2d42147c171051d 0x32ec65f4b5182f6) (w 0x1b0e17f86c29977 0x2492591c48b1645 0x16f45f949258b7e 0x29fe2df8a7e97e7)))) (q (q (q (w 0x58a592c4891649 0x122c5c540bb8176 0x241e245890682c7 0x192a5a9c14716a5) (w 0x1e40f6464b8682 0x12ee0c784ba83db 0x2d8a5b4c2fd16d1 0x10244e44b638912)) (q (w 0xbde17b864c9393 0x2a82326c5bf11a1 0x1e645e948d187c2 0x1b462d986d09543) (w 0xca18dc31b16f5 0x170c46d40338342 0x2ac62de8ab091b7 0x2dda58bc5bf162d))) (q (q (w 0x12fc3a34b77891a 0x267e244899e8e8f 0x182237fc5c70dfd 0x170434d4609897a) (w 0x2ae625f8ab88d37 0x6aa248c48b0921 0x171c4cd41898312 0x138e25e84e28357)) (q (w 0x12724cdc48d1379 0x1e4634449d8b7e 0x236629b88d8937b 0x320a571c5c515c5) (w 0x12345a24b7b8b8a 0x168e29c85a2968b 0x27e22a0c5b50a81 0x14cc1b549f98b86)))))) (q (q (q (q (q (w 0xc16241830486d7 0x241a3d4c1a70f51 0x12245da490785be 0x2ed629c8c969717) (w 0x23425d1c5c31745 0x17045ea489f913e 0x268624489a091a3 0x168a5e9c07317b1)) (q (w 0x16bc2a045a38b7e 0x2f562448c068a83 0x228a1b5c5c306d5 0x2d412982470086) (w 0x159c21484270126 0x12c41e08b250ada 0x10c41af40938b72 0x2e2c2b888e69147))) (q (q (w 0x2f6622e874691cf 0x10e2634c45117e5 0x3cc6204c838882 0x310264bc4491883) (w 0x1352620c0a90b66 0x4240a14cbf8962 0x337e1ae833899bb 0x15742628c3d169d)) (q (w 0xbcc396828919c3 0x33961c682dd19c7 0x116c673c933092d 0x33ae16e863499d3) (w 0x11162dc85b30889 0x27ec4b38b1b09f1 0x125c62086770f86 0x2a42dc85b70b66)))) (q (q (q (w 0xb743e584b10f82 0x134c00881ae9637 0x13e4350869109aa 0x259c306832b069a) (w 0x112422a87c30612 0x1f2c3e884b11636 0x2bbc3e681bb09de 0x11143ea85a50a42)) (q (w 0xe5c67582ed056a 0x1c043e287490722 0x2a42db87c70f7a 0x157426d815f028a) (w 0x5a40b6855b0a1a 0x6be1c682dd19ca 0xbb2184c1b11529 0x30f4306c28505a6))) (q (q (w 0x33ae15e84449637 0x2a64108850103d5 0x28842c64ced80e6 0x156c67681ae99df) (w 0x33aa0d7c38d0526 0xa141764ceb8152 0xd14679cc3d19e3 0x326c4ee4cf58ef6)) (q (w 0x514675874519ea 0x27142ad850d19ca 0x6bc3c3838d0526 0x308c1c24cf785be) (w 0xb6c12e827b0036 0xa1461e4cf985da 0x140467c4cfb8512 0x2e3267cc213041e))))) (q (q (q (w 0x33f654e8b8d98f2 0x1dec67d8c9319f1 0xa4c4e2855d0ab6 0xc445134cf985be) (w 0x33e46498a9499ff 0xb7c67b877702f2 0xa4c0d789c519ca 0x6c461e4c93871a)) (q (w 0x14846488a95952a 0x27143bd855b1926 0xe3416f8293035e 0xe34676855a835f) (w 0x6bc14988ff12ee 0x313c62b8212835f 0x324e2238c3e98af 0x307654c8c1d0f25))) (w 0xa4c4bb8c5711fd 0x9f42c987d291ff 0xbcc34582f098af 0x672c15f0d17)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(1,125356406538375),(3,9664774160),(25,55616823422433217888854151),(32,95663820357678),(35,16616688715103144019930474951534026758),(36,13651113095330943262770),(38,1541626551262151097847801211600902),(39,13624279181),(48,720663361621205127),(58,936859784845705360),(60,1835103),(63,3189376806225323373304488776745499767196491790),(70,316945898985363894700081561642),(73,2268352339660451890939053325606752926706107787283620184089),(75,6937420966373282454330931436748870),(84,5973205051),(93,87421443252359),(101,1139539913509396685),(141,941344690761965702),(142,121508115734677),(145,66801121396443998319747208),(151,316945898985363879305039527958),(177,12765709898993713274909),(195,132504641192071),(196,2089335797133173826439968242941962),(200,13020487814),(201,13020520582),(202,12483723443),(203,1859718),(205,14905419600110310195234),(206,13020504198),(207,13020602502),(211,13087703208),(213,2535581007247682056356711945732113),(215,1085464272655867963),(220,95668787273862),(223,1062978719843827886),(227,101716571013289),(232,76471679362595747410477102),(233,130307833077937),(240,8744783628215627874498),(241,10994736881380184383498),(243,12483674283),(244,15704899755),(245,15704998059),(246,9298240000218438680622),(247,284383374490713567236819640542284531886791210102628386),(252,8620303888645783627377463232553007),(270,101167016362023),(271,13577348635934796931113),(291,1378133375302656018),(292,1378164161628233746),(294,16913440980),(303,116560246309013),(306,9335133493863080468661),(308,139104060408020),(327,106115020071065),(332,132506721845329),(353,2596457948433448329085804542820394),(363,13959807051),(369,1751934893556088862),(379,32040223946946570214768650),(386,1427404240209083502869363181046295735086366752),(388,1053944579198673065),(397,1139531116543705242),(402,1468220762355195910),(403,846849518089057878094811643976),(405,114362766917826),(412,8412701696993644462222),(415,7342632900436203716742),(417,132506990485680),(418,7121294485151041167390),(420,977373487780929670),(425,1486237360156401674),(426,1486246156249423882),(431,128657491853515),(437,4103505916690493054526937070523963172245274690),(439,1053962173196845198),(442,3936251688831021646868733900778557884997058589),(444,123156979982382),(462,277328795487568756363026300994),(465,129206374768782),(471,564568667813847574484555776168),(472,8412728724089973784721),(474,96768768532615),(479,32245773834903729331148669626335220712184117264418),(483,12470404365078758055954),(484,15975159623998677270554),(485,1736915),(491,124523639479311455545344020),(493,1810643),(498,869297544769216672),(500,1013416029702013078),(502,7121294488449777377343),(545,131957302051029),(546,309517654397539365418002808861),(565,9335079443522806939842),(567,8301953677456122576942),(568,8412728729037172129949),(570,316941969865886788396133883930),(572,76473265980763713637466300),(573,139104060408019),(584,2332702436106670082195404007612430),(585,8117553796211801309340),(590,2535581007247682056356713288040480),(601,194620672491619),(602,282282369181081190045405478946),(603,2596457949340327102683570799861789),(605,29922832695026112912244742),(619,2596448044006218302380552472690726),(625,2454431560583041301546289728946210),(626,2777395),(629,7627077366491404415415201427030088),(630,13282196226605859799080),(632,15638003880),(634,4650209049288385189583074884517069763633700946),(654,14610325769466728251436),(655,13318999609771288756258),(658,5132029054579331923509718602580162),(660,138554573168874),(661,131957302051020),(662,138554371817693),(663,138554573168844),(670,869298094524833937),(672,2535600816706752643054070257090622),(689,517286693199637728055689100903967705489437),(703,921139219441970303187357958226),(705,16443408564),(706,16913440948),(707,15637995688),(708,114852675792881974466011165),(721,2535581007247054731934273276076046),(733,1909596618132013118),(740,14351864145614343323654),(741,13557153926),(742,14499438098204019736582),(743,14647012050793696149510),(744,14315123789751604543522),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(748,20771479611374824904953459660200058906),(749,11179222364007808188458),(750,8412728729038447247554),(751,316945899096188491924010156064),(752,3547451),(753,14056842370916001824790),(754,8458307069007840865101375485657130),(756,3514641),(757,3547409),(758,3547417),(761,3547421),(762,3383583),(766,3514655),(767,1292603469182255166),(768,14499591230488700059682),(769,14647165183078376472610),(770,14794739135668052885538),(771,1945625415150977086),(772,2535600816102142132265419658395682),(773,2580783),(774,139101174407344),(777,1572959),(779,3481903),(781,3547439),(782,869296444787769390),(785,3350835),(787,3350841),(788,61484137663793039905343291003197284450),(789,113643749955257344492765209),(791,12886204567),(793,129207382007962),(794,106115288645678),(795,3187015),(796,1097830),(797,3219811),(798,2028448957264014187361744988487686),(799,3285323),(800,1058448728514674830),(801,14942313105852063088706),(802,1010196855158188369478356107330),(803,8043627195683594027164),(804,30226318708690562383929350),(805,1139543211507392713),(806,309519165923766777377276010522),(807,1097842),(809,1013397337400262751),(810,3187027),(811,16107225200),(813,10470080540),(814,3383639),(816,21269980649851854681295169527417667606),(818,3514711),(820,3383643),(821,2842911),(823,1139543211977171160),(824,3514715),(826,1097848),(831,3023201),(832,1418704258748629054),(834,15704572010),(835,15637995687),(837,869291496784003118),(838,594258976149584119129943883806),(839,2974055),(840,3449191),(841,3481959),(844,120410483564738),(845,309520072249205630018011766801),(846,15237506060223909740586),(847,264948790594866604011866636302),(849,2231330005192241800838497230733354),(852,132505110683753),(853,2271899778577775247328590166507581),(854,16443400371),(855,94905289007684416478355482),(859,3481969),(860,7121294495597475463214),(863,3383667),(864,3039591),(865,1026942225639629000),(869,911181903773496907051444265040),(872,309521584107447415906389950520),(873,1026944424327389378),(877,26296350451642499535708185),(878,37782990583552575351013408),(880,15200693646216236204092),(881,1715941834155081790),(885,1661898638626635838),(886,9530073159),(887,316950433269060387975448985662),(888,1891582219622531134),(889,783695062760333358),(890,1544805048315002942),(891,122408203798455938494070850),(895,2292184664665857762898551278665745),(899,2454458798286921186300601679102022),(913,10201645080),(918,106115020226720),(931,2535581007851665260734022372622370),(947,10604298270),(965,9298244509318241714379),(967,12483346490),(969,111063963394207),(970,76171219020332837100945608),(972,14698438810),(974,14630830170),(976,109412029921715683303440426),(979,94905288935628472513347613),(980,125356406628520),(982,2596457949339663019895266176401437),(983,123709018079325),(985,170161290326087664951897333753144326504473),(987,138550546071676),(1037,14056963983500848717912),(1039,1053945129088696474),(1040,2596457948433448329080305776836656),(1099,8264925050529462878257),(1100,864786795631353905),(1101,1612349146718330947),(1102,1612349146718330915),(1103,1026942225639555214),(1104,13557637262),(1105,1053963822531436699),(1106,16107552879),(1107,747749031476021552104815714321),(1108,3383655),(1109,123152886472800),(1110,123155503693913),(1111,1080987066072694873),(1112,3449209),(1113,3088753),(1114,113945981374128907373641776),(1115,3383599),(1116,3088671),(1117,170157800514327138535910292746713447022621),(1118,3088737),(1119,2454451367624149564049094705676313),(1120,2596448045819348736853068325781536),(1121,13872496542763753201752),(1122,2596388616234354967852985130106902),(1123,1860057022230937662),(1124,316949224343240765649289986104),(1125,316945899096188491924547026976),(1126,316945899096188489724986900512),(1127,15532703509397612847192),(1128,309517654397566396361548759069),(1129,2892091),(1130,1080943082252017745),(1131,5829819707767476854814),(1132,316947410622438425180156444710),(1133,36574286196931022201487422),(1134,129207382008018),(1135,1026940026280878283),(1136,8412692695292216623246),(1137,174244678729141404509673156020632772018218),(1138,316946806270213585908124860464),(1139,2596457950851484363689409118781496),(1140,3547423),(1141,2596448045819939104729267943637040),(1142,2454451367624149555046293497446417),(1143,8855419025868775497821),(1144,1927611016641495102),(1145,2482463),(1146,21269940117222110898404196886589472785),(1147,103370831845972206933950479),(1148,123705729687687),(1149,86867928883230),(1150,106389641527148872540037137),(1151,105564927942715),(1152,12885696601),(1153,16107036779),(1154,13873055027051705081944),(1155,10551947470165694996494),(1156,91277847263391892245962766),(1157,13020586118),(1158,1013397337400287374),(1159,2007251),(1160,2596448044913134050547204306174000),(1161,309521583996834513706558095408),(1162,91579599102934788543299598),(1163,1013416029701980302),(1164,88521223381088),(1165,995401079087431770),(1166,1139543212648366288),(1167,1013430876934512793),(1168,68917073743779359821660314),(1169,103914385932346),(1170,13577366650333239574576),(1171,3121505),(1172,132506252411040),(1173,96218006151322),(1174,1097814),(1175,16912531580),(1176,851267201528725534),(1177,3514721),(1178,1085473625417785504),(1179,1085491219751575712),(1180,2596388617443280652359075392307214),(1181,14631026783),(1182,316941969902793790644325449754),(1183,3416379),(1184,2580767),(1185,309521584070553927758970847288),(1186,3121499),(1187,13020692614),(1188,1572998),(1189,15033483360),(1190,2028448957264014187371642338213922),(1191,8412728729038447321282),(1192,9335079445721628819616),(1193,9335079445720152146073),(1194,9335079445721964413122),(1195,139102919434394),(1196,139102986403949),(1197,1008893737302753326),(1198,132506252296390),(1199,14630969439),(1200,68917073748282960992862402),(1201,138549069316191),(1202,76171219020335037466517712),(1203,14765744323),(1204,16980418780),(1205,3449175),(1206,1906764406486890646808698917437462),(1207,871548477747684348347361263641),(1208,3088727),(1209,2596448045819238029366477877346326),(1210,76472675612895760893886644),(1211,105563719983163),(1212,1013416029702004872),(1213,2892119),(1214,3416445),(1215,7121294490094010843182),(1216,76472860116370792163573914),(1217,96768768688287),(1218,9298028306845622304814),(1219,12080971862),(1220,14315123807345938333762),(1221,16980418748),(1222,869282149525782664),(1223,986391133402873998),(1224,8412728727938734244000),(1225,842260551895662682),(1226,1058448728581857446),(1227,96217939001494),(1228,1085473625686343855),(1229,217903743633626957657296543758),(1230,3416411),(1231,27506309415048039130251290),(1232,34760011924706101771681818),(1233,1134993976173994014),(1234,12885958781),(1235,1135030815182258288),(1236,12885958769),(1237,16913268865),(1238,123155906568222),(1239,16107962497),(1240,15033958529),(1241,95668115595310),(1242,7674737343057508827270),(1243,13423403142),(1244,15369224287),(1245,68917073707744515891708064),(1246,72543814101932680071807022),(1247,16107724911),(1248,87971601760401),(1249,13087522911),(1250,102266259619903),(1251,119853613244499),(1252,38689205287875585987829785),(1253,105564794503231),(1254,108203325476542386792874022),(1255,11678040110),(1256,10604183647),(1257,1053929181136314398),(1258,8265123215508995563547),(1259,15033442406),(1260,1085497267870630056),(1261,131957099716711),(1262,106114617516174),(1263,837756402579324955),(1264,316945898985363879305039495182),(1265,103366643851434),(1266,106115422920874),(1267,132505715417264),(1268,8855446076609705607312),(1269,128453091209504457470115888),(1270,131957100232815),(1271,104575551798932480008347677),(1272,1135030266030686301),(1273,138554573168849),(1274,1080987070167130256),(1275,3449203),(1276,8356830649921149777070621303963728),(1277,3383659),(1278,309521584070648513799190675530),(1279,2596448044913134032524009166798896),(1280,132506252443864),(1281,13873054991866326212696),(1282,102816753819802),(1283,9298167940976341516444),(1284,10671480878),(1285,109714741005477705530802224),(1286,129207382008025),(1287,13614192581737469198378),(1288,10671480918),(1289,873792346692771990),(1290,3039601),(1291,1135030266098114719),(1292,1135011022429954204),(1293,15200693644016407478328),(1294,13614192581737469001770),(1295,123155906240542),(1296,13909421561056567590972),(1297,123708816752792),(1298,13288718417),(1299,138554371817676),(1300,1135039612953886896),(1301,2028404384168011861222355525255174),(1302,113643749955256794804297784),(1303,123155973791840),(1304,1134993975368638494),(1305,3416435),(1306,299616552599090951114170499154),(1307,316949224343263289145656016946),(1308,1053944579131490446),(1309,477901379235346250862649589896),(1310,623994624701744423106663227548),(1311,123709823721632),(1312,986394431937814670),(1313,1062970471224934524),(1314,76171218835662161023672476),(1315,3121521),(1316,837765196256469035),(1317,13651153631026661179442),(1318,990912328639144095),(1319,114359343890567),(1320,1085492868750647490),(1321,8892199937224012578862),(1322,227),(1323,87971601760391),(1324,96218677100679),(1325,114852675792886373586575389),(1326,129207783759915),(1327,14020592919508079771708),(1328,139104060383445),(1329,1139544860908855483),(1330,129207314727054),(1331,1139543212648317098),(1332,14056914437307206746150),(1333,7464243683368047276318743912120337),(1334,1139543212648267957),(1335,113643491624267574021652505),(1336,16443449524),(1337,106389641527148872540094481),(1338,76472970792326687528386754),(1339,7121240445803803050014),(1340,1139531664621740211),(1341,139102986403957),(1342,3481963),(1343,14020088508102268911676),(1344,139104060407989),(1345,96218677321870),(1346,2231332483791665460843981494894618),(1347,139104597278829),(1348,3416427),(1349,114362699333767),(1350,106115489988777),(1351,8080624275417260540046),(1352,12886204559),(1353,3529448792618612639439047449051182),(1354,8634103149477773050031),(1355,129206576586946),(1356,114362766712991),(1357,1085497267870892232),(1358,129207314809030),(1359,132506990682288),(1360,8412701700842472407194),(1361,105563787837590),(1362,13490512064),(1363,1139544861244612796),(1364,73751374862455614747664430),(1365,86441406115155582617075737),(1366,8412728726838417309849),(1367,1013430876196315281),(1368,309521584070634995852476137528),(1369,316945898985499019732876509210),(1370,37782990583552574948458558),(1371,693282995252667918627511648273),(1372,2535600817311215543840439949131810),(1373,10551947470165694996502),(1374,986391685037965471),(1375,1085497268139204777),(1376,13356005721448725102666),(1377,72542670448848202592682128),(1378,12765709902292852490266),(1379,869298094524833945),(1380,708130114515660456140170567702),(1381,86441664356061815668711446),(1382,5756068777307792465944),(1383,32039338462675541940060166),(1384,7674737343058112921744),(1385,86441553675596823252877329),(1386,316947713149072761414828572734),(1387,986376289995956366),(1388,6420169552525349576750),(1389,97318457368710),(1390,1139516820946157725),(1391,1873567821113049150),(1392,2596457947526274290473322548559901),(1393,299616552193190518950048956448),(1394,9335137994165515296968),(1395,869297544769020057),(1396,15052993570294320398402),(1397,9335079445720152416409),(1398,4706014259679983407852216439144582),(1399,9334921799940642766894),(1400,316945898985363894149721702426),(1401,1013405584475758655),(1402,113643491664796120766554137),(1403,111228886720091576758796392),(1404,39881221351922337230715959867732074646),(1405,13960298631),(1406,14056842373115293614106),(1407,132506252296327),(1408,1085473625686343849),(1409,284755831186615783449415794710),(1410,15532735037343984844888),(1411,8301872598368305799214),(1412,10738720903),(1413,130307229155533),(1414,120411087610010),(1415,1010190205586466055113014829122),(1416,1139514621251797055),(1417,108203325476542386793103430),(1418,240188176162233725026115518486),(1419,309520072839573508968824930384),(1420,114362498211975),(1421,9335079428126758265000),(1422,76473450479740094625972418),(1423,8670996659067816575170),(1424,129207717552333),(1425,12765561280205473407007),(1426,12618090910408166268950),(1427,316945898985363894700081561626),(1428,108207716076357553914167342),(1429,71334740708348416979001390),(1430,123709354016928),(1431,1058469622188777682),(1432,869297544366383261),(1433,1013430876196397216),(1434,76171219020332837100937416),(1435,1013405584475693119),(1436,13208620918393929523298),(1437,114362498277535),(1438,1053962173532438726),(1439,9298244509318241714380),(1440,138554573152475),(1441,8117513259416302600238),(1442,67962582269071984779177599206112215050),(1443,1562819446824484926),(1444,68917073730254814561116305),(1445,13614273655877214765116),(1446,123709823385745),(1447,98967724818478),(1448,106114214731921),(1449,86441553801714655652192281),(1450,869295895300276381),(1451,96768768655505),(1452,1139540462862344379),(1453,846817485871376203669716557846),(1454,3813816748534706075352523109547033485602136086),(1455,132506252443808),(1456,227808473537925018619830550550),(1457,299616249518986732073845473305),(1458,15200693646216236073020),(1459,783689563188650030),(1460,128107064934599),(1461,132505111232621),(1462,106115221422141),(1463,123709823385681),(1464,86441406115155032525709329),(1465,129207314882773),(1466,2596420804489023371579108203118617),(1467,299607786669183913019509448718),(1468,1052307068252030258389944426576),(1469,2454451369740175590262812298125329),(1470,9298240006267967471818),(1471,252561531298705554139634548742),(1472,869295894964723857),(1473,9335151511563212128460),(1474,106664440488106),(1475,86441553689108172293513230),(1476,9298240006267967594700),(1477,12618090910408166268998),(1478,41875570492507998084282132150068199580),(1479,106115489833113),(1480,106115422724249),(1481,594279228055562781601308024976),(1482,132506990542953),(1483,1013405584475791423),(1484,106115489857689),(1485,109412029921716233327927370),(1486,12064467880474358923270),(1487,139104060408025),(1488,16443400372),(1489,114852565094406983399596124),(1490,13288718411),(1491,1085473625686147217),(1492,129207784521837),(1493,5829873742162616893457),(1494,1801471740275482642),(1495,132506990485703),(1496,1085495067505336465),(1497,626455997338384356734415519767),(1498,13355929156955920621615),(1499,12655042961845294792792),(1500,916177787583101432530488442964),(1501,1085496717980950733),(1502,1139516821147566234),(1503,986391685037965469),(1504,76472970792326687394119834),(1505,72846193360509895997669536),(1506,2596420804489023371579108203110414),(1507,287236849790274271574143680582),(1508,132506923581645),(1509,534854176828936409132123234440),(1510,1085473625417711761),(1511,9298240006267967611082),(1512,139104395952333),(1513,1053962172861112479),(1514,124829265238709666251997271),(1515,87971601793039),(1516,20771479616323561899027244192165543965),(1517,120960977633482),(1518,1013427025824710702),(1519,4746475074996811395586201957580830),(1520,139104597016685),(1521,129662016957052695440130080),(1522,114852675792886373519163437),(1523,1053944579131293831),(1524,1135039063265132763),(1525,10671546454),(1526,911162559004888583535002779696),(1527,106664373108870),(1528,119310971912386),(1529,14020088512500852293692),(1530,120960977633485),(1531,15839617226),(1532,134705946779861),(1533,14056995511447220715608),(1534,14765744333),(1535,871548477452536443168008413201),(1536,556749474090266561228193417926154849067022),(1537,13087662239),(1538,299616551934913580619765579808),(1539,1022601340835518593685573533783),(1540,7464357575967281715629634546434094),(1541,1058470170803519662),(1542,76473561110659443088392348),(1543,115154907193743536548347952),(1544,8855446083207178027152),(1545,1878064824006098994),(1546,130870278536229392593797158),(1547,123155973857376),(1548,9335151511563211997372),(1549,1135039612953632910),(1550,1085478572616048774),(1551,123705863954527),(1552,14630510679),(1553,15637995654),(1554,114852675792886373922201660),(1555,12685099187),(1556,14564253830),(1557,1135039063265132714),(1558,1008911880251637793),(1559,8855274911783164182555),(1560,871548477895258300936769241117),(1561,95665162543135),(1562,12080971890),(1563,8412584591307564245127),(1564,68915929924028158407221423),(1565,102266662355002),(1566,1026919682899566760),(1567,2454456317570733495200563322945562),(1568,2332717292596215012932956641820701),(1569,98967322083358),(1570,139104060145844),(1571,2535600817008984079946625629782072),(1572,12886376616),(1573,12886335631),(1574,1515673),(1575,105564861620367),(1576,2596457950851484377201857268244509),(1577,92370185216143),(1578,105565532782745),(1579,113645853122779125843165230),(1580,103366643884202),(1581,15237506058024618049574),(1582,9298172442926029996188),(1583,1013397337601654926),(1584,6862891440531216744481),(1585,240187873930756292923244126234),(1586,72846340947976033335263408),(1587,299615645461932319828600889361),(1588,114852565094406981922816029),(1589,8264979100320718872634),(1590,96217938911248),(1591,986391685037899935),(1592,1053911040402563178),(1593,1134986279055695888),(1594,5111598070405356927913731023110190),(1595,1139544862251368636),(1596,1135028616763613340),(1597,8633787863964255625246),(1598,123705796304985),(1599,76171219011303095710113958),(1600,13557096529),(1601,120410617364573),(1602,8892141388779454971934),(1603,111225898279992691584794671),(1604,911162559004888583535338512432),(1605,1378133375638200343),(1606,1139516821147680944),(1607,1139544862318485692),(1608,626470504780315182005716770846),(1609,2535600816706162257166219499274266),(1610,990912328639144093),(1611,2596433184796258281169247512297501),(1612,129207314808974),(1613,96217871802398),(1614,8670956111825279893534),(1615,8892393618398617551024),(1616,1013428677374386335),(1617,72846193360499449428967577),(1618,837753099548024890),(1619,783692861589012505),(1620,95667712892974),(1621,8892199937224012447774),(1622,856689267271199337875698573341),(1623,96217938903174),(1624,87421376192536),(1625,123708011569311),(1626,83571877027927),(1627,711635267550953497),(1628,891808944158212231),(1629,123155503849561),(1630,123155503587415),(1631,108203104102101054196080678),(1632,15033630809),(1633,106114684625056),(1634,106114617516192),(1635,105563854987406),(1636,105564861628575),(1637,132506722246832),(1638,711622073411420185),(1639,810744151402594334),(1640,128657491828878),(1641,96218475913350),(1642,873801694353506438),(1643,869297544769044637),(1644,136126905203972540194209550650157849239558),(1645,76473598022154291630325941),(1646,8043618173089700036750),(1647,8670996655768073355406),(1648,8892267491218355978286),(1649,8892267498365181493294),(1650,7121235941654487343150),(1651,129662016957052695708631072),(1652,1062191243945206863271234371613),(1653,37782916796560885403615261),(1655,316950433453554850310979780668),(1656,106115490029744),(1657,8412584595705543647400),(1658,58337164838542107812798494),(1660,41875570509834019777026716464256114747),(1661,1026926830329135279),(1662,2810221966267267623222123037917910312928428188),(1663,138554371817673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1428847,get4 s1428847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1428847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x338e0b683a919c5 0x33b616e863511fd 0x33de16e87c913b1 0x1f0c2358005139d) (w 0x2cac22087c11882 0x33dc0d082db0fa2 0x1f4c3e482930686 0x33b417682f3028a)) (q (w 0x33943a48ce30f8a 0x13e2595c2dd11fe 0x1f2c25884d30dda 0x1f5429087d10f9a) (w 0x1634595850d11a2 0x27ec45487490b6e 0x126c33d88b10cee 0x339467682f3028a))) (q (q (w 0x16e40d785b30152 0x1f4c47f8ce30f8a 0xf045a146ed85ba 0xa5c1a6856d0776) (w 0x12c43e084fb09f2 0x16943e887cd0f96 0x143446887d50a42 0x1afc4fd82dd0b6e)) (q (w 0x16cc054849b0cee 0x136c37642978b72 0xbb40a282970ab2 0x1d243e28ced05e6) (w 0x23fc67181af19ca 0x6dc65746ed85ba 0x131c2ac4b2b8426 0x2cac3764b43898a)))) (q (q (q (w 0x9ea595c0730ddb 0xbb409d8c27984e 0x1bb41498ced05e6 0x11ba657cb2b11fe) (w 0xa246708a230766 0x5b4179872d189a 0x2cac47f82dd0b66 0x72414b855899c3)) (q (w 0xb743a481af169e 0x33b4179814505da 0x6840dc429791fe 0x1f14657801d052e) (w 0xb745958ce519c2 0x33ea14bc6ed11fe 0x271416f86ed8ef6 0x2cae14988ff052e))) (q (q (w 0x309a657c1b113b1 0x84c3b38c278036 0x32be3bd8caf19c3 0x27145958ce105d9) (w 0xa4c16f88ff052e 0x338e67f84f099c3 0x30f4648855d19f2 0x6c467a8caf0ef6)) (q (w 0xa4c4e282ed19c2 0x23fc59582df052e 0x1e1c46887770752 0x33d461e87451922) (w 0x32bc2868ce10362 0x2cac17982ed028a 0x1dec47f81af0b72 0xa4c14b89c505be))))) (q (q (q (q (w 0x16e42d987ac835f 0x19e44be8a7e852f 0x23462248c408f5b 0x1f143e887c10f86) (w 0x1d9a595c2dd0e92 0xb7c03881931806 0x1d9a620c20f0426 0xb744ad4c918036)) (q (w 0x18043128282995f 0x33962208b6e99c3 0x23fc17982731881 0xefc12c84b499db) (w 0xefe33d88b11186 0x12d644084dd1129 0x135e2db85b309ad 0x3104669c1b719a5))) (q (q (w 0x33de224870a99eb 0x1a6a67cc5b71399 0x340615e8cff8ae2 0x310a681c0a90b72) (w 0x341e1768d0585a6 0x230c684ca310f05 0x2a467c88a90d9a 0x3422685c2df0f0a)) (q (w 0x2f642cf4d0d85be 0x230c367897d0b3a 0x1e1c68583211a1a 0x9fc17682b51a0a) (w 0x2a42d9827d0502 0x1d943b781b10352 0x1df43c281af0f02 0x1d140bf871f1882)))) (q (q (q (w 0xb7c67688ff02f2 0x32743ba4bd999ea 0x311c368877f08a2 0xc7c3c38d0d057a) (w 0x1e1426e80a909ae 0x9cc68346d185be 0x1d145ec86d10362 0x33b40d488ff02f2)) (q (w 0x33d43c08c410efa 0xe22368c2df035e 0x2f661c686fd00d6 0xc7c499849b14e6) (w 0x16cc2c984d70dae 0x51405482df0b72 0xc7c5ec44d789ba 0x24cc67c849b14e6))) (q (q (w 0x16cc36686d71152 0x2f6605482df0b72 0x146c33b83bf18b5 0x116c67584970a1e) (w 0x16e42db85b3057a 0x15421dfc4dd0152 0x1c7c35b817b11ae 0x125c57a81c10cfa)) (q (w 0x16cc5ec845b077e 0x51405485b90b6e 0xb7c3bc87650ede 0x2ae21dfc4d709ba) (w 0x1adc67c854b0642 0x2b8c33b867d1152 0x1c7c1cd88fd0502 0x1d140ba81710dfa)))))) (q (q (q (q (q (w 0x9f46838787077e 0x16cc368877709ae 0x23fc05485b90b6e 0x33b40a281b10352) (w 0x1e1426e87650ede 0x33d43c08c410efa 0x33d43b982df035e 0x15cc57443bf85be)) (q (w 0xb741df87ca89af 0x1c94380839b117e 0x2c1c0b281690f8a 0x23fc2dc868b028a) (w 0x6bc3e78293138a 0x1b4616e83bf0fa6 0x2ca246bc0470101 0x1f3c2588511161e))) (q (q (w 0x14463e587bd0f8e 0x175c28881bf0f99 0x152c2a8850d03e2 0x1f0426e88c30ae6) (w 0x22c452a87cb0fa2 0x19f433d88a90d6e 0x9fc1cd88fd0cee 0x1f1439287010376)) (q (w 0x2c1c0b2816915de 0x16dc2d9868b05da 0x271447f80a90b72 0x1e240d787cf0526) (w 0xb741df87d30f8e 0xbca0f8c6d104fa 0x9f40f881ed02da 0x23fc1df89c50da2)))) (q (q (q (w 0x6be16e8293035e 0xbba0f8c15f15b9 0x57c5aa43bf8c6a 0x2a42d98c568a23) (w 0x259c3e1468b85ba 0x1f2422084511786 0x28fc186846e8da3 0x23fe5ee87c91786)) (q (w 0x11fc55cc33b1539 0x155c4b2852308de 0x136c47f83af1942 0x167c37288b10b1a) (w 0x1f443e985710da2 0x74417787d5056a 0x2a42d9816d17ba 0x14443a487bf0f92))) (q (q (w 0x6bc31a8235169e 0xb7414989c50f76 0x1f4468187d28da3 0x1c040e888ff8faa) (w 0x2d3c28887490472 0x1eec0d78635046a 0x1b443e28293138a 0x23fc3e24aef85ba)) (q (w 0x2d3c28887490da2 0x8e43808635046a 0x1eec14989c5035e 0x1bc0c34af585ba) (w 0x2c3e3df819f160f 0x1f2457a8b2b08d6 0x1b443e281570f7e 0x8d45a785110e92))))) (q (q (q (q (w 0x6bc11c87010c6a 0xb743dd8293138a 0x149c587831c95eb 0x1f242d585ad0b02) (w 0xba411a8b4f0f7e 0xa4c4e28aef035e 0x23fc57a82dd0f76 0x14443a486d10f8a)) (q (w 0x271431a8235169e 0x1eec11c87010526 0x227a368c2dd035e 0x1f2414989c51412) (w 0x328425582dd0f7e 0xb743dd816d071a 0x2f5247fc293138a 0x27e436987af8f5e))) (q (q (w 0x16cc0b68bdd11fe 0xa4c4e280a90b6e 0x1f0c3df87c90f76 0x1f4c26e87c10fa2) (w 0xb7436887cf0f96 0x1a2c5d98ad891ff 0x24cc4588b25092a 0x1ac435d86b50cba)) (q (w 0x16e42db85b30aa2 0x1eec0d782170152 0x18d40e8468b85ba 0x1c040e8c1690466) (w 0x1f140f6868b0736 0x1f4c3e084dd11fe 0x27140d787c30fa2 0x1f3c3e587bb0526)))) (q (q (q (w 0x26f2345c2dd0da2 0x23fe16e827d189a 0x29cc33e86b71811 0x23fc0f8874902ae) (w 0x7b40e887010736 0x16e42db85b30f8a 0x27140d782170152 0x1f3c3e587bb0526)) (q (w 0x2f6a0e8c2dd0da2 0x12ac25488ff91be 0x2b5a4dec7c908ca 0x28260b682db1412) (w 0x11042b8881b17e5 0x6841d784ab0fa2 0x26f43ea87d31412 0x1f2c3e482ef056a))) (q (q (w 0xebe0b687cf0f7e 0x1d243ea82bd1525 0x28fc220846708ca 0x313451187d308de) (w 0x5b45ee83af04fa 0x16cc368868b03a2 0xa4c4e281af0152 0x6420e8c2dd0f76)) (q (w 0x6dc5f743af836e 0x1b461ae868b9472 0x5743a688d10ff2 0x19c1498141028a) (w 0x201c4bb81d11806 0x3045f749bd8fee 0x300c03389bd1413 0x1c1454c897703a2))))))) (q (q (q (q (q (q (w 0x1c2a4dec1d112ee 0x57c37d88d10da2 0x1c245048141028a 0x300c03982930e2e) (w 0x6bc11686fd1532 0x502368c1d105be 0x1b444de4a939412 0x742368c38d0736)) (q (w 0xf044cf49bd9966 0xd745f3894a95af 0x265c0708ad7108e 0x2a64504831f069a) (w 0x32bc41a8c031676 0x2a414989bd10c6 0x26f6368838d03a2 0x72c56cc19504f5))) (q (q (w 0x5ac577c23f0342 0x25240db80c10282 0x19c4864af5989e 0x26f457a87fa921b) (w 0x14fc0e881af0526 0x2f9c3b349bd8da2 0x16aa587c38706ba 0x28c43a282d308ee)) (q (w 0x2b5c38380f30ade 0xc7c1a687750782 0x326c1c48387161e 0xe3405482930b72) (w 0x6bc4bb82271886 0x1df4368877703a2 0x26f43b987850f06 0x1c452746d185be)))) (q (q (q (w 0x1dcc5c587748e0f 0x1ac40f5865d06ba 0x13740d48551042a 0xc7c3c187850d1a) (w 0x16dc2d98389070e 0x14fc10b80a90526 0x7440d7877d0da2 0xb7c0e88c9b05be)) (q (w 0x26f61a282ee8d1b 0x16aa527c2bd17e5 0x2c3e16982ef0942 0xbbc3bb814514e5) (w 0x15bc51882d3161e 0x1ad449988b11186 0x1e1426e85510d76 0xa14346877d0f06))) (q (q (w 0x8b411386fd1886 0x16e42db85b312ee 0x6bc10b80a905be 0x2282346c6d103a2) (w 0x11f40e983b906ba 0x27d42d585a906ee 0x15c458286b4961f 0x219443188670aa2)) (q (w 0x2a42db85b31156 0x2c1636881af042e 0x1c4443e8d030eb1 0x2fa442a4b2989ba) (w 0x1d8444388d11657 0x143c59488911086 0x1adc2a8854f096a 0x2c3c582849b0cfa))))) (q (q (q (q (w 0x16e42db85b300e6 0x7440d782170152 0x295434686d10a7e 0x1d1c2bb829691a3) (w 0x1d8427084df057a 0x1ec4415887f1122 0x14342d484b51652 0x19f435b85510a9e)) (q (w 0x16e42db85b30936 0x1b440d782170152 0xd7460388469767 0x11041bd8c191532) (w 0x15442d585a90d62 0x22ac4318835160a 0x51417488d11766 0x2a42dc85b70b66))) (q (q (w 0x1a34368853f042e 0x23460e881af045a 0x30ac5d9c20b1525 0x9e451c4bd994aa) (w 0x2f6403982798282 0x302622089f112ce 0x15dc27084df0e8d 0x1ec4415887f1122)) (q (w 0x153c25a8b290b3e 0x19e435b897d0aa2 0x2c1460484950cfa 0x234417782b505a6) (w 0xa4c2dc85b70b66 0x1b4429f82170152 0x7440d7822d049e 0x224226fc68d0a22)))) (q (q (q (w 0x1412270c87d09ba 0x15de52a8bd905fe 0x14ba582c07303a1 0x9e405e85771446) (w 0xb4c582816d122e 0xa4c26f816d05de 0x1a3429f81d1035e 0x5ac24d87fa84f3)) (q (w 0x1aec4998cc7028a 0x8fc26e80670aa2 0x68413c88011012 0x2a42dc85b70b66) (w 0x14fc0e881af042e 0x246a033c68d0da2 0x16aa13cc441195a 0x202c3a6827905b2))) (q (q (w 0x230c3fd857102c2 0x19a449988b10936 0x154435886bb0d6a 0x201c40487f709ba) (w 0x16e42db85b31002 0x6bc10b80a90526 0x9e60a2868d0da2 0x89c0d38c3717dd)) (q (w 0x15de13f8c6689bf 0x216c39b870f10e6 0x15dc3914b2990d2 0x31b44a586390cea) (w 0x23445948c3709be 0x8b40b6815f02ca 0x7440d785b904f2 0x137a13cc0670d1a)))))) (q (q (q (q (q (w 0x744033868d160a 0x32b442548d1835e 0x1d5c24a885b08ca 0x26144b481f10882) (w 0x24cc45888c30ae2 0x154433486bb0d6a 0x21bc43984dd13f2 0x89c4c388d110d2)) (q (w 0xb742dc85b70b66 0x7440d782170152 0x9e4033868d0da2 0x1a340e882791992) (w 0x2004475880880cf 0x85c05485b70b66 0x23aa13cc6d1035e 0x85c05485b70b66))) (q (q (w 0x18e216ec6d1035e 0x30413d48d1986e 0x98431c88eb836e 0x132434682dd11a2) (w 0x744033856f04f2 0x98447542dd835e 0x19d4264c4c9186e 0x19c2b7827905ba)) (q (w 0x19e34681d1035e 0x18e433a84dd13fd 0x85c05485b70b66 0x19c13e86d1035e) (w 0x2bd445f87fa8153 0xbac40088090e52 0x2a40368141028a 0x14fc0d782930b72)))) (q (q (q (w 0x9d4626827d0da2 0x19e346806703a2 0x21a4400828511a1 0x9e600186748153) (w 0x1a3614282dd90e6 0x143c37f46d18396 0x211c5928834917f 0x15c442249ff90c6)) (q (w 0x29b44054af59082 0x30fc223880a960b 0x5843fc8a6d0ff6 0x3840a280ff0232) (w 0x2f662aa85049653 0x424583835d0656 0x201c40487f71652 0x28e452a8cc70286))) (q (q (w 0x1403681b70182 0x20141158c491292 0x19c0e881af0526 0xd745878afa80db) (w 0x13241748a3917d2 0x195c0a08a55036e 0x300c1168a091966 0x21b403984df050a)) (q (w 0x30fc41f44c9845e 0x514224888b111a 0x2824659814110c2 0x19c11780731806) (w 0x214403681af03a2 0x8bc149875d0992 0x1b40d781d100ce 0x57c54944c981c2))))) (q (q (q (q (w 0x300c039806d0992 0x28240a1406d83a2 0x7440398c0300da 0x1b453b897680db) (w 0xb7c0d781d100ce 0x1b611786ec80cf 0x83c0d7c2a304f5 0x26641628c3d0362)) (q (w 0x1dac1178b4300da 0x143b3406d80ce 0xb7e20b8c0483a3 0x8bc03683b50ecd) (w 0x2d0c67d82f280db 0x2d0c67d44c9845e 0x19c3c746ed845e 0x252a4bbc22f076a))) (q (q (w 0x5fc07484511272 0x1e54061879d071a 0x196c277830d0f32 0xa9c0f2819d125e) (w 0x6c4029820f18fe 0xb141638c3d13ba 0x1bb44cc8977191a 0x2ac0a28b430b66)) (q (w 0x1b4264822f076a 0xeb41d4818480db 0x1461be80508993 0x83c4cc826d0559) (w 0xb1461e426d845e 0x83c0d8826d06fb 0x9ea136c22f1686 0x2664151837d0362)))) (q (q (q (w 0x8bc5a1826d19f6 0x6dc3c7406d80da 0x1412136c06d00ce 0x25de2ad89398702) (w 0x84c03380710f1d 0x1b6136806d045e 0x9b665582e1169d 0x279253bc2e10ecd)) (q (w 0xa044a64a9383d2 0x273e53b89ce929b 0x1f0453bc0e9187d 0x1f4c3e187490f8a) (w 0x2992587c2e10fa2 0x9ec00e8b29804a 0xbbc0b88107017e 0xabc14289cf1526))) (q (q (w 0x1b44e2824b058a 0x14842328b589813 0x9344878b2e9833 0x11841ef88dc849b) (w 0x3064126826b014a 0x8e41778101030a 0xb141578a9305da 0x1b414289c50496)) (q (w 0x324c3b940a59812 0x1e1c3c287750eee 0x324c3ea424d8f06 0x1f4c3e187c50f82) (w 0x29b412682e10fa2 0x2940838b970232 0x5141578a9301c2 0xb14142824b05de)))))))) (q (q (q (q (q (q (q (w 0xbb2052c06d138a 0x15c4602827d14a6 0x1f143ea8aa9082e 0x1f4439287d30f86) (w 0x9f4602426b8b0a 0xbb45188417088e 0x1c7c3c287750eee 0xb8465587830f0e)) (q (w 0x29403689c504d6 0x9ac2908c4484d7 0x14845ac426b814a 0x294e11a8a8c8b0b) (w 0x2714163817104d5 0x9b2546c14500da 0x9b6052806d046a 0xa5a4e7c003139d))) (q (q (w 0x1ddc3c18a3111f6 0x2c3c554c7870e8a 0x1b417682b513e2 0x2a36546814504da) (w 0x2a34587c289139d 0x9b45a1806d014a 0x2c44626826a951b 0x27141368a8d191a)) (q (w 0x2c3a135c14500da 0x9b45a1806d014a 0x2fcc2078bfa951b 0x1c7c3b984511462) (w 0x1e143ba87450f06 0x13bc23782e10f0e 0x148c66585b309b6 0x32345798179153e)))) (q (q (q (w 0x2a344e782ed056a 0x9ac052826d1686 0xbca135c06d138a 0x1b45a1826b161e) (w 0x310a135c26d014a 0xa2431a852385c2 0x9b4052806d05e6 0x148e2918b4e939f)) (q (w 0x58a587c0a500da 0x167c36f866916ce 0x114417085b30ae2 0x1f0c3ea87490fa2) (w 0x159a597c2e10fa6 0x1df43b989d30782 0x28c42cf86df0d7e 0x1e1c3a284510f06))) (q (q (w 0xad41f68b2f0eea 0x2c3c14482ed191a 0x1b44e285b304d6 0x1632135c9cf04da) (w 0x2bcc26d871f081e 0x22c45548a290ee6 0x1e140a285b30dca 0x1dda554c7831462)) (q (w 0x167c286845b153e 0x1e0c5188aa90b3a 0x32342d987870e8a 0xbb41f682b5138a) (w 0x2aa603689cf04da 0xde2587c3cb0871 0x2a7a597cca915e6 0x2f74237841f1616))))) (q (q (q (q (w 0x2cbc14b87c515e6 0x1f442b88a2909de 0xb843e987d50e92 0x32340a285b31552) (w 0xbb41f682b5138a 0x2aa603689cf04da 0xe9c28582a71541 0x1b44e2826b06ba)) (q (w 0xb843e54b6794aa 0xb843ea4bfb8efa 0x2d9c1764c098f0e 0x2d9e1368aa90346) (w 0x101c38f8af30eed 0x14346774c37881e 0x2d9c2ae855b09b6 0x1e0c3b98a31186e))) (q (q (w 0xad42d982e10f0a 0x323460489cf05da 0x2d9e03689c504da 0x2f7423784ef18c9) (w 0x2c863df81a31642 0x2c843e28379052d 0x1f4c3a487d10ae2 0x5142d98aa916ce)) (q (w 0xbb41f682b504d6 0x27146468c09139e 0x1b4291806d04da 0x116c602406d814a) (w 0x2a3403640a5882e 0x28fc20f84a880db 0x1f4465389430882 0x2f7460482ef056a)))) (q (q (q (w 0x1672135c0c50b66 0x2843a3859b021e 0x34c06883bd0666 0x16cc05983fb07f2) (w 0x1f040598ab70b72 0x17b432e897d1866 0x164436c86cd0d9e 0x1da403687cf0b66)) (q (w 0x329c38087bd0f12 0x9ac0bc81810e92 0x2f6a050c6351812 0x31d422087c31666) (w 0x1f441ff8aad1286 0xb1c5a781cd1796 0xbcc17782b5058a 0x1efc3e48c4d15e6))) (q (q (w 0xefa087c5b317ba 0x5140a38749058e 0x271408787250142 0x1672050c7691812) (w 0x16cc28784b114d2 0x1144603410f8b6e 0x230c3e1826b8d9a 0x1b4c59787c117d2)) (q (w 0x1efc3e487cf0b72 0x1f443e985b317ba 0x103c209864884db 0x230c00883630732) (w 0x22c426984f90a96 0x1b9445489fb0d6e 0x43c2ce86df0dce 0x9b43e6850f0962)))))) (q (q (q (q (q (w 0x16cc5fd8a5509ba 0x1f1c60487cf0b6e 0x463e882b50fa6 0x3a4199c45116c5) (w 0x1c04008872486f3 0xfb40c0817f0e92 0x28413e82ed05e6 0x1542008c06d0fa6)) (q (w 0x1adc2cf83ed99ca 0x230c36786d512fa 0xb1c5e583ff0a47 0x16dc57982ef056a) (w 0x1b6626e85b317ba 0xad41748ca70a45 0x137410b85b70b66 0x30243e9801117f6))) (q (q (w 0x1d1a291c06d0f9e 0x16cc2a685510732 0x22ec2ce49cf8b6e 0x22c446187b30832) (w 0x273c35986b512fa 0x13742d9845d08be 0x104c3d948bb84fe 0x25f4458859b1186)) (q (w 0x1ace2d986b30d6a 0x1534287826d0f99 0x5e43a488bb0d66 0x1b64392852305de) (w 0x16cc0d081bb039a 0x1ef43e387890b6e 0x1f3c5fd84dd042e 0x28413e801114aa)))) (q (q (q (w 0x302403689c50fa6 0x1dc0368011047a 0x159c2118ba284db 0x8cc35c82ee8847) (w 0x4413687010302 0x27143e980a104fa 0x4437987d28023 0xbac67d40119812)) (q (w 0xab410584de8143 0x130c67d426d85e2 0x21bc2b888768a47 0x15c461a46b390e6) (w 0x1acc0018675125e 0x1bce14282890db3 0x21cc3d9c6d119f5 0x25f42118ac08f7b))) (q (q (w 0x1b3436789fb0d7e 0x21ac26e84b10b1e 0x21bc43b884b10d2 0x9b2211c5b310da) (w 0xa1467d80a105ca 0x108c0f285068143 0x1ef413880a1098e 0x2954379827d00da)) (q (w 0xc0cb426d8022 0x1ea405044238986 0x28614282890022 0xad427d81d70559) (w 0x21ac2878c470962 0x9c436689fb17d2 0x9b443484dd0b1e 0x1bcc13e85b70b66))))) (q (q (q (q (w 0x1ef414282890846 0x44437806d10da 0x1ea2008c0a110ee 0x15c444540a18496) (w 0x114442a426d911e 0x6c41be44c38ec2 0xbb2379c2ed041e 0x1ef616289e50412)) (q (w 0x89c17682a30de5 0x28542a646f38346 0x16cc25884dd0ad2 0x89c17648bb8b6e) (w 0x273e08382b0938b 0xe1250ac0b31649 0x128c534cbf105fa 0x2a3626e858e8947))) (q (q (w 0xc0c17f830d16f9 0x39407185d48607 0x16e42d98bfe9553 0x2b061198c42956f) (w 0x2c8617782f3058a 0x1db40a281570dfa 0x2d9e0da827a9667 0xdd43c24b7d847a)) (q (w 0x287c3c18b33092e 0x19c3b585b90b66 0x1ddc3bc87650ede 0x1db250fc71f189a) (w 0x287c3c08bcb80da 0x29fc5238924943f 0xb2c12582aa948f 0x84c11480a08597)))) (q (q (q (w 0x2fc0db806304f6 0x339a5f8c77b0ece 0x15a437986c7185a 0x6dc13d82410142) (w 0x7944e98767017e 0x23ec3bd85b90b66 0x2fc43c1877d0eee 0x1b1e033876b189a)) (q (w 0x83c1258c390ed9 0x1405f81b704f6 0x3424363877b0ece 0x3134033876b0b2a) (w 0x2b9c4e546c78e3e 0x313450f87450d8e 0x1b1e033876b0e3e 0x310a50fc2330141))) (q (q (w 0xbbc5f8c2850512 0x5140aa8745058e 0x2fee4e580670ed6 0x1e1424b88bd1185) (w 0x16cc47d8d090efa 0x1e045fd85950b72 0x1b1c3bb89cb00da 0x19fe33f89248d8f)) (q (w 0x310a45ecc9b0429 0x2fee033876b1526 0x2ffe0368c851395 0xdec603c5830b55) (w 0xdee0d0852b062e 0x19c3b58c9b0c81 0x272c11581b106f6 0x302652a8c2a86f7))))))) (q (q (q (q (q (q (w 0x1dac1bd852903ca 0xdee4e5822b00ce 0x163c2b383cf03dd 0x27dc35886df0b1a) (w 0x13ec35089fb1162 0x1d943b789d309ba 0x143c2db85b30ef2 0x34243c287830efe)) (q (w 0xa243b645298f0e 0x31061428c429867 0x28da619cc330eda 0x32dc38f4a378b66) (w 0x16e42d9896e988f 0x1d1422d877692df 0x2c92627c175166e 0x110c2c14c57881e))) (q (q (w 0x2302221cc77188a 0x16e42d984170736 0x319621889ce98b7 0x2fca636cc85041d) (w 0xf042dc845115fa 0x2fec0368c2a98eb 0x1d9c0db81b51396 0xb346674bfb94aa)) (q (w 0x19c3b58bfb1622 0x22f645e8b1097f7 0x14a43bf81fd021d 0x1b43c08c2b09ba) (w 0x324410a89cb0ed2 0x9ec45e87871a12 0x29543be878317f6 0x43e15a87851866)))) (q (q (q (w 0x19c3b58bbd0ed9 0x19c3b5810f054a 0x22ee28788ba917b 0x19043be82170efe) (w 0x31b43c08c9b041a 0x1e1c12582410f0a 0x43c3c188bd1462 0x282106c0670ed6)) (q (w 0x43c3bd820d0362 0x1d9a106c0670ed6 0x1b460448bd836a 0x274c3be4bfb9396) (w 0x1b7c35f85691813 0x2fec3bf850f0b3a 0x1b43c38a310f02 0x1e0c10689cb1622))) (q (q (w 0xad42d9810f0482 0x92c00d827a821f 0x1dac0db8c6d042a 0x1b44e58c3300ce) (w 0x1e1426e87810ece 0x1dac08789e2841b 0x43c15649e380ce 0x7ba588c0670ed6)) (q (w 0x16dc2878ba307a6 0xf4c221878687a7 0x1adc36686df1186 0x15a451b86c50d7e) (w 0x1d943b7877f13a6 0x43c3c187850ef2 0x1e04588824113c6 0x1dca1e9c20d1796))))) (q (q (q (q (w 0x1ad445888c3186e 0x3114177850d0a9a 0x1dec64682171872 0x1e1461985b70b66) (w 0x19c3b5810f03a2 0x2f2c3c08b1113c6 0x1bf2106c76d041a 0x30cc17649e38442)) (q (w 0xf4c1068c2a946f 0x2e12106cbcb14aa 0x1dec050850706f6 0x43c033876b03a2) (w 0x8343be437b9396 0x319452a850a841b 0xac42b785ab0232 0x43c3c1820d1462))) (q (q (w 0x110c17780670ed6 0x28c4156824b1866 0x1dac0878783041a 0x110a1e9c53f00ce) (w 0x14fc1e98a5506f6 0x83451882ad0496 0x19c3b5810f0f06 0x2ffc5c289ca841b)) (q (w 0x92c106878100da 0x1dac0e8810f055a 0x110c294410f80ce 0x1dac0f281d70f02) (w 0x8363be810f00ce 0x16dc4fd8ba509fd 0x1dd21bdc10f03ae 0x28a21e9c65d18ae)))) (q (q (q (w 0x2ca40834b1199c6 0x2140ba82af0372 0x8240e281e9047a 0x19c3b582ed05de) (w 0x1db4036810f1866 0xb1445e8c429653 0x19c3b58b29117b 0xeec6414b298eda)) (q (w 0x315c1fc8bf30eea 0x1b34367865d12fa 0x2fc38f8c471186 0xb243c38a310ece) (w 0x43c2dc82b5054e 0x2ac3c1806d0f02 0x1db4033876b04f6 0x2ca43b987850efa))) (q (q (w 0x5e41264ba59866 0x29942808107188a 0x68411381e90716 0x324407082ed021e) (w 0x8c3b682ef028a 0x1dac5d282af0ece 0x30cc594827b00ce 0x2cdc62786c6849b)) (q (w 0x1e1c29481e5047a 0x43c0eb80670ed6 0x1df43b6806d0f02 0x8f404583888a53) (w 0x230a363c76d00da 0x274c1bd856f0d9a 0x1b1c0f2877f18ee 0x1c7c207824d0a52)))))) (q (q (q (q (q (w 0x32443b38023017e 0x1dcc5d282ed05de 0x2ca413d877d0f0a 0x43c61980670ed6) (w 0x9363b6806d0f02 0x1dac126877b0141 0x1b4106437b80ce 0x43c151824b0eda)) (q (w 0x836033876b049a 0x9341518a370ed9 0x14a608780670ed6 0x230a363c65d18ad) (w 0x1dd45188c5712e2 0x92c280835d188a 0x2bcc38f81e90f06 0x51426e88f50eee))) (q (q (w 0x16cc2db85b9042e 0x287c37e806d0f02 0x30dc3be877b0a52 0x43c12682a305de) (w 0x30cc3b680670ed6 0x25c610687850ee6 0x152c18d83d30d61 0x320428689f30da6)) (q (w 0xaa44b8850515f6 0x7a43b381d10f06 0x1ddc579871f14aa 0x30dc3be84dd11ea) (w 0x1bf40a287850ee6 0x14a410b877b143e 0x16dc2dc806d0f02 0x93415182ef0b66)))) (q (q (q (w 0x1db4033876b021e 0x235a0e8c20d1866 0x16342c985750192 0x1af435a85eb1162) (w 0x9ac46143d38aa2 0xd743c38a310eea 0xe346408501188a 0x1c7c0e880af07a6)) (q (w 0x1ddc5cb8af30e8a 0x51461b84dd11ea 0xbbc3be87850ee6 0x14a410b8a1f0dfa) (w 0xdec0dd820d03d2 0xa8c3c187670012 0x1dbc3bd824d0496 0x16dc2d987790eca))) (q (q (w 0x30cc033876b0b72 0x1db40368781021e 0x74620788da821f 0x8362de86e317e5) (w 0x7541d98015006d 0x167200ac2350aba 0x1b3c4be84c916d6 0x103c00a84db0b1a)) (q (w 0xbcc0bf81810e3e 0x1c7a00ac5bd046a 0xffc2078441123e 0x1e0429988db041a) (w 0x563be810f002a 0x116c24b892717e5 0x543bb8b3311f6 0x1e0c1638745056a))))) (q (q (q (q (w 0x34241628c430512 0x1e1c3c285bd0ee6 0x8d466540158592 0x230c2c6878109b6) (w 0x75611a8a9e806f 0x7543c08be918f5 0x1c7a0eac7870a1a 0xffc207899102fe)) (q (w 0x167437288b1006e 0x1e449d89c303aa 0x1e143b985bd002a 0x9ec52a8d090efa) (w 0x1e1c15a877b117a 0xb1462182890592 0x15ac1f58036802b 0x1b7c37286bf1162))) (q (q (w 0x1e0c49d81d50b3a 0xde3c385bd0ee6 0x231c28386df14bd 0x1e20eac10f17be) (w 0x16f429d81d5006e 0x1bcc3be87850ed2 0x1e1c15a8a551a12 0x9041628c430512)) (q (w 0x5600a82a30592 0xd7454e82fd0655 0x7564638b64806f 0xbcc25481cd0245) (w 0x102c2c6412382fe 0x9362de87470c12 0x9ae148817f05e5 0x1c8a1bdc2cd055d)))) (q (q (q (w 0x1a121d9c7370006 0x64a294c86b0006 0xae40c4454b8006 0x14ec29c88788b73) (w 0x10403387b88dc7 0x1cde07387528de7 0x24223dcc131120e 0x19c29c81dd0bb6)) (q (w 0x77429c8a848bb7 0x3e439b48bd80ce 0x235e16482ac8e6f 0x177a48fcb431879) (w 0x105c46549278b8a 0x1e4431873f0b8a 0x252c224879c92e3 0x252a4e1c0030cb6))) (q (q (w 0x55c00349f38006 0x2a160018a378cb6 0x55e0ab81550df1 0x1f7254fc5c51199) (w 0x2ca6393876b0166 0x19c10188f3120d 0x27ce42d89f291e7 0x2cce43480030c71)) (q (w 0x23ca59bc2d305dd 0x305430348f380b6 0x2dae1d6855c96cb 0x2e5e03385bf0b75) (w 0x58a593c067164d 0x19944ff4ba58cd6 0x2f7e170810e9797 0x2ed25fdc8991009))))))))) (q (q (q (q (q (q (q (q (w 0x1d3c5564bff8a1e 0xf8c20f474f8eae 0x1b4c0378a8a982b 0x6ce0d982129867) (w 0x3e461bc05b0261 0x14e40ee88f2988f 0x319602d8772989f 0x2ba2636c4530c85)) (q (w 0x31b263dc45708a6 0xaec2eb4c6d88ae 0x31fe2a3859a8baf 0x1b32640c0531931) (w 0x29f427d469d8d3a 0x321622384989907 0xa5a410c5311041 0xd7457f4c9182aa))) (q (q (w 0x1476301851c9927 0x2e5a301c0e70ea1 0x320e298850f1906 0x12b21e4c3c90c0d) (w 0x2d265a48c9b8756 0x261a535ca6b0e11 0x5c414782f30522 0x5fc5568990993b)) (q (w 0x27ae1c689ea994f 0x32741478227130d 0xc5c2318bf4993b 0x32be168898697eb) (w 0x19c14f89410269 0x16fc1cd8c849967 0xe6c22d85de990b 0x32de2df8079106a)))) (q (q (q (w 0x96e12e825b1331 0x36406a80170691 0x11aa00bc26304ce 0x14cc41d40d58686) (w 0xd2636984a481b3 0x331e03c84651275 0x332603c8cc11191 0xec2667c39b0a9d)) (q (w 0x338e25484ab0836 0xe1a672c537118d 0x13b2608c8a11822 0xcc626a84d90662) (w 0x23226cc23916d5 0x236033853903ba 0x261a276ca11122d 0x1742e94a1185a6))) (q (q (w 0x14842ad4b6b80be 0x2d360c08b4c99cf 0x320a675c1dd0535 0x14ec4634c838962) (w 0x33be258856c99db 0x232a14cc2170531 0x14c0a04cf58882 0x33e630d80671212)) (q (w 0x12c456f8a8909fd 0x83463e88da9a07 0x33960338ce49a0b 0xa7a671c17d19c5) (w 0x182e0ee89090c16 0x9740d0801704f5 0xf40fa804c802f 0x168405680b106da))))) (q (q (q (q (w 0x25f45658115053e 0x19e447485f30bc2 0x39c15e80670d06 0xa141448986807b) (w 0x32ba08ac7f7009b 0x45417782f30466 0x8cc50841f58fee 0x1fdc08a82ef05e6)) (q (w 0x1d7c2b88762822b 0x240c4ed887884bb 0x240e1e0856a86db 0x852683c04305ed) (w 0x17bc07d4d0b80e2 0x14e446540fb8b9e 0x7ec10980408bdf 0x7ee10b80530352))) (q (q (w 0x125c24d839718f5 0x34361cd888e98f7 0x36a687c4470b3d 0x15043c14035806a) (w 0xf040b14d118f02 0xe6c29a85de9a27 0xe6c203888c9a2b 0x2ada68bc499092e)) (q (w 0x17da68cc45b06ea 0x346e5c383c11826 0x75268ec4470cc1 0x134425941d5888e) (w 0xfc00680fa89a3 0x4cc1fc83fb0136 0x19dc474865d1556 0x84a006c0b30d06)))) (q (q (q (w 0x152a01fc2290362 0x2aa4574409b834e 0x19c41f7842881f7 0xd8c02f8cd88453) (w 0x10ac5c383c5079e 0x267419a88e90852 0x2b7c2ef86071196 0x1c621e2c0e90892)) (q (w 0xf1444843cf80b6 0x20ac43887b10ec2 0x1c5c37f888a8a97 0x23c4114812e99b3) (w 0x10941fc42299196 0x23c4465812f0cca 0x347e0f482ac884b 0x2142690cc0115d1))) (q (q (w 0x1c2a691c88f088e 0x2142692c71b088e 0xaca693c75d01d2 0x2ba2694c7a90136) (w 0x91a22cc45908aa 0x23a45c34d2b813a 0x3e41144d2d8c0e 0x34be0ee83c88453)) (q (w 0x130626084bd0b19 0x1aaa698c5fd170d 0x1aae2cd859f06d2 0x20cc3a883c51081) (w 0x34ce40688370f2e 0x10f269ac003000d 0xc3c17f830d0902 0x14ac2d6443d8602)))))) (q (q (q (q (q (w 0x34de22482288903 0x215444a84470451 0x292652488868453 0x321a683c3631a0d) (w 0x101c41d4d398c12 0x34f6001865a9a77 0x213a69fc0030cad 0x1d326a0c889088e)) (q (w 0x11243a64d439246 0x2c9409484289a8b 0xd4421641298782 0x25142cd40f781ee) (w 0x110c11a87a8928b 0x4c26a3c2c91316 0x101c4644d4981ce 0x220c54688869a97))) (q (q (w 0xb4c2114d4d90f2 0x52c0a886fa9a9f 0x354e16982dc9aa3 0x1e026aac2d318ed) (w 0x39c35749e393c6 0x1fbc44a87610f0a 0x1fac0ee88829aaf 0x1fc448387869ab3)) (q (w 0x356e0d0823c920f 0x1bf26aec17b1799 0x7b25d5cd511756 0x52c5654d5f80da) (w 0x358e0a487549ac3 0x672301c6030fb9 0x101c47a4d6585fe 0x1e0437e87730f0a)))) (q (q (q (w 0x39c1e44d6793c6 0x35ae2588bb49ad3 0x8d46464d6d8eb2 0x357e6af80409adf) (w 0x10926b8c14f0e51 0x1a32212c4090166 0x1a3617882ef0466 0x23326b9c0030f39)) (q (w 0x34dc4264d758736 0x1c7269bc7e70eb2 0x1d126bbc14f0296 0x35e66bb871f02aa) (w 0xbbc17682390309 0x34fe4368d3e9af7 0x1fba425c84b1ae5 0x17ac03f4d73882e))) (q (q (w 0x26c46b407f91d2 0x35fe4c58d7d8142 0x55c38e81590df5 0xecc0aa8d3c82af) (w 0x125c22387b69b03 0x1c0a6c1c5f50cee 0x1c9a6c2c13300b6 0x116c3b04d739ae6)) (q (w 0x311c55586f89b0f 0x16c0994d8981f2 0x36245948d849b17 0x223c22d875c9b0b) (w 0x363611c8d3e9b13 0x362a6c3cd871129 0x16c37c4d8b8166 0x1dca6c7c1311556))))) (q (q (q (q (w 0x214a61bc709186e 0x41421e4d919562 0x364e264855a887b 0xbca6c1cd831575) (w 0x2d4c3b14d9582ea 0x1c7a6cbc743108a 0x24d26ccc15102b2 0x6ac44349358512)) (q (w 0x221a0d5c719111a 0x30d224ec88d093a 0x5543ab4d9b9562 0x214a6c0cd810766) (w 0x215c3cd885106ea 0xdd640888550ea6 0x21144218af50b3d 0x367e1688c349b3b))) (q (q (w 0x1bc4097896b16b5 0x25ac47b4b5b8166 0x2f3247bc6f113c2 0xd746054bcd82ea) (w 0x7dc52a86e31b43 0x2cc5ef88f71b47 0x155c15d8a5e9b4b 0x297e2c684db09c6)) (q (w 0x22c468487850efa 0x2f7c56f86f112fa 0x369e3b587650ede 0x369c6d4c53b0ef9) (w 0xd141768cab049e 0x115c2298da50e8a 0x23da6d3c45b071a 0x2bec0cb4dab8166)))) (q (q (q (w 0x65e4f6835d17d2 0x1e041cd853d0df9 0x65c6d58745068a 0x2f7c0fb838d1b4e) (w 0xeb4389419788b6 0x23a40598b5c9b4f 0x126c33b865d0d06 0x2d746d488f096bb)) (q (w 0x2f7c0cb849b1266 0xe346d241978882 0x36965ef844116ba 0x36b63c18da91561) (w 0x36943c28daf97be 0x26f20cbc19704fa 0x5146bc814f1882 0xe220cbc0c5032e))) (q (q (w 0x232a4deca651b4e 0xc7c4de8a6513da 0x19740fb85ef07f6 0x14c02d84970cee) (w 0x23a45ef80b30266 0x17be0cb84970d06 0x2f7c2f78da91195 0x151c2c645ef832e)) (q (w 0x26f637888b10dde 0x143c53f821f0bad 0x25c18f8a9d0efe 0x15f457489890caa) (w 0xe544de8a310af6 0x19dc24a838d071e 0x231c35b897d12d6 0x34445cb8adf0de2))))))) (q (q (q (q (q (q (w 0x1dac3c28ba70f02 0x1bf43b787650ef2 0x35e46cc814f068a 0x2f7c0cb85ef028a) (w 0x220204bc421018a 0xe3447b41978a76 0x15ee0cb821f919a 0x53c5ae838d1b55)) (q (w 0x53c059857a8afb 0x25e5ef80970f0e 0x21322bdc2d11095 0x53c5ef821f0a76) (w 0x175e04b84470166 0x35044288221117d 0x17be2ca84471a4a 0x215a29ec2d50a79))) (q (q (w 0x195621288cb0bae 0x208c3d585d70609 0x23de447888b10a2 0x232c53fc44116b5) (w 0x53c5ef865496b7 0x2d6a32ac409012e 0x1c2a5adc409029e 0xc7c1c483ad1b0a)) (q (w 0x4cc1fd805300b6 0x1a0c33b88e90cba 0x16c2484b5d97be 0x2f3444988570e36) (w 0x2d7424b89f10bae 0x53c0628bdf091e 0x310620480970166 0x102404b814f11ed)))) (q (q (q (w 0x195429a85390a76 0x1fc46c188568cab 0x310424b82850bae 0x31404b865516ba) (w 0x25e0598409029e 0x29542ebc521037d 0x23de3718b5a8cab 0x7dc10f86550dc5)) (q (w 0x2f7c0598409029e 0x2d74452821e96bb 0x2f7c0fb809716bb 0x25e0598409029e) (w 0xa141628bbf1af5 0x142c26380a10136 0x295447b835d0a0a 0x2f7c04b80c5091e))) (q (q (w 0x2d044f68b5a91ef 0x2f7c0fb88f716b7 0x21f4223830491ef 0x213444087a5103a) (w 0x87c29d8539060b 0x214468e888a977f 0x23dc5df4c41911e 0x2cc204814f17be)) (q (w 0x2140458c9891ef 0xa1467882ef047a 0xd7452a850b0136 0x110a688c2c91316) (w 0x360e1648d1d9526 0x29b417781191af5 0xabc04d82851526 0xb244c580a1055a))))) (q (q (q (q (w 0x369605082ae9b0b 0x3614452812f01c2 0x25c47b82c91316 0x3145ef848f03ee) (w 0x2a7204bc0b3029e 0x15f247bc31f071a 0xbb416d81211b46 0x684204823505e6)) (q (w 0x4865ef80970512 0x4845f489ed043d 0x10240a78bdf03ee 0x2f7c5df8a550166) (w 0x2d740598409029e 0x10240a78bdf03ee 0xc3419541218166 0x13bc01b8b350f2a))) (q (q (w 0xb1c26481851762 0x68c11a82f305da 0x3142478b5b0512 0x53c5ef81f7177e) (w 0x48404b80b30812 0x325418d83ca8afb 0x29ca5adc10108da 0x1e6c4088851001a)) (q (w 0x22942128b5b0e16 0x8cc11a81850216 0x15f41648c8d05de 0x25c14481210526) (w 0x2f7c24781f70812 0x168a006c14f018a 0x25e02d839b0442 0x612085c17503e9)))) (q (q (q (w 0xb6c17782ed0466 0x241c42b41218342 0x8cc6ca812083eb 0x34942f78d0c8243) (w 0x19322bec49b092e 0xb722d1c45b01ce 0x221a2f7c7b71b36 0x16c4f0464d9aae)) (q (w 0x236a483c7091023 0x2d7641f883b15ea 0x222a5d8c8431982 0x12d25dfc88f1562) (w 0x23242c9825d08b6 0x1d62686c6f11162 0x22226abc25d1186 0x2efa6cac7f103ba))) (q (q (w 0x343624b8d871a1a 0x1b7c13f845314bd 0x232c1c683670d9a 0x14ec46688c71192) (w 0x330441d8bb10ae2 0x1e5c40687dd1086 0x2f7c2478841108a 0x366e006814f018a)) (q (w 0x221c5248c831119 0x1fbc44a889110fe 0x1c0c2878d6a9907 0x1c4c38a87170e36) (w 0x369e20b88429b47 0x21a26d8cbbf1119 0xb7405086d91186 0x230a6d9c24b1a7e)))))) (q (q (q (q (q (w 0x1c6446a871518e6 0x36de46d88689b6b 0x34fc16e80a10db2 0x1eb424b4db98496) (w 0x224c442875f08b6 0xabc11a80a08f5b 0x1d44163810105da 0x9f441f845b1066)) (q (w 0x232446d88cb0dba 0x20e441d8af50a76 0x53c5ef8843108a 0x346d38d9b001a) (w 0x1d84073829e9b37 0x1c626ddc7ef1492 0x231c50d48f391e6 0x29e61698a789437))) (q (q (w 0x36146b7c2891add 0x2a6c18982689b0b 0x2a241c684fb0a1a 0x23340ee84b10882) (w 0x1f7441e88cb15be 0x20ec6c285d70a76 0x7dc4208a551072 0x53c0628bdf091e)) (q (w 0x123c6608d9b001a 0x24f44284dbd818a 0x286a49ecc2f11de 0x319c3814dbf89ba) (w 0x319e3f787e70fd6 0x192253cca790329 0x134c3a881ad08aa 0x1c242a3810b09aa)))) (q (q (q (w 0x1a441cd838f176a 0x232c25883951512 0x20f456f86f1119a 0x210441d883f0fba) (w 0x6b60fb88a5106e 0x34ca1c7cc6b0fbd 0x1c24605810b06ba 0x20fc0d688cd0736)) (q (w 0x7dc4528a55029e 0x36f40068bdf1b4e 0x8cc6888d329b4f 0x85c47a87090a7a) (w 0x20fc0fb88a5191a 0x20fc26e8d1d009a 0xb245ef88431076 0x36f46d38cc103ee))) (q (q (w 0x123c0a7800d1b36 0x33a4318400d818a 0x2e9c144834499d3 0x4841a24d9b979a) (w 0x28c452f4da785de 0x1b7c6d7878304fe 0xe3422b84530d9a 0x14ec54f88cb118e)) (q (w 0x1d943b78bdf0efa 0x1e1420b876b0f0e 0x366c37e4457801a 0x115c0a28d791b32) (w 0x66a22bc00d018a 0x31b43a3859d0576 0x9fc1ca84530dbe 0x2a7c46588c70502))))) (q (q (q (q (w 0x1d943b78a311562 0x1e1420b87870ef2 0x1e0429a8bdf0f06 0x297e5f88da688a7) (w 0x23c449989bd0929 0x366452f86fc98db 0x115c22981451af2 0x343b580c5091e)) (q (w 0x51456e8d7888a7 0x310c16985ac88af 0x297c11a855a94bf 0x1dfc4e98bb50a1a) (w 0x1df43b581f70caa 0x86c5438c8894bf 0x15d414086430336 0xe5450d856f0ae6))) (q (q (w 0x297c3c084dd11b6 0x232c1c6844106ce 0x1de43b2876f153e 0x231c358841708a6) (w 0x14ec3c18adf1512 0x343c2877d17be 0x2fc422980c508ae 0x335c6bc421b801a)) (q (w 0xe6c3c04453828a 0x5d412586fd1956 0x40417782ed055e 0x1dd422d8745002a) (w 0x24cc36e88cb0936 0x28c446d401591e2 0x23ec229801488af 0x3145ef877d0a76)))) (q (q (q (w 0x114e00687870436 0x9f43c284171b59 0x345ef878708a6 0x2b76688810688a7) (w 0x2846c18d11855e 0x23d437e853d0466 0x85c3bd878509ba 0xb241778145191a)) (q (w 0x114c6c287810a6a 0x7dc24780c50436 0x34666800d0efa 0x34fa006c00d17e2) (w 0x33a4357421b851e 0x220c10d8c2f0eba 0x14a2229c88f0fd6 0xb446bc46af851e))) (q (q (w 0x123c37c81210766 0x34d25f8c14505de 0x5446a8870f051e 0x33a65ef821e999b) (w 0x34d65ef8603186d 0x153a6bccb550765 0x14e43404d399a72 0x1a065ef88870c9a)) (q (w 0x1c6269cc5351a71 0x34564468d871a2a 0x321a6ccc4070ce9 0x321e26e839b0442) (w 0x1cbc6608b4518f5 0x19dc2fe813101ea 0x16c29d88c711e2 0x1d0c37c873902a2)))))))) (q (q (q (q (q (q (w 0x1cd4390872b0e4e 0x3d60068bdf091e 0x1b7a0a8c0250371 0xc2ce863919da) (w 0x6fc5a2c4c70a1a 0xad411a87b70db2 0x5c41478ac705e6 0x36844f84c7b83ee)) (q (w 0x2f7c24781f71196 0x340443f4ced9756 0x220443e87110eb2 0x33b6676853b0fce) (w 0x1c643b0805b1a91 0x2f7c69a84070fde 0x34ec43f4d019756 0x34042fe88f10a76))) (q (q (w 0x31ee5ef8c7b19da 0x7dc676c1e71855 0x3d452a8c7b1a77 0x5d40908d7881eb) (w 0x232c22d871c8243 0x2fc40908cc10a76 0x2f7c24787430e72 0x3574676412180ee)) (q (w 0x7dc07a8a550242 0x25c38840f5801a 0x21ec3f3888110f2 0x1c542878c88812f) (w 0x1d62090c71b0e26 0x1f9c44088790b46 0x101c08545a390f6 0x220c13680488217)))) (q (q (q (w 0x143c6384bf19116 0x21e42b88c2498e3 0x31ee43d888110fa 0x138a2afc55f1125) (w 0x9441b28517077a 0x2ed456a85690b1a 0x12c42b88ab11a06 0x330439f874103ba)) (q (w 0x1d0c39d87390e5e 0x1b34390872b0e4e 0x2b7c5198a89118e 0x4ac10f4ced8dc6) (w 0x101c0ee89090792 0x32bc3578c3b199a 0x2f7c303861b05ba 0x35641014ccd856a))) (q (q (w 0x25c090805b190e 0x7dc66682351906 0x181c30d88c70d62 0x25e10b86e317be) (w 0x1edc5ff84b118f5 0x320c61a86af1876 0x25c5e68b511b1a 0xa3c56382f3056a)) (q (w 0x231c36f81f702e2 0x2f7c3718adf1512 0x36c12f827a812f 0xcf41a3834b15a2) (w 0x2cfc26287950626 0x321c617813084bf 0x97c2d18db500b6 0xe344f8843d0d32))))) (q (q (q (q (w 0x33a454f88cb0156 0x7dc5d58d351a02 0x17f446386cd0d62 0x25c34086e311e2) (w 0x123c5ef800d19da 0x36546b4425f81ea 0x114c6ab845b0fe2 0x2f7c46386cd1196)) (q (w 0x1d721a5c2b50dc6 0x1b341a5814b1aae 0xd2e3718bdf118e 0x1d446ce845b1089) (w 0xad41a5843d880e 0x5ec6ae8b5105de 0x33b404b868104be 0x3d437188c70dbe))) (q (q (w 0x25e0068bdf091e 0x5c41478cab05e5 0x236c08586fc81eb 0x28c407a8781190e) (w 0x1ac4006871f0f0a 0x14ec5ef8783118e 0x1e1207ac0970efa 0x1d1422d82bd041a)) (q (w 0x1df429d878301ea 0x2f7c04b876b0f0e 0x1ce429d8cc8812f 0x15c413e8bdf091e) (w 0xa2c3a087430e7e 0x232a04bc097001a 0x229c37c40f59982 0xb54176853d042e)))) (q (q (q (w 0x97e14483b28217 0x186c085834b850a 0x1cec29c81dd0c0e 0x7dc38f87270caa) (w 0x42e04b800d17be 0x231c39c86b1190d 0x1be4229c7410a6a 0x42c39e8bdf0a7a)) (q (w 0x3404b82d5171e 0x3416a8b8f0696 0x1b8c697410b812e 0x35ec15a86550e76) (w 0x1c740738bdf03ee 0x123c1a587270e3e 0x168e006810b012e 0x135404a82430b71))) (q (q (w 0x7742588af10792 0x295426e8da10e76 0x1a44098805d0e72 0x23c437887310bfa) (w 0x1cfc3a083c5025e 0x1c8439a8bdf03ee 0x1c740738d770e56 0x14d4393871f0216)) (q (w 0xf1600685a30e7a 0x34f22d1c22111e9 0x1d5c16985b98466 0x52c6a882ef05e6) (w 0x17fc0984681828a 0x1c6429c80e700b6 0x195444387ef0ec2 0x1abe14581f71aba)))))) (q (q (w 0x215254fc17b0229 0x1abc452854b1b42 0xf1452a8bdf0216 0x1c622a5c1f7012e) (w 0x333602d8ad182f6 0x39c15a813105de 0x17843f787611b76 0x152c47886070bfa)) (w 0x2f7c0fb86af114a 0xf14145810b012e 0xa97 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(1,125356406538375),(3,9664774160),(6,58336500544047234823872537),(8,623989788998470468737870323758),(10,17631448870454155967281090608106508278944984465438),(11,57128534193849857373028496),(25,55616823422433217888854151),(26,65288783422201560281809041),(27,129207314809032),(30,32245807291462555348314668855016078309596625838096),(31,96218610016398),(32,95663820357678),(35,16616688715103144019930474951534026758),(36,13651113095330943262770),(38,12953526358),(39,13624279181),(40,15906078861),(48,720663361621205127),(51,516155),(54,132504104452159),(58,936859784845705360),(60,1835103),(63,589384679741348435351477003970130569469966),(70,38689574254271261716135983),(73,2268352339660451890939053325606752926706107787283620184089),(75,623980117333528498943170428975),(77,125356406562984),(80,125356876390568),(82,2535600817008393585952042715947033),(84,101716705271910),(93,87421443252359),(101,1139539913509396685),(106,626470506366924345523415040176),(108,7584211030),(122,4543636123679601878832950389751840),(123,104576031423285595711201291),(125,16617053857906804222867422093791944710),(133,477901076044647129176655773743),(135,10603716638),(138,139098959519830),(141,941344690761965702),(142,121508115734677),(144,500937519657846347408922769383509635498000),(145,8302007716804031750297),(148,57496047686536682561383837842467463199),(151,316945898985363879305039527958),(168,109413085282471),(171,702645114417979425),(177,12765709898993713274909),(195,132504641192071),(196,2089335797133173826439968242941962),(200,13020487814),(201,13020520582),(202,12483723443),(203,138546787508271),(205,14905419600110310195234),(206,13020504198),(207,13020602502),(211,13087703208),(213,39881586313959245351701369235456884768),(214,2676407960190511018825432532420814073193947168),(215,6973711534159075524758),(217,792729753027199111),(220,95668787273862),(223,1062978719843827886),(227,101716571013289),(232,299616552525258933874517852185),(233,130307833077937),(234,2596457949340142648755282122358844),(240,8744783628215627874498),(241,10994736881380184383498),(243,12483674283),(244,15704899755),(245,15704998059),(246,9298240000218438680622),(247,284383374490713567236819640542284531886791210102628386),(248,1139516820946149533),(250,708177872841491411418101317646),(252,8620303888645783627377463232553007),(253,423372453121941519),(262,309521584070634995852744572988),(269,8855306442478181359728),(270,101167016362023),(271,21269879237803836275351068505633185814),(276,2810190642508895668260861294212209035364794399),(291,1378133375302656018),(292,1378164161628233746),(294,4192710258614144095408718211193115768867061794),(301,1085473625216540847),(302,1134992876125462556),(303,869296444988915736),(306,9335133493863080468661),(308,139104060408020),(309,1013416030842986649),(310,1135039055613829232),(316,125356406538360),(327,106115020071065),(331,309520072249178594676352221213),(332,132506721067057),(353,2596457948433448329085804542820394),(357,842272647530389658),(363,13959807051),(366,12080971896),(367,299616551934913566875400273945),(369,1751934893556088862),(379,32040223946946570214768650),(385,138554573152451),(386,5111707000666886769466817569808416),(388,1053944579198673065),(397,1139531116543705242),(402,1468220762355195910),(403,846849518089057878094811643976),(405,114362766917826),(408,7302553858654636839461814853238822),(409,2535600816705940878192147867844633),(412,8412701696993644462222),(415,7342632900436203716742),(417,132506990485680),(418,7121294485151041167390),(420,8412728728488490205378),(421,106115288465432),(425,1486237360156401674),(426,1486246156249423882),(431,128657491853515),(437,4103505916690493054526937070523963172245274690),(438,16108044399),(439,1053962173196845198),(442,58657297075506644182813412027487944767),(444,309521584070549423607439925273),(445,1139513522210095258),(446,68915893012529460567990440),(455,8265123232005697019962),(462,277328795487568756363026300994),(465,129206374768782),(471,13020553383),(472,8412728724089973784721),(473,98967322034200),(474,96768768532615),(479,869298093853769774),(482,477901076044624611178518921263),(483,12470404365078758055954),(484,316945898985363894700081496090),(485,1736915),(487,648584320193388559),(489,28951363142156619857287755915240803206722523724685760302784350937075924738054),(491,124523639479311455545344020),(493,1810643),(498,869297544769216672),(500,1013416029702013078),(502,7464483855523248797171567725092912),(529,15235186856),(530,21269879237803836386031532947890495513),(542,940910597939485408837988196412),(545,1139542662825083060),(546,309517654397539365418002808861),(553,3083243206560844457626383197339665),(555,41873886787558477254200936281825329182),(556,123314123386407213708361757),(565,9335079443522806939842),(567,8301953677456122576942),(568,8412728729037172129949),(570,316941969865886788396133883930),(572,76473265980763713637466300),(573,139104060408019),(576,9335133493865228107964),(584,2332702436106670082195404007612430),(585,8117553796211801309340),(590,39881586266916011853009652914485329952),(593,123709622403233),(601,194620672491619),(602,138546787524713),(603,2596457949340327102683570799861789),(605,29922832695026112912244742),(608,1693423836756484184),(609,981870489063325789),(612,8892271984371414827160),(616,1594335298098847815),(619,1010195646379969729036085166146),(620,132506721984657),(623,8412584591307564245134),(624,7651336297),(625,2454431560583041301546289728946210),(626,2777395),(629,7627077366491404415415201427030088),(630,1013416029701980246),(632,15638003880),(634,4650209049288385189583074884517069763633700946),(648,869295895300268189),(654,2271899778577775211286597128749090),(655,13318999609771288756258),(657,1022423230701764783),(658,5132029054579331923509718602580162),(660,128654941421674),(661,131957302051020),(662,138554371817693),(663,138554573168844),(670,1139516820946133137),(672,2535600816706752643054070257090622),(677,32071398317725117112566513054064574495),(687,1134975283670835283),(689,517286693199637728055689100903967705489437),(699,299615645461932319828399562769),(701,8043649714780571410522),(702,32155846241884835643896392551445929821859180044320),(703,921139219441970303187357958226),(705,16443408564),(706,9335137998014611202235),(707,15637995688),(708,114852675792881974466011165),(721,21269940117222110898404196886522363921),(732,68915892971991565021093916),(733,1909596618132013118),(740,14351864145614343323654),(741,13557153926),(742,14499438098204019736582),(743,14647012050793696149510),(744,14315123789751604543522),(745,14942159955973048975366),(746,15089733908562725388294),(747,9335137998015013798062),(748,20771479611374824904953459660200058906),(749,32644945066125572801159182),(750,8412728729038447247554),(751,316945899096188491924010156064),(752,3547451),(753,14056842370916001824790),(754,8458307069007840865101375485657130),(756,3514641),(757,3547409),(758,3547417),(759,623976187660315773270393077816),(761,3547421),(762,3383583),(766,3514655),(767,1292603469182255166),(768,14499591230488700059682),(769,837755298369495067),(770,14794739135668052885538),(771,1945625415150977086),(772,2535600816102142132265419658395682),(773,264937908971150433195214979086),(774,139101174407344),(777,1572959),(779,3481903),(781,3547439),(782,869296444787769390),(785,3350835),(787,3350841),(788,61484137663793039905343291003197284450),(789,113643749955257344492765209),(791,12886204567),(793,129207382007962),(794,106115288645678),(795,3187015),(796,1097830),(797,3219811),(798,2028448957264014187361744988487686),(799,3285323),(800,1058448728514674830),(801,14942313105852063088706),(802,1010196855158188369478356107330),(803,8043627195683594027164),(804,30226318708690562383929350),(805,1139543211507392713),(806,777502515631768517173306130479),(807,1097842),(809,1013397337400262751),(810,1139543212647989422),(811,16107225200),(813,10470080540),(814,3383639),(816,21269980649851854681295169527417667606),(818,3514711),(820,3383643),(821,2842911),(823,1139543211977171160),(824,3514715),(826,1097848),(831,13023964328121953026096),(832,76471679362585847040057375),(834,15704572010),(835,15637995687),(837,1053948977916272782),(838,869298092914122872),(839,2974055),(840,3449191),(841,3481959),(844,120410483564738),(845,309520072249205630018011766801),(846,13909340486916822024234),(847,264948790594866604011866636302),(849,2231330005192241800838497230733354),(852,132505110683753),(853,4237315833064222388369022851401518292576829506),(854,16443400371),(857,16913309813),(859,3481969),(860,7121294495597475463214),(863,3383667),(864,3039591),(865,1026942225639629000),(867,124826055505240290765250582),(869,911181903773496907051444265040),(872,106115288670328),(873,1026944424327389378),(876,138550546071669),(877,26296350451642499535708185),(878,37782990583552575351013408),(880,15200693646216236204092),(881,15704383535),(885,1661898638626635838),(886,132504104673455),(887,316950433269060387975448985662),(888,1891582219622531134),(889,102266259095598),(890,1544805048315002942),(891,122408203798455938494070850),(895,2292184664665857762898551278665745),(899,114360954577031),(913,10201645080),(918,106115020226720),(923,981870484633411611),(931,2535581007851665260734022372622370),(935,8302012226449093894172),(947,10604298270),(965,9298244509318241714379),(967,12483346490),(969,111063963394207),(970,76171219020332837100945608),(972,14698438810),(974,14630830170),(976,109412029921715683303440426),(979,94905288935628472513347613),(980,125356406628520),(982,343043508939555525238636944212317578952736),(983,1022606482201643603789332807767),(985,1026926830329127032),(987,138550546071676),(988,5801308935653081399160779732934670),(990,7121285486749423100071),(1032,2596420804488100966821428314947601),(1037,14056963983500848717912),(1039,1053945129088696474),(1040,316950433158366405036788400176),(1061,119858848399450),(1099,8264925050529462878257),(1100,864786795631353905),(1101,1612349146718330947),(1102,1612349146718330915),(1103,1026942225639555214),(1104,13557637262),(1105,1053963822531436699),(1106,16107552879),(1107,747749031476021552104815714321),(1108,3383655),(1109,123152886472800),(1110,123155503693913),(1111,1080987066072694873),(1112,3449209),(1113,3088753),(1114,113945981374128907373641776),(1115,3383599),(1116,3088671),(1117,20771641892938202267211529747220021296),(1118,32644945066126123295170586),(1119,20771479618803674140429980210865373201),(1120,2596448045819348736853068325781536),(1121,13872496542763753201752),(1122,2596388616234354967852985130106902),(1123,1860057022230937662),(1124,316949224343240765649289986104),(1125,316945899096188491924547026976),(1126,316945899096188489724986900512),(1127,15532703509397612847192),(1128,8412584591307564245094),(1129,2892091),(1130,1080943082252017745),(1131,1139516821147631786),(1132,316947410622438425180156444710),(1133,36574286196931022201487422),(1134,129207382008018),(1135,1026940026280878283),(1136,8412692695292216623246),(1137,174244678729141404509673156020632772018218),(1138,316946806270213585908124860464),(1139,2596457950851484363689409118781496),(1140,3547423),(1141,828760199716397191),(1142,2454451367624149555046293497446417),(1143,8855419025868775497821),(1144,1927611016641495102),(1145,23928538085655237794831293367915380767),(1146,21269940117222110898404196886589472785),(1147,129207313768519),(1148,123705729687687),(1149,86867928883230),(1150,106389641527148872540037137),(1151,8412706209940664647889),(1152,12885696601),(1153,13651113095329869389874),(1154,13873055027051705081944),(1155,23928700344932974698746626292234575894),(1156,91277847263391892245962766),(1157,13020586118),(1158,1013406134097330321),(1159,2007251),(1160,2596448044913134050547204306174000),(1161,309521583996834513706558095408),(1162,91579599102934788543299598),(1163,1013416029701980302),(1164,88521223381088),(1165,995401079087431770),(1166,1139543212648366288),(1167,1085466478055383208),(1168,68917073743779359821660314),(1169,103914385932346),(1170,13577366650333239574576),(1171,299614738546193168075422416928),(1172,132506252411040),(1173,96218006151322),(1174,1097814),(1175,16912531580),(1176,851267201528725534),(1177,3514721),(1178,132504104542368),(1179,1085491219751575712),(1180,1062978719844016271),(1181,14631026783),(1182,326707297479905486366830966807844929290272),(1183,3416379),(1184,2580767),(1185,309521584070553927758970847288),(1186,12802616916633994494044),(1187,13020692614),(1188,1572998),(1189,15033483360),(1190,164713282643592123120496281013406914592793),(1191,8412728729038447321282),(1192,9335079445721628819616),(1193,9335079445720152146073),(1194,9335079445721964413122),(1195,139102919434394),(1196,139102986403949),(1197,1008893737302753326),(1198,132506252296390),(1199,14630969439),(1200,68917073748282960992862402),(1201,138549069316191),(1202,76171219020335037466517712),(1203,14765744323),(1204,16980418780),(1205,3449175),(1206,1906764406486890646808698917437462),(1207,106389936675052950703570969),(1208,554643081245621255737992265760),(1209,2596448045819238029366477877346326),(1210,76472675612895760893886644),(1211,8892393622247847624847),(1212,1013416029702004872),(1213,2892119),(1214,3416445),(1215,7121294490094010843182),(1216,76472860116370792163573914),(1217,96768768688287),(1218,9298028306845622304814),(1219,12080971862),(1220,14315123807345938333762),(1221,16980418748),(1222,869282149525782664),(1223,986391133402873998),(1224,8412728727938734244000),(1225,842260551895662682),(1226,1058448728581857446),(1227,96217939001494),(1228,1085473625686343855),(1229,217903743633626957657296543758),(1230,3416411),(1231,27506309415048039130251290),(1232,34760011924706101771681818),(1233,1134993976173994014),(1234,12885958781),(1235,1135030815182258288),(1236,12885958769),(1237,16913268865),(1238,123155906568222),(1239,16107962497),(1240,15033958529),(1241,95668115595310),(1242,7674737343057508827270),(1243,13423403142),(1244,15369224287),(1245,68917073707744515891708064),(1246,174245343505413430890941361710214907830334),(1247,16107724911),(1248,87971601760401),(1249,68917036841262570926211165),(1250,869298094524981417),(1251,119853613244499),(1252,38689205287875585987829785),(1253,105564794503231),(1254,108203325476542386792874022),(1255,8043627195683057156252),(1256,10604183647),(1257,1053929181136314398),(1258,8265123215508995563547),(1259,15033442406),(1260,1085497267870630056),(1261,131957099716711),(1262,106114617516174),(1263,837756402579324955),(1264,316945898985363879305039495182),(1265,8855148803289835233310),(1266,106115422920874),(1267,132505715417264),(1268,8855446076609705607312),(1269,128456079649600042498326576),(1270,131957100232815),(1271,104575551798932480008347677),(1272,1135030266030686301),(1273,123157383282784),(1274,1080987070167130256),(1275,3449203),(1276,8356830649921149777070621303963728),(1277,3383659),(1278,309521584070648513799190675530),(1279,12618581872587074895894),(1280,132506252443864),(1281,13873054991866326212696),(1282,102816753819802),(1283,9298167940976341516444),(1284,873794545648853134),(1285,109714741005477705530802224),(1286,129207382008025),(1287,13614192581737469198378),(1288,1139516821281767510),(1289,873792346692771990),(1290,103367400738063698075312153),(1291,1135030266098114719),(1292,1135011022429954204),(1293,316949224121852815167011143736),(1294,13614192581737469001770),(1295,8412584595155989176465),(1296,13909421561056567590972),(1297,123708816752792),(1298,13288718417),(1299,138554371817676),(1300,1135039612953886896),(1301,2028404384168011861222355525255174),(1302,113643749955256794804297784),(1303,123155973791840),(1304,1134993975368638494),(1305,3416435),(1306,299616552599090951114170499154),(1307,702640715700379681),(1308,1053944579131490446),(1309,477901379235346250862649589896),(1310,623994624701744423106663227548),(1311,123709823721632),(1312,986394431937814670),(1313,1062970471224934524),(1314,76171218835662161023672476),(1315,37783101309053563100954672),(1316,1053944579064004651),(1317,13651153631026661179442),(1318,990912328639144095),(1319,114852565094406981989916701),(1320,1085492868750647490),(1321,132504104698025),(1322,227),(1323,87971601760391),(1324,96218677100679),(1325,114852675792886373586575389),(1326,129207783759915),(1327,60152698855650764651861456894688616478),(1328,139104060383445),(1329,1139544860908855483),(1330,129207314727054),(1331,1139543212648317098),(1332,14564327626),(1333,61147408790038280226676479332520214576),(1334,1139543212648267957),(1335,113643491624267574021652505),(1336,16443449524),(1337,106389641527148872540094481),(1338,76472970792326687528386754),(1339,20106906153539448792683014741570084893),(1340,1139531664957325491),(1341,139102986403957),(1342,3481963),(1343,298108623301972469887724339993427897999385),(1344,139104060407989),(1345,96218677321870),(1346,68915413302590907366514721),(1347,139104597278829),(1348,3416427),(1349,114362699333767),(1350,113643749955257346237980728),(1351,8080624275417260540046),(1352,12886204559),(1353,1053948428227616942),(1354,8634103149477773050031),(1355,129206576586946),(1356,114362766712991),(1357,1085497267870892232),(1358,129207314809030),(1359,1139516818865659990),(1360,8412701700842472407194),(1361,105563787837590),(1362,13490512064),(1363,1139544861244612796),(1364,123615100178952994481725446),(1365,86441406115155582617075737),(1366,8412728726838417309849),(1367,1013430876196315281),(1368,309521584070634995852476137528),(1369,316945898985499019732876509210),(1370,37782990583552574948458558),(1371,106389641527147771350720529),(1372,1058466323519635657),(1373,10551947470165694996502),(1374,986391685037965471),(1375,1085497268139204777),(1376,7121253957702197059614),(1377,72542670448848202592682128),(1378,12765709902292852490266),(1379,869298094524833945),(1380,708130114515660456140170567702),(1381,86441664356061815668711446),(1382,5756068777307792465944),(1383,32039338462675541940060166),(1384,869283249037180944),(1385,86441553675596823252877329),(1386,316947713149072761414828572734),(1387,34759975017706604842237978),(1388,837770697841623190),(1389,97318457368710),(1390,42041703726892996916275782954058481819),(1391,1873567821113049150),(1392,2596457947526274290473322548559901),(1393,299616552193190518950048956448),(1394,9335137994165515296968),(1395,869297544769020057),(1396,15052993570294320398402),(1397,9335079445720152416409),(1398,4706014259679983407852216439144582),(1399,72542633564368903561461904),(1400,316945898985363894149721702426),(1401,1013405584475758655),(1402,138546586230870),(1403,111228886720091576758796392),(1404,39881221351922337230715959867732074646),(1405,13960298631),(1406,14056842373115293614106),(1407,132506252296327),(1408,1085473625686343849),(1409,284755831186615783449415794710),(1410,8892389110399601385596),(1411,132504641331335),(1412,10738720903),(1413,130307229155533),(1414,120411087610010),(1415,120960977633434),(1416,9298244510967643111592),(1417,108203325476542386793103430),(1418,240188176162233725026115518486),(1419,309520072839573508968824930384),(1420,114362498211975),(1421,9335079428126758265000),(1422,76473450479740094625972418),(1423,8670996659067816575170),(1424,58337570707439728022659102),(1425,12765561280205473407007),(1426,12618090910408166268950),(1427,38689684934735703973445658),(1428,837756402310529047),(1429,9298240006267966783578),(1430,123709354016928),(1431,783714851821707310),(1432,869297544366383261),(1433,12080971878),(1434,76171219020332837100937416),(1435,1139516820946329760),(1436,13208620918393929523298),(1437,114362498277535),(1438,1053962173532438726),(1439,9298244509318241714380),(1440,138554573152475),(1441,16175112368),(1442,39382030624843333473775522831103655983),(1443,1562819446824484926),(1444,68917073626653331433922705),(1445,13614273655877214765116),(1446,123709823656081),(1447,98967724818478),(1448,106114214731921),(1449,86441553801714655652192281),(1450,869295895300276381),(1451,96768768655505),(1452,1139540462862344379),(1453,1139531114865975453),(1454,76171181617864256455884862),(1455,132506252443808),(1456,227808473537925018619830550550),(1457,299616249518986732073845473305),(1458,316945898985363888102206423078),(1459,828760199313670279),(1460,128107064934599),(1461,122406174417886809864421391),(1462,106115221422141),(1463,123709823385681),(1464,86441406115155032525709329),(1465,129207314882773),(1466,2596420804489023371579108203118617),(1467,299607786669183913019509448718),(1468,1052307068252030258389944426576),(1469,2454451369740175590262812298125329),(1470,594266836012522927935840190599),(1471,252561531298705554139634548742),(1472,869295894964723857),(1473,9335151511563212128460),(1474,106664440488106),(1475,86441553689108172293513230),(1476,9298240006267967594700),(1477,12618090910408166268998),(1478,41875570492507998084282132150068199580),(1479,106115489833113),(1480,106115422724249),(1481,594279228055562781601308024976),(1482,132506990542953),(1483,15643401986588910796859),(1484,106115489857689),(1485,109412029921716233327927370),(1486,12064467880474358923270),(1487,139104060408025),(1488,16443400372),(1489,114852565094406983399596124),(1490,10588994098295986184221),(1491,1085473625686147217),(1492,129207784521837),(1493,711654512695975969),(1494,1801471740275482642),(1495,132506990485703),(1496,76171182081766904314904638),(1497,7158133933952094961823),(1498,13355929156955920621615),(1499,12655042961845294792792),(1500,916177787583101432530488442964),(1501,1085496717980950733),(1502,1139516821147566234),(1503,5111761467913216538829344341475384),(1504,76472970792326687394119834),(1505,72846193360509895997669536),(1506,2596420804489023371579108203110414),(1507,287236849790274271574143680582),(1508,132506923581645),(1509,15828315341412536877078),(1510,1085473625417687185),(1511,9298240006267967611082),(1512,139104395952333),(1513,1053962172861112479),(1514,124829265238709666251997271),(1515,87971601793039),(1516,8892389113699277291697),(1517,120960977633482),(1518,1013427025824710702),(1519,10603716655),(1520,139104597016685),(1521,129662016957052695440130080),(1522,114852675792886373519163437),(1523,1053944579131293831),(1524,1135039063265132763),(1525,10671546454),(1526,911162559004888583535002779696),(1527,106664373108870),(1528,916151800253308189284718403634),(1529,14020088512500852293692),(1530,15101288653),(1531,15839617226),(1532,134705946779861),(1533,1080969475363307569),(1534,14765744333),(1535,109412398870107956040917039),(1536,556749474090266561228193417926154849067022),(1537,13087662239),(1538,299616551934913580619765579808),(1539,1139531666232410292),(1540,128653464461342),(1541,1058470170803519662),(1542,76473561110659443088392348),(1543,115154907193743536548347952),(1544,8855446083206707806350),(1545,1878064824006098994),(1546,134704738664600),(1547,123155973857376),(1548,76473450479738445492658363),(1549,1135039612953632910),(1550,1085478572616048774),(1551,123705863954527),(1552,14630510679),(1553,15637995654),(1554,114852675792886373922201660),(1555,6973707030559112421511),(1556,14564253830),(1557,1135039063265132714),(1558,1008911880251637793),(1559,8855274911783164182555),(1560,871548477895258300936769241117),(1561,68917073707740667198038151),(1562,12080971890),(1563,5801160379221589802771945644883994),(1564,68915929924028158407221423),(1565,102266662355002),(1566,1026919682899566760),(1567,2454456317570733495200563322945562),(1568,343044507118061758746891969220571591606294),(1569,98967322083358),(1570,139104060145844),(1571,5801001906877113450976767297970193),(1572,12886376616),(1573,12886335631),(1574,1515673),(1575,264946673646399610962649014289),(1576,2596457950851484377201857268244509),(1577,92370185216143),(1578,105565532782745),(1579,103367622207080622914215958),(1580,103366643884202),(1581,2454458798286699685742532838498321),(1582,9298172442926029996188),(1583,1013397337601654926),(1584,6862891440531216744481),(1585,240187873930756292923244126234),(1586,711616023278788623),(1587,594267439220693806281348546585),(1588,114852565094406981922816029),(1589,8264979100320718872634),(1590,174245343505413430890941375222113570062398),(1591,986391685037899935),(1592,8633639242977797611629),(1593,1134986279055695888),(1594,2535600816705940878209742134288410),(1595,1139544862251368636),(1596,1135028616763613340),(1597,940910601039015798631595556924),(1598,123705796304985),(1599,940873120095325175170542043217),(1600,129207314808847),(1601,76171182126821597655269470),(1602,871547570758171732196060299281),(1603,911162559004888579686309158929),(1604,911162559004888583535338512432),(1605,1378133375638200343),(1606,1139516821147680944),(1607,1139544862318485692),(1608,309520072249178594676352196633),(1609,1085496717913841799),(1610,990912328639144093),(1611,2596433184796258281169247512297501),(1612,129207314808974),(1613,123709554950289),(1614,869290945887281238),(1615,8892393618398617551024),(1616,1013428677374386335),(1617,72846193360499449428967577),(1618,837753099548024890),(1619,68917073739267513857351833),(1620,95667712892974),(1621,8892199937224012447774),(1622,856689267271199337875698573341),(1623,869298643206905942),(1624,87421376192536),(1625,232750863449850680044907839502),(1626,83571877027927),(1627,4543569270384008595186054317973521),(1628,891808944158212231),(1629,123155503849561),(1630,123155503587415),(1631,108203104102101054196080678),(1632,15033630809),(1633,106114684625056),(1634,106114617516192),(1635,139103053267039),(1636,554643081503907201267060424760),(1637,132506722246832),(1638,58336611337114308994916367),(1639,911162558709727166456853299217),(1640,128657491828878),(1641,11745419423),(1642,873801694353506438),(1643,869297544769044637),(1644,39879760822813980429694985959970832416),(1645,76473598022154291630325941),(1646,8043618173089700036750),(1647,8670996655768073355406),(1648,30225248653401504820248600),(1649,8412728728487013326993),(1650,15237587124467178127419),(1651,1139543212648169648),(1653,94904624722236330264117295),(1655,13651108587333000773682),(1656,106115490029744),(1657,8412584595705543647400),(1658,547208187049086346701912391712),(1659,8043428987816261165072),(1660,1072104436920664117441204715567),(1661,1026926830329135279),(1662,2810221966267267623222123037917910312928428188),(1663,2535600816706162270677567935848465),(1665,2596433188725857558284994743877674),(1666,2509051636321166396977587132646737549260734524),(1667,32040223946949318993838107),(1668,138549069258782),(1669,96218677297287),(1670,3925274199447250225273002441479240150799548448),(1671,114852675792886372848328764),(1672,344405636930707431040842329254013997138076),(1673,104576695600647841765384221),(1674,343044505860591982238297377304641861443616),(1675,7140002430393450291168765622353937),(1676,1393961290683698279873004532226591023360614417),(1677,19276138641317083673341247239772938254),(1678,76473413581729104179716270),(1679,1053945679448522926),(1680,214019743191125550814704121846788658190989822309670926),(1681,9298239996914467348573),(1682,9298140877039728304144),(1683,8855419025868774957083),(1684,1026923531458642074),(1685,1378147119600664627),(1686,2596420804489170945531697879556110),(1687,2596420808418290539759079996645402),(1688,129660651740331165289259022),(1689,296752146497396951395560380728174170079263),(1690,47523673768733227501240772875176378399),(1691,2431034422643369439256976808140673582637514783),(1692,4103511361873140064037057048693753816040202274),(1693,9298240006267967324207),(1694,1026919682362540060),(1695,131953476305008),(1696,9298212975316300472413),(1697,864795040625934364),(1698,864776896872423515),(1699,76473192036149335871086769),(1701,2596448045819828365713082660929592),(1702,113647882534843212341526584),(1703,1139535513248047272),(1705,1139516821281767544),(1706,9335151511563211907253),(1707,113648324905416361943695388),(1708,8855491099955487432747),(1709,1080963428250927248),(1710,1085473625417654417),(1711,76170591646357056083705902),(1712,86441775194167088290963478),(1713,8264843959342521901073),(1714,13624483974),(1715,326697327418001605838524470793194327769118),(1717,109412029912708484048576559),(1718,896315740792817874105564258332),(1719,1139543209829425321),(1720,864774697848676383),(1721,837753100084912186),(1722,2596428236965331441346724969578513),(1723,702645111263338527),(1726,9335079428127496503464),(1727,9334921799391759466664),(1728,6641584557044945133601),(1729,9335133493863416029358),(1730,626470505924044843072709968024),(1731,1134992876058189917),(1732,9298239962829606887517),(1733,5801001905668187577310696190451729),(1734,7121253957702868148336),(1735,47522984132125641791178723186801106970),(1736,4421874815179950247915823099789368),(1737,72846488287706254392131736),(1738,9298212957725321977899),(1739,708177870553942005196874301471),(1740,73673789349975),(1742,14020660473500275490876),(1743,869298643206905970),(1744,1058470171944370350),(1745,7342856270845887615980403117383696),(1746,1026924081684218010),(1748,86868868063262),(1749,34562524311212301755876657306337009689),(1752,623994319481574656452543889464),(1753,113648325283755018956374104),(1754,931007080724327415421294223376),(1755,69215467807483043454320702),(1756,623994322248897056565598289982),(1759,2596448044913134028023708611231800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1428847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5444e889b0c79 0x230c1ca805d09ba 0xd7447787b91a6e 0xd9c05c80b71816) (w 0x232c46684c1043e 0x17f446386cd080e 0x2294378869111e2 0x2a7c69a46af83ee)) (q (w 0x31ac6d087de953f 0x2a7c20386af1196 0x2f7c24788f10bfa 0x19540fb88a514aa) (w 0xf14085809703ee 0x12c431446af8a96 0x39c3af875b18d7 0x1e82674c0e113be))) (q (q (w 0x1c4438b834d03ba 0x14c02d83870e26 0x33a409847138dc6 0x1b8c5ef87130f72) (w 0x16c1cb8d208e27 0x1f643a5870308aa 0x11045ef87130f1a 0x34ba22ac367071a)) (q (w 0x270c2948c3b19d2 0x2d4417782b505a6 0x11044b4845502f6 0x101c46588cd0982) (w 0x17f45448a33153e 0x231c4788adf0d9a 0x123c2a586af0dc6 0xa2c085809717be)))) (q (q (q (w 0x42c04b8681078a 0x297a22ac3c50516 0x232c4668441071a 0x14ec56f8a8911f6) (w 0x11545ef80970efa 0xbcc1698ac08a97 0x1e12340c17b05de 0x229446386b1190e)) (q (w 0x2eac2a5877d0f02 0xa2c22a86810dfa 0x7dc04b810b078a 0x343a0409797be) (w 0xf166c488ca8217 0x348222ac50f0ddd 0x9e21c8c05b0722 0x5ec5a882ef058a))) (q (q (w 0x210c20083910e32 0x177c47883350bfa 0x361c3b0853b1196 0x1ec4438887310fe) (w 0x25c5ef8ae71056 0x1d82085c10b0516 0x52c3a0828b15ce 0x42e04b800d0216)) (q (w 0x75c11a82cb0765 0x4c4101873d01c2 0x1ac42fe861b190e 0x16c46388f10c0e) (w 0xbb40ba82170df2 0x25c5ef82c705de 0x9e600687390a76 0x9e438e845b01e9))))) (q (q (q (q (w 0x14ec3a18bdf091e 0x9e6085800d0e72 0x14ec39f85711991 0x42c5ef848f0e72) (w 0x3413c827d0e86 0xd2c66b809684f3 0x3413c81451aee 0x1a1422d8ba284f3)) (q (w 0x24bc32b864f0cb6 0x241c203821e8597 0x64c285434b97be 0xe344b3835d15f6) (w 0x232c466844113e2 0x2ea452d4391891e 0x2bd4422835d0803 0xe442038d330ea2))) (q (q (w 0x80a1c8c8c70dbe 0x2f7c1c8454b922a 0x25c0858a5515ce 0x1002340c2790516) (w 0xc1433c835d12fa 0x116c2b88407092e 0x220443e87591076 0x42c27986810a76)) (q (w 0x25c13c828b15ce 0x1d5c69e440194aa 0x101c465845b0d03 0x1b8c54987b7130e) (w 0x2b9c5ef81f70802 0x42c04b82790516 0x36d41cd8d888803 0x231c36688cb119a)))) (q (q (q (w 0x1d4465b88448d5f 0x1abc2038709107e 0x101c34d4713891e 0x1d64388883b0ae2) (w 0x10ea48ac88110fa 0x11044f8838d166a 0x10f424788cb119a 0x724277827b054a)) (q (w 0xe4436f80ab1452 0x245429d88c70696 0x295404b8ae717be 0xad45a881a30216) (w 0xa2c200823505da 0x281c21f434b84f2 0xd7428582a70876 0xd6c5e78bda8723))) (q (q (w 0x2294389435b862e 0x2b9c2008b510696 0x42c04b8bdf03ee 0x21a2085c2790516) (w 0x30d436c85290092 0xa2c5738baa8697 0x100604b82790216 0xbbc17982c50b71)) (q (w 0x16e65c8843d8eae 0x42c0a284010296 0x42e04b82790516 0x52e6468d850479) (w 0x52c11a84530e79 0x2f7c24781f70df2 0x25c0858c8d001a 0x148421885048297)))))) (q (q (q (q (q (w 0x26c5498a6d020e 0x262c05088d7055e 0x295411e82798592 0x52c5738c8d03ee) (w 0x2232200c0970216 0x273a229c719199e 0x1d5e164850b06ba 0x1af430d820303ae)) (q (w 0x2f7c38c845300b6 0x2f8a4e1cc8d042e 0x80c57d8619071a 0x20fc02d84070cae) (w 0x2bec0034a078e2a 0x1c2252fc38d0736 0x80c24d805b080e 0x1af435d861b1266))) (q (q (w 0xe3403a46bb8a9e 0x75c2808a070d76 0x110c28689c30eae 0x8d452a88a5188a) (w 0x52c57384010342 0x323410b8bdf03ee 0x42c16482ef028a 0x2b745494075812e)) (q (w 0x8cc50f83b3055e 0x1d429e817b0472 0x340fb8c8d05de 0x42c04b82c91316) (w 0xa14145825e80eb 0x5203ac00d00ea 0x2f7c3be853b11f6 0x3403a871f0516)))) (q (q (q (w 0x2eac03a8787012e 0x3438f828b15ce 0x2c8200ac075012e 0x9e2085c28b02f6) (w 0x52e646823514aa 0x1df43c284dd1acd 0x2eac0a587810a6a 0xa2c085801515ce)) (q (w 0x3404b80750e3e 0x27c407a400d83ee 0x158c4194015891e 0x1f744208751108a) (w 0x231c29d830480eb 0x19a434185e100ea 0x125c33c897d0cee 0x123c660848f13e2))) (q (q (w 0x6fc0338b4480eb 0x8d461d87b70db2 0x144417782f3056a 0x25e52a81f702be) (w 0x29540fb8da100e9 0x6fa03ac15709e6 0x25f42cd80f58a1a 0x116c2b8896f0cf2)) (q (w 0x1fc43a587ed0fde 0x55c03a80670e4e 0x295400681f7012e 0x2904029890880eb) (w 0x754303857b0c36 0x1edc36c852900ce 0xad410b82351876 0x57c28882ef05e6))))) (q (q (q (q (w 0x22046818892812f 0x116c1a68d951112 0x1634189825d17b6 0x1a6459f84db09e2) (w 0x285c2208d87071a 0x5446588cd0d9a 0x123c66086e3118e 0x187c695401582ae)) (q (w 0x1afc30285690ace 0x19dc140827f0582 0x15c44b78c05052e 0x1fb43f784b108b6) (w 0x1fc43f487e70e96 0x19c393878d0fc6 0x25c0ab8a45002a 0x123c03a86e31982))) (q (q (w 0x143c5bd4015801a 0x1bec1cd875c80eb 0x1c6c6ba888e812f 0x1fbc11080748217) (w 0x1c9c38187e90fd6 0x484643865680eb 0x2b7c35b897d18f6 0x7dc64188a50b76)) (q (w 0x19c03a87f083ab 0x3040f38c2b03aa 0x29540e2827b114a 0x2b0c0ca82b5042e) (w 0x57c28882ef05e6 0x1d600a800d03ee 0x1adc20b8c870df1 0x16ec68a88ad115e)))) (q (q (q (w 0x123c0fb88a50d5e 0x75603a8157002a 0x1e343f78d731a31 0x1fac03387d90fc6) (w 0x1fc4381874b0fda 0x168c447425d80ce 0x116c04b425f8e36 0x9740ea4401919a)) (q (w 0x232a00ac01500ea 0x12d412f40758802 0x7560fb88a5111e 0x236a030c0c100c1) (w 0x19d466086390ae2 0x1e3c32b892f00ce 0x1842478bcd0c9e 0x976006801502d2))) (q (q (w 0x19c29a845b0419 0x195c497865b0cea 0x196c15e864f0f1e 0xbcc11c878f125e) (w 0x540b4806104ba 0x7456d4015801a 0xa3c179819504f6 0x9760b280bd0282)) (q (w 0x974177801705b5 0x1a412ec0bd02ca 0x540b280bd0282 0x1c9a00ac00d03ee) (w 0x19c50d425f98ce 0x19d43c7865709ba 0x15c405244018c72 0x1fc43f687ef0e96))))))) (q (q (q (q (q (q (w 0x2cca2d1c0670e4e 0x19c20b88c90a76 0xecc61d82dd0db2 0xa24145828504fa) (w 0x31842d14015802a 0x19843ce441780ce 0x168e055864f17d6 0xb7a302cc571095)) (q (w 0xb7e1d982dd0db2 0x2fea35dc3711145 0x2f4658475783ee 0x228e1198d8c8f3b) (w 0xa7a14ec0670539 0x19c150429f80ce 0xa6e033829a8543 0x1e9a171c06705c5))) (q (q (w 0x19c48447a780ce 0x22be43488d0915b 0x3582132c26304c9 0x122c07b4487890e) (w 0x1a66186869881ef 0x231a186c30d152d 0x7461348d180ce 0x23ee1858ca2803b)) (q (w 0x296a091c2910245 0x170c64442918b82 0x270e2418c849213 0x182a276c4ed00f1) (w 0x170c643460b80ce 0x27665a189d8940f 0x292008cbdf0021 0x19c3dc40a582aa)))) (q (q (q (w 0x285e0ac8c5a8f73 0x1472170c2e1188d 0x98c00b451d897e 0x29060b78b48802f) (w 0x2bc22dcc17b0b71 0x16dc2a04a5b80ce 0x23062e288c08a83 0xf2247ac5c711e9)) (q (w 0x121468b43c980ce 0x120e2418660890b 0x158a330c2cf16b5 0xc4c619456380ce) (w 0x2a5e2468c0094db 0x4a203fc14d00fd 0x276c09041298912 0x276e29b8d028243))) (q (q (w 0x34e21bac84906e9 0x19c04948498b7a 0x2a7e2998b128127 0x242247dc31511f5) (w 0x170468749098a66 0x2b760338cea9583 0x1ef2170c48b05c1 0x16f4473448b850a)) (q (w 0x12262448b028f7b 0xd6a410c5bf1041 0x170c1e9435b9776 0x19d467f892e87a7) (w 0x239e327865b000e 0x57c13b82af056a 0x5942478cc102d2 0x5400680c1026e))))) (q (q (q (q (w 0x18ce220863295cf 0x8042c684cf10d1 0xb7436c809b0ad2 0x90412581d7186a) (w 0xabc1588217046a 0x1afc341861b05da 0x80633d88b10cee 0xd6c1c8806f19a9)) (q (w 0x50c0af848f14aa 0x34081879915ce 0x1bc485435b802a 0xd6c1c8c1e90566) (w 0x7dc08181430f32 0xd6e00a8ae7001a 0x92c29d88690135 0xabc1588201046a))) (q (q (w 0x1bc473420185da 0x50c0298201056a 0x27c424b8ae702d2 0x33040a2815f06b6) (w 0x340b2848f002a 0xab426387a88403 0x44a578c9e50a0e 0x14740258081019e)) (q (w 0x18ac2cd82c10502 0x1d4c127857117e6 0x20cc425885710aa 0x1e6c429870b0e62) (w 0xe241a6838d0856 0x9ec0dc80250716 0x85c11a8af10552 0x5a452a853f05da)))) (q (q (q (w 0x1a0c2f985eb15ce 0x19e44be86770cd2 0x27c424b867b1162 0x33040a2815f06b6) (w 0x3840b2848f03ee 0x13cc00682010272 0x6d4001404b802a 0x206473827b1686)) (q (w 0xad415282e9058a 0x33040b4815f0096 0x8045738165091e 0x1ea2025c015001a) (w 0xab411a82410696 0xba404040cf85da 0x7a406782b5054a 0x1afc100804b1526))) (q (q (w 0xd6c4f884970cee 0x33040b4815f028a 0x59424781f7002a 0xab2025cae7001a) (w 0x2d0c040c2710136 0xa1417582e7019f 0x12e00a804b0512 0x231c3878a85052d)) (q (w 0x101c36f853b0d36 0x261c22d8bf3122a 0x30d416e86d90d02 0xb1411a82390f6e) (w 0xbbc17982b5058e 0x1a046c08c308227 0x9bc0c982aa8403 0xb1c09f813d0036)))))) (q (q (q (q (q (w 0x1b5c499820101fa 0xb7436c8cc10b22 0xa1414581a70f6e 0x34089827d0512) (w 0x12e00a804b091e 0x1b64340850f0521 0x44e2948d3f0f6e 0x50a100c0c10325)) (q (w 0x30ac100829180de 0x34025830314aa 0x29541818c2b0326 0x31c413642ab8096) (w 0xd2e0d5859f0b42 0xd6e4468bf110f5 0x127638c839b0939 0x21e22f5c39b1b69))) (q (q (w 0x17ac492855109ba 0x9041ad85f3893a 0xbb4157835b842e 0x25f4458834b056a) (w 0x19e433d86bf0d6e 0x27c42be86770cfa 0x7540fb88a5091e 0xaac13b881e8daf)) (q (w 0xe423cdc01503ee 0x1e6c0a183918f32 0x57c0a282ab0dae 0x7dc00a804b02d2) (w 0x123c00681651982 0xbb41ad82ac8557 0x25f4458834b056a 0x19e433d86bf0d6e)))) (q (q (q (w 0x125c0ea86770cfa 0x5a40a281e91982 0xaac08189f102ca 0x123c006815f002a) (w 0xd6e0fb804b13da 0xaa40c98b7d05d9 0x29541818c2b054e 0xaac09b835b0daf)) (q (w 0x3400a804b02d2 0x24c44142ab83ee 0x208c3d5883f10f6 0x85c2f9888b0e7a) (w 0x22c41a582b505da 0x19a435f86b712fa 0x19e433d83750cba 0x75435786770cfa))) (q (q (w 0x7dc4f68cc1092e 0xac21adc48f13e2 0x3464387437583d2 0x36e425c87a31032) (w 0xb7469f8c350d02 0x1aba25cc2af0142 0x12e408189f105be 0x57c0a288a503aa)) (q (w 0xa14144827d02d2 0xaac0b28cc105ce 0x123c00680150096 0x2e2c40642ab83ee) (w 0x18aa17ac2f5104e 0x1cf4446883f04da 0x2f466085a28973 0x4fc09e801b0b47))))) (q (q (q (q (w 0xd6a2f9c48f13e2 0x2db41a5435b8096 0x19e44be804b03aa 0x7dc02589ed0afa) (w 0x24b20eac48f13e2 0x3740098675080e 0x2f40a081d507fe 0x376155800d06b6)) (q (w 0x75607e82c706e9 0xd2e0818391027d 0x50451b80131475 0xd2c06e8157017a) (w 0x5400681f703aa 0x168c09e40dd8556 0x1bba1adc061091e 0x193c2878571187e))) (q (q (w 0x1a1432b892d125e 0xd6c07089930cea 0x55432d437580c2 0xe46030813d0f3a) (w 0x193c16583c115f9 0x3844c98675125a 0xd2c4f883750722 0x1844f6848f03aa)) (q (w 0x5400681f701ba 0x1d206ec2ab0096 0x24bc3278535187e 0x264c33a8657125a) (w 0x30436b407581c2 0x27c40fb8cc100ea 0xaac06e85f3091e 0x37600a800d0096)))) (q (q (q (w 0x19d4496840700e9 0xce0198ac280eb 0x27c42f980dd00ea 0x54006848f03ee) (w 0xaca06ec2ab0096 0x4f400d82011216 0x7560818799027e 0x3740ab8033146d)) (q (w 0x7540258cd703ee 0xce00680150556 0x14d42038c3f1195 0x19d432b892d0c9e) (w 0x1841ad80e11326 0x22c4461863881bb 0x15c41e084290cda 0x24b4497864f080e))) (q (q (w 0x3844c986750cae 0x123c4f880dd0722 0x335c0ea803300c2 0xaac0258015001a) (w 0x17cc58480748067 0x8f4178407593e2 0xd6e14482c70697 0x7dc1ad815700e9)) (q (w 0xcc247828b0096 0x5400682ab03aa 0x27c46c080dc80eb 0xa14144804b091e) (w 0x540ea80330516 0x12e00682ab00ea 0x3f4598826f0279 0xaac00a800d0096)))))))) (q (q (q (q (q (q (q (w 0x2dec32b40158066 0xce39180070cea 0x229413b814300de 0x28462282350a1a) (w 0x262c0fb82af0496 0x85c0b480150592 0xab2025c00d02ca 0xb2454981e91a8e)) (q (w 0x376484885080eb 0x1adc2158453109a 0x125c33b867d0cd2 0x1c2456b870a84df) (w 0xd3413788ef0dfe 0xaa4013850b063e 0x143413d8cd90066 0x229462281c5039a))) (q (q (w 0x330410b8d5b047a 0xce52a80e1091e 0x16a41b8858108f9 0x14842c2809b0a0a) (w 0x29540198a67046a 0x4dc081813900ea 0x262c24781f70096 0x5a40af81450592)) (q (w 0x54646800d02ca 0x25c1cd8cf68067 0x12e46588cd11de 0xcc14482850101) (w 0xce00a82c91316 0xbbc14482851af9 0x54164898b0066 0x9be6ad84428067)))) (q (q (q (w 0x30ea155c0f308e9 0x261c61a8681192e 0xddc54d43759096 0x16a41f3847d0622) (w 0x1f7a1bbc1a50b5a 0x19c3ee87ed17aa 0x114e24b88cb0cee 0x11d63af8d6d0eb5)) (q (w 0x21344298d6b109d 0x2a24224c4750892 0x114c1c7806715be 0xdd41bb850d03a6) (w 0x7dc13786e3091e 0x19c67a85aa88a7 0x2e5223acc3b0b06 0x22c43f7858d14a2))) (q (q (w 0x125c465867b00ce 0x16b42d484410ade 0x2c1c3c7457d834a 0x2c3a2d1c8cb00ce) (w 0x149c18e85a30882 0x1e6423a81a50afa 0x8d437184530636 0x57c0a281f704de)) (q (w 0x340b28cc102d2 0xcc00a82ed091e 0x1fac37f87028afb 0xc6c2208c068b47) (w 0x168c033804b1196 0x295445281bf0a1a 0x85c2be86551ab6 0xcc00a81f705da))))) (q (q (q (q (w 0x33040b4815f028a 0x15f6247800d02ca 0x8842f9c4dd11e9 0x1fac3f387ef0e06) (w 0x12c391c0670daf 0x1fbc50387028f37 0x19c35b87eb0fce 0x19f624b88cb0cfa)) (q (w 0x10e44ab852b08f5 0x7dc4f6867d0882 0x11ee0fb89ed0f36 0x197433486bf0125) (w 0x1f7c1c7896f0cee 0x1fb43c687ef0e4e 0x1fa43ee87d90fce 0x24e2478cc100ce))) (q (q (w 0xe342ad850d0891 0x2b7c466838f1512 0x123c66080931196 0x169464f438f8dc6) (w 0x27ec35f862908d2 0x11263f384b10f32 0x27dc1fc8c8b0ad9 0x136c350859312d6)) (q (w 0x14342ae862309f2 0x156c22c834d0776 0xe341cb843b0872 0x1b3424b849b0882) (w 0x1c0c25884490cee 0x1fb43f187ef0e96 0x1fa43ee87d90fce 0x20ea1cbc6e30346)))) (q (q (q (w 0xfe4420883d18d6 0x7240ca827b0156 0xe3421c83bb0aba 0x11044b589f71512) (w 0x232c3788adf119a 0x1b8c1c7839700ce 0x15f4169847b05d2 0x5a424781651982)) (q (w 0xcc0a2800d02be 0x12c431c4397802a 0x2a244b486290006 0x1bc456f844113ee) (w 0x14a403385391196 0xe5c1ba8c3b186a 0x33040af81450066 0xb4c247800d02ca))) (q (q (w 0x232a1cbc0150afa 0x18cc03381f7114a 0x229436b80670096 0x540fb865503ee) (w 0x11a60338c3a8893 0x1b8c1ba831b08e9 0xe5c144828505ce 0x51401980150892)) (q (w 0x594660816902be 0x6721cbc48f001a 0x11044b3819516ce 0x27b40d0879b0cfa) (w 0x94512444983ee 0x110453c827b0372 0x112439188cb119a 0xcc00a81f713da)))))) (q (q (q (q (q (w 0x33040b4815f028a 0x4e409b848f02ca 0x142a23ac00d072e 0x65413d81b51aca) (w 0x368223dc1a114aa 0x11ec11e82ed1a9e 0x7dc391804b03ce 0x5a40af81450066)) (q (w 0x4dc24781651982 0x5423a800d072e 0x224223ac1f7114a 0x352c6a68bb50962) (w 0x1b5c46a856f0a1a 0x2a242d585ad035a 0x2b7c46684411162 0x27b423488cb0de2))) (q (q (w 0x514019801503ee 0x340b28cc102d2 0xa14144827d091e 0x12a0d6c47505ce) (w 0x34fc03385351b42 0xa140d68c3b0846 0xcc0fb84750512 0x33040b4815f028a)) (q (w 0x6b6006848f02ca 0x2afc0c885a512cd 0x65413d81c9036a 0x68411a838f05da) (w 0x4dc0b2815f028a 0x6b432a800d072e 0x6460fb8033002a 0xdd4169845319e1)))) (q (q (q (w 0x33040b4815f028a 0x1954006848f02ca 0x540d6803303ee 0x25a4001438f8322) (w 0x9ec46581b90882 0x114e61d819500ce 0x11ac2d58bd119b5 0x15f65838475834a)) (q (w 0x67a311c7db0f1e 0x232c22089670afa 0x114c169862300ce 0x5946608145071e) (w 0x341cb8137091e 0x540d6803303ee 0x29ec6a541918322 0x232c22082dd130e))) (q (q (w 0xa141738c3b00ce 0x1b8c0c8827d0512 0x59466081ad0caa 0x3424781f7028a) (w 0xdd20c8c033002a 0x27b4019879b0466 0xbcc00681f103ee 0x540c882ef05a6)) (q (w 0x2f4084813c835b 0xcc24781ad1982 0x5400681f10322 0x3044b3819c835b) (w 0x8cc33e84490882 0x7c40fb89ed0066 0x6b40c882f3001a 0x3841e441ad802a))))) (q (q (q (q (w 0x14a403481dd027e 0x340d68ac31876 0xad40fb89ed0066 0x540c882ef05a6) (w 0x330405e8af8835b 0x29e21c7c2f307fe 0x2f409e827b023a 0x7140e68157131a)) (q (w 0xb4c17981f10466 0x33e4303411d85de 0x30ec29480bd00ce 0xe3c0d6811d1b02) (w 0xbbc17982d3042e 0x54006848f03e2 0x7dc4f680330322 0xc1cd8006827b))) (q (q (w 0x233422089691a7e 0x7dc4f684691196 0x3842b082a0835b 0x4fc2f08a89176a) (w 0x181c56f88cd0a8e 0x352c50d81dd00d2 0xb7461a852900ce 0x6b408a8d3f1876)) (q (w 0x123c66081f713da 0xb5413782f080d3 0x184200411582ae 0x33040348115035b) (w 0x9f414482850516 0x123c0fb89ed027a 0x6440198015001a 0x3594060847a80d3)))) (q (q (q (w 0x340fb8a551816 0x353c6d08374822b 0xcc03481e7022a 0x123c006838f03e2) (w 0x64417782d303ee 0x8741024069802a 0x2c9c30d80530482 0x2f407086070282)) (q (w 0x36041c8853500ce 0x4745618d3f1876 0xad4169821700d2 0x7dc0f882ef05e6) (w 0x540c88033001a 0x9d44e088d480d3 0x45661d8067119a 0xb5417881ad0479))) (q (q (w 0x286c26e81151b02 0xb74660853500ce 0xa141458d3f1876 0x7dc034827d0512) (w 0xcc00a800d091e 0x2f5c45640698322 0x181c1e4861b01c2 0x14a4033853903ba)) (q (w 0xb4c10b82351876 0x45617782f3056a 0xc2868d6b0c71 0x2a2422089690b4e) (w 0x352c56f88cb0ade 0x261c61a852900ce 0xa2413e8c3b05ba 0x4541458cc1050a))))))) (q (q (q (q (q (q (w 0x64403481f70caa 0x123c00680150066 0x1c442868d6a823b 0x56416a85a9174e) (w 0x4742b78a891b02 0x19c29c8d4b15be 0x261c61a85290766 0xa141458c3b05ba)) (q (w 0x195408a827d0512 0x340fb819100d2 0xe2a006c033002a 0x33c200ac38913d2) (w 0x22b2019c2d31ab6 0x1a641e883f0442 0x456660828b071d 0x2cda08ec2331985))) (q (q (w 0x18242ce413d850a 0x22c44be845d0b1a 0x1bc456f820d04fe 0x15c403382bd1562) (w 0x211c4f88bd48323 0x143c1c6885f17d2 0x1b5435b89090aa2 0x22ac42e858d0d9a)) (q (w 0x57c431857114aa 0x20d40b28cbd10ca 0x218444b853510ce 0x5b400681f702d2) (w 0x267451984f4835b 0xdd6517898e843b 0xe3e2c684cd0acd 0x268433688b113ee)))) (q (q (q (w 0x2e2a1c8c3c10852 0x197435f88b1071e 0xe3e1e086df0dca 0xabc1388b010141) (w 0x3841c78bf3056a 0x216c42389f10722 0xdd442e88670ae2 0x59465e815f182e)) (q (w 0x5b44328863106a 0x145c0df885e86eb 0x16342ce84e30a1a 0x1b7c13f845f08ba) (w 0x2344558820d0d9a 0xdd43f08067057a 0x15c452a885d0a76 0x57c3aa81f710c6))) (q (q (w 0x1e7c3998865102a 0x219c41a8165197a 0x6b60d6800d02da 0x27ca1bac2891919) (w 0x2f521cbca931ade 0x11044238c0d13ea 0x140421f44498b56 0x40c18d8c6f0796)) (q (w 0x230c137856f0892 0x1ad413e88b1191a 0x143448489110d62 0x21940af82c9188a) (w 0x218c41a8165197a 0x5a444b803310ba 0x9be0b688611156 0x66c0df851310bd))))) (q (q (q (q (w 0x14341c983990c86 0x15cc14089090aa2 0x236c50d86b10aea 0x9bc3f0806711a2) (w 0x1c3443088971156 0x1ccc432881502d2 0x59465e88590f3e 0x217452a8863106a)) (q (w 0x2af41bb426f82da 0xe5c2908c450496 0x175426b431b8592 0x2bc05a8ad50642) (w 0x27fc1e08b8b06a2 0x21643cf8815108e 0x25ac43184b1106a 0xba406a43778de2))) (q (q (w 0x29d206ac5a90b4e 0x136c1dd8557074e 0x3542b7858d15aa 0x14341a6836506ee) (w 0x77454484fb13b6 0x217c56f86cd0962 0x1f8432a806711a2 0x217429d826f0636)) (q (w 0x21940af81f710c6 0x32f440b885b0e66 0x340b6883502ca 0xf0c5bf40d5835a) (w 0xfe41fd805f00ba 0x163405984e70266 0x205465e873311b6 0x231c366879f10ca)))) (q (q (q (w 0x1bc44b5860711d2 0x102c322405d8a6a 0x2a5c46d89090806 0x225c3aa805b10ba) (w 0x1740bd89190e1a 0x231c30386b111d2 0x20540a281f70a6a 0x21942b888590f3e)) (q (w 0x90c271405d801a 0x15a428a8517077a 0x15c42588bb515aa 0x1bc44fb85bb14fa) (w 0x28a411a89f280bf 0x217c02f87e11526 0x136c3cf881503ee 0x231c36685710b1a))) (q (q (w 0x6b600688670a76 0x15a40f184cf040d 0x187c1418c8b0332 0x173c00086250c1e) (w 0x24643aa80e50b9a 0x2dc05c80b30e66 0x20540a289e10262 0x23a42dd86170f3e)) (q (w 0x14ec37889f70c0e 0x136438641998386 0x24643aa426f80b6 0xc6e05980e70e66) (w 0x9bc4f081310332 0x163426d81ad09e6 0x1b342b881451192 0x14ec30388e9118e)))))) (q (q (q (q (q (w 0x91a0ccc00d10ce 0x83430f81ad857e 0x39c22f80010ad6 0x2dc05c83ef01ca) (w 0x2a5c4f0813115d2 0x2464386875500b6 0x3304201840b02f6 0x1bc447489f70332)) (q (w 0x218442e853b0c0e 0x219c431857100ba 0x1e7c42c88350eee 0x514006881510ca) (w 0x1d0a02ec0d517be 0x31cc2b8805b178a 0x1e020cccbdf1462 0x2f7c39e87151b16))) (q (q (w 0xdde02d8bc484df 0x1ce21dec6fb0e3a 0x2f12224c71106ee 0x1d04421805b0a6a) (w 0x2f7c3c28719111a 0x1374224877c88a7 0x1b34474858d04de 0x2f7c46386070332)) (q (w 0x11a622981f7114a 0x1e0c38b83770e7d 0x7dc4528bdf08d2 0xdde2298bdf16ba) (w 0x39c12082b31949 0x363c2b581d701c2 0x23a44fb83ef0406 0x181c37889e10c2e)))) (q (q (q (w 0x14d402d82210b76 0x1d0c39e86f90ae2 0x103c38e871f0e7e 0x3ec61b42b397be) (w 0x1fc47480b10726 0x88429a8607120e 0x20fc209841900b6 0x20343a887730e12)) (q (w 0xacc3978797106e 0x1fe5ef845306ee 0x1dac5498cab1451 0x2f7c0fb877f00be) (w 0x1e1c3b7876509b6 0x1dd41d48a9c81f7 0xace1fd8b25063e 0x1f603d829900f9))) (q (q (w 0x14343ba84510ddd 0x14c1d485571932 0x2d4064804700fa 0x1df407d82b3015e) (w 0x1e1c3a286fd04fe 0x179c3b2876f0e3e 0x136c26086f112d6 0x231c366858d0386)) (q (w 0x278203ecbdf1192 0x18840008b6b0172 0x63412882470c3e 0x27dc56a856905f2) (w 0x8640f140fb8de2 0x1be410382050c22 0x2e4059812b0ba6 0x12c426684cf07f6))))) (q (q (q (q (w 0x112407d818f05f6 0x363c07180e501ce 0x23242c6807d077a 0x1b3430b88e912d6) (w 0x16ec30386f10332 0x1ce203ecbdf118e 0x213444087590666 0xc7c54e40e393be)) (q (w 0x16c248899b109a 0x1b8c38887390752 0x1fc5ef853b0efa 0x21f203ec07f00fa) (w 0x4cc47486070a76 0x1c5c39f805b0166 0x1f65ef807d0f06 0x117c15782b50419))) (q (q (w 0x3840738ae9194a 0x15ac6c78a970482 0x1bc41f785fd13ee 0x102c20189e111e2) (w 0x15c439087350e56 0x3ee20786f900b6 0x1ce2095c4b70e61 0x1cfc3a180fb0a76)) (q (w 0x1f4207871d0e3e 0x394515407d97be 0x11c03d8c370432 0x2b406485e90bfa) (w 0x23c413f82810162 0x1e5c5ef8ab113c2 0x1c2402d880d106e 0x14ec41d40c98ee6)))) (q (q (q (w 0x15ac0d68d9c81f7 0x2ba431083c708be 0x39c55485d30cb2 0x106461b8b8701ca) (w 0x17f436f89f70826 0x1bc406480b1015a 0x3ec4f088f1118e 0x1dcc420870900b6)) (q (w 0x20dc4068af50ea2 0x1f439788450f2e 0x14ec43f407d97be 0x210c02d80b313c2) (w 0x1f43c287190e82 0x1740bc818102fe 0x17606a8bdf028a 0x32638c840f0df1))) (q (q (w 0x3232072c40f0e85 0xb2403a8aa7120a 0x296c2b284fe80eb 0xd3403a876b03ba) (w 0x119421c843501c2 0x2c941fc87750776 0x1e14006877703ee 0x23c433288c70d9a)) (q (w 0x1e0c3bf85bb14fa 0x2a9c3ba407597be 0x15b42b483c10ade 0x13ec0eb88d70482) (w 0x31142868c090592 0x1e0c0fb82c91526 0x364c4f1418d8efe 0xc8426b418f842e))))))))) (q (q (q (q (q (q (q (q (w 0xd4c1e08b8b15aa 0x80c02b85d50ca2 0x2ed42868365031e 0x1dbc3b289d313b6) (w 0x1c7c20786fd0ef2 0x186c47886650ee6 0x1e0c2dd8a7d0c0e 0x1df43bf81dd17be)) (q (w 0x6040bc818d0ed6 0x1bc44fb85bb14fa 0x1d405a80af17be 0x1c7c02e8785081e) (w 0x1dcc006877702fe 0x119446e407581aa 0xfe43ba818d8776 0x1434484418f964a))) (q (q (w 0xcc4f18781188a 0x6b6164878503ee 0xa2414282eb019d 0x6b2067c2c90296) (w 0x7dc3be80cf0dd6 0x1ddc0c0817917be 0x3d448441ad801a 0x231c3588a550efa)) (q (w 0x6b432a89e30f02 0x1745ef81f700ea 0x1e1400687770302 0x1d606a8da901aa) (w 0x1f8416483971a39 0x1ccc48c875501ce 0x5144f081310166 0x31120d6c8f10bfa)))) (q (q (q (w 0xb241cb8a930a56 0x27fc07087e112ae 0x1d540598aab01ce 0x5ec0ba8cc10e66) (w 0x19940d6805b0e1a 0x7dc41a88f10bfa 0xdd20d6c145001a 0x2ef4157809b1a8e)) (q (w 0x14aa0f1c2c91316 0x29c458584a50992 0x5fc0bc8465154e 0x81654982c9188a) (w 0x23c42fe8d8f186d 0x7dc54981e301c2 0x6b40bf8181028a 0x3545ef805d00ea))) (q (q (w 0x2ca44088702840f 0x34d46c783bd01ce 0x81c14cc8f10bfa 0x6b40bc818102fe) (w 0x17406a8bdf028a 0x198442341ad80ea 0x330439981850922 0x81e4318835028a)) (q (w 0x4c40eb80e11779 0x1af430d88e90406 0x3114455850d0a9a 0x52c10b8d5b10c2) (w 0x81c1458919191a 0x340fb870d00b6 0xb2406a8bdf028a 0xc7c532414b80ba))))) (q (q (q (q (w 0x199402989d507f6 0x2cc47889e1025e 0x5ec0ba8cc10e66 0x2f7c0a2814b040f) (w 0x20d40d6807501aa 0xc6c098414b801a 0x23c42fe814513c2 0x16c103870c8567)) (q (w 0x20d40a587e10566 0x3545ef8145001a 0xf3a0a5c1ad00ea 0x323410b82031212) (w 0x2ef40eb809b0512 0x1ac41378d8f01c2 0x231c22485fd0c36 0x262c5ef88f10c0e))) (q (q (w 0x14340fb80330592 0x2a9c5fc8582840f 0xcc1038c4485f3 0x34b2103c2c903ee) (w 0x1d44384883300b6 0x33c01982f9040e 0x2f7c0a281f70592 0x1740d6807501aa)) (q (w 0x52c0bf818102f2 0x5e40c0817f0532 0x3545ef81450296 0x33c452407580ea) (w 0x195445240cf83ee 0x21740bc80cf0dc6 0x340fb80750a76 0x135202ec05d01aa)))) (q (q (q (w 0x1d625884fb03fa 0x2d62067c0b31595 0x3562328bf50a56 0x22a44fd8075118d) (w 0x14d428789090d62 0x2ac52b894a80eb 0x230c366865d13fe 0x218443281d5022a)) (q (w 0x52e145825c822b 0x1f8403388db1982 0x218c4338571022a 0x7dc42e886110ca) (w 0x252a08ac05d001a 0xa141f241ad80c2 0x81e49a89f303fb 0x217c15a80f50b39))) (q (q (w 0x163413e805f05de 0x20540fb8cc11992 0x219c2b888350f3e 0x1b7c366806710ca) (w 0x1f8442e853b11a2 0x218c52a800d040e 0x454103814b001a 0x17400681f7035a)) (q (w 0x1d6c634884e81eb 0x1374367807512fa 0x2fca08ac5711186 0x1d744288451071e) (w 0x2f5208ac571022a 0x114436f8a47071a 0x21ec43c884d18f6 0x1d208ac1150eb2)))))) (q (q (q (q (q (w 0x1cf439d807589ba 0x45608a840f0e72 0xc74523838d1659 0x20b444684c3110e) (w 0x8045094115822a 0x454181814b9856 0x45662e82b514aa 0xe34523814b1109)) (q (w 0x214c18e8451165a 0x454414875f1116 0x85c15a8a2314aa 0xf4a08ac1d518ba) (w 0x2e2c5928323015e 0x2cb41c689f90cba 0x22040a9831d081e 0x1d0c4478857096a))) (q (q (w 0x21d444a88930e36 0x20bc3b188310f6a 0x68c0dd8c5d022a 0xbcc56182c7042e) (w 0x7dc45281d505de 0x45602e80f51446 0x103c22889431561 0xecc34082dd1096)) (q (w 0x7541a5814b856a 0xa14144827d114a 0x7dc02e811506b6 0x164c1c688b4835b) (w 0x884207825d965a 0x1d0c44784b5063a 0x21dc41888950e36 0x97214cc1f7114a)))) (q (q (q (w 0xc74207822109c2 0x1cfc44887171116 0xa640d6886f1052 0x45413e835b18ba) (w 0x288c0fb88a503aa 0x303a08ac05d01ea 0x11445968d9d071a 0xad462e8751063a)) (q (w 0x203c42282ef19ae 0x134419883f1072 0x20ec41f822109ba 0x288c08a88430e12) (w 0x229402e81d501ea 0x2cb420f404d83ee 0x1320d6c4ad022b 0x17407a81f71726))) (q (q (w 0x18e403a8684809b 0x1c9c36387de84bb 0x8345f980670dbe 0x107c187819c8533) (w 0x1bd217dc4a9147e 0x1fc442b8c5700ce 0x22b218dc2990e86 0x222c4428b970c2e)) (q (w 0x20f2190c7ed1126 0x211441d883f00ea 0x1d4233831a80eb 0x47c09f80530642) (w 0x2ac06082fb0882 0x6540df827b1906 0x356c0e2852f05b6 0xbcc56182b5042e))))) (q (q (q (q (w 0x3d45c98a2305de 0x229452a804d00ba 0x31f4558411f83ee 0x8f450c82f0838b) (w 0x2ac43db42fb8512 0xecc16e8067081e 0xbec1a58caf1876 0x13402e80f51726)) (q (w 0xa2413e81f7114a 0x1f7217dc11f050a 0x19c4a1831b994a 0x138450d4333841a) (w 0x1fb4445840f00ce 0xbec39f88411122 0x2e4c452811f04fa 0x1340fb805d01ea))) (q (q (w 0x3294095871c809b 0x214208fc571081e 0x1144106412b8ac6 0xd2e0338b4685f7) (w 0x1d4429a806705f5 0x20fc3ee8833195e 0xbee15a88451086 0x83409f80e118e9)) (q (w 0x14d40d68451010e 0x1edc16e884b130e 0x228c62e843d186a 0xbcc15a82c7058a) (w 0x97416e435385de 0xbc410b88a30f6e 0x1edc0a5898684bb 0x64c283414b858e)))) (q (q (q (w 0x52c12e852f034e 0x30d40fb88a514aa 0x288c1a9827d050a 0x1740ea811d00c2) (w 0xbca0a5c0f5009a 0xa2c4bc8c5f0106 0x1adc4844083817a 0xf041a589ee8327)) (q (w 0x97642a84c30fde 0xd2e62e83ab0359 0x15c403388db0c71 0x195c497878f196a) (w 0x184327892d0cea 0x3d402680830296 0x103c464404d80ba 0x1b6416e898700ce))) (q (q (w 0x10020a5cc3b0766 0x11443404353996a 0xfa407080fd0852 0x19743348c570156) (w 0x261c31583c10d9a 0xecc36c82dd1096 0x9f41428c350f6e 0x2ac07083e886b7)) (q (w 0x19743348c570852 0x11441e08bf30dbe 0xecc16e884b130e 0xb143408c350f6e) (w 0xd6c17782b5058e 0x4c041803886b7 0x2f447d897918be 0x7541ad4013926a))))))) (q (q (q (q (q (q (w 0x1eba041c013126a 0x103c31586cd0752 0x1b6416e884b130e 0x9f41428c350766) (w 0x134009893505de 0x2d7a1adc05d01ea 0xad41bac20d0882 0xc54536863886ef)) (q (w 0xddc29d83a9035a 0x69c16e8c3b00ce 0x17400989350f6e 0x1d8412e889486ef) (w 0x30400e891684bb 0x31741d481ac872f 0x4c1bb83bd8a22 0x174026808306b6))) (q (q (w 0xef461a437781ea 0x134009893506ee 0x4521bbc05d01ea 0x24a41d4811593ce) (w 0x3d4026801305ca 0xb961bb835b00ba 0x67a1adc46716bd 0xdde1d481ad0616)) (q (w 0x12a420f830f033d 0xd6c1bb82da861f 0xdde00982ef072e 0x108c29c8da10a51) (w 0xcca1dec1f70296 0xa141de41c5838a 0x20c172837704fa 0x3d402689350026)))) (q (q (q (w 0x2f2c478401380ba 0x330439985350166 0x2f7c41a877710c2 0x286c55884b4809b) (w 0x1e140a684528107 0x1d0a07ac7190e82 0x365c42b42e596e2 0x7dc11e43338f0e)) (q (w 0x17417782f10512 0xef60598c5686ef 0x30d41d982dd130e 0x1bc44b58c431096) (w 0xbbc142828917be 0x1cc21e3c05d0026 0xf3e3ba870b029a 0x21043c18b530ebd))) (q (q (w 0x53437d43d38e7e 0x11443a2871d07cb 0x1fc1e783d3041a 0x23c42fe833301ea) (w 0x2d4c34043cf97be 0x310c42583b3130e 0xb1c16283cf023a 0x23c41e385fd056a)) (q (w 0x2f7c02e81f7114a 0x27c410643c78026 0xf3e432886310ce 0x1d8c02d8129170d) (w 0x2fcc3c3871b10ae 0x11443a7412997be 0x106c369839f1026 0x23c42fe83ff0252))))) (q (q (q (q (w 0x1bc44b58adf133a 0x4a65ef88c70dbe 0x16c1f4c149170d 0x1c6c42b8763087b) (w 0x1d42224cbdf0f0e 0x12ac094883308a2 0x17f4224820d0882 0x1d7a094cbdf11e2)) (q (w 0x1e0c38b8853087a 0x344c3c2443d97be 0x4a4421876110aa 0x68c0918449087a) (w 0x2b7c4ce828b1586 0x22941e788f10bfa 0x2e6415a82c703ee 0x4c5ef805d078e))) (q (q (w 0x344c4c34129801a 0x2c844258c350f6e 0x2674094811d0b72 0x2f7c0fb88a515be) (w 0xf1c5cc82c50516 0x2122094c05d0026 0x1cac39083c7871a 0x103c20182b7095a)) (q (w 0x2ac40e283ff194a 0x114e0598ad2887b 0x11a63a187f110ae 0x1f74419814d05c1) (w 0xb8639787730e12 0x1c5c3f6845310a5 0x52a229c73f0f06 0x11ee13e8289050a)))) (q (q (q (w 0x12de094805d05de 0x1eac441805f0fd5 0xffc461858d1046 0x8342b884410952) (w 0x17c234878680bf 0x29540df8c7b1b46 0x231c36f86cd03ee 0x23c42fe8adf1512)) (q (w 0x52a234c2b517be 0x114a261c27d0512 0x3d4170852f08d2 0x340268a230252) (w 0x2f7c47885fd00ba 0xeca229c4b70026 0xb441a2857b077a 0xd2e378896b0696))) (q (q (w 0x9741dec2d105b9 0xd2e5ef82fb0696 0xd2c4298d9f07a5 0x17f425b8453023a) (w 0x4a45ef805d11e2 0xd2e0068013009a 0x23a45a68ad30e29 0x315c5b186670882)) (q (w 0x21443f580b301f2 0x1e0441f888b0e7a 0x1341a58535111a 0x1360948013001a) (w 0x27cc12181bb0499 0xa3c2ce844b164e 0x1f842b8820d01f2 0x1ddc4308847079e)))))) (q (q (q (q (q (w 0x1e7c41a886310ce 0x1b7c366881510ca 0x3e4305424d918e 0x1fc442b888900b6) (w 0x31ec6d1805f0f0e 0x295469d8c8300ea 0x231c36f86cd03ee 0x93410b8adf1512)) (q (w 0xa2c17782b505e6 0x2f7c094804d00ba 0x1d3a1a5c00d0026 0x110422884a9155e) (w 0x11044f743cf841a 0x20c43f8876319c6 0x338a1e7c3c1079e 0x215c409820d0882))) (q (q (w 0xad416d81a5079e 0x90c1e384aa879f 0x110422587a31032 0x3e41068a41164e) (w 0x15ec61d87b7034e 0xf3c10d828f068a 0x2b7c4ce88c70d62 0x9721e7c2b517be)) (q (w 0xf3c439882d1482 0x85c1a5811d05f6 0xbbc15a82f3049a 0x4a4026805d0516) (w 0xbee006801317be 0x48c20e841b163d 0x20a4437828b1586 0x187c31f83548697)))) (q (q (q (w 0x10ac04e85190492 0x110412781630b12 0x29046718c350ebe 0x76c442834b023a) (w 0x3e41e48b2703ba 0x1fb4449888b10a6 0xbec43788290f06 0x7dc17782b5049a)) (q (w 0xa2c094805d001a 0x267446386df009a 0x22940098bdf15be 0x22ac2c6404d83ee) (w 0x1b3400688651982 0x2d0442f4129918e 0xad40b1c59d0a1e 0x1b7c094828b05de))) (q (q (w 0x219c4308571118e 0x174006886510c6 0x4a6026801317be 0x1d8a0edcacd0e3d) (w 0x1d72124c787028e 0x1374126c781028e 0x107c2c68b7318f6 0x1b7c2548a3f07fe)) (q (w 0x83446384410d9a 0x1fc0ed82490ae2 0x3d41bb82b5058e 0x1340098bdf00ba) (w 0x103c4c342fb8252 0xa141aac5ef0766 0xdde08e82ef04fa 0x51c106840f14fd))))) (q (q (q (q (w 0xecc62187b7130e 0xad416382c50d02 0xb721e7c11d06ee 0xf3c3468453858a) (w 0x2f7c02e82fb023a 0x325217dc04d0026 0x1fc5bb84670776 0x2f7c38b814d00b6)) (q (w 0x1e0c44888410e7e 0xddc1628c3480ff 0xbec448807f023a 0x1340098bdf00ba) (w 0x23fc255407f8252 0x20c4106882c85f7 0x106c17d844112c2 0xf3e0d18123083a))) (q (q (w 0x12a467183ff1b6d 0x1b640d3820d0882 0x2b0c16e8d3f0f6e 0xbbc16282b5079e) (w 0x258417d44698516 0x48c20e841b096f 0x11a44378829186a 0x1fc14582ef058a)) (q (w 0x2f7c02e81f70252 0x7dc452804d0026 0x4a616889f280ff 0x11a62b888db10b9) (w 0x219443388611982 0xf1a267cbdf001a 0x1f742568413056e 0xffc3978797101a)))) (q (q (q (w 0x7160e28ab1087a 0x1d0c0a681990c55 0x7143c388450e36 0xbc413e82170972) (w 0x231c36686b105de 0x1e1a0ccc0f517be 0x3846d1805f05ca 0x259c4908c7b00ea)) (q (w 0x14bc16d8467037e 0x85c6ad8a550346 0x1340fb82f31586 0x2a2446386df0d9a) (w 0x2f7c47885fd15be 0x66415a80f51446 0x174009807f099e 0x2d3202fc07f08f6))) (q (q (w 0xad45ef820d0882 0x1d8c1248aca80eb 0x1fc43db80b305a2 0x1d43c388450e86) (w 0x1d65ef88f10bfa 0x3d639684c305e5 0x133c5ef807506ed 0x17c08e801300fe)) (q (w 0x51c565407580ba 0x6641de87608333 0x1fbc3c2868d0166 0x47403a88430e82) (w 0x23c42fe805d00be 0x17e0098bdf00fe 0x12ac1c684e113f1 0x2cc0cc875f08ce)))))))) (q (w 0x1e0c3f6888b081e 0x218c39f88411122 0x13402e800d00be 0x1fc47885fd118e) (w 0x2fc01317be 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(1,125356406538375),(3,9664774160),(6,869265103337013295),(8,76170628539852352140853311),(9,9298028295297461633071),(10,8855446071661567279246),(11,6973684499365963677840),(14,851282596503609479),(25,9335133471322622247056),(26,65288783422201560281809041),(27,129207314809032),(30,32245807291462555348314668855016078309596625838096),(31,96218610016398),(32,95663820357678),(35,16616688715103144019930474951534026758),(36,13651113095330943262770),(37,326707296871398527473035975797028770267168),(38,76171182054767848820817967),(39,13624279181),(40,15906078861),(46,869283247359246383),(47,623994322470136366271015141423),(48,87971601719431),(51,516155),(52,747788327911010132292324696078),(54,132504104452159),(60,1835103),(62,2810200181215917765762326688654533320692326432),(63,76171181942174559601672239),(64,8412562077158255001768),(65,41873278315270367704119743061678342200),(70,38689574254271261716135983),(73,579421831705618406474028408864),(75,8855139796093801996316),(77,125356406562984),(80,125356876390568),(82,309521584107469920160161439769),(84,101716705271910),(93,87421443252359),(100,684626314170916880),(101,1139539913509396685),(103,708130115437997659825648148505),(106,76473413581746698446184635),(108,7584211030),(110,911196412506542171149054984240),(113,343040851092110532613958432222401052467231),(114,9297843628470816153687),(122,5111645121196929690274532625858654),(123,12765628834200420605963),(125,7449788463),(133,343044505617163451703925445552376453251104),(135,10603716638),(137,940910601039015827222052438113),(138,72846082644010057235431576),(141,941344690761965702),(142,106114214789265),(143,296757131670392610065949471619338050674775),(144,61149599567608196705190767746540240912),(145,1013428676367556761),(148,8265010643665086029920),(149,4237612590693704128368591561493510662757244957),(151,316945898985363879305039527958),(158,139101174407328),(165,5111627788222695781581568556646456),(168,109413085282471),(171,702645114417979425),(177,517271073270026657521738178726731268751420),(195,132504641192071),(196,2089335797133173826439968242941962),(198,1139539913442287699),(199,465548319550133893615011065917803858214934),(200,11693407059937907043934109560353833640597899157529),(201,15680277460337686274096),(202,12483723443),(203,138546787508271),(204,86441664356061265778647062),(205,14905419600110310195234),(206,13020504198),(207,13020602502),(211,13087703208),(213,39881586313959245351701369235456884768),(214,1013424278790733976),(215,6973711534159075524758),(217,792729753027199111),(220,95668787273862),(223,1062978719843827886),(227,101716571013289),(232,299616552525258933874517852185),(233,130307833077937),(234,120409073909919),(237,5829873772406635765784),(240,8744783628215627874498),(241,9335106449725260726426),(243,12483674283),(244,15704899755),(245,15704998059),(246,9298240000218438680622),(247,284383374490713567236819640542284531886791210102628386),(248,1139516820946149533),(250,708177872841491411418101317646),(252,8620303888645783627377463232553007),(253,423372453121941519),(254,106115422920864),(256,106664104812695),(258,5132029053672416071752027324293278),(259,8892339555959957618784),(262,309521584070634995852744572988),(269,8855306442478181359728),(270,69288605738238080202272175032671887442),(271,21269879237803836275351068505633185814),(276,2810190642508895668260861294212209035364794399),(291,1378133375302656018),(294,8855148809891132743705),(301,1085473625216540847),(302,41875103893079293504655753754129973335),(303,594267439516053382294871162936),(306,1139542662825058485),(308,139104060408020),(309,1013416030842986649),(310,1135039055613829232),(311,47524769018850615765705120591594774560),(316,5132046385134238264258955316543644),(327,106115020071065),(328,87421510402183),(331,309520072249178594676352221213),(332,2431034421978694621374318269484960470247374870),(333,1414163272303001642),(334,1414163272303001626),(335,1414163272302936090),(336,1414162721943142426),(341,316941969865886788397945847837),(345,304919754070996839788870485785892421361678),(353,2596457948433448329085804542820394),(357,940910601039015814025630916705),(363,13959807051),(366,12080971896),(367,5111612929314856354646249668280352),(368,708167595791306962265946374191),(369,213859239837726),(378,188022595977283),(379,32040223946946570214768650),(380,9335110970919221690548),(381,68917073743779361365590176),(385,138554573152451),(386,5111707000666886769466817569808416),(388,1053944579198673065),(390,15772287181),(391,68010194821534765295009926),(397,102264782659642),(400,41875550224941884039894815093610110990),(402,1468220762355195910),(403,846849518089057878094811643976),(405,114362766917826),(408,7302553858654636839461814853238822),(409,708177872841365309530903117886),(412,8412701696993644462222),(415,7342632900436203716742),(417,132506990485680),(418,7121294485151041167390),(420,8412728728488490205378),(421,4868360204704063610726192222699634),(425,4868238864515140512498497333420088),(426,5111612929314856462742538410246200),(429,1085491219952566429),(431,128657491853515),(437,4103505916690493054526937070523963172245274690),(438,16108044399),(439,1053962173196845198),(442,40047557311360008264887261226221420604),(444,309521584070549423607439925273),(445,1139513522210095258),(446,68915893012529460567990440),(455,7727915008215629694812498170675287),(456,174244678790001011511763133071718060056602),(459,68009198647817939467886727),(462,277328795487568756363026300994),(465,129206374768782),(471,13020553383),(472,8412728724089973784721),(473,98967322034200),(474,96768768532615),(478,869298643206905976),(479,869298093853769774),(482,343044505860552363320968031795855944564768),(484,38689684934735703973380122),(485,1736915),(487,2810200185536618668588290289098701310427381820),(489,86444025976218390614466622),(491,124523639479311455545344020),(493,1810643),(498,5756032687487743918105),(500,86441553689107622403383310),(502,7464483855523248797171567725092912),(512,594267438851898545194115203128),(523,76169189527162169223274552),(529,15235186856),(530,21269879237803836386031532947890495513),(545,1139542662825083060),(546,309517654397539365418002808861),(548,708177872841365309530366246959),(553,869298644482064504),(554,2596457949340253387773666562637886),(555,41873886787558477254200936281825329182),(556,123314123386407213708361757),(564,4543569272802044823471935560810558),(565,9335079443522806939842),(567,8301953677456122576942),(568,8412728729037172129949),(570,76473450407667105881620661),(572,76473265980763713637466300),(576,9335133493865228107964),(577,2596433184796295188168745448374294),(578,871582327928887973896339587089),(579,10551974491763392094230),(580,34760233285634986286137366),(581,869297544567840935),(584,2332702436106670082195404007612430),(585,8117553796211801309340),(590,326709955083954137921727935107420544958496),(593,123709622403233),(601,194620672491619),(602,138546787524713),(603,564568668072138030210656780448),(604,113648325283735774079877176),(605,29922832695026112912244742),(608,1693423836756484184),(609,5111645121197261821739851945197662),(612,8892271984371414827160),(616,1594335298098847815),(620,132506721984657),(623,8412584591307564245134),(624,7651336297),(625,2454431560583041301546289728946210),(626,2777395),(629,7627077366491404415415201427030088),(630,869282149324021846),(632,15638003880),(654,277331515939561726010775109666),(655,13318999609771288756258),(657,1022423230701764783),(658,5132029054579331923509718602580162),(660,128654941421674),(661,131957302051020),(662,138554371817693),(670,1139516820946133137),(672,309521584070648515997811310680),(677,18278791642064410224852839465377546254),(687,1134975283670835283),(699,299615645461932319828399562769),(701,8043649714780571410522),(703,921139219441970303187357958226),(705,16443408564),(706,9335137998014611202235),(707,15637995688),(721,326701979715942286597944182689565740761120),(733,1909596618132013118),(740,14351864145614343323654),(741,13557153926),(744,14315123789751604543522),(746,15089733908562725388294),(747,9335137998015013798062),(748,20771479611374824904953459660200058906),(749,32644945066125572801159182),(750,8412728729038447247554),(751,316945899096188491924010156064),(752,3547451),(753,14056842370916001824790),(754,8458307069007840865101375485657130),(756,3514641),(757,931007080724327424217991282769),(758,3547417),(759,623976187660315773270393077816),(761,20106865620910007278158462051550494737),(762,3383583),(766,3514655),(767,1292603469182255166),(768,14499591230488700059682),(769,837755298369495067),(770,6937123880713860244455677898203158),(771,1945625415150977086),(773,32340979549718945017839630),(774,139101174407344),(777,1572959),(779,3481903),(781,3547439),(782,869296444787769390),(787,3350841),(789,113643749955257344492765209),(791,12886204567),(794,106115288645678),(795,3187015),(796,1097830),(797,3219811),(798,2028448957264014187361744988487686),(800,1058448728514674830),(801,14942313105852063088706),(803,8043627195683594027164),(804,30226318708690562383929350),(805,1139543211507392713),(806,777502515631768517173306130479),(807,1097842),(809,1013397337400262751),(810,1139543212647989422),(811,16107225200),(813,10470080540),(814,3383639),(818,3514711),(820,3383643),(821,2842911),(823,1139543211977171160),(824,3514715),(826,1097848),(831,13023964328121953026096),(832,98967322066972),(834,15704572010),(835,15637995687),(837,1053948977916272782),(839,2974055),(840,3449191),(841,3481959),(844,14698545357),(845,309520072249205630018011766801),(846,13909340486916822024234),(847,264948790594866604011866636302),(849,2231330005192241800838497230733354),(852,132505110683753),(853,4237315833064222388369022851401518292576829506),(854,16443400371),(855,343044505860591982237928442423169415364640),(857,16913309813),(859,3481969),(860,7121294495597475463214),(861,128657693171867),(863,3383667),(864,3039591),(865,1026942225639629000),(869,911181903773496907051444265040),(872,106115288670328),(873,1026944424327389378),(876,138550546071669),(877,26296350451642499535708185),(878,37782990583552575351013408),(880,15200693646216236204092),(886,132504104673455),(887,316950433269060387975448985662),(888,1891582219622531134),(889,102266259095598),(891,122408203798455938494070850),(895,2292184664665857762898551278665745),(899,114360954577031),(905,343044505860591982238334329341235851411488),(918,106115020226720),(923,981870484633411611),(931,2535581007851665260734022372622370),(939,1080969473349263407),(947,10604298270),(965,9298244509318241714379),(967,12483346490),(969,111063963394207),(970,76171219020332837100945608),(972,14698438810),(974,10671546392),(976,109412029921715683303440426),(979,11585118278274758623261),(982,343043508939555525238636944212317578952736),(985,1026926830329127032),(987,138550546071676),(988,708167594684214036332414230542),(990,309521584070549424160954171448),(1032,2596420804488100966821428314947601),(1037,14056963983500848717912),(1039,1053945129088696474),(1040,37783101309054662612598832),(1061,119858848399450),(1100,864786795631353905),(1101,1612349146718330947),(1102,1612349146718330915),(1103,1026942225639555214),(1104,13557637262),(1105,869293696008462448),(1106,16107552879),(1107,747749031476021552104815714321),(1108,3383655),(1109,123152886472800),(1110,11142315338119512449038),(1111,869293696008708198),(1112,3449209),(1113,3088753),(1115,3383599),(1116,3088671),(1117,20771641892938202267211529747220021296),(1118,32644945066126123295170586),(1119,20771479618803674140429980210865373201),(1120,299616551934922587820161171488),(1121,13872496542763753201752),(1122,2596388616234354967852985130106902),(1123,1860057022230937662),(1124,316949224343240765649289986104),(1125,316945899096188491924547026976),(1126,316945899096188489724986900512),(1127,15532703509397612847192),(1128,1860057022230937659),(1129,2892091),(1130,1080943082252017745),(1131,1139516821147631786),(1132,316947410622438425180156444710),(1133,36574286196931022201487422),(1134,129207382008018),(1135,1026940026280878283),(1136,8412692695292216623246),(1137,174244678729141404509673156020632772018218),(1138,316946806270213585908124860464),(1139,623968933220062457998013562940),(1140,3547423),(1141,828760199716397191),(1142,2454451367624149555046293497446417),(1144,1927611016641495102),(1145,23928538085655237794831293367915380767),(1146,2292184663456931943283922103959569),(1147,129207313768519),(1148,123705729687687),(1149,1085491218744606873),(1150,106389641527148872540037137),(1152,12885696601),(1153,13651113095329869389874),(1156,13577348635934797389872),(1157,13020586118),(1158,1013406134097330321),(1159,2007251),(1160,2596448044913134050547204306174000),(1161,309521583996834513706558095408),(1163,1013416029701980302),(1164,88521223381088),(1165,995401079087431770),(1166,1139543212648366288),(1167,1085466478055383208),(1169,103914385932346),(1170,13577366650333239574576),(1171,299614738546193168075422416928),(1172,132506252411040),(1173,96218006151322),(1174,1097814),(1175,16912531580),(1176,851267201528725534),(1177,3514721),(1178,132504104542368),(1179,1085491219751575712),(1180,1062978719844016271),(1181,14631026783),(1182,326707297479905486366830966807844929290272),(1183,3416379),(1184,2580767),(1186,12802616916633994494044),(1187,13020692614),(1188,1572998),(1189,15033483360),(1190,164713282643592123120496281013406914592793),(1191,8412728729038447321282),(1192,9335079445721628819616),(1193,9335079445720152146073),(1194,9335079445721964413122),(1196,139102986403949),(1197,1008893737302753326),(1198,132506252296390),(1199,14630969439),(1200,68917073748282960992862402),(1201,138549069316191),(1202,76171219020335037466517712),(1203,14765744323),(1204,16980418780),(1205,3449175),(1206,1906764406486890646808698917437462),(1208,554643081245621255737992265760),(1209,2596448045819238029366477877346326),(1210,76472675612895760893886644),(1211,8892393622247847624847),(1212,1013416029702004872),(1213,2892119),(1214,3416445),(1215,7121294490094010843182),(1216,76472860116370792163573914),(1217,96768768688287),(1218,9298028306845622304814),(1219,12080971862),(1220,14315123807345938333762),(1221,16980418748),(1223,986391133402873998),(1224,8412728727938734244000),(1226,1058448728581857446),(1227,96217939001494),(1228,1085473625686343855),(1229,217903743633626957657296543758),(1230,3416411),(1231,27506309415048039130251290),(1232,34760011924706101771681818),(1233,1134993976173994014),(1234,12885958781),(1235,1135030815182258288),(1236,12885958769),(1237,16913268865),(1238,123155906568222),(1239,16107962497),(1240,15033958529),(1241,95668115595310),(1242,7674737343057508827270),(1243,13423403142),(1244,15369224287),(1245,68917073707744515891708064),(1246,174245343505413430890941361710214907830334),(1247,16107724911),(1249,106390084321065885076029457),(1250,869298094524981417),(1251,119853613244499),(1252,38689205287875585987829785),(1253,105564794503231),(1254,108203325476542386792874022),(1255,8043627195683057156252),(1256,10604183647),(1257,1053929181136314398),(1259,15033442406),(1260,132506990280872),(1261,316947410622438425180424880170),(1262,106114617516174),(1263,837756402579324955),(1264,316945898985363879305039495182),(1265,8855148803289835233310),(1266,106115422920874),(1267,132505715417264),(1269,128456079649600042498326576),(1271,104575551798932480008347677),(1272,1135030266030686301),(1273,123157383282784),(1274,1080987070167130256),(1275,3449203),(1276,8356830649921149777070621303963728),(1277,3383659),(1278,309521584070648513799190675530),(1279,12618581872587074895894),(1280,132506252443864),(1281,13873054991866326212696),(1282,102816753819802),(1283,111225640025575111036100625),(1284,873794545648853134),(1285,109714741005477705530802224),(1286,129207382008025),(1287,13614192581737469198378),(1288,1139516821281767510),(1290,103367400738063698075312153),(1291,299616552525231895232242720785),(1293,316949224121852815167011143736),(1294,13614192581737469001770),(1295,8412584595155989176465),(1296,13909421561056567590972),(1297,123708816752792),(1298,13288718417),(1299,138554371817676),(1300,1135039612953886896),(1302,113643749955256794804297784),(1304,1134993975368638494),(1305,3416435),(1306,299616552599090951114170499154),(1308,1053944579131490446),(1310,623994624701744423106663227548),(1311,123709823721632),(1312,8412728714190879137937),(1313,1062970471224934524),(1314,76171218835662161023672476),(1316,1053944579064004651),(1317,13651153631026661179442),(1318,990912328639144095),(1319,114852565094406981989916701),(1320,1085492868750647490),(1321,132504104698025),(1322,227),(1323,87971601760391),(1324,96218677100679),(1326,129207783759915),(1327,909806297150136401),(1328,139104060383445),(1329,1139544860908855483),(1330,129207314727054),(1331,1139543212648317098),(1332,14564327626),(1333,61147408790038280226676479332520214576),(1335,113643491624267574021652505),(1336,16443449524),(1337,106389641527148872540094481),(1338,76472970792326687528386754),(1339,20106906153539448792683014741570084893),(1342,3481963),(1344,139104060407989),(1345,96218677321870),(1347,139104597278829),(1348,3416427),(1349,114362699333767),(1350,113643749955257346237980728),(1351,8080624275417260540046),(1352,12886204559),(1353,1053948428227616942),(1354,8634103149477773050031),(1356,114362766712991),(1357,1085497267870892232),(1358,129207314809030),(1359,13208413754460270772294),(1360,8412701700842472407194),(1361,105563787837590),(1362,13490512064),(1363,1139544861244612796),(1365,86441406115155582617075737),(1366,8412728726838417309849),(1368,309521584070634995852476137528),(1369,316945898985499019732876509210),(1370,37782990583552574948458558),(1371,106389641527147771350720529),(1372,1058466323519635657),(1373,10551947470165694996502),(1376,14020088509750865256508),(1378,12765709902292852490266),(1379,869298094524833945),(1380,708130114515660456140170567702),(1381,86441664356061815668711446),(1383,32039338462675541940060166),(1384,869283249037180944),(1385,86441553675596823252877329),(1386,316947713149072761414828572734),(1388,837770697841623190),(1389,97318457368710),(1390,11585037196439035723823),(1391,1873567821113049150),(1392,2596457947526274290473322548559901),(1393,299616552193190518950048956448),(1394,9335137994165515296968),(1396,15052993570294320398402),(1397,9335079445720152416409),(1398,4706014259679983407852216439144582),(1399,72542633564368903561461904),(1400,71032730699978875457585320),(1401,1013405584475758655),(1402,138546586230870),(1403,111228886720091576758796392),(1405,13960298631),(1407,132506252296327),(1410,8892389110399601385596),(1411,132504641331335),(1412,10738720903),(1414,120411087610010),(1416,9298244510967643111592),(1418,240188176162233725026115518486),(1419,309520072839573508968824930384),(1420,114362498211975),(1421,9335079428126758265000),(1422,76473450479740094625972418),(1423,8670996659067816575170),(1425,12765561280205473407007),(1426,12618090910408166268950),(1428,837756402310529047),(1429,9298240006267966783578),(1430,123709354016928),(1431,783714851821707310),(1433,12080971878),(1434,76171219020332837100937416),(1436,13208620918393929523298),(1437,114362498277535),(1438,1053962173532438726),(1441,16175112368),(1443,1562819446824484926),(1445,13614273655877214765116),(1446,123709823656081),(1447,98967724818478),(1449,86441553801714655652192281),(1450,869295895300276381),(1451,96768768655505),(1452,1139540462862344379),(1454,76171181617864256455884862),(1456,227808473537925018619830550550),(1457,299616249518986732073845473305),(1458,316945898985363888102206423078),(1460,128107064934599),(1463,123709823385681),(1464,86441406115155032525709329),(1465,129207314882773),(1466,2596420804489023371579108203118617),(1467,299607786669183913019509448718),(1468,1052307068252030258389944426576),(1472,869295894964723857),(1473,9335151511563212128460),(1474,106664440488106),(1475,86441553689108172293513230),(1476,9298240006267967594700),(1477,12618090910408166268998),(1478,41875570492507998084282132150068199580),(1479,106115489833113),(1481,594279228055562781601308024976),(1485,109412029921716233327927370),(1486,12064467880474358923270),(1487,139104060408025),(1488,16443400372),(1489,114852565094406983399596124),(1490,10588994098295986184221),(1491,1085473625686147217),(1493,711654512695975969),(1494,1801471740275482642),(1495,132506990485703),(1496,76171182081766904314904638),(1497,7158133933952094961823),(1498,13355929156955920621615),(1499,12655042961845294792792),(1500,916177787583101432530488442964),(1503,5111761467913216538829344341475384),(1504,76472970792326687394119834),(1505,72846193360509895997669536),(1507,287236849790274271574143680582),(1508,132506923581645),(1513,1053962172861112479),(1514,124829265238709666251997271),(1516,8892389113699277291697),(1517,120960977633482),(1518,1013427025824710702),(1519,10603716655),(1520,139104597016685),(1522,114852675792886373519163437),(1523,1053944579131293831),(1524,1135039063265132763),(1526,911162559004888583535002779696),(1527,106664373108870),(1528,916151800253308189284718403634),(1529,14020088512500852293692),(1530,15101288653),(1531,15839617226),(1532,134705946779861),(1534,14765744333),(1535,109412398870107956040917039),(1537,13087662239),(1538,299616551934913580619765579808),(1541,1058470170803519662),(1544,8855446083206707806350),(1545,1878064824006098994),(1546,134704738664600),(1548,76473450479738445492658363),(1549,1135039612953632910),(1550,1085478572616048774),(1551,123705863954527),(1552,14630510679),(1553,15637995654),(1554,114852675792886373922201660),(1556,14564253830),(1557,1135039063265132714),(1558,1008911880251637793),(1559,8855274911783164182555),(1562,12080971890),(1564,68915929924028158407221423),(1565,102266662355002),(1566,1026919682899566760),(1567,2454456317570733495200563322945562),(1568,343044507118061758746891969220571591606294),(1569,98967322083358),(1570,139104060145844),(1572,12886376616),(1573,12886335631),(1574,1515673),(1575,264946673646399610962649014289),(1576,2596457950851484377201857268244509),(1577,92370185216143),(1578,105565532782745),(1579,103367622207080622914215958),(1580,103366643884202),(1582,9298172442926029996188),(1585,240187873930756292923244126234),(1586,711616023278788623),(1590,174245343505413430890941375222113570062398),(1591,986391685037899935),(1592,8633639242977797611629),(1593,1134986279055695888),(1594,2535600816705940878209742134288410),(1595,1139544862251368636),(1596,1135028616763613340),(1597,940910601039015798631595556924),(1599,940873120095325175170542043217),(1600,129207314808847),(1605,1378133375638200343),(1606,1139516821147680944),(1607,1139544862318485692),(1608,309520072249178594676352196633),(1609,1085496717913841799),(1612,129207314808974),(1613,123709554950289),(1614,869290945887281238),(1616,1013428677374386335),(1618,837753099548024890),(1619,68917073739267513857351833),(1620,95667712892974),(1621,8892199937224012447774),(1622,856689267271199337875698573341),(1623,869298643206905942),(1625,232750863449850680044907839502),(1626,83571877027927),(1628,891808944158212231),(1629,123155503849561),(1630,123155503587415),(1631,108203104102101054196080678),(1632,15033630809),(1634,106114617516192),(1635,139103053267039),(1637,132506722246832),(1638,58336611337114308994916367),(1640,128657491828878),(1641,11745419423),(1646,8043618173089700036750),(1647,8670996655768073355406),(1648,30225248653401504820248600),(1649,8412728728487013326993),(1650,15237587124467178127419),(1651,1139543212648169648),(1655,13651108587333000773682),(1656,106115490029744),(1657,8412584595705543647400),(1661,1026926830329135279),(1662,2810221966267267623222123037917910312928428188),(1666,2509051636321166396977587132646737549260734524),(1667,32040223946949318993838107),(1668,138549069258782),(1669,96218677297287),(1670,3925274199447250225273002441479240150799548448),(1672,344405636930707431040842329254013997138076),(1676,1393961290683698279873004532226591023360614417),(1677,19276138641317083673341247239772938254),(1679,1053945679448522926),(1681,9298239996914467348573),(1682,9298140877039728304144),(1683,8855419025868774957083),(1684,1026923531458642074),(1688,129660651740331165289259022),(1695,131953476305008),(1696,9298212975316300472413),(1697,864795040625934364),(1698,864776896872423515),(1705,1139516821281767544),(1706,9335151511563211907253),(1707,113648324905416361943695388),(1708,8855491099955487432747),(1710,1085473625417654417),(1711,76170591646357056083705902),(1713,8264843959342521901073),(1720,864774697848676383),(1727,9334921799391759466664),(1729,9335133493863416029358),(1731,1134992876058189917),(1736,4421874815179950247915823099789368),(1737,72846488287706254392131736),(1738,9298212957725321977899),(1740,73673789349975),(1742,14020660473500275490876),(1744,1058470171944370350),(1746,1026924081684218010),(1749,34562524311212301755876657306337009689),(1752,623994319481574656452543889464),(1753,113648325283755018956374104),(1756,623994322248897056565598289982),(1759,2596448044913134028023708611231800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1428847 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219c430857102c5 0x2f7c46386df001a 0x8f203ac2ef056a 0xbbc17982b5079e) (w 0x21a452041638516 0x228c16d81a71186 0xc040828436838b 0x6941688ce311be)) (q (w 0x12a41ff841b038a 0x15c45f984410956 0x71615a86df0d9a 0x118c1d88aad0959) (w 0x20c4124cce308c2 0x58c08e81c510ee 0x231c02681f700ea 0xbbc0098bdf00fe))) (q (q (w 0x17402f828b05e6 0x20b4124816280eb 0x7dc03a886510e6 0x4c5ef805d001a) (w 0xc8203ac05f009a 0x7dc38b834b00b6 0xa2c179821700fe 0x34431805d00be)) (q (w 0x92400980750f06 0x1d443788631052 0x13402e800d00be 0x17e52a81be809b) (w 0x1360fb88a50099 0xbbc0cc81290ea9 0x2cc478827d0bfa 0x330439987e11562)))) (q (q (q (w 0x218c4338777040e 0x1d649a8865106a 0x9f4142835505b9 0x51c11c807c80ff) (w 0x1a0465582dd0766 0xbbc17982c7058a 0x13403a893500fe 0x3402e801317be)) (q (w 0x24d403f82ee8253 0x1d140a9807c82c7 0x4c38f86fd068a 0x666026805d126a) (w 0x1f40ed814707c9 0x315c61a407d8026 0xecc059835b0af6 0x66403e8caf05a2))) (q (q (w 0x13411c805d126a 0x2cc0a68810838b 0x210c3a087850e32 0x3403a8239038a) (w 0x1340b186f112d6 0x1d602e801317be 0x3d20b1c07d0331 0x1d602e812900ea)) (q (w 0x17f407ac1491595 0x5c47887550156 0x1c344f987e105a2 0x357449a8777040e) (w 0xb72094c28b05de 0xb1461a87b706ea 0x2f0a0ccc2b517be 0x11040e2c4a90836))))) (q (q (q (q (w 0x1dc43c38783041a 0x2f7c1ba42078ef6 0x11244b08bc28493 0x3d43af42b79062) (w 0xadc12487ed0e2e 0x2fc01c80df0836 0x69413380170156 0x17f447d8d5d05b6)) (q (w 0x81c49a819911e2 0xbbc15a800d0252 0x2f7c02680750516 0x14a207ac05d0026) (w 0x13dc0eb834d0a12 0x143456a83c9085a 0x212c2ce83c101f2 0x30ec3db86d90846))) (q (q (w 0xa3c657835b186a 0x1b7c15a820701ea 0x66456f899d118e 0xa2c177800d0252) (w 0x174026893500ea 0x278207ac01317be 0x16c3b080ab0292 0xb7438c82d1002e)) (q (w 0x357417780f50f0a 0x4c5ef80750516 0x1d6026805d126a 0x12ac32e84670c09) (w 0x2cc31583a90d9a 0x1b6416e83b300fa 0x32ac4f98c35130e 0xbc45d3827d050a)))) (q (q (q (w 0x24d4009800d05de 0x217203ec04d00ba 0x45425640f58a76 0x26d208ac3b70472) (w 0x6b418a833b0006 0x45416889290752 0x4a40b1887e8253 0x7dc03e80f5022a)) (q (w 0x17449a8013001a 0x4e03a853b009a 0xea418688691559 0xb140d385291252) (w 0x1f614582ef126a 0x110418f85e30b3d 0x15c41d484ab1376 0x2ac0d282b5032e))) (q (q (w 0xe406f841b07fe 0x99c47d8017017e 0x3442e807d05b6 0x14ec29c82ef01f6) (w 0xa2c6ae805d126a 0x21f402680750026 0x1b7a01cc0750a76 0x119c2cf884b17aa)) (q (w 0xea41ff84ab0882 0x30d43db86d91252 0x1f615a828f195e 0x217403e803910fd) (w 0x14ec009828b05de 0x34026893500ea 0x15c0c4401380ba 0x144c5b282450486)))))) (q (q (q (q (q (w 0x217c0ee808d115a 0x185c484850d00be 0x16ec386885d0d62 0x14d4033811d118e) (w 0x218c43087e113e6 0x7dc40a886510b2 0x85c17782b5001a 0x14945cf403985e6)) (q (w 0xe5c0ce404d8a56 0x1f6c03ac2ef0592 0x154203ec2ef0592 0x18e41c688db0b16) (w 0x6b465a84010cae 0x1ac4185880f105a 0x19c03a808d918e 0x7dc452821700fa))) (q (q (w 0xb2401c839705e6 0x174009813d05de 0x9bc0a6878080eb 0x153a03ec7150e7a) (w 0x3d628685a516de 0x232026c04d12a1 0x3d402f804d000a 0x1ac42fe82e100fa)) (q (w 0x22940d188c711e2 0x1365ef8a2303ee 0xbec5cf8b7303a5 0x13423284ab0952) (w 0x68c01c821700ea 0xb2409e82f3023a 0x136009805d05de 0x17e4aa89750955)))) (q (q (q (w 0x1d647885fd0f71 0x52403a81050f31 0x1f6c003865b00b6 0x2f7c02f80050ee2) (w 0x48c4bc841d0836 0x4740e688a5009a 0xb5417981f70346 0x4f417782c90072)) (q (w 0x12aa026c05d0026 0x2ac2208917010e 0x17e1e08c5713de 0x119403acb9f0951) (w 0x2d4c02f8c4280fb 0x110403a405f80ce 0x1f442583c113de 0x2b7c358899d01ea))) (q (q (w 0x1a040338535118e 0x284461d8c351a7e 0xb5410b8039009a 0x4f417782f30592) (w 0x1a0201cc05d0026 0x15bc02f85ab08ee 0x23242fe86650ce2 0x212c207806711e2)) (q (w 0x30d44c383b31876 0x16aa026c2dd047a 0x13202fc4a914e2 0x27cc02f846503ee) (w 0xa2414582f11afe 0x4f4006803904fa 0x18f2026c05d0026 0xf2422780450316))))) (q (q (q (q (w 0x27bc21680af016a 0xf0462b80f305ea 0x2674378896b081e 0x1002022c06715be) (w 0x212c23289690006 0x12f42738573008a 0x103c0338a1b1192 0x34fc1d98c3b0d02)) (q (w 0x354c50889f3186a 0x13415a82c905aa 0x9f4144828b114a 0x4f400681f70072) (w 0x2d1a01cc05d0026 0x14a403389ef0a72 0xf046bf86551876 0x119423b884b0d02))) (q (q (w 0x27cc0fb805f0882 0x4f449a8c35001a 0x212c2328980808b 0x7741e480e101e6) (w 0x30ec34085290a72 0xad416482d50caa 0x27cc0d38987008a 0x340fb8039126a)) (q (w 0x4e02e8013027a 0x286a01cc50f1211 0x1cea022ccbb1156 0xd4a026c83d081e) (w 0x12aa02ec9870006 0x22cc461407588ca 0x143c597807d9212 0x1f4c3e687cb0ae2)))) (q (q (q (w 0x26143e887cf0082 0x21e0d08217044e 0x239a046c13b0185 0x252c4968675080e) (w 0xed4046817b016b 0x7ac15182c704f6 0x7b40d889dd041e 0x4c04382ed056a)) (q (w 0x2884461408d8512 0x32a42b8850f01eb 0x1f4c3e687d50f96 0x31d207dc7d10f9e) (w 0xed4061411581d2 0x6c410782a304f6 0x5e40b682db01f6 0xbb415a808d04d6))) (q (q (w 0xa240d08013010e 0x154447b87c2810f 0x197435b8c5707f6 0x2cc46186cd0daa) (w 0x1f2c3b4840f09ba 0x15c4579816d0e4a 0x7b43e987c1114a 0x26143e887cf0082)) (q (w 0x6840098217044e 0x111c14c408d810e 0x1fb43f08b290fbe 0x19c2db87dd1246) (w 0x111c24140fb856a 0x4a63ba87770f0e 0x27fc24d85eb1881 0x17d4458896b0cee))))))) (q (q (q (q (q (q (w 0x4a43c141638bf2 0x2132094c1630266 0x16342b489030996 0x270c42941638ae2) (w 0x58c431888b0e2e 0x22c44fb8adf03ea 0x18b449f85fd1266 0x9ec120829b0c62)) (q (w 0x2ec409480ab1652 0x3ee66082b501f6 0x1fbc29980670451 0x210c446887f0f0a) (w 0x57c5f480fb10ca 0x79416d817102ea 0x84c107805303ae 0x6840a281ed0362))) (q (q (w 0x3ee52a828905da 0x1f543a481150f85 0x6c44ca41158fa2 0x1da45f481148253) (w 0x4a402087d30f82 0x3ec0bc816d05b6 0x21c0d0801314aa 0xa2404682ed056a)) (q (w 0x9ec1548996810f 0x23660182090402 0x1cc0468cd30429 0x24c3f0408d85d6) (w 0x57c0a28067011a 0x15c44de408d82ca 0x219c430885f1042 0x85c04686af12e2)))) (q (q (q (w 0x27c40b4836d028a 0x2360b28cc102be 0x9f44f982df00fd 0x23467882ed0127) (w 0x4c0f68087028a 0x5940af89f106da 0x89417185d0811b 0x1abc0d582c1057e)) (q (w 0x22343b08719093a 0x21943d88871112a 0x5a44f88cc1011a 0x4c093815f02ca) (w 0xe3a046c36d028a 0x30d44258113080e 0x216c45789870db2 0x3ee32380a10496))) (q (q (w 0x1c64242839b0cfd 0x210c44a888d110e 0x29dc3f6416390ca 0x1f843a587df0fba) (w 0x58c033810f01f6 0x3ee10b822d13e2 0x218442f86df1745 0x1c4c463886710c6)) (q (w 0x5144f8816301f6 0x3ee116821706da 0x30c0118cd10029 0xab4104820b04f6) (w 0x19ec4588db3002b 0x21a20c5ccc1092e 0x21dc437886d1176 0x65e12080a10d66))))) (q (q (q (q (w 0x85c0c58d41002a 0x143c2b8807c8317 0x218442f885d0333 0x520d5c86710c6) (w 0x33040d5818b1b72 0x143c3f54015842e 0x62e2d187e90fe2 0x349439888fd10a1)) (q (w 0x232c08586dd0cee 0x540c58067118e 0x330410b836d0356 0x221c45f8718802b) (w 0x544328895111a 0x8b407d81711982 0xdb40a2821705d6 0x5144f88092802b))) (q (q (w 0x21f2049c28b06da 0x9b447688810ae2 0xeca07dcc0518e6 0x7d636c8d3f142e) (w 0x164c25a857109c1 0xe6c33d88c11162 0x3ec6928d2314e6 0xf042588a3481f7)) (q (w 0x217c42e88470ae2 0x219c41a886310c2 0x42c36e8d90840f 0x3ee1b6820701f6) (w 0x2cc36e84471629 0x1e143a088550782 0x22444328843112a 0x3304049817501f6)))) (q (q (q (w 0x33c4176827d0516 0x21c0a2808d002a 0x561b6801303da 0x1e641058201131d) (w 0x19c0c5810318de 0xdb40a281850e26 0x21aa046c2170356 0xabc049c0a1032e)) (q (w 0xdb4033818b0202 0x1e046d5873c81f7 0x1b341c685eb107e 0x57c07d88c7119a) (w 0x51466081ab011a 0x236116821706da 0x122c13d80bf0595 0x25f445881131b66))) (q (q (w 0x3ee56386790cf6 0x116c4478a730e35 0x3ec24b849b012e 0x8b410b836d0316) (w 0x2c5a04bcac705da 0x143c26e845b0736 0x20f441d87510e12 0x101c57a8845107e)) (q (w 0xbb4116836d012e 0x2fc13d4097958e 0x1f84050848b1296 0x7b404b885b13e6) (w 0x21743588038812f 0x231c433886110be 0x2b1c04b80670e26 0xdb40438145011a)))))) (q (q (q (q (q (w 0xbb41168217002a 0x32f2046c01303da 0x143c6c386ff02e2 0x2234443871902c6) (w 0x2344328843112a 0x5141768217045a 0x2361b6801303da 0x25e0fa870f0135)) (q (w 0x614389841718de 0x3ee13e836d028a 0x97c08080970561 0x1b342f5409780ce) (w 0x25c46388cd177e 0x9f41b6814501f6 0x29434040979982 0x3ee36c87b70766))) (q (q (w 0x62e145828504fa 0x62c46386771a19 0xdb40a2809702ea 0xa2c660828504fa) (w 0xa1416e828513e6 0x560438015011a 0x1f82046c1e515e1 0x1fac3f387030be6)) (q (w 0xc1204bc0670b6e 0x293c3f5418b8a66 0x62c445888f0eba 0x1c4c24b867912fa) (w 0x17ac428419793e2 0x42c46686cd088e 0x3102085c8c71196 0x62c3c0873d0166)))) (q (q (q (w 0x5140cb815f0216 0x2182085cbb11982 0x7d6433886308d2 0x51466080970216) (w 0x1f7420387e0840f 0x25e03380970453 0x20fa0cbc19716b9 0x1c4c0cb840701b2)) (q (w 0x1f84628875481b3 0x219c41a8863108e 0x81c56380d981b2 0x5141768217012e) (w 0x65e52a84f317d2 0x177c65e8ac71b0d 0x19c299839b119a 0x210c446887f0e32))) (q (q (w 0x2340cb87ef10ca 0x29540a282ed045a 0x7941818b84832f 0x916033825f040f) (w 0x27cc122817501f5 0xa2c175828504fa 0x13cc5f4810a848b 0x14cc558410b94aa)) (q (w 0x219c431886110ba 0x62c45884b88493 0x27c424b88cb0cf6 0x42c0ba8be91982) (w 0x5141228bb10492 0x330413e8a5509e6 0x65c17582070516 0x4c0f68015010e))))) (q (q (q (q (w 0x14cc36e8b2a8317 0x2254446887f00ce 0x81c0c587ef10ca 0x65c175828b1982) (w 0x7b4043814514aa 0x64a00ac0150026 0x230c17686d5042e 0x15c4008850f081e)) (q (w 0x1f543e087cb0e4a 0x1f3c02087d30f9a 0x143c2af418b8fa2 0xfe427e84ff1186) (w 0x1ad432e89fb1162 0x64e26e85510d62 0x22042878a1d1249 0xe2c1c6834d0326))) (q (q (w 0xdb401180ab0e0e 0x143c258869c8327 0x2114420883b1186 0x64e1b6819315ea) (w 0xf0c000c0011759 0x4b41fc8bf100aa 0x1a84474896b13ee 0xe2c1a684ff0d4e)) (q (w 0x34fc38a84b1049e 0x222c3d58823107e 0x2ac1b6819310f6 0x1c1a0c9c0230012) (w 0x137446186d513d6 0x220c44488790ae2 0x64e1b68193110a 0x12c42878a0f1211)))) (q (q (q (w 0x1ce439f8743032f 0x21040cb883a840f 0x65e103840f108a 0x81e41f840f0e79) (w 0x30c0c9804d032e 0x82410580e104f6 0x24c15682af03ae 0x4408782ed042e)) (q (w 0x4c0c5829306da 0x1e0c22b87808127 0x9ec06181930efa 0x75c104820b01c2) (w 0xa4c6dc82ad055e 0xe44574193842e 0x65c0eb89e5130a 0x64c0268207042e))) (q (q (w 0x1ac40a2801305d6 0x138201cc36d118e 0x1ce2041ca1b0106 0x214a0c9c83b081e) (w 0x65e199857107a6 0x103c39f85710e85 0x64c26e858f15ea 0x9f4122c4b90106)) (q (w 0x231c366803905da 0x60404381450126 0x5fc0b6818b06da 0x249201cc013002a) (w 0x27ec01186b1144a 0x82c13d84fb0186 0x284156848b03ae 0x21cc176821705ba)))))))) (q (q (q (q (q (q (q (w 0x4403f40938a1e 0x221c43f84b10126 0xe44488895111a 0x5fc04380130316) (w 0xe61b6801502da 0x1fac3f3840f0331 0x1c9c3ee87f10fda 0x39c555407f8fd2)) (q (w 0x2bd43c387430127 0x19c48488db0a1e 0x220415e8c7a8317 0x62c63888888333) (w 0x355c0cc890911b6 0x394422418b80ce 0x1340c989090a1e 0x2aac3c040e58316))) (q (q (w 0x39441f873d185e 0x1ac436686df0bfa 0x1fc03388c711e2 0x2bdc1c240e586da) (w 0xd3436a831f0d6e 0x13744fe88c312e6 0x2ca4652850f0ae2 0x1fc43f687eb0fce)) (q (w 0xdb403387e90fba 0x231c36682448317 0x85c176827d0316 0x4ba0c5c36d01ca) (w 0x916033819981ce 0x1fbc3c287610166 0xe40c588430e82 0x5fc0bc814506da)))) (q (q (q (w 0x8f201cc01502da 0x10400882ed011a 0x2fa43ef418b811a 0x230c366865d164a) (w 0x1f9c594840f0ae2 0x1f743f887ed0fd6 0x8f652a87ef0e4e 0x23c42fe8be9032d)) (q (w 0x65e52a853311b6 0x1df441d8be901c5 0x29540cb80e390fa 0x25f45f4812a8493) (w 0x2dc42fb893f133a 0x1cf461787810eba 0x222c447883f0e2a 0x4ae0338a550492))) (q (q (w 0x1c7439f8a4f0e85 0x1d4415e8d9c8493 0x1104124840f108a 0x1b7c2a8838d094a) (w 0x14cc26e88c70d62 0x81c124c3ff00ce 0x4ae11e812b0326 0x20c071c53301c5)) (q (w 0x9ae11e806714aa 0x1e0425c88b916e1 0x20fc38a873d185e 0x64c29984c284df) (w 0xbb413e826f04d6 0x19c095821719e2 0x39c5ba426b847a 0x1d043c287610a66))))) (q (q (q (q (w 0x9be421888d10fe 0x62c11e806704d6 0x5140098a550072 0x5b40bf8179010e) (w 0x1c4a00ac0150302 0x1b643db83b31922 0xad416289f30d02 0x1d2a01cccc106da)) (q (w 0x1e343f087031a32 0x1fb43f587e30fb2 0x1f820c5c0670fe2 0x218439987550322) (w 0x20543cf886710c6 0xdb401c818b0e26 0x143c22240399982 0x221c3b086af04d7))) (q (q (w 0xe44328895111a 0x57c0b281691982 0xa661b682b5028a 0x116c203829718d9) (w 0x261c36c87b71a7e 0xb1c16289f30d02 0x101c13542b1856a 0x1fc43f587e10e96)) (q (w 0x9ae03387e90fba 0x1fc215bc7ad10c5 0x15c451887430126 0x24e6ab88db056e) (w 0x2ec404983c510c1 0x23c42fe86cd1982 0x9ac46386df18f6 0x7bc2c7409386da)))) (q (q (q (w 0x15c4287845d11b6 0x1d5442f88ab041a 0x1e7c433886310c2 0x5ec3898859102a) (w 0x1b3436f8c7b0126 0x51413588c70d62 0x2cc10f409386da 0x30ec1d98067041b)) (q (w 0xd141688cc113e6 0xac40498171195e 0xa641b682b5028a 0x2adc5688cbc8127) (w 0x1ba44638933088a 0x361c3b085a10dbe 0xef444a8865028a 0x225444688870a1e))) (q (q (w 0xad41b680931086 0x101c2b882968127 0x1fc43f687e10e96 0x19c2db82b10fba) (w 0x794615421f856a 0x3665f480d884d7 0xa5e2798a55028a 0x1e7c43181910e65)) (q (w 0x1d0a14ccae1102a 0x355c14c8787019e 0x231c47886cd0bfa 0x2fa4182885c8533) (w 0x13cc52a82990a66 0x116c01e84968533 0x223c39e87810eba 0xa6443087ab1046)))))) (q (q (q (q (q (w 0xa5c03b8169047a 0xf60a28cc11762 0x87c01e817b01b1 0xf62798a55028a) (w 0x8f44f980670215 0x5c40ba815f05a2 0x2fa412e403d807a 0xef403bc8431122)) (q (w 0xf4446887f0a66 0x7b452a809304d6 0xf600a80870026 0x1b9445888c31665) (w 0xecc287840f0b3a 0x261c36c87b71a7e 0x24e15a82c50a52 0x143c652857101e9))) (q (q (w 0x1fc43f687eb0fce 0x342207ac7e90fba 0x18043128283019e 0x2bd463982590446) (w 0x236c2608d570382 0x17f446386cd0106 0x1a4426e889d11e2 0x2a7a041c0670de2)) (q (w 0x1cfc56584b107e6 0x42e207871d0e3e 0x42c57a8c251089 0x231c36f8083009a) (w 0x23c42fe86f10d22 0x33c3ae41c180ce 0x20fc10fc73d0f02 0x1b7c2fe8c7b0382)))) (q (q (q (w 0x3d403388c711e2 0xdb415a809301ca 0x114c12287ee81cb 0x1d843a087850166) (w 0x3961b680e51086 0x3d6162826b169d 0x220443e81910e71 0x355c04187a5103a)) (q (w 0x20e03388c70d9a 0x1cfc3a18be9023d 0x10643a341c1881e 0x163c112827f0826) (w 0x2114384872f0b3a 0x70444e889b15ea 0x1a44041819309ba 0x231c37886cd0dbe))) (q (q (w 0x38c11e806714aa 0x2fa4428408394aa 0x1cf43c0875d06f2 0x20c445888f107e) (w 0x19c1378a550256 0x295407280f5047a 0x1ae43794083856a 0x5b40c0808281c7)) (q (w 0x5401e817902fe 0x560a28013010e 0x15c42e882810149 0x1f443e387890f8a) (w 0x247a01ec2bf0582 0x21e4cc822f050a 0xb8c01e40a594a6 0x1d242b8869b0082))))) (q (q (q (q (w 0x1f543e287010e4a 0x49c0b480a50fa2 0x5944cc8d5e807b 0xf43e940f58516) (w 0xf607a815f014a 0x294c01e80871abd 0x4c00a80f51982 0x1d242b88c90807b)) (q (w 0x1043ea87c50e4a 0x4ec0d740878fa2 0xdf40d889dd041e 0x3d617482e71686) (w 0x9ea043c0870fa5 0x83c03182a30186 0x6141be81b113ba 0x330404380f51686))) (q (q (w 0xb9c15a80150026 0x18e01e82c705d2 0xa8c13d83b50169 0x2d0c1be81b1041e) (w 0xad40bd81651abe 0x18c16382e905ce 0x18e01e80150026 0x9ea043cb1113b1)) (q (w 0x140460e40b58276 0x1bcc4c180130de6 0x4c37988eb0026 0x84428085ca81eb) (w 0x2d5c0db818500d6 0x96c04380f5030a 0x1bcc17489d905b6 0xb9c0318a450026)))) (q (q (q (w 0x2bb207ac015007a 0x14041c28553074e 0x740f5833f12ee 0x30f40d889dd041e) (w 0x2d0c07a817505a2 0x18c3798a5505d2 0x5401e82e70026 0x4ae473894a81eb)) (q (w 0x6be15a8213003a 0xad40d781b70255 0x196c0738cb28257 0x7405587670f1e) (w 0x84c13d81d700a6 0x252a0d7c2b5041e 0x6bc0db892d1b32 0x5c416d825b0256))) (q (q (w 0x1bcc07a817b02ca 0xf417382e900c6 0x2cd201ec0150026 0xed419f895d0992) (w 0x83c27782a304f6 0xdf409481b11452 0x5fc0bc80a505ce 0x18e1178b4302da)) (q (w 0x5b403680a50081 0x29600a803d0026 0x25742648c230ab9 0x83c1098501003a) (w 0xc4c4f38b8c81eb 0x1a1c2788a9d0616 0x3d45a184c90aba 0xb9c52289d9010e))))))) (q (q (q (q (q (q (w 0x1041178063014a 0x5e40bf816d00da 0x560098015007a 0xdb42f780fb13e5) (w 0x23413e82850da2 0xf61138a5505de 0x18e135809308a5 0x330452a8227007a)) (q (w 0xdb407d85ee807b 0x9f414489f305ba 0xf439682f304d6 0x233a01eca551982) (w 0x1b6445786e5080e 0x34fc4f9811305ba 0x89c162826b12fe 0xf414582f305de))) (q (q (w 0xf614981ed14aa 0x23469f89130a51 0x85c0548cc1130a 0x9f414281cb0da2) (w 0xb1c17782f1171e 0x7b400a8a55007a 0x14cc69f403d8026 0x9f414280a90296)) (q (w 0x55c0d5406d844e 0x58a01cccc10072 0x361c3b0874102aa 0x36201cc03910ca) (w 0x29540c581f502ae 0x14cc03b40a589e6 0x29403bc88d10fe 0x295403682ef0072)))) (q (q (q (w 0x33041168227042e 0x29614282ee8073 0x1d543f085fd1591 0x25c38988f10eee) (w 0x1c346b1877681eb 0x361c0b140fb9756 0x3ec1b680f510ca 0x295404b80d881eb)) (q (w 0x3d403b84f301f6 0xb6c00b80ab017a 0x295401c828b05de 0xbc201cc217045a) (w 0xe601c872d05b6 0x1b64457806711b5 0xb4461d8d3f05ba 0xe4660806d05de))) (q (q (w 0x101c46d4077844e 0xb7436c88af00ce 0xa3c10d8c3b13e6 0xe41138077193a) (w 0x14cc4348c3c8073 0xa2c14484c31a7e 0xe439682f300ef 0x5400981ed007a)) (q (w 0xbbc15a8bf28073 0x1104367801112fa 0x317451f88c303aa 0x1c942378571081e) (w 0x1f4c3ea87c10f96 0x4c3e887cf0082 0x4600a80391446 0x34fc4c3840f1225))))) (q (q (q (q (w 0x2a429489850766 0x23413e82850da2 0xf6113821705de 0x2954008822700c6) (w 0x452008c0150026 0x2e4c20e8769096e 0x2f74071811d0246 0x1043df87c90fa6)) (q (w 0xbbc15a80390026 0x2422031c0150516 0x9ac294850f1696 0xad410b8a55115e) (w 0x1b6416282271a7e 0x2614031822708a6 0xa2c17782c512fe 0xa4c00a80130022))) (q (q (w 0x187452a803c8023 0x4416382ef171e 0x24a008c0150026 0x18d429182dd04d6) (w 0xbc4179828b0512 0x5400980110e5a 0x12b419d8b3a8023 0x13744fc838d035a)) (q (w 0x117428b84e2807b 0x2fcc2ce858d08be 0x223c3ae888304da 0xf444587ab1046) (w 0x1b7c63d86cd06da 0x223c2208bf280c7 0xffc12484a91116 0x5340a987448127)))) (q (q (q (w 0x24c03180e503b6 0x1ac436f8c7b0242 0xdb403f8067118e 0xfb45f94063856a) (w 0x1b3c36a897d0d6e 0x32942b884dd1186 0x1fc43f687eb0fce 0x1fe03385b70fba)) (q (w 0xc3a01ec8c70079 0x223c5f98441147e 0x231c36f803d1116 0x85c15a807f05b6) (w 0x5403682ef072e 0x4401c80130de6 0x26fc0398bee807b 0x1d640c887e68153))) (q (q (w 0x220443e887b0e72 0x2a401e87a5103a 0x1bcc03682ef072e 0x5401c80110026) (w 0x1d640a3877c807b 0x20c0ed824d032e 0xb6c1278063007a 0xad403f8227045a)) (q (w 0x4c379806d05de 0x5401c8011042e 0x24c6528d9c807b 0x24e1ff84a90882) (w 0x222c447811f107d 0x1b7c463853317d2 0x1fc01e81930126 0x89c10b803900c6)))))) (q (q (q (q (q (w 0x93c15a8a55045a 0x1bcc03682ef05b6 0xf600a80130022 0x54c04183970ce9) (w 0xf43b087410e32 0xbbc11682270072 0x4c00886f300da 0x19c0e8403d802a)) (q (w 0xecc69f82dd0db2 0xb446578c3b115e 0x89c03682ef007a 0x5400980110de6) (w 0x29a420e86c2807b 0x27e41c684ab095a 0x195c26e8533118e 0x37a031c78f00ce))) (q (q (w 0x18e2036c4ad0236 0x2fc03683ff00c6 0xb6c0d28267002e 0xa2c177822d044e) (w 0x14cc0338d0480c7 0x30ec45786d9186a 0x18c168821b130a 0x4437982270072)) (q (w 0xa2c17782b50026 0x66201cc015007a 0x2ac05e87850292 0x19c16880170ec2) (w 0x1fbc16e87190a66 0xbbc01c888d10fe 0x89c116803d0516 0x4c00886f3002a)))) (q (q (q (w 0x4403b86f2802f 0x5c179872d0026 0x38c1df4011802a 0x8bc396891e802f) (w 0x540088935002e 0x14cc6df40118026 0x1d64067877c802b 0x5e41d87e70e72)) (q (w 0xe641f821f0fd5 0x1fbc3b080cf0f09 0x190a01ec8430e82 0x29cc38140638732) (w 0x101c42e406d8fc2 0x66c1c9806280ef 0x1fe1428b5480c7 0x20e0d082891479))) (q (q (w 0x1d2c381805b170d 0x287c68840938fbe 0x1c0429e81690466 0x51416487c511ea) (w 0x1f4c3e787cb09ba 0x2d82054c2170c6a 0x1f0c22083c101d2 0x160c05982f90b56)) (q (w 0x1d2408787250066 0x5b40bf818117ba 0xbb459780a902f2 0x1043e88d830c6a) (w 0xb244c580130f82 0x2152054c011114a 0xa246bf40bd81ba 0xb2405481fd05de))))) (q (q (q (q (w 0x5b423e40a98022 0x9e42c0843106e2 0x148408c85a90a0a 0x4f41bd8a930b0a) (w 0x262c52a8d7f0142 0x2a406cc2c914a6 0x4e410840a98022 0x33c414481e30136)) (q (w 0x376164898b191a 0xdec245813704f5 0xbac11384430142 0x376164898b01ba) (w 0x4642d681d30e0d 0xb2411680c3030a 0x1c20385f281bf 0x252c32b86390cea))) (q (q (w 0x51406f80bf125a 0x8b410b80dd06da 0xdec175848b04f6 0x2a411380a10886) (w 0x1e00882c91316 0x1c0bc80d50c8d 0xb244c582270142 0x1e00880a901ba)) (q (w 0x323467882890101 0x44164898b000e 0x2341138128800f 0x7f422140818592) (w 0x295404082c9000e 0x33ca003c0110152 0x2a40038a53045e 0x1e00882c91316)))) (q (q (q (w 0x217442f88ab197d 0x1bca040c86110c6 0x1fba009c0070026 0x1832046c067012e) (w 0x19c0468c3b042e 0x8942bb85d08153 0x1c9c3f087030446 0x1fac3f1878d0fce)) (q (w 0x19c171808d0fde 0x259c039868a81ab 0x376465804b0882 0x31dc174895b0425) (w 0x20446d81a90ade 0x374430885d10ca 0x330406a86f10d22 0x5140b6816902ca))) (q (q (w 0x7c4009812703ee 0x376003836d0022 0xe3454f831f1675 0x1ac437885510d22) (w 0x12c4672806709ba 0x14a461d8d3f05ba 0x22bc10b8227186a 0xdb406e813d05e6)) (q (w 0x3760098011000e 0x326460889f517b5 0x12c06fc07306ba 0x330400880dd03e2) (w 0x5b40b4816501aa 0x4c0fb8127028a 0x2f8448440e3800e 0x2772072c21705d2))))))))) (q (q (q (q (q (q (q (q (w 0xbb416989f300e6 0x236c358856f01ca 0x218442e886511a2 0x330400880e30fc2) (w 0x5b40b4816501aa 0x4c0fb8127028a 0x14cc3f340d5800e 0xaac42640e38fd6)) (q (w 0x37c5048cdc81eb 0x5a406a89bf00e6 0x4c0f8800702da 0x141a06ac01101ba) (w 0x1adc484850d1766 0xb7403385330b76 0x89c0d38c3b1a7e 0x4f417988af042e))) (q (q (w 0x1c52a80dd01aa 0x5206ac0130022 0x2ccc20780dd80ce 0x261c61d8d3f05ba) (w 0xa1414582890766 0x35600380d504fa 0x61405482d51389 0x1f8412f827d028a)) (q (w 0x7ac10840df80ce 0x3ee06f822d00d6 0x25c05482170611 0x1fbc0a280fb02f6) (w 0x89c184409780ce 0x315c23287de81f7 0x1b34286865d0b5a 0x31dc2b7858d00fa)))) (q (q (q (w 0x30ec16982ed042e 0x1fac26e87ed01f6 0xa14144805c8227 0x2ca418d811304fa) (w 0x1f9c04b817f0e4e 0x19c3f787e50fba 0x35400980070022 0x1b43f5405d86da)) (q (w 0x27cc10683b2812f 0x1be2089cc43130e 0xe3438486fd1b56 0x23c449988cd14e6) (w 0x18e2898062822b 0x242414085510ae6 0x11438688ab11b6 0x20543cf885f0e66))) (q (q (w 0x218c42e886510b2 0xdb42dd86b7022a 0x83439e40459982 0x46e41f88610f02) (w 0xb541768217008a 0x3304089824f030a 0xdb402e801101f6 0x1c00980d5028a)) (q (w 0xb4c11682ec808b 0x3546608113008a 0x3ec02e836d028a 0x11600380130022) (w 0xa0c1ca862708b1 0x15d444d84d5037a 0x137400a88cd092e 0x27cc25884c11186))))) (q (q (q (q (w 0x14a469f82dd1666 0x23c44998681186a 0xdb437886911162 0x110434c8480823f) (w 0x233424b804b071a 0x4861b688f11266 0x15442b981bd00c5 0x22ac46d80151212)) (q (w 0x219442e85bb0d6e 0x21843cf881510b2 0x218c42f80810e1a 0xb4c17682170242) (w 0x1bc4348811f049e 0x4c00880fb06da 0x101c4f94063800e 0x20ea040c98705ba))) (q (q (w 0x1752090c40714d6 0x2e405b845900aa 0x39c24384850262 0x1d843c28719080a) (w 0x1ec441588710fde 0x48441f40b99086 0x134a090c0b9080e 0x22ac2588acb07e6)) (q (w 0x217442f87550eee 0x1f8441a886110c6 0xb4c17682170242 0x5ec0b880630102) (w 0x51406a8045018a 0x1a4447889330bfa 0x1742dd86b70de2 0x4c00880fb06da)))) (q (q (q (w 0xba463b4045800e 0x33c1d940638ade 0x284462186811876 0x18c461412185a6) (w 0x48417686f11162 0x5e400b803901f6 0x23c42fe814502fe 0x2c4324406386da)) (q (w 0x12c45658413153e 0x21043b987510e5e 0xc6c02683350216 0x154425f836900c6) (w 0x48417682171212 0xe401e801709ba 0x3ec022817902fe 0x51406a80130022))) (q (q (w 0x1bc434888f10bfa 0x1c02e85bb0d6e 0x5400b404586da 0x44a031c039007a) (w 0xc92091c1451982 0x2c40568055173a 0x2b2c3dc8419153e 0x1c243978aa70962)) (q (w 0x15bc42087730ea2 0x226c44e858f0216 0x18c26e831b009a 0x60401c803d002e) (w 0xa24173812302f2 0x11413e82850516 0x1bc42fe88b10d22 0x441b6805d11e2)))))) (q (q (q (q (q (w 0x1160a280d5000e 0xb4c035803f1875 0x19c06f822d05da 0x44c0d88b56809b) (w 0x6141168cc1028a 0x61411682ed05a6 0x1c00980d5009a 0x15bc072405d8022)) (q (w 0x45442e886511b6 0x16ec35b8cc1028a 0xbb466081450236 0x13402e853d05aa) (w 0x44003801301aa 0xecc36d868080bb 0xb4c50881d71886 0xbb401f8211056a))) (q (q (w 0xfe0c2822d00d6 0x2134099805314c9 0x1a0c07c831f11d2 0x2cc47e88c51392) (w 0x1df442e871111aa 0x1ae299883b0e72 0x384428805319bd 0x21b45558ad30266)) (q (w 0x110446e40df8166 0xfe424b88510776 0x17d44b5867718ae 0x1c5405980df0bf2) (w 0x222c43087810e7a 0x14f4035888d107e 0x1744df80e3007e 0x51406a8007009a)))) (q (q (q (w 0x330400880450026 0xb7406e8b32807f 0xa141448c3b1a7e 0x1c660803f04fa) (w 0x15d46708592807f 0xe6c33d8ae31162 0x6ec111806d09ba 0x1f9c3f087030452)) (q (w 0x1fb43f587e30f1a 0x19c054808d0fde 0x12c1ae8a5e809b 0x277461e405d919a) (w 0xacc176805305a6 0x236c2b780e5106a 0x216c432877710ba 0xa2c00980d500ba))) (q (q (w 0x25c2dd86b702e2 0x31402688f11266 0xfc0bd8011008a 0x3202035c007028a) (w 0x23340258131071a 0x1ac4308c2f0f02 0x5c406a88f10bfa 0xfc062817b009a)) (q (w 0x440038145008a 0x1ae4e380f48097 0xd7464c88a10771 0x14c03580cb00db) (w 0x29cc34188e90262 0x21743ac89df0e22 0x2954299883b0efa 0xf0449e406b81c6))))) (q (q (q (q (w 0x1c432b408d90a2 0x218404680cb00da 0x12c035883f1116 0x5c40098a5501aa) (w 0xfc062817b009a 0x440038145008a 0xe6c1b589268097 0x203441b883b0e12)) (q (w 0x2e42088415080e 0x1adc47889330bfa 0xe4c2a8406b8b76 0x17244e6898903f6) (w 0x2c02a83f3016e 0x102c2018acb0017 0x1ddc38688ab0566 0x216440a879f0eaa))) (q (q (w 0x1f8441a885d10ca 0x23c42fe814500d6 0x16ec35b86f10d22 0x20fc203886080d7) (w 0x1dc43f406d911a 0x1b403585331076 0x5ec0b8804d0096 0x1c2ca803f018a)) (q (w 0x44279814501aa 0x280c2d5403f808a 0x2d8c32e84410d9a 0x1f2025cc5701d2) (w 0x1362b785ad0a1a 0x12c3ef8aa708ca 0x5fc393821705d2 0x672025c1790e96)))) (q (q (q (w 0xb4c61e89dd003a 0x33ec3ed87e505da 0x1fac3f38b290096 0x1fbc3f287dd0fda) (w 0x12e0bf8067021e 0x1ae3b58b2913c1 0x2ac4f0818f0f05 0x1ac14d824104f6)) (q (w 0x2774107805303ae 0xbb415a81210362 0x230c13e856f01ca 0x1adc031803d002e) (w 0x17f433285e11162 0x23c430386f10b76 0x18e0bf8179028a 0x315c1fc818d1099))) (q (q (w 0x17e44b587390166 0x21fc43e877d002e 0x5e40a280630a66 0xad4088401782fe) (w 0x31c072804705da 0x17c435880b1015a 0x9f412c82810ade 0x236c29988d1025e)) (q (w 0x1c243978603002a 0x20ec3b987dd0ea2 0x1e5c40688371086 0x5fc0bc8145002e) (w 0x63442840178302 0x2cc4b58c5707f2 0xe43c0873d0bf2 0x5c446883f1116))))))) (q (q (q (q (q (q (w 0x12c0bf8179028a 0x11406a8013000e 0x4c200bc03f0022 0x1a4435b812f0016) (w 0x1bc42dd80e70bfa 0x1c7438f86f911e2 0x137439a87210e56 0x100c0c9840f0a66)) (q (w 0x17fa005c0670816 0xf643f803d0a66 0x484022ccf1130d 0x14c2b789dd01ca) (w 0x1adc06681310b1e 0x16ec09785fd1162 0x1cbc30188f10de2 0x2c29984dd0ee6))) (q (q (w 0x19c0a2803d0326 0x81c446400b8636 0x5fc0c080170016 0x1c008803f02f2) (w 0x44a005c0d50026 0x310c4f983b3029e 0x47a00bcc3b00ce 0xbcc16a822d1756)) (q (w 0x5c13e80c505de 0xb745998067002a 0xdb407d89f31876 0x2c09e80d5000e) (w 0x17200bc0110026 0xbcc16a822d1756 0x5c00a827d05de 0x30ec03382dd01aa)))) (q (q (q (w 0x34fc5998533000e 0x4f40098cc513e6 0x4f404080110016 0x4c0058cc50022) (w 0x1194656884a802f 0xb5425586810882 0x19c44fc82ef071a 0x5447888c704fa)) (q (w 0x14cc61d8067186a 0x4f4662898709ba 0xbcc10b88e4802b 0x12b41d9838d0516) (w 0x5c00a83ff081e 0x2ccc033853309ba 0x34fc61d898705ba 0x44005813d198a))) (q (q (w 0x1daa005c013000e 0x14844bb40158126 0x29544ee80fb002f 0x8bc5a1860d187a) (w 0x44003800b0026 0x4f41648442800f 0x11dc16a805e8017 0xbc40e985ac8023)) (q (w 0x4e23b82d50956 0x1db201ec0071291 0xa3401a403f9ae2 0x11e6a287f8806b) (w 0x12e40085371005 0xc7202ec3c119dd 0xdcc54d405f95ca 0x2cf41c283110632))))) (q (q (q (q (w 0xc5c1d0805e80c7 0x1b609d8a0880d7 0xa7a03bca510709 0xd343d0408191a6) (w 0x1ae035835e811b 0x1e4060806f0ca5 0x25e4c880788127 0x257c03789170fed)) (q (w 0x2a6610893b00f2 0x2b63bf848d1079 0x16c45ff850f1415 0x2e64b180b18b6a) (w 0x2422026c04d0b55 0x21143588cc712b2 0x182c2ec88b7056a 0x2b402d822100d2))) (q (q (w 0x1a63b980e7107e 0x242205cc9e30171 0x278c0198ba1150e 0x331c3588b4d0872) (w 0x27f427f878713f6 0x1e42da8339069a 0x26cc4e889b9000a 0x1e043c1877d0962)) (q (w 0x2d3405c40c78126 0x41423381790026 0x7743c084dd018e 0x1df425889b30ed6) (w 0x29546d080ad0f06 0x329c246871f081e 0x1e45fa89b9000a 0x2c3205cc09313a2)))) (q (q (q (w 0x5e450080c7820a 0x2cd402f81ad198e 0x1e457f83a9030e 0x326a02fc9b9000a) (w 0x32e0c08b4d113e 0x2114009c1790025 0x1a4066c0b10ea2 0x137406587090442)) (q (w 0x20ec3ee883f0962 0x329c02f80b91082 0x26cc4e889b9000a 0x2fd452a8da1015a) (w 0x17e309809300f2 0x13421d89310209 0x1a7c3c3834d198e 0x1e044f184dd0162))) (q (q (w 0xbb2058c76b03ba 0x136c537827d003a 0x1a8410b88b10aba 0xea41a684ff0d3e) (w 0x12c420780b115fe 0x1e0c3be871f03ba 0x27442da848d0ed6 0x17c03280531366)) (q (w 0x2fd44dc8005194e 0x33200ec09300f2 0x20fc03484dd0442 0x112034c0ad00f2) (w 0x180c45e82b514a6 0x14344d987dd0ee6 0x11603c83a90ab6 0x11423381790955)))))) (q (q (q (q (q (w 0xea41a6869f042e 0x12c40ee806915fe 0x210441d87dd0e12 0x274403c80ad003a) (w 0x24c03280531366 0x29546d0861300be 0x264408b8aa6803b 0x4145f48b7317f2)) (q (w 0x326466f8aff0da6 0x6dc0388a3906ba 0x1403c8a55003a 0x2a00ec0931372) (w 0x2f1a005c079040a 0x1162da83eb07e2 0x143c0fc86d50b1a 0x274c00589631462))) (q (q (w 0x26cc05685b10f06 0x1e044e8877d09ba 0x11403e405f891a 0x7402f861280d3) (w 0x2c309405f8126 0x91a005c093003a 0xf4404e8bb909ca 0x159c0248ba304a2)) (q (w 0x1b5436286e70b1e 0x258c57a850f03f2 0x20fc25884dd0016 0x16c402f88411076) (w 0x7414989d10842 0x2e04989b3015a 0xa024c0d90c25 0x1e2c27786131526)))) (q (q (q (w 0x2bfc1d480490f2a 0x2fd400e89b90016 0x2f02005c0790126 0xa9c1668ba10626) (w 0x331c2d685a704d2 0x274c03440499372 0x1e0c684850f09ba 0x17e24687810efa)) (q (w 0x20fc25884dd0585 0x258c02f88411076 0x16d42d8852b0092 0x2fd405689d1000a) (w 0x85c68581d700f2 0x1c400e81b70426 0x11d2024c0930016 0x8ac3ca8003059a))) (q (q (w 0x84c02483a9030e 0x2fd400581b700e2 0x24c4dc800500f2 0xa9c553400b803a) (w 0x29541ae850b1712 0xe7c3698aa117f2 0xd7457f8afb074a 0x24c4dc801d0016)) (q (w 0x26a005c00500f2 0x7610982150396 0x2a2024c1010249 0x12343b3400b8016) (w 0x257c27687f680bf 0x24b2034cc211276 0x2bda02fc00b00be 0xd3436a8a690d6e))))) (q (q (q (q (w 0x16c41ff89fd1186 0x1f626e850f0b6a 0x24e17e82ff0709 0x11945cf8a0d0a55) (w 0x25a04ec07917ea 0x259c4b4809d183e 0x25e03c805f08ca 0x27618b837317b5)) (q (w 0x18e4327857100f9 0x24bc32b86750d0a 0x295404b8be90016 0x12a40b6894880fb) (w 0x17c005807900fa 0x12c4022881a80fb 0x15c4287859b09ba 0x19d434286390c9e))) (q (q (w 0x16c44978657125a 0x295404b8be90016 0x116034807d0882 0x1f659a84c50f15) (w 0x4e421c8b0d0795 0x28042558c290712 0x17c1d4800b08ca 0x1e2a005c04500f2)) (q (w 0x29a41ae807d068e 0x25c6508612812f 0x1e41d4805f0016 0x155a005c069008a) (w 0x223a022c4c5098e 0x223202fc5c30b7a 0x10a2034c5bd0b7e 0x2aec335800b01f2)))) (q (q (q (w 0x17e02f889480f3 0x84a054c9a91009 0x171c40240ad8462 0x221c2e188828163) (w 0x21542e188508173 0x27cc2e282dc8197 0x1e142e18780819b 0x29242e2885e81ab)) (q (w 0x2c14986f303ba 0x21fc2e1887a81b3 0x37e4d2880a81bb 0x5202fc06900bd) (w 0x1fc43a5876b174a 0xd3c31e40158fbe 0x38e164864680d3 0x4ca072c00b1565))) (q (q (w 0x2c1fb40f58016 0x42e005849a81f7 0x4c2087c00b092d 0x2c09641118016) (w 0x45600581348227 0x10a208dc00b0855 0x2c213411f8016 0x48e00584988243)) (q (w 0xfea092c00b0929 0x2c1fe412b8016 0x4be00583f8825b 0x2782098c00b0859) (w 0x2c53941338016 0x4de0058ab0826b 0x181a09dc00b118d 0x2c37841478016)))))))) (q (w 0x5560058ade8297 0x16ea0abc00b11e1 0x2c02041638016 0x5a600586a28083) (w 0xb8c00b064d 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,163425616528745694349412614150),(1,125356406538375),(3,12953059422),(5,95),(6,869265103337013295),(8,9335065917328144466077),(9,1139539363686260893),(10,343040851092110532613663108647696220938272),(11,9335137998015013716111),(14,8412548562510410989710),(25,9335133471322622247056),(26,7969754632302258978961),(27,129207314809032),(28,5801363414084115209633526560047136),(30,8993636446),(31,864778000075071521),(32,11677450286),(34,16175112400),(35,981890282352812125),(36,66499000599488434212601996),(37,15705047151),(38,626464157735001993102588837936),(39,13624279181),(40,15906078861),(46,111829881547431942942285874),(47,16913399937),(48,87971601719431),(49,1085496167688175814),(51,516155),(52,145657470238016244339653328211612732047366),(53,626470506293137367578235699394),(54,873794545783136407),(58,1139534415481405600),(59,8892357580804834508994),(60,27808651527885493341773846),(62,9298244509316631060680),(63,106115020095645),(64,1589803657770385434),(65,9298244486775166017692),(67,1135039612953428136),(70,109415276571192303857492010),(73,1704131),(75,1135039611947131088),(77,125356406562984),(78,130306893635789),(80,125356876390568),(82,106115490029728),(84,16107700353),(86,1085463728604979342),(88,131954281291873),(90,6789203551129057878159),(92,131957099864170),(93,87421443252359),(94,111230030823545363965362224),(99,8080651302514394906780),(100,684626314170916880),(101,131956026122330),(102,123157383282817),(103,708130115437997659825648148505),(106,131951999590430),(108,8634085128478770290731),(110,16107184230),(111,16913006721),(113,76472601740338977031045276),(114,38689684925745548692537370),(122,10551816850933027094542),(123,12765628834200420605963),(125,1540279456911474758),(133,12987084341976047943712),(135,12987084341976316444704),(136,10551816850933027127310),(137,10551681742394114621454),(138,10551816850382935736334),(141,1558296054712582170),(142,106114214789265),(143,1558296054712647706),(144,1558296054712647754),(145,12987084341976316379168),(146,12987084341976316444752),(148,1058448728581857449),(149,1540279456911376406),(150,1540278906820018198),(151,1540279456911474710),(152,1558295504352788506),(153,38689684790605120855523342),(154,12987016787981636993041),(155,37783396492997435614281784),(157,227057741971518),(158,139101174407328),(163,237503102435390),(165,230906032668734),(168,109413085282471),(170,228707009413182),(171,235304079179838),(177,233105055924286),(180,272379151024434571454303518762),(184,103375185313602399407587400),(195,132504641192071),(196,2089335797133173826439968242941962),(202,12483723443),(205,14905419600110310195234),(206,13020504198),(207,13020602502),(211,13087703208),(217,792729753027199111),(220,95668787273862),(223,1062978719843827886),(226,72846193360509894789431449),(227,101716571013289),(233,130307833077937),(240,8744783628215627874498),(243,12483674283),(244,15704899755),(247,284383374490713567236819640542284531886791210102628386),(256,106664104812695),(270,69288605738238080202272175032671887442),(291,1378133375302656018),(306,1139542662825058485),(328,87421510402183),(333,1414163272303001642),(334,1414163272303001626),(335,1414163272302936090),(336,1414162721943142426),(363,13959807051),(366,12080971896),(379,32040223946946570214768650),(380,9335110970919221690548),(397,102264782659642),(405,114362766917826),(408,7302553858654636839461814853238822),(412,8412701696993644462222),(417,132506990485680),(420,8412728728488490205378),(431,128657491853515),(438,16108044399),(439,1053962173196845198),(445,1139513522210095258),(456,174244678790001011511763133071718060056602),(462,277328795487568756363026300994),(465,129206374768782),(471,13020553383),(474,96768768532615),(491,124523639479311455545344020),(493,1810643),(500,86441553689107622403383310),(530,21269879237803836386031532947890495513),(545,1139542662825083060),(553,869298644482064504),(554,2596457949340253387773666562637886),(565,9335079443522806939842),(568,8412728729037172129949),(570,76473450407667105881620661),(572,76473265980763713637466300),(576,9335133493865228107964),(580,34760233285634986286137366),(581,869297544567840935),(584,2332702436106670082195404007612430),(585,8117553796211801309340),(593,123709622403233),(601,194620672491619),(605,29922832695026112912244742),(616,1594335298098847815),(620,132506721984657),(623,8412584591307564245134),(629,7627077366491404415415201427030088),(632,15638003880),(654,277331515939561726010775109666),(655,13318999609771288756258),(662,138554371817693),(672,309521584070648515997811310680),(677,18278791642064410224852839465377546254),(703,921139219441970303187357958226),(706,9335137998014611202235),(707,15637995688),(740,14351864145614343323654),(746,15089733908562725388294),(747,9335137998015013798062),(749,32644945066125572801159182),(750,8412728729038447247554),(752,3547451),(754,8458307069007840865101375485657130),(756,3514641),(758,3547417),(766,3514655),(774,139101174407344),(779,3481903),(781,3547439),(791,12886204567),(794,106115288645678),(795,3187015),(797,3219811),(798,2028448957264014187361744988487686),(800,1058448728514674830),(801,14942313105852063088706),(803,8043627195683594027164),(805,1139543211507392713),(806,777502515631768517173306130479),(810,1139543212647989422),(811,16107225200),(814,3383639),(818,3514711),(820,3383643),(823,1139543211977171160),(824,3514715),(839,2974055),(840,3449191),(841,3481959),(852,132505110683753),(853,4237315833064222388369022851401518292576829506),(854,16443400371),(859,3481969),(861,128657693171867),(863,3383667),(864,3039591),(865,1026942225639629000),(869,911181903773496907051444265040),(873,1026944424327389378),(877,26296350451642499535708185),(880,15200693646216236204092),(886,132504104673455),(887,316950433269060387975448985662),(889,102266259095598),(891,122408203798455938494070850),(899,114360954577031),(923,981870484633411611),(939,1080969473349263407),(965,9298244509318241714379),(969,111063963394207),(974,10671546392),(976,109412029921715683303440426),(979,11585118278274758623261),(985,1026926830329127032),(987,138550546071676),(988,708167594684214036332414230542),(990,309521584070549424160954171448),(1039,1053945129088696474),(1100,864786795631353905),(1104,13557637262),(1107,747749031476021552104815714321),(1108,3383655),(1118,32644945066126123295170586),(1121,13872496542763753201752),(1122,2596388616234354967852985130106902),(1126,316945899096188489724986900512),(1131,1139516821147631786),(1132,316947410622438425180156444710),(1133,36574286196931022201487422),(1134,129207382008018),(1136,8412692695292216623246),(1137,174244678729141404509673156020632772018218),(1140,3547423),(1141,828760199716397191),(1145,23928538085655237794831293367915380767),(1148,123705729687687),(1149,1085491218744606873),(1152,12885696601),(1156,13577348635934797389872),(1157,13020586118),(1158,1013406134097330321),(1159,2007251),(1160,2596448044913134050547204306174000),(1161,309521583996834513706558095408),(1163,1013416029701980302),(1164,88521223381088),(1165,995401079087431770),(1166,1139543212648366288),(1172,132506252411040),(1173,96218006151322),(1177,3514721),(1178,132504104542368),(1179,1085491219751575712),(1180,1062978719844016271),(1183,3416379),(1184,2580767),(1186,12802616916633994494044),(1187,13020692614),(1188,1572998),(1190,164713282643592123120496281013406914592793),(1191,8412728729038447321282),(1192,9335079445721628819616),(1193,9335079445720152146073),(1194,9335079445721964413122),(1198,132506252296390),(1202,76171219020335037466517712),(1204,16980418780),(1205,3449175),(1206,1906764406486890646808698917437462),(1213,2892119),(1214,3416445),(1221,16980418748),(1227,96217939001494),(1228,1085473625686343855),(1229,217903743633626957657296543758),(1230,3416411),(1231,27506309415048039130251290),(1232,34760011924706101771681818),(1233,1134993976173994014),(1235,1135030815182258288),(1237,16913268865),(1238,123155906568222),(1239,16107962497),(1240,15033958529),(1242,7674737343057508827270),(1243,13423403142),(1252,38689205287875585987829785),(1253,105564794503231),(1255,8043627195683057156252),(1259,15033442406),(1261,316947410622438425180424880170),(1262,106114617516174),(1267,132505715417264),(1273,123157383282784),(1275,3449203),(1277,3383659),(1280,132506252443864),(1282,102816753819802),(1283,111225640025575111036100625),(1290,103367400738063698075312153),(1297,123708816752792),(1299,138554371817676),(1302,113643749955256794804297784),(1305,3416435),(1308,1053944579131490446),(1313,1062970471224934524),(1316,1053944579064004651),(1317,13651153631026661179442),(1318,990912328639144095),(1321,132504104698025),(1322,227),(1323,87971601760391),(1324,96218677100679),(1326,129207783759915),(1328,139104060383445),(1329,1139544860908855483),(1330,129207314727054),(1331,1139543212648317098),(1332,14564327626),(1336,16443449524),(1338,76472970792326687528386754),(1342,3481963),(1344,139104060407989),(1345,96218677321870),(1348,3416427),(1349,114362699333767),(1350,113643749955257346237980728),(1351,8080624275417260540046),(1352,12886204559),(1353,1053948428227616942),(1354,8634103149477773050031),(1356,114362766712991),(1357,1085497267870892232),(1358,129207314809030),(1359,13208413754460270772294),(1361,105563787837590),(1362,13490512064),(1363,1139544861244612796),(1366,8412728726838417309849),(1370,37782990583552574948458558),(1372,1058466323519635657),(1376,14020088509750865256508),(1378,12765709902292852490266),(1383,32039338462675541940060166),(1386,316947713149072761414828572734),(1388,837770697841623190),(1389,97318457368710),(1390,11585037196439035723823),(1396,15052993570294320398402),(1397,9335079445720152416409),(1399,72542633564368903561461904),(1405,13960298631),(1407,132506252296327),(1410,8892389110399601385596),(1411,132504641331335),(1412,10738720903),(1420,114362498211975),(1421,9335079428126758265000),(1422,76473450479740094625972418),(1423,8670996659067816575170),(1425,12765561280205473407007),(1426,12618090910408166268950),(1428,837756402310529047),(1430,123709354016928),(1436,13208620918393929523298),(1437,114362498277535),(1438,1053962173532438726),(1441,16175112368),(1446,123709823656081),(1449,86441553801714655652192281),(1452,1139540462862344379),(1460,128107064934599),(1464,86441406115155032525709329),(1465,129207314882773),(1467,299607786669183913019509448718),(1468,1052307068252030258389944426576),(1472,869295894964723857),(1473,9335151511563212128460),(1475,86441553689108172293513230),(1476,9298240006267967594700),(1477,12618090910408166268998),(1485,109412029921716233327927370),(1487,139104060408025),(1495,132506990485703),(1498,13355929156955920621615),(1499,12655042961845294792792),(1504,76472970792326687394119834),(1508,132506923581645),(1513,1053962172861112479),(1516,8892389113699277291697),(1519,10603716655),(1522,114852675792886373519163437),(1523,1053944579131293831),(1524,1135039063265132763),(1526,911162559004888583535002779696),(1527,106664373108870),(1530,15101288653),(1531,15839617226),(1534,14765744333),(1541,1058470170803519662),(1545,1878064824006098994),(1546,134704738664600),(1548,76473450479738445492658363),(1549,1135039612953632910),(1556,14564253830),(1558,1008911880251637793),(1559,8855274911783164182555),(1564,68915929924028158407221423),(1567,2454456317570733495200563322945562),(1570,139104060145844),(1572,12886376616),(1573,12886335631),(1574,1515673),(1575,264946673646399610962649014289),(1577,92370185216143),(1578,105565532782745),(1579,103367622207080622914215958),(1580,103366643884202),(1582,9298172442926029996188),(1585,240187873930756292923244126234),(1586,711616023278788623),(1595,1139544862251368636),(1596,1135028616763613340),(1599,940873120095325175170542043217),(1605,1378133375638200343),(1606,1139516821147680944),(1607,1139544862318485692),(1609,1085496717913841799),(1612,129207314808974),(1625,232750863449850680044907839502),(1628,891808944158212231),(1632,15033630809),(1634,106114617516192),(1637,132506722246832),(1638,58336611337114308994916367),(1640,128657491828878),(1646,8043618173089700036750),(1647,8670996655768073355406),(1651,1139543212648169648),(1662,2810221966267267623222123037917910312928428188),(1667,32040223946949318993838107),(1669,96218677297287),(1677,19276138641317083673341247239772938254),(1679,1053945679448522926),(1683,8855419025868774957083),(1684,1026923531458642074),(1688,129660651740331165289259022),(1695,131953476305008),(1697,864795040625934364),(1705,1139516821281767544),(1706,9335151511563211907253),(1708,8855491099955487432747),(1720,864774697848676383),(1737,72846488287706254392131736),(1738,9298212957725321977899),(1744,1058470171944370350),(1746,1026924081684218010),(1752,623994319481574656452543889464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1428847 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23620c2c00b1199 0x2c56a418b8016 0x63e00588da831b 0x1ee20c8c00b0ddd) (w 0x2c37941938016 0x6660058cb2832f 0x10920d5c00b13b5 0x2c2a541ad8016)) (q (w 0x36005800c835f 0xe420dec00b1b61 0x2c22a41c18016 0xe6005803883a3) (w 0x872067c00b019d 0x2c00341d58016 0xf6005803c800f 0x2962005c00b12d9))) (q (q (w 0x34c40ab41db8036 0xcac1b9835e83c7 0x2a0f5c3a90ab6 0x1d32005c5b30166) (w 0x25045c341ed82c2 0x1d443b987dd0f4e 0x520f8c8451066 0x1c2200ac7df0782)) (q (w 0x41c69441f598ca 0x7e62d785e483ef 0x4920fdc0e70221 0x171420381571266) (w 0x7f61a08ab8824b 0x2f7c29a8221114d 0x5bc06b4205824e 0x5be2e2889081af)))) (q (q (q (w 0x72c1a68aff047d 0xaa418f88eb133e 0x1904685821317a6 0x265c0708949036e) (w 0x1f5c3fb87f9121a 0x1ca20e5c07300ce 0x19020e5c1cb081e 0x244c4054207836e)) (q (w 0x9f440182651002 0x1fdc2078809100a 0x7410b82311012 0x272c32087ff0426) (w 0x19c3eb8c4d0e52 0x8364e58213047e 0xb4014809100d1 0x34427f80f7145a))) (q (q (w 0x29f44ce86cd01a6 0x198c32f865d0bda 0xf0459284890cce 0x53405985b70b66) (w 0x27c1b2863c80d3 0x13ec5168055005a 0x44c06980d109fe 0x23a42f68a7d0d9a)) (q (w 0x16cc33386630cba 0x9a016c14d0b6e 0xb4095831f04ea 0x252400481870076) (w 0x281407081010e9a 0x8c438280690ff2 0x83410a821303ae 0x68440488070962))))) (q (q (q (q (w 0x200c3f987910ffa 0x272c320880104fa 0x1ca405980670fae 0x1ffc00e876d189a) (w 0x103c404402d9396 0x3134394802d0077 0x156074874c805b 0x2522034c36f0715)) (q (w 0x2464e581b11a16 0x272c2108c4b00d1 0x312c4e5409f863e 0x15b43608a9e81a3) (w 0x12c413d82411012 0x26dc40088050046 0x84c66880690456 0x794401809f01a2))) (q (q (w 0x201c21083c10122 0x19c3eb89cb0362 0x1a3c54f40698fee 0x8ac1a6880509fe) (w 0x202403881b30672 0x9ec40082a91216 0x6c42db87f50ffe 0x272c03387d703ae)) (q (w 0x3460118948813f 0x27c069c4b11001 0x1fe4403831f01a2 0x238c402406980d2) (w 0x85c115838d069a 0x1c41da87070716 0x25244e585b70b66 0x27e404880103ae)))) (q (q (q (w 0x1c40d981cd004d 0x12c404f827b1216 0x201c3fa80691002 0x2444e581b11006) (w 0x1a40f2809080d3 0x1a64e580670fae 0x5341d4810b0ff5 0x2461c68705047e)) (q (w 0x2441d68bed1009 0x27ec20789330d62 0x12c427f88090d4a 0x1ca410b834d1002) (w 0xed40eb838b071a 0x1c40118707017e 0x16dc2d981b71a16 0x1fdc40380690eda))) (q (q (w 0x2464a489cb1006 0x2440f281db1291 0x2464e580670fae 0x24405083af04f5) (w 0x1f5c3fa87ff00d2 0xb2034c9cb00ce 0x272c13987f71896 0x11440f6402d80d2)) (q (w 0x482034c4470ff6 0x18f2048c65f133a 0xb204fc40d0646 0x40c55140d18c5e) (w 0x19c3eb80d1005a 0x101c63141138ff2 0x1fec0b381ca8257 0x5043a681450256)))))) (q (q (q (q (q (w 0x265c03980e101fa 0x108406880670fae 0x6ce01681130782 0x72e01680d11545) (w 0x19a4285834d0261 0x153402686b1054e 0x1484402875709ba 0x1f5c2db85b30a1a)) (q (w 0x31120e6c0e100ce 0x7342838a81054e 0x1b120e6c0670fae 0x159c402838d16f2) (w 0x2e7c2b78a01094a 0x2ce413d41ed8b4e 0x1ac413e82a51152 0x22642a68911009a))) (q (q (w 0x1ac57f404d89ba 0x7b4286804d100a 0x7344018cd10962 0x16dc2d987f50ffe) (w 0x1eec08983c10842 0x5ac548880114aa 0x1ca420780d114ae 0x6cc0e5894911f2)) (q (w 0x13601680670fae 0x202c2b880690381 0x23e4394840f009a 0x72c070894914ae) (w 0x34401685b31002 0x4ac3a6404d8226 0x50c0a280e101fa 0x19c3eb806f14ae)))) (q (q (q (w 0xf4016811301a2 0xf042d9804d0ff6 0xf640388090226 0x44c3fd8c3f1011) (w 0x201c070803d0882 0x25240688a57028a 0x2e2a026c02d0396 0x1ca41c4831f0076)) (q (w 0x295c02684a102ce 0x47c336896b1522 0x3844a488070782 0x44c01e84410396) (w 0xb63fb802d01a2 0x350a01dc3c101c9 0x4c201ec0f901d2 0xc5f7404d8782))) (q (q (w 0x146028808e80d3 0x1c3442f8c4f0eed 0x2c605887fa811f 0x3460d281a31891) (w 0x82c089ca5514cd 0x155c27783430476 0x11945d780630712 0x1140498a0112aa)) (q (w 0x37c05489b10752 0x22445cd887e80c7 0x2cf2095c5af110e 0x11940318521154a) (w 0x37c500895508e6 0x26c41d480450126 0xd3402640638152 0x3c4227809e809b))))) (q (q (q (q (w 0x484592812d01da 0x17e44ce896b0262 0x8ea04fc3c10bee 0x60c5838073033a) (w 0xc5418988e113ce 0x12ac19d80a90616 0x107406f84650682 0xb3c024414380c6)) (q (w 0x68405385db0fae 0x37c2d980410476 0x3122024c053042e 0x1241158071033e) (w 0x119420e81431006 0xc5418988e113ce 0xcec54e850d0616 0xd1c2ab804f069a))) (q (q (w 0x18c05480df0682 0x2a403b864b1362 0xc2c18983150676 0x60a024c06301be) (w 0x2ab41c481170272 0x16ac4d883a90956 0xf645e0846b07c6 0x3440318357063a)) (q (w 0x13e17f80df0092 0x67c02080251471 0x29343eb82d9117a 0x12ac55681170306) (w 0xf642d989b11006 0x16ac15a8a610a1a 0xe0c07080df07c6 0xf645e0804f06fe)))) (q (q (q (w 0x18c068846b063a 0xbfc1a680df0092 0x13e054835d06ae 0xea457f8093128d) (w 0x13c03bc0a91362 0x16405785c8809f 0x80c59286c900ae 0xf5430d896b0afe)) (q (w 0x13fc0b486a70d42 0x2a202bc3c10ace 0x2c74054405980d6 0xbfc03180df06b2) (w 0x37c3ff805900ee 0x1dc17f804f0092 0xf04079899e8093 0x16604288e0809f))) (q (q (w 0x1240bb816b0209 0x12ac251835f1782 0xc4c4b48317163a 0x24c06f84a507b2) (w 0x8dc02840638152 0x252462480650062 0x29842d58063059a 0x37c024817707c6)) (q (w 0xc625584a50152 0x107c19d805913cd 0x25a405480930062 0x12ac0be84a501be) (w 0x2c2018c9b10092 0x14602483ad0756 0x156c5d780850711 0x332c0428cd080b3))))))) (q (q (q (q (q (q (w 0x1642908b3d067a 0x24c4aa864b126e 0x11cc232804901a2 0x37c02880311362) (w 0x16c08840318152 0x1464a0829e8093 0x52a02cc4090309 0x4ba031c56913ee)) (q (w 0x552035c40f0166 0x11c40e240779826 0x111c087408591f6 0x2a653e8162814f) (w 0x143c2df813b0dc1 0x2c60b38952815f 0x272042c1730109 0x210a04eca270a5a))) (q (q (w 0x268c3c240d18b7a 0x17c00989ae81bf 0x14408840138062 0xbcc1768145056a) (w 0x25ec592405180ce 0x642033c4090216 0xad40cc41058ae2 0x10e435682ae8273)) (q (w 0x30bc23282c914c6 0x50e3c080e11a4e 0x6320b4c1b70cad 0x71c69f41778962) (w 0xa2469f417d84c6 0x1c016418384c6 0x316413d41918b66 0x16cc00388048333)))) (q (q (q (w 0x17c1388c8c834b 0x21b41258c39000e 0x6620d9c805104a 0x5a40d9827b02fa) (w 0x9ec0c1880482fb 0x34fa0c1c1b302d2 0x110a0ccc287051a 0x1cf420781bd04ca)) (q (w 0x7941b681830332 0x9f4446883f02fa 0x5a40d281b304f6 0x60e060865682fb) (w 0x6660be81db0cad 0x201416289dd00d1 0x195a034c86d104a 0x5f403481a58036))) (q (q (w 0x6960d2817c80d3 0x160423288e10691 0x17c0098c7701c6 0x201426f8007135e) (w 0x21b413b86570046 0x7940be88250402 0x84c0cc8069034a 0x242009c169034a)) (q (w 0x13fa034cb8b0782 0x2c8c3a540918152 0x1fea054c7450ea6 0x16f444840e39ae2) (w 0x339c0e7891c82d3 0x66602d81ae82fb 0x1dda031c4b100c5 0x346a01fc03f01c6))))) (q (q (q (q (w 0x11cc1af41a580b6 0xb40ab41b388ca 0x171400641bd8062 0xa144f982dd0c6a) (w 0x2cc07a41c18512 0x1ddc4d6800c838b 0x215452488f2838f 0x342e285af0fde)) (q (w 0x23c423400d832e 0x8e40e3800d0fc2 0x4f43068145042e 0x17143f0408f832e) (w 0x2c7a06cca4901b2 0x2d620cbc6d31516 0x1c1c1c581d30d76 0x9840cf82af0046))) (q (q (w 0xb2432082131aaa 0x11e20e5c21309be 0x736450838703a6 0x7120e7c96b0295) (w 0x1bec38e875100b6 0x170c16e41c58e8a 0x47409e81d39a7e 0x4764d7805f0302)) (q (w 0x6fc59e41db800e 0x25542d2833b14aa 0x1b4c255807508e6 0x5020f2c2ef12a2) (w 0x33c09780d50156 0x19cc33688e912d6 0xf041a683810262 0x23740658c0b01e6)))) (q (q (q (w 0x17c52a8b831122 0xf841ec88430fde 0x79418b8b2d07c6 0xffc16a876102a6) (w 0xa244a882ef198a 0x26bc4168aeb0e82 0x8120f6c1a300be 0x2f2100c0411492)) (q (w 0x14346d08c0b009a 0x10410081bf0442 0x14c0eb8138809b 0x89c4ee820f05da) (w 0x1adc30b804d0362 0x2dc42fb85fb133a 0x210c44880dd0166 0x1d843c280e714aa))) (q (q (w 0x1d040f6817902da 0x1fbc38c882d15d6 0x26bc14481a30b86 0x50c09c404d80be) (w 0x5e4176805303ae 0x331411389dd041e 0x2f609382890362 0xd3405c8d590f41)) (q (w 0x2a24232843511ba 0x12442fb83bb0196 0x10402d80f516ee 0x16bc0a680b3017a) (w 0x103c06e888b0fd6 0x2094575873d107e 0x22340d1805f135e 0xe040c181408173)))))) (q (q (q (q (q (w 0x2cb41f08b830a16 0x288c53881e703ca 0x3540b68951198a 0xa240d08a550172) (w 0x1344128aeb0e2a 0x6440d1805f135e 0x42026c1db000e 0x4aa008c17900fe)) (q (w 0xd3419d80cb153a 0xffc534841f164a 0x160428686d3094a 0x17c4d785ab0b5a) (w 0x2e6448882d10e6 0x119406583c100f1 0x2a244b580b90882 0x2cc06785f70bf2))) (q (q (w 0xb7409e816d0f0a 0x1d84575874102a6 0x1c6441688431122 0x170c3f788731aa6) (w 0x1e64d7805f0022 0x119446e8bf50901 0x315c03580cb0776 0xe405985f912d6)) (q (w 0x4f4169816d01aa 0x1cf441f888d1a7e 0x17c4d7882515d6 0x2bac39e815310da) (w 0x209438a888b0eba 0x17c008807910da 0x1340ed8007135e 0x1362de87b68073)))) (q (q (q (w 0x7ec0e2406b85ba 0x6e40a88b1880f3 0x1cc4027873e8173 0x7c44cd87270e3a) (w 0x1be439b800a809f 0x13c02d81f50e06 0x16c06481f48017 0x2a415e8856809f)) (q (w 0x24fc4ce829d0236 0x13c054c1930bee 0xc6c50087370882 0x9ec120800b07fe) (w 0x5140bf817905d6 0x15741ae8b1f165a 0x13c403e80df09b2 0x1140118329122e))) (q (q (w 0xe1c1a68389063e 0x11fa005c9ab0752 0xc4c60d817906ba 0x26dc4948a010622) (w 0xe241c3800b1852 0x2802005c9ab0752 0x7c61489b718f2 0x13e39b80a8803f)) (q (w 0x13c00ac0150fd9 0xbac13d824103e2 0x110463c84f10aba 0x2854449407d828a) (w 0xa742cb874310ae 0x17dc2fc893f12d6 0x5439b8193009e 0xa14001401583e2))))) (q (q (q (q (w 0xffc00a824104f6 0xd3400d807d1402 0x10400f8385136a 0x14c1d480b9008a) (w 0x5e40bf8181028a 0x564d5816d01be 0x2ca200dc1691125 0x23200fc0f500f2)) (q (w 0xe1444088891b2a 0x2594326833d0b7a 0x26ac1d480450b5e 0x17dc49f8a891b42) (w 0x25c50085dd003e 0x5e40b680df002a 0x1040a2818102fe 0x6c02983a9008a))) (q (q (w 0x1fc03540159356 0x29a404b86c318ba 0x2c00a89290956 0xea404980450172) (w 0x10452a80071356 0x1a005c0390322 0x24d40bc80159356 0x2e01c800b0106)) (q (w 0x36047800d13e5 0x16c38685c50e31 0x243c21c80e1035e 0x85c006846d0b56) (w 0x175c0e080d905da 0x5d40af81c714aa 0x1c2d78041028a 0xbba006c2d514a6)))) (q (q (q (w 0x3616a800d0382 0x7e49a813d0199 0x13e0eb81131491 0x2d203cc0e70331) (w 0x13fc1a681cd18a6 0x1c2d789d70962 0x1f6003801f05da 0xa401584bb03f1)) (q (w 0x3ac077807b10aa 0xae408680e101e6 0x1f41208add0542 0x186449f8a890bd2) (w 0x20b443982030c2a 0x26b40b28741110e 0x85c11c871900f2 0x16bc0a28d5305da))) (q (q (w 0x67a014c007003e 0x15c42a8475030e 0x330427f86a113ee 0x275c421834d0962) (w 0x21cc2d78595039a 0x221c416882b0f62 0x1d0411c8719042e 0x14c003801f02ca)) (q (w 0x1c6403c89ad0052 0xbb412782170472 0x5142d78d5305ba 0x1c0b785c5003e) (w 0x864121851e8053 0x1a440ff829b0662 0x1a9c350861b0bc2 0x7242ac850d176a)))))))) (q (q (q (q (q (q (q (w 0x12c40dd853f0352 0x9ec060819c8057 0x2e0438c802b032a 0x21c43f7816f0b5e) (w 0x684443882d0f62 0x171452982b5046a 0x33343a0402b800e 0x71c07386db00a2)) (q (w 0x275c15a88430056 0x13c0148a53046a 0x1042e287ef0ec2 0x1c00f800d0caa) (w 0x5ec38640298382 0x1b6c028873300b6 0x30456c402b81ce 0x672027c1a1036a))) (q (q (w 0xac4d6804f102e 0x294c11a82b5106a 0xe43f08007003e 0x13e40b819e8057) (w 0x2c1c060847519b9 0x26b402782d300de 0x85c11c870d00f2 0x1d5401589f30c1a)) (q (w 0x70401487e1102e 0x64400685af0082 0x195406c801f028a 0x3601c800b000e) (w 0x26d2014c5870711 0xe0c2558b4d02da 0x2da44ae402b8366 0x332c00180290056)))) (q (q (q (w 0xa2414283a9008a 0x2cb4325841e8007 0xc175895100ea 0xe1d4804515d6) (w 0x1d4255864b12a9 0xa61d4804512a2 0xae1748c150b55 0x149c18e80c703d5)) (q (w 0x2554500802b0ab6 0xea40228aeb0022 0xae014816d0caa 0xba42d5890f0925) (w 0x5b424f864b13ce 0x30c485827a809f 0xcf4194855d15b6 0xc44027866f167a))) (q (q (w 0xc014816d0056 0x44049804515d6 0x2c32a800d0752 0x2c6c00a400b8072) (w 0x26aa006c22f1686 0x2a5452a8007002e 0x2d0c00681a113ba 0x148454a400d845e)) (q (w 0x8bc5a181a10106 0x279c19e8cfc8023 0x332c5a184f10626 0x4458d80870752) (w 0xea40bc80930ab6 0x2d0c37682f3001a 0x2e01c800b045e 0x9ea006c9af000d))))) (q (q (q (q (w 0x235c245820b0396 0x323411380a105ba 0x4c2e1882d10e6 0x21cc3d9800700be) (w 0x2c00980070b86 0x22440d288428023 0x74a009c7190ec2 0x17c08e80330512)) (q (w 0x69441f4017800e 0x170c38a875d1116 0x2bec48540138026 0x15bc53184a10126) (w 0x51402082410026 0x273c28080cb01aa 0xbbc0bc816d05f2 0x64400b8c450886))) (q (q (w 0xb24008811d0066 0x2c006800700be 0x5b422182f90c8e 0xcc00b82ef02f2) (w 0x1c02f811d0592 0x36008800d0016 0x4641f3843108f9 0x2f2464785210a0a)) (q (w 0xa144cc81e90b0a 0x28446b82af0136 0xb24529898b14aa 0x46006800b002a) (w 0x7dc050810706f5 0xb2460c8a531316 0x14c1d48c988027 0x3840eb81af020e)))) (q (q (q (w 0xbb415782ad042e 0x13422940158082 0xd3404f4017858a 0xcac07a83cd10aa) (w 0x13bc02d831d006e 0x1d043b0887f0166 0x1ec4415882d0e32 0xea45e48ccb10e2)) (q (w 0x1c0c885bd01a2 0x215a015c00d1686 0x103c2778491006e 0x1d0c4228ccb00b6) (w 0xac44a89a70e36 0x14fc0c882e9002e 0x5e40bf8181028a 0x1c06f800b001a))) (q (q (w 0xea4022402b82da 0xac52980150142 0x16bc00980df0036 0x5b40bc8145000e) (w 0x644020800b0022 0x7aa009c00d14aa 0x20b400ac4ef013a 0x1c2de8ccb1b26)) (q (w 0x440b6817902fe 0x364a00dc00d046a 0x6c4188ccb002a 0x5fc003806b046a) (w 0x34008816d02f2 0x262c0508d1e802b 0x2a4c00a82c914a6 0x4e006800b0026)))))) (q (q (q (q (q (w 0xb1400b81290029 0x4c1178999191a 0x4e003800d0016 0xa00ac6ed0019) (w 0x3462281a70a42 0xb9c14482850022 0x1aa001c013002a 0xc0038289050a)) (q (w 0x5c05240038026 0x69c014401180d6 0x24d4008813d003e 0x3400580070006) (w 0x5643ce8a568007 0x1e0a28705185a 0x1fdc403805d0ff1 0x27dc005c8031002))) (q (q (w 0x18c403400d8296 0x4601888031002 0x9ea009c407021d 0x5605f81b5051a) (w 0x1d343b681490e09 0x6e06280e2802f 0x6b200fc5c1014d 0x16fc0e84029829e)) (q (w 0x4601680108057 0x412002c005032d 0x14c405740338b7a 0xae298802a806f) (w 0xe1a008c04b0021 0x2f9201cc8a103c2 0x57403040458576 0x10ec1ed843e809b)))) (q (q (q (w 0xe2419e8a9a809f 0x14840be823b0416 0x1ffc533891d19ce 0x166c2a186aa80a3) (w 0x100c19a86df02aa 0x4840348669133a 0x3ea02bc3c10ae2 0x1762058337176e)) (q (w 0x114425389190e99 0xbda02fc7fb0882 0x47c021802b06c6 0x1ff4016805f0242) (w 0x5cc2574061871a 0x1fec1ff840f0e52 0x18e228874d0882 0xd9c22585310739))) (q (q (w 0x197c33281d502ae 0xda44a2812080d7 0x18c015839d06c6 0xb40358b8b0806) (w 0x1741c687fd0fe6 0x1ae01883c10ae2 0x39436f85430b35 0xbdc03080430cd2)) (q (w 0x1ca402b8363073a 0xffc201840f00c6 0xe343fe87f3005a 0xc41e0857100ba) (w 0x18ec34b405780d6 0x151426584b309d6 0x1b340ab85670b1a 0x197c32e86651466))))) (q (q (q (q (w 0xb4035805701f6 0xc41e0857100ba 0x7cc0e1851c80af 0x166c2c6854104a2) (w 0x1b340ab8a4b1582 0x1994519897d03aa 0x1ef41b1865f0cba 0x111c203806901f6)) (q (w 0x1e44016803100ae 0x147202bc3c10ae2 0x70c0f9825506d2 0x16342c88ac10b36) (w 0x111c2b886cd0dbe 0x10e0218ace80bb 0x292c04a800f06c6 0x1afc0978121023e))) (q (q (w 0x111c1e0865d0cd2 0x31fc2c64061880e 0x18436686df00ba 0x18620384470ae2) (w 0x13ac0b886370d29 0x1b3c32f81550a6e 0x101c030802b03aa 0xcbc1e08571088e)) (q (w 0x163426d878a80c3 0xc40ea86cf12ba 0x1a627985710b2a 0x1a41b3844b0739) (w 0xe343fe87f3100a 0x1fec197831f0782 0xb43c8805700c2 0x1140cd40698062)))) (q (q (q (w 0x16343108c8b09d2 0x1b3436f8643025e 0xd9c22582550cca 0x55c09d8077026e) (w 0x1a4298802b006e 0x1ff43f9802d0062 0xcbc1e085710f22 0xd8459e403780ae)) (q (w 0x100c031802b073a 0x1ff43f984f3006e 0xc7c2108571071a 0x1e4402b8061065e) (w 0x47a015c031005a 0xcbc33481211a0e 0xa5404c8246806f 0x1dc01d862104aa))) (q (q (w 0x151c2a186f70b1e 0x166c2cf86ab0a32 0x18c01b86cd0dbe 0xe343fe87f30806) (w 0x18419783c10ae2 0xc4016879100ae 0x151c35540458056 0x1b3436f858d0b36)) (q (w 0xde1978571006e 0x70c2a381f30a39 0x16442cd859f04ae 0x1b3436f83d70b1a) (w 0x10a034c3070ae2 0x47c525800f012a 0x19a435f812f0242 0xdc18380690cba))))))) (q (q (q (q (q (q (w 0x13442b340378782 0xe72021c6bf0276 0x12ca034c32f0a8a 0x1634034818d099a) (w 0x190c34480430d9a 0x11401b83670896 0x15c19780610056 0x1fcc01680310782)) (q (w 0xae2b887910ffa 0x104c20c827f1299 0x46c02a876c806f 0xd340b3817300be) (w 0x200c01b85050e52 0x143428785190a36 0x123c3c887fd0fe6 0xcc22581ee806f))) (q (q (w 0x15c40c78a8d006e 0x29543c887fd0fe6 0x1b7c36686b10ff2 0x14cc0aa899d0276) (w 0x1374256802d0062 0xb5c08d40339012 0x1db40f180e900a6 0x1fe43ff87f50162)) (q (w 0xb40188155133a 0x2ba41b48908806f 0x2cec2ea88990d96 0x3c18f857302d6) (w 0x230c07680f10eda 0xec5a98c571716 0xdc39487f7081e 0x255423b832d0e9a)))) (q (q (q (w 0xcc40584a50882 0x1fcc3ff87f51012 0x1ac43fc87910ffa 0x52c4b5813b0d9a) (w 0xb401881570bfa 0x3e25681450a66 0x1cc1c38707151d 0x265c036892a8067)) (q (w 0x1cc5f340378fea 0x48a021c0370206 0x1fec15e81d70102 0x11044a7880b042a) (w 0x228453a838d004a 0xd7464c8a6511ba 0x1fd401881450086 0x1f5c07080730ffe))) (q (q (w 0xdc07f874d0206 0x8c5328a388087 0x10c52b80218042 0x252403980370206) (w 0x1fd40368996806f 0xb645538b888087 0x8fc1ee81a114aa 0x1fd464986d3073e)) (q (w 0x2ff41dc40458ffe 0x1542aa8bf680ab 0x84c51c808b008a 0xcc450838b004a) (w 0x252401b8433085e 0x10c039810301fe 0x40c01089488067 0x1cc019813f0282))))) (q (q (q (q (w 0x1fec00389488043 0x20142998800800f 0x1cc541823e8067 0xdc1048aee806f) (w 0xc03981410116 0x10e1bf8bd8806f 0x20144008bed1011 0x7f418e40458062)) (q (w 0x5f411d405596e6 0x1c4020405799ce 0xb6400802d0a76 0x15e290893900ad) (w 0x49202fccdf0ff1 0x14c409d4061888e 0x38433b8cdf1006 0x19c462810b0ff2))) (q (q (w 0x2fc394803f0812 0x1ffc01881910156 0xc3fd81270fea 0xc400d8058807f) (w 0x13542a480448037 0x9c25881a909f2 0x6c394802f1002 0x58c358869314fa)) (q (w 0xd3401881910276 0xc402803f0ff6 0x36943eb401b80ca 0x38407c803d036a) (w 0x19c40178131004e 0x2ad401481570e52 0x200c1ae87f90782 0x1ffc01881910036)))) (q (q (q (w 0x201401f87fb069a 0xcc0328003100e 0xe241c683ad0756 0xc4a480650716) (w 0x14ec05680408037 0x13e2013c8010066 0x1a4c53e84d30d52 0xc01884b102c6)) (q (w 0x1d3405180d68053 0xffc05980e90e52 0x19c45c5812d0262 0x1fe41e081570cca) (w 0xe8c64c831d005f 0x2bec1a680291006 0x1fd43ff8031075a 0x9c40088070fee))) (q (q (w 0xa60c8800300ca 0x2bec64c834d005d 0x201c03280310322 0x36c01a8c54805f) (w 0x2fa402a8a7507be 0xc3fa87ff063a 0xf60018900806b 0x1fe401e81cf1715)) (q (w 0x1fec4e48729006a 0xbc1c683ab06fe 0x1ffc01883a3063a 0x295440387f70fea) (w 0x6440018065004e 0x9400c80230052 0x2022017c31f0652 0x12c40b18693153e)))))) (q (q (q (q (q (w 0xa4402802f1006 0x640118801004e 0x6c18f8329004a 0x252403280310322) (w 0x6600188070fee 0x77457d834d0355 0x36840c28803071a 0x8408180410fae)) (q (w 0x6e40380310322 0x6c3fc80471341 0x944008a55004e 0x201c0328191063e) (w 0x2ec394840901c2 0x14d40c2401b8fee 0x2244028cb90082 0x6c1c4838d075a))) (q (q (w 0x5ac39487fb0812 0x13405d8291028a 0x643b680c11612 0x252403280310322) (w 0x61200cc0030fee 0xea43fd80071202 0xe3400180310322 0x6c3ab80448037)) (q (w 0x4ec3588afb071a 0xc01881910096 0x1040388be6804b 0x960c88025004f) (w 0x24400180d3100d 0xd3401887d703ba 0xc40181910a72 0x25240c88025004e)))) (q (q (q (w 0x30414840258006 0x38407c876d004f 0x2b1452140298006 0x20141c68050805f) (w 0x7c09a810b1016 0x102401786690cee 0x58408c87290ff6 0x514084815b022e)) (q (w 0xc40608b09132e 0x1404281834d0e0a 0x1fe401481b71a16 0xc4a487d706ba) (w 0x9ec143809a803f 0x1ca412080bf002a 0x23a42f08b710542 0x560eb80030ffe))) (q (q (w 0x19cc09883c1100d 0xa400f876d002a 0x6441a6835d0ff2 0x6dc68587d70e0a) (w 0x7e01280031292 0x2c12017ca550085 0x202201ac441088e 0x1fec00380350026)) (q (w 0xc404d823f15fe 0xca009c0030ffe 0x1a0c0a380130456 0x1c140188191002a) (w 0x342c03882130fae 0x940018949036e 0x26844034013803e 0x1fec04d8409006a))))) (q (q (q (q (w 0x56c0b0822b0e52 0x265c18f8109006e 0x30458487931532 0x6dc1098d0b0ffe) (w 0xc3fc894900e2 0xd4009876c806b 0x7c01280030ff2 0x51c01780328027)) (q (w 0x3264532876d002a 0xc40c880130042 0x84c68587d70e0a 0xc4a48071036e) (w 0xa402f4013804a 0xc3fa87ff01c2 0x1f5c4a480710026 0x3682009c0250006))) (q (q (w 0xe34022401594aa 0xf04098834d15f6 0x55c3588671100e 0x20143ab85350276) (w 0x1fe401480310322 0x2bea00fc0030fae 0x19c4098834d0036 0xc4400853b02ae)) (q (w 0x1f5c01481910082 0x7c00188070782 0xc3fc81910082 0x25240128013002a) (w 0x297448440138006 0x1c144028757040a 0x184203805c802b 0x21402b87fb1016)))) (q (q (q (w 0x2ddc39480150a7e 0x1e443fa87ff0062 0x64402084f30e0a 0x202435880530782) (w 0x17f430b83e90e9a 0x295409d815702c6 0x1c140188801005a 0x14c0018191100e)) (q (w 0xc4a48a910eda 0x14530800e802b 0xe343fd850d1016 0x11450389090056) (w 0x1ffc40287571012 0x201c3fc87050fee 0x200429d813b0d62 0x160c880030062))) (q (q (w 0x2ad422683350739 0xc7c40581211716 0x2bec1c48051069a 0xf043f987fd071a) (w 0xc40ab86710cca 0x2e2a007c53f0322 0xc7c405880900c6 0xd341c480510242)) (q (w 0xf043fd8aff0752 0x6e52a8003100e 0x123c00389010215 0xc741e6800f0036) (w 0x19c400281871792 0x4ec0ab86770cca 0x544008a550a76 0xc40c88041100e))))))))) (q (q (q (q (q (w 0x644a487f50ffe 0x1600187f90fee 0x55a007c071040d 0x17f401888010a76) (w 0x5c3b6805b0222 0x13c07081010206 0x3c020800506ba 0x4c38289490322)) (q (w 0x1600187f70032 0x40c00b80490ed9 0x3e38280e10202 0x43c0c485791235) (w 0x4cc1fa83ef0316 0x4ec33b87f30ffa 0x11041e185390062 0x1c2338016802b))) (q (q (w 0xc0c8876d002a 0x9c3b6805b0842 0xeec0ec81df0872 0xd342b680110356) (w 0x3c40f804f0482 0x28cc0de85fd0e0a 0x12c429c803102aa 0x10440389491002)) (q (w 0x1fdc00c80130322 0x1e00180051006 0x2e0c2d383170071 0xd343fd880b15fe) (w 0x1d34220804708a2 0x38407e803b0262 0x16c3b6800f804e 0x1ffc018819100a6)))) (q (q (q (w 0xf0440185390fea 0xc40387f70ff2 0x644548800e8023 0x14e43fa87ff0062) (w 0x201c3fc83c11006 0x2dc08a400f8006 0x1db407b80010132 0x15bc1298011001e)) (q (w 0x2c3fc83c1031a 0x28cc40084b1000e 0x6f40aa85fd0ce2 0x6440208539100e) (w 0x243c887f30062 0x4c14987051292 0x1440187f70032 0x169c40540078006))) (q (q (w 0x143401d84410b32 0x29f400084fb0132 0x12c0d5816306a2 0x64440385611002) (w 0x1fdc3c887f30062 0x1fe440182930012 0x75c129856f0006 0x32000c1b71a16)) (q (w 0xc40c880010096 0x12c0bb40018006 0xc40c888071002 0xf0400080031006) (w 0xc3fb87f9100e 0x1ca4143801c8003 0xaa40118b7104f6 0x17f4027838b01c2))))) (q (q (w 0x12c0d58157069a 0x843b688071002 0x6dc68581d70002 0x14401800700e2) (w 0x252400c87050026 0xc40c887ff0fee 0x6 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h32 h61 h69 h73 h86 h91 h95 h103 h107 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have good : Claims4 f s1428847 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4073 u32 32) u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1152,Z2224,Z3488⟩,⟨⟨Z379,(R Z4157 u115 115),Z379,Z379⟩,Z1414,Z2381,Z3763⟩,⟨Z654,(R u98 (R u65 Z1694 65) 98),Z2736,Z3900⟩,⟨Z823,(R u103 Z1988 103),Z3010,Z3977⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4094,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1192,Z2276,Z3560⟩,⟨Z471,(R Z1473 u61 61),Z2476,Z3805⟩,⟨Z713,Z1754,Z2781,Z3920⟩,⟨(R u82 Z907 82),(R u103 Z2040 103),(R Z3201 u61 61),Z4000⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4121 u107 107) u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1235,Z2329,Z3635⟩,⟨(R u91 Z555 91),Z1520,(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1836 98),Z2860,(R Z3938 u124 124)⟩,⟨(R u18 Z981 18),Z2076,(R u63 Z3267 63),(R Z4023 u107 107)⟩⟩,⟨⟨⟨Z331,Z4137,Z331,Z331⟩,(R u82 Z1323 82),Z2356,Z3719⟩,⟨Z618,(R u63 Z1573 63),Z2654,Z3874⟩,⟨Z807,Z1905,Z2921,(R Z3959 u124 124)⟩,⟨Z1043,(R u98 Z2154 98),Z3339,Z4056⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4077 u32 32) u124 124),Z88,Z88⟩,Z1156,Z2230,Z3495⟩,⟨⟨Z397,Z4161,Z397,Z397⟩,(R u91 Z1425 91),(R u63 Z2394 63),Z3773⟩,⟨(R (R Z669 u69 69) u73 73),(R u34 (R Z1729 u2 2) 34),(R Z2749 u119 119),(R Z3907 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3085,Z3981⟩⟩,⟨⟨⟨Z146,(R Z4098 u121 121),Z146,Z146⟩,Z1214,(R Z2299 u61 61),Z3589⟩,⟨(R (R Z510 u66 66) u73 73),Z1490,(R (R Z2484 u111 111) u128 128),Z3813⟩,⟨Z725,(R u103 Z1779 103),(R Z2801 u86 86),(R Z3925 u32 32)⟩,⟨Z917,(R u103 Z2045 103),(R (R Z3225 u125 125) u128 128),Z4008⟩⟩,⟨⟨⟨Z261,Z4125,Z261,Z261⟩,(R Z1259 u27 27),Z2333,Z3644⟩,⟨Z573,Z1530,(R u98 (R u82 Z2587 82) 98),Z3842⟩,⟨Z779,(R u98 Z1840 98),Z2872,Z3943⟩,⟨(R u82 Z1000 82),Z2089,Z3317,Z4027⟩⟩,⟨⟨⟨(R u103 Z335 103),(R Z4142 u115 115),(R u103 Z335 103),(R u103 Z335 103)⟩,(R u82 Z1332 82),Z2361,Z3733⟩,⟨Z622,Z1646,Z2665,Z3878⟩,⟨Z811,(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),Z3963⟩,⟨(R (R Z1072 u69 69) u86 86),(R u98 Z2161 98),Z3397,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4083,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1179 u95 95) u119 119),Z2235,Z3524⟩,⟨⟨(R u1 Z414 1),(R (R Z4165 u121 121) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1437,Z2448,Z3787⟩,⟨Z692,(R u98 Z1735 98),Z2756,(R Z3912 u115 115)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2026,(R Z3094 u59 59),(R Z3987 u32 32)⟩⟩,⟨⟨⟨Z173,Z4102,Z173,Z173⟩,Z1218,Z2311,Z3595⟩,⟨Z517,(R (R Z1497 u95 95) u125 125),Z2499,Z3826⟩,⟨Z748,(R u34 Z1802 34),(R u63 Z2808 63),Z3930⟩,⟨(R u91 Z948 91),Z2052,(R u63 Z3235 63),(R Z4013 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z4129,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,(R u18 Z1290 18),Z2339,Z3670⟩,⟨Z588,Z1538,Z2606,Z3860⟩,⟨Z786,Z1872,Z2884,(R Z3950 u107 107)⟩,⟨(R u82 Z1011 82),(R u34 Z2122 34),Z3323,(R Z4031 u121 121)⟩⟩,⟨⟨⟨(R u103 Z345 103),(R Z4149 u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u123 (R u91 Z1371 91) 123),Z2368,Z3739⟩,⟨Z627,(R (R Z1656 u95 95) u128 128),(R (R Z2697 u115 115) u124 124),Z3883⟩,⟨Z815,(R u98 Z1936 98),Z2966,Z3968⟩,⟨(R u18 Z1089 18),Z2175,Z3451,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1185,Z2243,Z3542⟩,⟨(R u1 Z423 1),Z1464,Z2459,Z3799⟩,⟨Z701,(R u98 Z1740 98),Z2767,(R Z3916 u124 124)⟩,⟨(R u18 Z894 18),Z2030,Z3194,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4117 u107 107),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1228,(R (R Z2325 u111 111) u125 125),Z3613⟩,⟨Z530,Z1508,Z2541,Z3830⟩,⟨Z752,(R u98 Z1826 98),(R u63 Z2821 63),(R Z3934 u115 115)⟩,⟨(R Z966 u115 115),Z2063,(R u63 Z3246 63),Z4018⟩⟩,⟨⟨⟨Z306,Z4133,Z306,Z306⟩,(R u18 Z1303 18),Z2344,Z3706⟩,⟨Z614,(R Z1547 u86 86),(R Z2620 u59 59),Z3864⟩,⟨Z795,(R u103 Z1881 103),(R (R Z2907 u119 119) u128 128),(R Z3955 u115 115)⟩,⟨Z1027,(R u98 Z2145 98),Z3331,Z4051⟩⟩,⟨⟨⟨Z356,(R Z4153 u115 115),Z356,Z356⟩,(R u123 (R u91 Z1387 91) 123),Z2374,Z3759⟩,⟨Z634,(R u34 (R u1 Z1668 1) 34),(R Z2721 u61 61),Z3895⟩,⟨Z819,(R u98 Z1943 98),Z2972,Z3973⟩,⟨Z1130,(R Z2193 u59 59),Z3463,(R Z4069 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4074 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1153,Z2226,Z3489⟩,⟨⟨Z385,Z4158,Z385,Z385⟩,(R (R Z1415 u27 27) u32 32),(R u63 Z2385 63),Z3764⟩,⟨Z660,(R u98 (R u65 Z1695 65) 98),Z2745,Z3902⟩,⟨Z824,(R u103 Z1997 103),(R (R Z3012 u121 121) u124 124),(R Z3978 u121 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4095,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1198,Z2281,Z3561⟩,⟨Z498,Z1478,Z2479,Z3806⟩,⟨Z716,Z1766,Z2782,Z3921⟩,⟨(R u82 Z909 82),(R u103 Z2041 103),Z3221,Z4002⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4122 u107 107) u124 124),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1242,Z2330,Z3639⟩,⟨(R (R Z560 u73 73) u107 107),(R Z1521 u32 32),(R u98 (R u82 Z2577 82) 98),Z3837⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1837 98),Z2862,Z3939⟩,⟨(R u18 Z985 18),Z2080,(R u63 Z3269 63),Z4024⟩⟩,⟨⟨⟨Z332,(R Z4138 u121 121),Z332,Z332⟩,(R u82 Z1325 82),Z2357,Z3721⟩,⟨Z619,(R (R Z1574 u27 27) u32 32),Z2655,Z3875⟩,⟨Z808,(R u34 Z1906 34),Z2922,Z3960⟩,⟨Z1048,(R u98 Z2157 98),Z3341,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4078 u32 32),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1158,Z2231,Z3496⟩,⟨⟨Z399,(R Z4162 u121 121),Z399,Z399⟩,(R u91 Z1426 91),(R u63 Z2398 63),Z3774⟩,⟨Z671,(R u98 Z1730 98),(R (R Z2752 u119 119) u125 125),Z3908⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3086,Z3982⟩⟩,⟨⟨⟨Z158,(R Z4099 u124 124),Z158,Z158⟩,Z1215,(R Z2300 u61 61),Z3591⟩,⟨Z512,(R Z1494 u95 95),(R (R Z2485 u111 111) u128 128),Z3816⟩,⟨Z735,(R (R Z1796 u107 107) u115 115),(R Z2802 u86 86),Z3926⟩,⟨Z924,(R u103 Z2046 103),(R (R Z3226 u125 125) u128 128),Z4009⟩⟩,⟨⟨⟨Z262,Z4126,Z262,Z262⟩,(R u91 Z1262 91),Z2335,Z3651⟩,⟨Z574,Z1532,Z2595,Z3854⟩,⟨Z781,(R u98 Z1841 98),Z2880,Z3945⟩,⟨(R u82 Z1007 82),(R (R (R Z2114 u73 73) u107 107) u121 121),Z3318,(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4144,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1337,Z2363,Z3735⟩,⟨Z624,Z1649,Z2670,Z3880⟩,⟨Z812,(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z3965⟩,⟨(R (R Z1074 u69 69) u86 86),Z2171,Z3399,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4084,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1180 u95 95) u119 119),Z2239,Z3536⟩,⟨⟨(R u1 Z417 1),(R Z4166 u121 121),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1447,Z2450,Z3789⟩,⟨Z693,(R u98 Z1736 98),Z2757,Z3913⟩,⟨(R u82 (R u65 Z862 65) 82),Z2027,(R Z3096 u59 59),(R Z3988 u32 32)⟩⟩,⟨⟨⟨Z175,(R Z4114 u107 107),Z175,Z175⟩,Z1225,Z2320,Z3596⟩,⟨Z519,(R (R Z1499 u95 95) u125 125),Z2511,Z3827⟩,⟨Z749,(R u34 Z1803 34),(R u63 Z2811 63),Z3931⟩,⟨Z949,Z2054,(R u63 Z3236 63),(R Z4014 u124 124)⟩⟩,⟨⟨⟨Z300,(R Z4130 u121 121),Z300,Z300⟩,(R u18 Z1297 18),Z2341,Z3690⟩,⟨Z590,Z1539,(R Z2615 u59 59),Z3861⟩,⟨Z788,(R Z1874 u39 39),Z2897,Z3951⟩,⟨(R u82 Z1012 82),(R u34 Z2128 34),Z3325,(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R u103 Z346 103),(R Z4150 u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,(R u123 (R u91 Z1376 91) 123),Z2369,Z3741⟩,⟨Z628,(R (R Z1657 u95 95) u128 128),Z2700,Z3884⟩,⟨Z816,(R u98 Z1937 98),Z2968,(R Z3970 u107 107)⟩,⟨(R u18 Z1094 18),Z2179,Z3458,(R Z4065 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4090,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1186,Z2262,Z3543⟩,⟨(R u1 Z424 1),(R Z1469 u61 61),Z2460,Z3800⟩,⟨Z703,(R u98 Z1742 98),Z2768,Z3917⟩,⟨(R u18 (R Z900 u2 2) 18),Z2031,(R Z3198 u61 61),Z3997⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z4118 u107 107) u115 115),(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1229 u86 86),(R (R Z2326 u111 111) u125 125),Z3620⟩,⟨Z543,Z1509,(R u34 (R u18 Z2551 18) 34),Z3831⟩,⟨Z755,(R u98 Z1827 98),(R u63 Z2824 63),Z3935⟩,⟨Z970,Z2064,(R u63 (R (R Z3247 u59 59) u61 61) 63),(R Z4019 u32 32)⟩⟩,⟨⟨⟨Z308,Z4134,Z308,Z308⟩,(R u82 Z1316 82),Z2345,Z3707⟩,⟨Z615,(R Z1551 u86 86),Z2647,Z3866⟩,⟨Z804,Z1886,(R (R Z2909 u119 119) u128 128),Z3956⟩,⟨Z1037,(R u98 Z2148 98),Z3333,Z4052⟩⟩,⟨⟨⟨Z374,(R Z4154 u115 115),Z374,Z374⟩,(R (R u91 Z1388 91) u95 95),Z2375,Z3760⟩,⟨Z643,(R u34 (R u1 Z1669 1) 34),(R Z2722 u61 61),Z3896⟩,⟨Z820,(R u98 Z1948 98),Z2977,Z3974⟩,⟨Z1135,(R Z2195 u59 59),Z3464,(R Z4070 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4075 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1154,Z2228,Z3491⟩,⟨⟨Z387,(R Z4159 u121 121),Z387,Z387⟩,(R u91 Z1421 91),(R u63 Z2388 63),Z3765⟩,⟨(R (R Z665 u69 69) u73 73),(R u34 Z1719 34),(R (R Z2747 u119 119) u125 125),(R Z3903 u32 32)⟩,⟨Z825,(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R Z3013 u121 121) u124 124),(R Z3979 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1201,Z2283,Z3582⟩,⟨(R (R Z507 u66 66) u73 73),Z1479,(R (R Z2482 u111 111) u128 128),Z3808⟩,⟨Z722,(R Z1768 u39 39),Z2787,Z3922⟩,⟨(R u82 Z914 82),(R u103 Z2042 103),Z3223,(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4123 u107 107),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1254,Z2331,Z3641⟩,⟨Z565,Z1527,(R u98 (R u82 Z2583 82) 98),Z3839⟩,⟨Z777,(R u98 Z1838 98),Z2865,Z3940⟩,⟨(R u82 Z997 82),Z2083,(R u63 Z3270 63),Z4025⟩⟩,⟨⟨⟨(R u103 Z333 103),(R Z4139 u124 124),(R u103 Z333 103),(R u103 Z333 103)⟩,(R u82 Z1329 82),Z2358,Z3722⟩,⟨Z620,Z1643,Z2656,Z3876⟩,⟨Z809,(R u34 Z1911 34),Z2932,Z3961⟩,⟨Z1064,(R u98 Z2158 98),Z3375,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4081 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1176 u95 95),Z2232,Z3500⟩,⟨⟨Z400,(R Z4163 u124 124),Z400,Z400⟩,(R u91 Z1428 91),(R u63 Z2401 63),Z3784⟩,⟨Z679,(R u98 Z1731 98),Z2753,Z3909⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,(R Z3092 u59 59),Z3985⟩⟩,⟨⟨⟨Z159,(R Z4100 u124 124),Z159,Z159⟩,Z1216,(R Z2302 u61 61),Z3593⟩,⟨Z513,(R (R Z1495 u95 95) u125 125),(R (R Z2486 u111 111) u128 128),Z3820⟩,⟨Z746,Z1799,(R Z2804 u86 86),Z3927⟩,⟨Z936,(R u103 Z2047 103),(R (R Z3227 u125 125) u128 128),Z4010⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4127 u115 115),(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1286 u73 73) u121 121),Z2337,Z3661⟩,⟨Z575,Z1533,Z2597,Z3858⟩,⟨Z782,Z1852,Z2881,(R Z3946 u32 32)⟩,⟨(R u82 Z1008 82),Z2117,Z3319,Z4029⟩⟩,⟨⟨⟨Z343,Z4146,Z343,Z343⟩,(R u91 Z1369 91),Z2365,Z3737⟩,⟨Z625,(R (R Z1654 u95 95) u128 128),Z2673,Z3881⟩,⟨Z813,(R u34 Z1924 34),(R (R Z2938 u59 59) u61 61),(R Z3966 u32 32)⟩,⟨(R u18 Z1077 18),Z2172,Z3439,(R Z4062 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4085,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1181 u95 95) u119 119),Z2240,Z3538⟩,⟨⟨(R u1 Z420 1),(R Z4167 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1453,Z2456,Z3793⟩,⟨Z695,(R u98 Z1737 98),Z2761,Z3914⟩,⟨(R u82 (R u65 Z864 65) 82),Z2028,Z3177,Z3992⟩⟩,⟨⟨⟨Z184,(R Z4115 u107 107),Z184,Z184⟩,Z1226,(R (R Z2323 u111 111) u125 125),Z3602⟩,⟨Z521,Z1500,Z2513,Z3828⟩,⟨Z750,(R u34 Z1810 34),(R u63 Z2815 63),Z3932⟩,⟨(R u91 Z951 91),Z2055,(R u63 Z3244 63),Z4015⟩⟩,⟨⟨⟨Z302,(R Z4131 u124 124),Z302,Z302⟩,(R u18 Z1299 18),Z2342,Z3697⟩,⟨Z612,Z1542,(R Z2616 u59 59),Z3862⟩,⟨Z790,(R Z1875 u39 39),Z2901,Z3952⟩,⟨Z1021,(R u34 Z2134 34),Z3327,Z4033⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4151,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u123 (R u91 Z1377 91) 123),Z2370,Z3756⟩,⟨Z632,(R u34 (R u1 Z1663 1) 34),Z2706,Z3885⟩,⟨Z817,(R u98 Z1938 98),Z2969,Z3971⟩,⟨(R u18 Z1095 18),Z2185,Z3460,(R Z4066 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z4091 u115 115),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1188,Z2267,Z3553⟩,⟨(R u1 Z426 1),(R Z1470 u61 61),Z2461,Z3801⟩,⟨Z704,(R u98 (R Z1745 u66 66) 98),Z2776,Z3918⟩,⟨(R u82 Z901 82),(R Z2032 u39 39),(R Z3199 u61 61),Z3998⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4119 u107 107),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1231 u86 86),(R Z2327 u125 125),Z3632⟩,⟨(R u91 Z544 91),Z1510,(R u34 (R u18 Z2557 18) 34),Z3832⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1828 98),(R Z2829 u39 39),Z3936⟩,⟨(R u18 Z972 18),Z2067,(R u63 Z3265 63),Z4020⟩⟩,⟨⟨⟨Z314,(R Z4135 u115 115),Z314,Z314⟩,(R u82 Z1319 82),Z2348,Z3716⟩,⟨Z616,(R u63 Z1568 63),Z2652,Z3868⟩,⟨Z805,(R u103 Z1892 103),(R (R Z2910 u119 119) u128 128),Z3957⟩,⟨Z1038,(R u98 Z2151 98),Z3335,(R Z4054 u107 107)⟩⟩,⟨⟨⟨Z375,(R (R Z4155 u115 115) u121 121),Z375,Z375⟩,Z1394,Z2377,Z3761⟩,⟨Z647,(R u98 (R u65 Z1689 65) 98),(R Z2724 u61 61),Z3897⟩,⟨Z821,(R u98 Z1950 98),Z2978,(R Z3975 u115 115)⟩,⟨Z1140,(R Z2196 u59 59),Z3465,(R Z4071 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R Z4076 u32 32) u121 121),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,Z1155,Z2229,Z3493⟩,⟨⟨Z389,(R Z4160 u124 124),Z389,Z389⟩,(R u91 Z1423 91),(R u63 Z2392 63),Z3767⟩,⟨(R (R Z666 u69 69) u73 73),(R u34 Z1723 34),(R (R Z2748 u119 119) u125 125),Z3905⟩,⟨Z829,(R (R (R u103 Z2008 103) u111 111) u119 119),(R (R Z3015 u121 121) u124 124),Z3980⟩⟩,⟨⟨⟨Z139,(R Z4097 u121 121),Z139,Z139⟩,Z1213,(R Z2297 u61 61),Z3587⟩,⟨(R (R Z509 u66 66) u73 73),Z1481,(R Z2483 u111 111),Z3809⟩,⟨Z724,(R Z1769 u39 39),Z2793,Z3924⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),(R u103 Z2043 103),(R (R Z3224 u125 125) u128 128),(R Z4006 u115 115)⟩⟩,⟨⟨⟨Z249,Z4124,Z249,Z249⟩,(R Z1256 u27 27),Z2332,Z3642⟩,⟨Z568,Z1529,(R u98 (R u82 Z2586 82) 98),Z3840⟩,⟨Z778,(R u98 Z1839 98),Z2871,Z3942⟩,⟨(R u82 Z998 82),Z2086,(R u63 Z3272 63),Z4026⟩⟩,⟨⟨⟨Z334,Z4140,Z334,Z334⟩,(R u82 Z1331 82),Z2359,Z3724⟩,⟨Z621,Z1644,Z2664,Z3877⟩,⟨Z810,(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),Z3962⟩,⟨(R (R Z1070 u69 69) u86 86),(R u98 Z2160 98),Z3392,(R Z4059 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4082 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1177 u95 95) u119 119),Z2233,Z3521⟩,⟨⟨Z402,Z4164,Z402,Z402⟩,Z1432,Z2435,Z3786⟩,⟨Z690,(R u98 Z1732 98),Z2755,Z3911⟩,⟨(R u18 (R u1 Z840 1) 18),Z2025,(R Z3093 u59 59),Z3986⟩⟩,⟨⟨⟨Z172,Z4101,Z172,Z172⟩,Z1217,Z2309,Z3594⟩,⟨Z516,(R (R Z1496 u95 95) u125 125),(R Z2487 u128 128),Z3823⟩,⟨Z747,(R u34 Z1800 34),(R Z2805 u86 86),(R Z3929 u107 107)⟩,⟨(R Z938 u27 27),Z2051,(R u63 Z3234 63),(R Z4012 u121 121)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z4128,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1288,Z2338,Z3666⟩,⟨Z579,Z1536,Z2598,Z3859⟩,⟨Z784,Z1860,Z2883,Z3948⟩,⟨(R u82 Z1009 82),(R u34 Z2119 34),Z3321,Z4030⟩⟩,⟨⟨⟨(R u103 Z344 103),(R Z4148 u121 121),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u91 Z1370 91),Z2367,Z3738⟩,⟨Z626,(R (R Z1655 u95 95) u128 128),Z2692,Z3882⟩,⟨Z814,(R u98 Z1932 98),Z2965,Z3967⟩,⟨(R u18 Z1087 18),Z2174,Z3445,(R Z4063 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4086,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,Z2242,Z3540⟩,⟨(R u1 Z421 1),Z1458,Z2458,Z3794⟩,⟨Z700,(R u98 Z1739 98),Z2762,(R Z3915 u121 121)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2029,Z3193,(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4116 u107 107),(R Z189 u66 66),(R Z189 u66 66)⟩,Z1227,(R Z2324 u111 111),Z3606⟩,⟨Z525,Z1507,(R (R Z2538 u115 115) u121 121),Z3829⟩,⟨Z751,(R u34 Z1811 34),(R u63 Z2817 63),Z3933⟩,⟨(R u91 Z960 91),Z2057,(R u63 Z3245 63),Z4016⟩⟩,⟨⟨⟨Z303,Z4132,Z303,Z303⟩,(R u18 Z1302 18),Z2343,Z3704⟩,⟨Z613,Z1545,(R Z2619 u59 59),Z3863⟩,⟨Z792,(R u103 Z1880 103),(R (R Z2906 u119 119) u128 128),Z3954⟩,⟨Z1023,Z2140,Z3328,(R Z4050 u32 32)⟩⟩,⟨⟨⟨Z353,Z4152,Z353,Z353⟩,(R u123 (R u91 Z1383 91) 123),Z2371,Z3758⟩,⟨Z633,(R u34 (R u1 Z1666 1) 34),Z2707,Z3886⟩,⟨Z818,(R u98 Z1942 98),Z2971,Z3972⟩,⟨Z1129,(R Z2191 u59 59),Z3462,(R (R Z4068 u32 32) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R Z4092 u115 115),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1189,(R (R Z2273 u107 107) u124 124),Z3559⟩,⟨Z460,(R Z1471 u61 61),Z2474,Z3803⟩,⟨Z707,Z1746,Z2778,Z3919⟩,⟨(R u82 Z903 82),(R u103 Z2039 103),(R Z3200 u61 61),Z3999⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4120 u107 107),(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1234 u86 86),(R (R Z2328 u111 111) u125 125),Z3633⟩,⟨(R u91 Z546 91),Z1519,(R u34 (R u18 Z2560 18) 34),Z3833⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1829 98),Z2859,(R Z3937 u121 121)⟩,⟨(R u18 Z974 18),Z2074,(R u63 Z3266 63),Z4021⟩⟩,⟨⟨⟨Z317,Z4136,Z317,Z317⟩,(R u82 Z1322 82),Z2349,Z3718⟩,⟨Z617,(R u63 Z1569 63),Z2653,Z3873⟩,⟨Z806,(R Z1903 u69 69),Z2920,(R Z3958 u121 121)⟩,⟨Z1039,(R u98 Z2152 98),Z3337,Z4055⟩⟩,⟨⟨⟨Z378,(R (R Z4156 u115 115) u124 124),Z378,Z378⟩,Z1410,Z2380,Z3762⟩,⟨Z648,(R u98 (R u65 Z1692 65) 98),(R Z2726 u61 61),Z3899⟩,⟨Z822,(R u103 Z1985 103),Z2991,Z3976⟩,⟨Z1151,Z2223,Z3467,(R Z4072 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
