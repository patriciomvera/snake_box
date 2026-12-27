import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1417261) (lf 132506252353681) (lf 3391803)) (node (lf 113810124955787) (lf 16443154611) (lf 139103053766869) (lf 95667175669776)) (node (lf 101715094462613) (lf 139101174472891) (lf 130307900334283) (lf 133051511095326)) (node (lf 4362313753) (lf 1044949476249747592) (lf 136905641320661) (lf 16107044931))) (node (node (lf 13355901063) (lf 1433647) (lf 133605092909203) (lf 3293523)) (node (lf 114910844559501) (lf 101717107957927) (lf 9298154428528259072156) (lf 86871619387416)) (node (lf 87421711769747) (lf 1581243) (lf 139104396091597) (lf 16241680498)) (node (lf 10773348927599370633250) (lf 981897982156300426) (lf 1693419988130267192) (lf 16242098290))) (node (node (lf 10403045515) (lf 97318524493969) (lf 118211594469526) (lf 3211625)) (node (lf 12013756563) (lf 136902151184567) (lf 133056612294818) (lf 86871887822876)) (node (lf 86322065875085) (lf 106115490054320) (lf 13503521123394619293742) (lf 136351119769646)) (node (lf 127005338427527) (lf 5436465227) (lf 139104664527037) (lf 136355146301546))) (node (node (lf 918828892453732493) (lf 63225878470707) (lf 120960977617098) (lf 3424633)) (node (lf 87421443301511) (lf 1414162721943142426) (lf 108807456308923179341512744) (lf 138548935098396)) (node (lf 1288046537603203086) (lf 118210990497927) (lf 64329148424243) (lf 136351925076026)) (node (lf 8560118009301034123400) (lf 62128917192721) (lf 3408159) (lf 8560118009301034123400)))) (node (node (node (lf 1204363) (lf 7315365933) (lf 8855446076609772716176) (lf 3522875)) (node (lf 113811198828687) (lf 12685058197) (lf 139103053766813) (lf 9664225296)) (node (lf 84122707067016) (lf 139100906021037) (lf 129758144512170) (lf 11678277678)) (node (lf 6510092317) (lf 99740291179273090748661770) (lf 134706483601589) (lf 126457662455886))) (node (node (lf 110511187370119) (lf 3154468903) (lf 1089988771796639890) (lf 3490139)) (node (lf 936845489248256140) (lf 12282388631) (lf 6510288977) (lf 102264782405656)) (node (lf 120407060603027) (lf 1532087) (lf 1135037413930401964) (lf 102266258800686)) (node (lf 1417385) (lf 6241755211) (lf 16712106216) (lf 128657491050586))) (node (node (lf 13624369291) (lf 132503030849681) (lf 66526963769429) (lf 3309933)) (node (lf 86321931657363) (lf 106115288604825) (lf 1892455) (lf 102265050841116)) (node (lf 103914386137229) (lf 630857) (lf 7584161873) (lf 113261912113206)) (node (lf 8486322024707295297670) (lf 114912858267791) (lf 139104597409980) (lf 8486322024707295297670))) (node (node (lf 25840603750411) (lf 133602810945683) (lf 120410617757850) (lf 3219847)) (node (lf 118207768879239) (lf 12550824107) (lf 136904835915977) (lf 100066161770526)) (node (lf 87421510402190) (lf 127007486173319) (lf 1666395090623021106) (lf 119859653066816)) (node (lf 58827831894059) (lf 123709085573321) (lf 3227941) (lf 58827831894059)))) (node (node (node (lf 9597689991) (lf 15906218155) (lf 120410953392339) (lf 3178821)) (node (lf 7600842271574581174406) (lf 1499191) (lf 123709890863261) (lf 123154966773776)) (node (lf 101165338624136) (lf 106115557073053) (lf 1941613) (lf 13825761358)) (node (lf 6510092305) (lf 129207314784459) (lf 139104664330421) (lf 136353267253326))) (node (node (lf 900812294115631238) (lf 97318524510375) (lf 16443416787) (lf 3408225)) (node (lf 5570453523) (lf 1515577) (lf 1843420) (lf 119856968712216)) (node (lf 120407194820755) (lf 1499295) (lf 925775) (lf 14362722350)) (node (lf 1368103) (lf 15906480331) (lf 16712007864) (lf 128657893703776))) (node (node (lf 112709673787531) (lf 106114751733905) (lf 51133398278171) (lf 3359091)) (node (lf 117110136348821) (lf 7084382990303170461848) (lf 128108608643239) (lf 14362574876)) (node (lf 990878240020267148) (lf 1745097) (lf 132506789224625) (lf 131953610063926)) (node (lf 12416524455) (lf 114363102478478) (lf 3293443) (lf 12416524455))) (node (node (lf 96216999387275) (lf 6863008549520194945170) (lf 68725718605853) (lf 3441021)) (node (lf 118208171532423) (lf 1548349) (lf 132506789159081) (lf 113260301500446)) (node (lf 6509813789) (lf 1035945575462789254) (lf 134156727894226) (lf 131954281152576)) (node (lf 129205167038635) (lf 123709085573265) (lf 3440943) (lf 129205167038635)))) (node (node (node (lf 10134610055) (lf 12684992653) (lf 120410819158163) (lf 3342661)) (node (lf 114908697059469) (lf 1396146674501828630) (lf 9298167940976811344076) (lf 133050571571216)) (node (lf 50031738724379) (lf 139100905906333) (lf 132507057873069) (lf 15033720928)) (node (lf 1368227) (lf 120410416439435) (lf 1135041812513849524) (lf 1753189))) (node (node (lf 9597722763) (lf 792729753094504590) (lf 16443416725) (lf 3162467)) (node (lf 14161191059) (lf 66524279136281) (lf 106993846205060452603936802) (lf 131951596797976)) (node (lf 8043618172539944263826) (lf 1441187618913452080) (lf 876591) (lf 126455514972206)) (node (lf 127005338443943) (lf 14027432077) (lf 1711436585663037500) (lf 138553498501216))) (node (node (lf 112710479126669) (lf 7084346957107568115856) (lf 1558295504352788506) (lf 3539315)) (node (lf 30238650327059) (lf 33539064422427) (lf 127558852821158) (lf 128653330300956)) (node (lf 990895282651824268) (lf 118211393167559) (lf 132506990543024) (lf 123157785346106)) (node (lf 15637815465) (lf 53331750412365) (lf 3482023) (lf 15637815465))) (node (node (lf 113809185431687) (lf 4094107701) (lf 123709890978005) (lf 83572547584016)) (node (lf 7896026202252887867526) (lf 68723570860077) (lf 1117020816129196200) (lf 10604027934)) (node (lf 4362330129) (lf 13490512009) (lf 2007157) (lf 13825065027)) (node (lf 129204361715851) (lf 132505178579089) (lf 3424567) (lf 129204361715851))))) (node (node (node (node (lf 1138823) (lf 4094009387) (lf 8855446076609906966728) (lf 3440955)) (node (lf 113811198697611) (lf 12685090997) (lf 121510733455517) (lf 100065222246416)) (node (lf 101715094462601) (lf 103916399665309) (lf 130307900334251) (lf 136350046027806)) (node (lf 6509797401) (lf 1663051) (lf 136905641320629) (lf 14362984526))) (node (node (lf 13356032135) (lf 26941189349415) (lf 133605361344659) (lf 3359067)) (node (lf 114910844559497) (lf 101717107957911) (lf 9298167940976408625308) (lf 10939990040)) (node (lf 87421711769739) (lf 1581239) (lf 139104396091565) (lf 16644333688)) (node (lf 1384611) (lf 1053955576194228362) (lf 1693419988130136120) (lf 16644751480))) (node (node (lf 11476787339) (lf 132503030849705) (lf 14430126230) (lf 3342697)) (node (lf 14161240211) (lf 106115288703129) (lf 827491) (lf 10940022812)) (node (lf 103914386186389) (lf 614467) (lf 1974385) (lf 138550143057966)) (node (lf 127005875298439) (lf 12322785372643846045710) (lf 139104664395965) (lf 133057014022256))) (node (node (lf 1171471) (lf 133602945179827) (lf 990912328639266970) (lf 3449251)) (node (lf 100615985504407) (lf 12685107371) (lf 136905372803303) (lf 10603487262)) (node (lf 87421577519247) (lf 127007083520135) (lf 1666395641519816786) (lf 12885450816)) (node (lf 1400875) (lf 123709085573325) (lf 3440927) (lf 1400875)))) (node (node (node (lf 1335435) (lf 11879686315) (lf 1728595) (lf 3350935)) (node (lf 6420178585566483398790) (lf 16443220149) (lf 139103322218709) (lf 113259361976336)) (node (lf 101165338640532) (lf 139100906021021) (lf 1062978719843958954) (lf 12215148598)) (node (lf 4362280977) (lf 120410416455883) (lf 139104933028053) (lf 128656685744206))) (node (node (lf 92919001391241) (lf 3154468879) (lf 1089990970819895442) (lf 3539291)) (node (lf 936845489248256136) (lf 100617327796375) (lf 1585320401323098192) (lf 105563317338136)) (node (lf 102814874558603) (lf 1532079) (lf 1135039063399170220) (lf 105564793733166)) (node (lf 1482921) (lf 7315497035) (lf 136905574121656) (lf 131956025983066))) (node (node (lf 13624500363) (lf 106114751766673) (lf 66526963769417) (lf 3342701)) (node (lf 117108257235091) (lf 136902151184553) (lf 7047274595) (lf 105563585773596)) (node (lf 121506572181645) (lf 696397) (lf 7584161841) (lf 14362787894)) (node (lf 7046832169) (lf 113813078204559) (lf 139104597278908) (lf 7046832169))) (node (node (lf 25840603750407) (lf 133603213631667) (lf 1810525) (lf 3375485)) (node (lf 118209782161559) (lf 12550824091) (lf 136904835915945) (lf 102265185058846)) (node (lf 2080612377) (lf 127008023044231) (lf 134706483716307) (lf 123158187999296)) (node (lf 90068884478223274941366282) (lf 132505178595529) (lf 3309861) (lf 90068884478223274941366282)))) (node (node (node (lf 10134560903) (lf 12685025453) (lf 133605092925651) (lf 3195205)) (node (lf 7600842271574514024582) (lf 31339772796967) (lf 139103322218653) (lf 126453501706256)) (node (lf 1269787) (lf 139101174472877) (lf 110016382146554406048989228) (lf 1753123)) (node (lf 1335331) (lf 120410282221707) (lf 1135043461982863572) (lf 138552290541646))) (node (node (lf 900812294652502150) (lf 11879702695) (lf 14295916693) (lf 3440993)) (node (lf 10134659219) (lf 66524279136309) (lf 15101296848) (lf 123155503644696)) (node (lf 120407194820747) (lf 1433759) (lf 925743) (lf 119858445107246)) (node (lf 30239724216359) (lf 13758980237) (lf 136905574121656) (lf 131956428636256))) (node (node (lf 95118293049483) (lf 132504104607913) (lf 1558296054712647754) (lf 3391859)) (node (lf 954862087250813074) (lf 9150449853405433594024) (lf 128108608413863) (lf 119857237147676)) (node (lf 990895282651873428) (lf 1745101) (lf 132506990739664) (lf 105565599039546)) (node (lf 15637749927) (lf 114363102445710) (lf 3326211) (lf 15637749927))) (node (node (lf 113809185431691) (lf 8929061901273753084066) (lf 68725987057749) (lf 3506557)) (node (lf 118209782210711) (lf 35738222026781) (lf 136904835670185) (lf 14362591262)) (node (lf 2080579601) (lf 1646665) (lf 134156727894194) (lf 133053792796736)) (node (lf 129204227498123) (lf 132505178595473) (lf 3457327) (lf 129204227498123)))) (node (node (node (lf 11208351879) (lf 15906349229) (lf 133604958691475) (lf 3342667)) (node (lf 97316511015049) (lf 1396146674501730326) (lf 8265136760400524181660) (lf 136349106503696)) (node (lf 32437673615379) (lf 7084401006900703232156) (lf 139104127639757) (lf 15436374118)) (node (lf 1400995) (lf 129206509461643) (lf 1135043461982617780) (lf 15436791910))) (node (node (lf 10403029131) (lf 1450033) (lf 1098999269653364884) (lf 3195235)) (node (lf 10403111059) (lf 66524816023577) (lf 133606435250403) (lf 133051108442136)) (node (lf 8043618172539944263818) (lf 12953559225) (lf 843855) (lf 128654538260526)) (node (lf 127005875314855) (lf 15906611405) (lf 1711436585662906428) (lf 128658296356966))) (node (node (lf 112711552966797) (lf 8855301943827497320616) (lf 121510733439179) (lf 3252619)) (node (lf 30238650327047) (lf 1414163272303001642) (lf 127558852591782) (lf 131951865233436)) (node (lf 1302559) (lf 127007486189767) (lf 132506722107568) (lf 126456320278586)) (node (lf 12416524425) (lf 53331750412361) (lf 3514795) (lf 12416524425))) (node (node (lf 96217938927759) (lf 12416622771) (lf 123709890977997) (lf 85771570872336)) (node (lf 7896026205551422750854) (lf 68723570860061) (lf 1117024664621220008) (lf 126454441230366)) (node (lf 6509813777) (lf 15638077641) (lf 68727597867123) (lf 1753155)) (node (lf 129205167022219) (lf 132506252353737) (lf 3506487) (lf 129205167022219))))) (node (node (node (node (lf 1204359) (lf 7315234859) (lf 8265082710607389065360) (lf 3473723)) (node (lf 113810124955783) (lf 12416622741) (lf 139103053766861) (lf 102264245534736)) (node (lf 101715094446217) (lf 139100906021045) (lf 130307900137643) (lf 138549069316126)) (node (lf 4362313745) (lf 50033081294923) (lf 139104664576213) (lf 119860592590926))) (node (node (lf 7305658333200028598407) (lf 3288719403) (lf 1089990970954121427) (lf 3391835)) (node (lf 792713258540826760) (lf 12416639143) (lf 1843297) (lf 95667712540696)) (node (lf 120407194837147) (lf 1581231) (lf 132507057627309) (lf 16912769148)) (node (lf 1417379) (lf 1053962173263995018) (lf 1693419987324829752) (lf 16913186940))) (node (node (lf 13624270987) (lf 106114751783057) (lf 14430027926) (lf 3178861)) (node (lf 14161436819) (lf 136902151184565) (lf 860261) (lf 95667980976156)) (node (lf 103914386186381) (lf 680003) (lf 7584194665) (lf 102266795671606)) (node (lf 6715398561535624495238) (lf 114912858300615) (lf 139104127525053) (lf 138554572243056))) (node (node (lf 25840603766799) (lf 102816485367955) (lf 120960977617050) (lf 3539321)) (node (lf 118208171548823) (lf 103916399648939) (lf 132506789404873) (lf 10940039198)) (node (lf 10671579287) (lf 127008023109831) (lf 1666395641519816754) (lf 113262583201856)) (node (lf 32438747504683) (lf 132505178595533) (lf 3490079) (lf 32438747504683)))) (node (node (node (lf 1335443) (lf 12684992683) (lf 63228026200147) (lf 3522881)) (node (lf 7600842263877932630150) (lf 16443154581) (lf 123709890928797) (lf 14362476560)) (node (lf 828746454143238280) (lf 106115557138589) (lf 129758144315562) (lf 12483584058)) (node (lf 6509764625) (lf 129206509478091) (lf 139104933028021) (lf 131955220676686))) (node (node (lf 110511187435657) (lf 3154436111) (lf 1089990970954113170) (lf 3318163)) (node (lf 936845489248239752) (lf 12282290327) (lf 15101296848) (lf 113259898847256)) (node (lf 120407060603019) (lf 1532063) (lf 925803) (lf 11677491246)) (node (lf 1482925) (lf 14027432139) (lf 16712106168) (lf 138553095848026))) (node (node (lf 7453250302387237781643) (lf 132504104607917) (lf 66526963769369) (lf 3162479)) (node (lf 99516339658901) (lf 136902151184537) (lf 7047274535) (lf 10469531676)) (node (lf 121508719730837) (lf 11953940565911115726914) (lf 132507057856721) (lf 123157516910646)) (node (lf 7046897705) (lf 114363102478534) (lf 139104060407996) (lf 7046897705))) (node (node (lf 43433863667727) (lf 133602945163411) (lf 68725987057755) (lf 3391869)) (node (lf 118208171532435) (lf 12550758555) (lf 136905372803273) (lf 105563719991326)) (node (lf 2080612369) (lf 963883583378350214) (lf 134706483585203) (lf 126456722931776)) (node (lf 129204361732267) (lf 114912858284177) (lf 3326245) (lf 129204361732267)))) (node (node (node (lf 11208302727) (lf 11879686285) (lf 118211795902611) (lf 3227973)) (node (lf 79724190736521) (lf 31339772698647) (lf 139103053717661) (lf 128652524994576)) (node (lf 32437673631771) (lf 139101174472861) (lf 139104396091627) (lf 1753251)) (node (lf 352291) (lf 129206375243915) (lf 1135043461982863540) (lf 14631485530))) (node (node (lf 1138699) (lf 11745452199) (lf 16443482325) (lf 3514795)) (node (lf 10403094675) (lf 66524816023607) (lf 1843408) (lf 126454038577176)) (node (lf 120409073868939) (lf 864793395251757214) (lf 876647) (lf 123156980039726)) (node (lf 30239724199943) (lf 14832771277) (lf 2072701) (lf 133055940280416))) (node (node (lf 112710479093899) (lf 132503030800529) (lf 1558296054712647706) (lf 3424627)) (node (lf 954862087519248530) (lf 1531963) (lf 127008828350631) (lf 123155772080156)) (node (lf 990895282651873420) (lf 14228750536) (lf 132506990739632) (lf 113262180548666)) (node (lf 12416589993) (lf 113813011087502) (lf 3350935) (lf 12416589993))) (node (node (lf 87420906365063) (lf 8929043885775664726162) (lf 68725987057741) (lf 3539325)) (node (lf 118209782145159) (lf 68723839311931) (lf 1117024664621465768) (lf 119857371365406)) (node (lf 4362330137) (lf 14027399367) (lf 134156727763122) (lf 136352327729216)) (node (lf 102816082649227) (lf 132506252353741) (lf 3359031) (lf 102816082649227)))) (node (node (node (lf 13355835527) (lf 15906218125) (lf 133605361377491) (lf 3490127)) (node (lf 114910844559503) (lf 1396146124410372118) (lf 9298167940976811344028) (lf 138548129792016)) (node (lf 32437673615371) (lf 9298023808194401697964) (lf 139104127639725) (lf 15704809578)) (node (lf 1466531) (lf 129207314768011) (lf 2039929) (lf 15705227370))) (node (node (lf 11476770955) (lf 97318524526737) (lf 118211661586583) (lf 3309923)) (node (lf 12013723795) (lf 101717107974297) (lf 128658297348258) (lf 136349643374616)) (node (lf 8043618171440365453450) (lf 12953559217) (lf 843823) (lf 131953073193006)) (node (lf 127004935774343) (lf 15906480269) (lf 1711436585126035516) (lf 131956831289446))) (node (node (lf 918828891648401546) (lf 8855234388183685070992) (lf 121510733439131) (lf 3375481)) (node (lf 87421443301523) (lf 1414163272303001626) (lf 127008761233574) (lf 133051376877596)) (node (lf 2080595991) (lf 113812943986823) (lf 1085497268139327664) (lf 128655343566906)) (node (lf 15637881001) (lf 62128917192783) (lf 3547567) (lf 15637881001))) (node (node (lf 113810124972175) (lf 12685058227) (lf 139103322218715) (lf 86871082516496)) (node (lf 1253401) (lf 68723839311901) (lf 1925227) (lf 128653464518686)) (node (lf 6510092319) (lf 14027399305) (lf 66528306159669) (lf 15033172035)) (node (lf 6862972516324592599178) (lf 123709085524113) (lf 3522871) (lf 6862972516324592599178))))) (node (node (node (node (lf 1335431) (lf 7315267629) (lf 8855378520966094717072) (lf 3506491)) (node (lf 113811198697607) (lf 16443187381) (lf 121510733389981) (lf 105562780467216)) (node (lf 828746454143238280) (lf 103916399599773) (lf 129758144512202) (lf 11677319203)) (node (lf 6509797393) (lf 58829979639883) (lf 139104664576181) (lf 123159127523406))) (node (node (lf 84122371432583) (lf 3288719399) (lf 981902380739747986) (lf 3440987)) (node (lf 936828446616682632) (lf 12282388647) (lf 6510321753) (lf 100065759117336)) (node (lf 102814874558611) (lf 1581215) (lf 1080994218401956012) (lf 100067235512366)) (node (lf 1482915) (lf 1679437) (lf 136905641238713) (lf 123159932829786))) (node (node (lf 11476885643) (lf 132504104607919) (lf 118211594469526) (lf 3244397)) (node (lf 7748434236364146507923) (lf 136901614280857) (lf 893029) (lf 100066027552796)) (node (lf 121506572230797) (lf 811075) (lf 7584194641) (lf 105565330604086)) (node (lf 8486322021408760414342) (lf 114912858300559) (lf 139104597410012) (lf 8486322021408760414342))) (node (node (lf 43433863553039) (lf 133603213615283) (lf 120960977551514) (lf 3187075)) (node (lf 100615582834823) (lf 103916399583387) (lf 132506789404841) (lf 95668115193886)) (node (lf 10671546511) (lf 118211393151111) (lf 1666395641519685682) (lf 14362869824)) (node (lf 32438747488267) (lf 114912858316945) (lf 3178789) (lf 32438747488267)))) (node (node (node (lf 89070240874630) (lf 11611234445) (lf 12470404363979179180050) (lf 3547567)) (node (lf 7600842271574581174410) (lf 9002857885867424759956) (lf 139103322218701) (lf 119856431841296)) (node (lf 101165338640520) (lf 139101174472885) (lf 129207784521898) (lf 12886237248)) (node (lf 6510092313) (lf 113813212455051) (lf 136905641074869) (lf 133054732320846))) (node (node (lf 110512261243017) (lf 11142049619144025096206) (lf 14832804051) (lf 3375457)) (node (lf 5570224147) (lf 828762948696850582) (lf 15101296848) (lf 14362542104)) (node (lf 120409073885339) (lf 1499311) (lf 925799) (lf 113261375242286)) (node (lf 98967590600866) (lf 14832738507) (lf 136905574121656) (lf 126458870415456))) (node (node (lf 86321394720907) (lf 132503030833297) (lf 1794139) (lf 3211631)) (node (lf 117108525703317) (lf 136901614182553) (lf 128108608643271) (lf 113260167282716)) (node (lf 846763051944411276) (lf 1679561) (lf 132507057856689) (lf 128655075131446)) (node (lf 11879653543) (lf 936862535504150670) (lf 3162371) (lf 11879653543))) (node (node (lf 87420906365067) (lf 133603213598867) (lf 53332555816989) (lf 3416479)) (node (lf 118209782145171) (lf 846779546229620890) (lf 136905372803241) (lf 10603749406)) (node (lf 4362330141) (lf 1035941177416278150) (lf 133605898215603) (lf 128655746220096)) (node (lf 102815948431499) (lf 132506252353743) (lf 3326251) (lf 102815948431499)))) (node (node (node (lf 13355786375) (lf 15906250925) (lf 133605361361107) (lf 3293509)) (node (lf 97316511015053) (lf 1396146674501828646) (lf 139103053652125) (lf 131951059927056)) (node (lf 50029859676187) (lf 139100905971869) (lf 132507057873101) (lf 14631067738)) (node (lf 811043) (lf 129207314800843) (lf 1117027414004367540) (lf 15034138720))) (node (node (lf 5033517067) (lf 11745419407) (lf 14832803989) (lf 3539297)) (node (lf 12013707411) (lf 66524279136297) (lf 1859683) (lf 128653061865496)) (node (lf 6862900449933387776138) (lf 1581121) (lf 876623) (lf 11677769774)) (node (lf 56628540203047) (lf 15906513101) (lf 1711436585663037532) (lf 136354475212896))) (node (node (lf 95118293082253) (lf 132504104607889) (lf 1558296054712582170) (lf 3506547)) (node (lf 1237015) (lf 33539064487979) (lf 127558852821190) (lf 126454307012636)) (node (lf 8117414155484147122316) (lf 1630279) (lf 1085497268139327664) (lf 14362820666)) (node (lf 11879653513) (lf 1712209) (lf 3449251) (lf 11879653513))) (node (node (lf 96216999387271) (lf 8929061901273685835922) (lf 68725987057693) (lf 3383707)) (node (lf 6715326495144419672198) (lf 68723570860085) (lf 1080992019110232232) (lf 123155906297886)) (node (lf 6509813785) (lf 15638012103) (lf 133605831098546) (lf 138551351017536)) (node (lf 129205167055019) (lf 123709085556881) (lf 3408183) (lf 129205167055019)))) (node (node (node (lf 11208417415) (lf 8707709976289488486540) (lf 120410953375891) (lf 3162451)) (node (lf 97316510998665) (lf 12416639155) (lf 9298167940976811278492) (lf 85772107743256)) (node (lf 50031738740763) (lf 9298010295745849426076) (lf 130307900154029) (lf 16107462768)) (node (lf 1859747) (lf 1053962173398221003) (lf 1693419988130267224) (lf 16107880560))) (node (node (lf 13624254603) (lf 132503030849709) (lf 14430126278) (lf 3342691)) (node (lf 14161207443) (lf 106115288719513) (lf 133056343859362) (lf 138548666662936)) (node (lf 8043618172539877081226) (lf 12953526449) (lf 647215) (lf 133052584837166)) (node (lf 127005875364007) (lf 1695823) (lf 139104664527069) (lf 131957099724906))) (node (node (lf 918828892453707914) (lf 1466419) (lf 120410684874907) (lf 3408249)) (node (lf 118207768879251) (lf 1414163272302936090) (lf 1908841) (lf 136349911810076)) (node (lf 2080595983) (lf 127008023060679) (lf 1990771) (lf 131953878499386)) (node (lf 15637749897) (lf 53331750412305) (lf 3383707) (lf 15637749897))) (node (node (lf 113811198713999) (lf 12148170901) (lf 123709890977949) (lf 10939924496)) (node (lf 84122774184073) (lf 106115557187757) (lf 7315742763) (lf 131951999451166)) (node (lf 1946361873) (lf 15638012041) (lf 139104933028083) (lf 15435874371)) (node (lf 8633913990596238000266) (lf 132505178546321) (lf 3359035) (lf 8633913990596238000266))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e223e3c41d087d 0xf423e4c52f0a62 0x1ce23e5c3d506ea 0x1cf23e6c7bd0a66) (w 0x1f363e6852f0a7a 0x1bea3e7c17d0dfd 0x198c2f847d182fa 0x1f4e0be87028be3)) (q (w 0x18323eac0430115 0x198c330460d8bba 0x1f5e25d84d68cc3 0x11823ecc6770bfd) (w 0x63c35b47db872e 0x1f7e0e984fa8fbb 0xd523f0c01907a5 0xd523f1c3e707da))) (q (q (w 0x15ac28347e5871e 0x1fa607484448fcf 0x1fae29685350f79 0x1fb60be81790d21) (w 0x1fbe34683650d25 0x1fc60ce826f001d 0x11123f9c2870b35 0x9ec13847f586ea)) (q (w 0x1fe628a85528fef 0x1b4c36783970db1 0x1ff61f784b48ff7 0x1ffe19383250dcd) (w 0x422400c715001d 0x177c335480381ca 0x201e1fd84b4900b 0x17e230ec6350c39)))) (q (q (q (w 0x4b400745d78bae 0x19dc31148098252 0x20362ed86069017 0x1784300c66f0c01) (w 0x20364068628901f 0x19aa38bc717001d 0x1c9400748119016 0x1c3e387800e9027)) (q (w 0x3a38cc719001d 0xfa41aa470d8e1a 0x12d4247848b102b 0xd941e648178962) (w 0x205623d88149033 0x206e247848b06a9 0x2076242838b08cd 0x17ca40fc47d0961))) (q (q (w 0x2409c45d98bb2 0xf8c1aa41398276 0x4c4099800e8277 0x17d633b85f48be7) (w 0x3a2f1c5d70bc5 0x12141aa470b8e16 0x2086337866c890b 0x1eda2edc5db0bc9)) (q (w 0x17963a6876b056a 0xd3238ac715035d 0x1c940d746118c22 0x1bfc29886f08e4b) (w 0x14cc29e84e09047 0x6842ea85ec904b 0x17b62bf85ac8bab 0x1c3a413c41f0885))))) (q (q (q (q (w 0x1432414c7650102 0x30400741f783ee 0x20b630085f69057 0x15ca417c29d05ba) (w 0x12ec28448318afe 0x1a9404486ac9067 0x20de3378624906b 0x1e6a41cc57f0b51)) (q (w 0x156241dc79f09c6 0x138c39e483d8a42 0x17c42fc483f8e72 0x10dc0a680d48be3) (w 0x11404545f98512 0x1182420c3d3079a 0x14b437e48438732 0x14ec37848458dfe))) (q (q (w 0x14dc37e48478df6 0x14fc3b248498de2 0x1c24007484b8e56 0x1c46388800e909b) (w 0x156a427c4150885 0x13e2428c1cf03a6 0x214e2ac855506f6 0x215629a852f0f7d)) (q (w 0x215e3df85390e79 0x215c299852d0e75 0x12428684c090af 0x1cd429c87b090b3) (w 0x1ee423887a690b7 0x86c286485d8daa 0xedc295485f841a 0xd441a9840890c3)))) (q (q (q (w 0x218e1b483d28813 0x219617d81e905bd 0x180c32ac6630ca9 0xf402180a48cc7) (w 0x21a633b865090cf 0x156c2aa83b70a51 0x6a40d682d290d7 0x21be0ea825890db)) (q (w 0x1942438c66f0bed 0x7741c04651900a 0x3c4076800e900b 0x21d6410865e90e7) (w 0x19aa43bc5a10b6e 0x17c414b48798bea 0x179c33385ce8be3 0x16822e7c1a10002))) (q (q (w 0x5b4348487b89be 0x21fe22685a290fb 0x194a440c57b0e05 0x21a432e46538cde) (w 0x220644087049107 0xf4a1b8c37506e1 0x15ec2b348858042 0x22260988718910f)) (q (w 0xdc61ea837107a1 0x222e3b081e90e81 0x223639382b50e55 0x223e3b281890d9d) (w 0x1b02448c16b0d65 0xfac1aa48938306 0x17762ee8608912b 0x12fa304c2b910fd)))))) (q (q (q (q (q (w 0x1f6433544bf833e 0x143a44bc2dd10ff 0x16ea44cc0470092 0xe5c1ea4897912e) (w 0x10c022850e9137 0x227e28a8508913b 0x171a450c82d052d 0xad437648a38a2a)) (q (w 0x12162408484914b 0x1102453c16b0da9 0x61c33e48a981be 0x5cc34848ab8d82) (w 0x22be0c886ec915b 0xb6a456c8ad0ded 0x98416e482d905a 0x22ce12880a49163))) (q (q (w 0x154a45ac3eb07a5 0x10d42e648b789ca 0x187e333861e9173 0x205625a84791029) (w 0x11a245dc3ef0959 0x107423448bd872e 0x23061b283d4917f 0xd52461c04107a1)) (q (w 0x11ec1aa48c586b2 0x7c0118440918f 0x232e1ac83cc9193 0x20a63b280851051) (w 0x15e42bd85a90ee9 0x233e1bd84ac919b 0x13e2468c42f0961 0x234e2a9855903b2)))) (q (q (q (w 0x110a46ac367088d 0x21c431248d788be 0x23661d684b290e3 0x10bc1aa48db875e) (w 0x166246fc7f511bb 0x23862d485b1050e 0x231a471c0c30885 0xdd425a48c788f2)) (q (w 0xb42473c43f11cb 0x77427b48e984f6 0x12c227bc5a90b5a 0xfa409d48eb886a) (w 0x1a8e351800e8277 0x177e2ef866b0b79 0x170c476c28b0b35 0x23c6468844291df))) (q (q (w 0xd520d1c1a3001d 0xed425848f387f6 0xdec25a48f5896a 0x23e62ee82dc91ef) (w 0x127624e8353093d 0xf5247dc1910d01 0x2040b488fd8092 0x240620e844291ff)) (q (w 0x1194481c4350ae1 0xe5c1e64905882e 0x242623f8464920f 0x16b2279c4f30b51) (w 0x1722485c5a903ba 0x19bc2f0490d85c6 0xdec1ba84da921f 0x244e25d85709223))))) (q (q (q (q (w 0xe8a48ac21b0b8d 0xe8e23284610092 0x188a48bc3bb0a51 0x15522efc4530bbe) (w 0xde4019491984a6 0x138c2ad491b802e 0x18964878624923b 0xe82479c3f511e5)) (q (w 0x1a7a487c3550822 0xca48fc67902da 0x4605680a90022 0x230a490c46d08ad) (w 0x18d432b48c38092 0xc2491c6290ac6 0x1f41e9492583b6 0x6bc28c84fa924f))) (q (q (w 0x1b12494c5890b02 0x33c362492b82a2 0x1caa496c1710222 0x5ec340492f82fa) (w 0x24ce28c81ae9263 0x6ec49ac4e709b1 0x24e60b886c4926f 0x11c417881570d89)) (q (w 0x1b1249dc5b70b72 0x11bc3a1893d8616 0x18641a6493f88da 0x250608586a48c33) (w 0x24d24a1c027020d 0x6f60d7852b037a 0x24a426b802309b1 0x16242c281bd0352)))) (q (q (q (w 0x25161a984bb0ae2 0x251e2ba82a90885 0x1cf24a4c1770dcd 0x252439a88bb0a5e) (w 0x12c439a494b8e72 0x3cc4a586a4929b 0x252e21a844301d6 0x1a924a4c9490d49)) (q (w 0x252c4a3494f81d6 0x242c49984f6928f 0x252e3fb85ac9267 0x2f44a582671265) (w 0x24ce2c085750886 0x13362d084cd0535 0x5ec496802b0d01 0x14640d784cd0562))) (q (q (w 0x1a9407286e70f9a 0x19bc32f85f70c12 0x1c2423685b70cda 0x15e439c87270a22) (w 0x16143a180d70b12 0x1cd445d87cc899b 0x133621a8443099a 0x63c304c7ff0e55)) (q (w 0x2546352892d82ee 0x14aa4a9c321125d 0x1cc24a83d107e6 0x9fc34086c50876) (w 0x9c40bd8171035a 0xd4c38486e712a6 0xc9c0c7872a92a7 0x2f44a980e50d4a))))))) (q (q (q (q (q (q (w 0x110c05e800f0886 0x24cc3a084cd0aea 0x133639989470e12 0x133439a87fd0f99) (w 0x24ce2a685a8899b 0x251e39582f50e51 0x1fc2266c4cd0e61 0x240fe495383f6)) (q (w 0x10fc398495584e2 0x1cd2266c4cd06de 0x1b9c23c86c502e2 0x11a42f984611012) (w 0x3a266c709099a 0x110c1b780bd0736 0x15dc39885f3887e 0x133626685010e12))) (q (q (w 0x110a2fec60f0bf9 0xf32307c43f0042 0x1682404c3d1003a 0x183c39849578562) (w 0xf52266c4cd12b3 0x23541b3895b8032 0x1ffc196894691ab 0x47c47c49478dce)) (q (w 0x257617d82dc91f3 0x14ac0d7893704e1 0x257e25d821112a6 0x7124b0c29d0e4d) (w 0x12ec49484d90556 0xaa40d889608557 0x6a429584e709b2 0x19b433785f70556)))) (q (q (q (w 0x143c01f80491276 0x35c05e800f12be 0x25141a985110886 0x10e42c485790e12) (w 0x1d0c2bb825f086a 0x133425d85710b0a 0x20aa155c7330e62 0xaac48284610092)) (q (w 0x25142b88577086a 0xaae38484cd0976 0x1336307836f087d 0x1a04415c07d0dcd) (w 0x24ee49886e69253 0x2024007808100e6 0x1cc24a2c70907a2 0xc8c395495f899a))) (q (q (w 0x1f324b0c6e702fa 0x258e15583550a2e 0x8c0dd895312a9 0x166c27584d709b2) (w 0x15dc2878281035e 0x147c4b184bb0ae2 0xaac1aa83b10a36 0x24bc37342ab8e12)) (q (w 0x25561988960925f 0xd544b0c4130e61 0xaac3e689638a2e 0x1ccc20e873092cb) (w 0xeec1db84ac92cf 0x25ae209896986aa 0x5c4495496d8e62 0x13640e885b09257))))) (q (q (q (q (w 0xba43fb496f89d6 0x6bc2c185730b5a 0x143c384895512de 0x25c61aa83b10a3e) (w 0x160c1aa851f035d 0xa7c2b949738862 0x25b64b6873492eb 0x25de27581bb09b1)) (q (w 0x25e62c182630ae5 0x25ca30ac6150699 0xaac4b284bb12de 0x12ec4b849738e12) (w 0x258415580c512ca 0x259425d89730ae6 0x25b6155896d0556 0x1a04495882b07a1))) (q (q (w 0xf741f081130e5e 0x18c431184ab08aa 0x19b4335866f0cee 0x15e42cd828d0b6e) (w 0x1cba1eec74308da 0x109c40c83e18a62 0x102c1ee8573018a 0x42a1eec4bb089e)) (q (w 0x6ac27d84d7087a 0x188e3f9859b051a 0x1364131836b0389 0x19b627d81af09ae) (w 0x1c244aa82e904e1 0x188c2b9866d0356 0x1cc422684210d4a 0x147c1de850f07ba)))) (q (q (q (w 0xec428d83bb076e 0xaac288870906aa 0x1d0439e89650976 0x8c1b643bd92da) (w 0x188e26b83dd89b2 0xef615589610779 0x19b626b87df09b9 0xef615583bd12cd)) (q (w 0x1cd4398896b0555 0x138c2d443bd877a 0xaac4b183bc8cdf 0xef608f89468557) (w 0x25223efc57f0b8d 0x1c24007887301be 0x5ec0c886089057 0xf9c495c68110e7))) (q (q (w 0xe344158009128a 0x13341c688d50886 0x4ec25a48d586aa 0x235439a84cd128b) (w 0x1ca408f82e091ab 0x23ee47d872a92c3 0x1cc24b1c027014d 0x185c1a648d591aa)) (q (w 0x15dc140859a8c2f 0x64449449658ae2 0x37c352492982fa 0x1ca24b3c44d0886) (w 0x45e08f8117127a 0x252a49ec1890e55 0x3c28681fb0552 0x110c30780bd0be6)))))) (q (q (q (q (q (w 0x95c340494b8e12 0x25ae0be817b0e56 0x1cc24b6c6350c51 0x16042ba82ab1296) (w 0x24f4362494b91aa 0x24aa4b9c31312e3 0x1f34469897b87e6 0x25344af894b0556)) (q (w 0x25824a5c8d5086a 0x253612f81e305d2 0x2534394894705b5 0x253612f81e305d2) (w 0x127a4b0c0cf0875 0x10ec2e483ef029e 0xf4413f827d0f9a 0x11c021803d04e2))) (q (q (w 0x17cc007850d03f6 0x183c26680bd0552 0x1c2422787310886 0x15d446a83530556) (w 0x11e4258449f9296 0xcc40d682708be7 0x11c060813703fa 0x120c286846905d2)) (q (w 0x171a4bec7db072e 0x25f44af497f8902 0xaac384849f0e66 0x127e4a5857511aa) (w 0x1424283804b0741 0x223415d894e91ab 0x63c352494b8e56 0x161424585c6929f)))) (q (q (q (w 0x26062e3874292fb 0x1f6a4c1c46b08da 0x8340fe498588f2 0x23ac2b842e585ca) (w 0x23ac46d835491d7 0xaac24f84bb0a0e 0x3044ac800e91b7 0xe842bb8709120a)) (q (w 0x2482475c3530096 0x19ac31485bb077a 0x17fc30386770c6a 0x11b4174894d0e52) (w 0x17fe1b2843e877b 0x141c41988eb0e62 0x18a624f82ab0976 0x1ccc2e683bd0e85))) (q (q (w 0x18a41aa8391075e 0x15c42bc88db0e6a 0x141c02582e50706 0x127c41984bb0aee) (w 0x154a1dec7090556 0xb042d6449f89c6 0x12f60cf84bc8c53 0x7220e2c1990389)) (q (w 0x67c26041c98332 0x9d60ce82748983 0x7fa0fec19b03f9 0x6640e341ff8336) (w 0x9de0ce8276838f 0x9c2139c19d04e5 0x6743fb4271833a 0x19de21a88ee8c6b))))) (q (q (q (q (w 0x7aa172c19d05c9 0x13142704195832a 0xd0e1a1838883d7 0x103a1c4c4c70a25) (w 0x65c25c4345868a 0x103e2628824832f 0x12c225cc0df109d 0x67c42c44c5891a)) (q (w 0x6f600381bc89c3 0x2289c5d10001 0x179c0d040018ba6 0x174e2f481a08ba3) (w 0xd320d0c5eb0341 0x193c2a0434d8c26 0x150632685408bcf 0x15022f4c6670c71))) (q (q (w 0x19a431d45418cce 0xd36334834c8bd7 0x18522e9c65b0ba5 0x18b431046138cb6) (w 0x144e31685128c2b 0x17ba30bc62d0c2d 0x182c00045ef8c16 0x6660cc800e8003)) (q (w 0x3a0d3c1a7001d 0x64c007419f833e 0x66e0cd800e8327 0x3a0cec19d001d) (w 0x1b9400741a5834a 0x188638d800e8c17 0x3a316c721001d 0x1b0c00746398e3e)))) (q (q (q (w 0x1936391800e8c77 0x3a327c71d001d 0x1c0d7400f8cfe 0x2e00581ae800f) (w 0x65a006c00d035d 0x13820cbc4c3068e 0x10c42641af808e 0x70c138434787a2)) (q (w 0x6a427c855a8987 0x2572270c529042e 0xa8c31a465b8232 0x2c003819c8547) (w 0x19a61dd85588ccf 0x240a33fc3310dcd 0x10c42bb46c3885e 0x1141d246e58ae6))) (q (q (w 0x14a2384c3d3079a 0x1c6e2a9855b042e 0x4642de881108ad 0x54238ec2fb08e2) (w 0x104c2ff471f8072 0x1c8e1b4884c8e43 0x18fa3fbc0c5084d 0x1c42648118002)) (q (w 0x15d2412c00b001a 0x3d442648598816 0xfbc4af40ef81de 0x12d41aa87cd085e) (w 0x1cc42ff83e091b7 0xd5446d842f0e7a 0x236e0b687fe87c3 0x1b1446d81850e55)))))))) (q (q (q (q (q (q (q (w 0xf8425a84010d02 0x20921f0c355091a 0x12c246dc2c50596 0x84429543e187c2) (w 0x141c477c50f11d7 0x252c15d89409207 0x7aa15dc72b0562 0x20440cb49058c82)) (q (w 0x2506022884c9023 0x110c30780bb1099 0x2ec024884c929b 0x110c307846108ca) (w 0x21324aec41112b3 0x117e22f88c31012 0x257e45480e91099 0x1b144c3c31502a5))) (q (q (w 0x4cc098884c9313 0x263619087289317 0x240a4c7c58b0b8d 0x102c2214903872e) (w 0x15e42bd89809323 0x264e47a83e09303 0x114a4cac28b0b2d 0x137c2a949239246)) (q (w 0x265e31386610b3e 0x26542e6499988a6 0x14c439e49958b8e 0x14224cec72f1337) (w 0x15ac49f831903fa 0x11bc4c185cd0d8a 0xeb44cc493f88d6 0x253c39549998706)))) (q (q (q (w 0x2094187893c929f 0x156436284e70426 0x17241da84970aa6 0x141a49ec5210b8e) (w 0x260c49f856b072a 0x234c1da88a2927f 0x141a4c1c4bb0ad6 0xd5449f89831332)) (q (w 0xaac1de840b0826 0x1cfc3a085370e76 0x171c1da88d2927f 0x1cea49ec521127a) (w 0x104c1de89838a6e 0x24fc2bc893d06aa 0x1ccc397899d0e62 0x209249ec73f0e86))) (q (q (w 0x154c45184e70b0e 0xeb41d781f111a6 0xaac46a85070a12 0x154c12a8404927f) (w 0xc6441284e70aaa 0x17344ccc59106a6 0x1cec28a88a3132a 0x1cf429d85370e72)) (q (w 0x11ac23786c50a62 0x26762af872f0e6a 0xaea4cfc1cd03d5 0x172441285a50512) (w 0x95412b824f09be 0x15642a986810af2 0x12ac1eb83df132e 0x189c41b86610c62))))) (q (q (q (q (w 0x1c9a4d0c5310e7a 0x2434198872904c2 0x15e42e481170dce 0x18bc43485630ad2) (w 0x141c28684ab096e 0x114c22a83830782 0x20924d1c5370e76 0x164410982bb1232)) (q (w 0x228c4ca85cd0872 0x164628a85550e82 0x101421b82570575 0x154c2c883b506aa) (w 0x167c2d184df0aaa 0xa6215dc5150e82 0x1ffc06b87271296 0x45c37384430662))) (q (q (w 0xaec2bc85610b92 0x18dc31985fd0cc2 0x102c28a87410abe 0x110c07286a4822f) (w 0x95c373872b031e 0xf7c2ac868112d6 0x25c22c8c4ab07ae 0xb84394830b0602)) (q (w 0x158428685c903c6 0x115c15d83830af2 0x18cc08b85dd0cc2 0x268c20585910c6e) (w 0x14dc39d85151342 0x1cc44ce85310e7a 0x157c3a1872f0e6a 0x1ccc39a893d0e82)))) (q (q (q (w 0xaee0728442822f 0xc0624a849706a9 0x1b1439583150b9a 0x15522b0c17102fa) (w 0x5a42678553013a 0x11541c181130a0e 0x125c46a409d88a6 0x15a42b384b71302)) (q (w 0x1a0404e86270caa 0x6240c882610d8a 0xcb4393872b0e52 0x111420583310ffe) (w 0x158437380e50576 0x1cf439d85150e66 0x14ec29885370e72 0x1a94398872f094e))) (q (q (w 0x114a04ec741089a 0x12ec20585070706 0x84c2e64591877a 0xeb41d781fd0ab2) (w 0x24fc2848507072a 0x1cec25d82ab11aa 0x14c429b87390e7a 0x2582313c72f0a76)) (q (w 0x1cfa31bc5850826 0x1cd408b809d0c4e 0x93c412409d8e86 0x10fc05f842a822f) (w 0x24fe1af893d888a 0xd3c1a888d5097e 0x12943a1809d0a2a 0x137c4ab409d8e62)))))) (q (q (q (q (q (w 0x25ac39585550682 0x8241c4494b82fa 0xe224abc5b70b76 0x139426b49618c8e) (w 0xefc04e497186be 0x14dc39d855f089e 0x263204ec5310e7a 0x5f4393872b04c2)) (q (w 0xaec22186e701d6 0x26362b185650816 0x1b9c1ab815f0785 0x114c20582bb087e) (w 0x18f430b83851242 0x1cb439b898d032e 0x19ac434896d0c3a 0xd5e28885b702bf))) (q (q (w 0x15920afc57b02bd 0x1c9c46a8261096e 0xc8c1fc88690e52 0x1a042ac865d0642) (w 0x5ec4b5894b0e56 0xbc42bd894702fa 0xd5c0af85bb070b 0x15ec39d844f077e)) (q (w 0x16ec288838482bf 0xefc0af86730b6e 0x14dc2bd873b089e 0x1cf404e84a90a76) (w 0x1cc4224844b0a62 0x57e3a0844d0d4a 0x7c1abc0eb0389 0x7341a68904870b)))) (q (q (q (w 0x114c2cf85a3081a 0x19ac338880b0cc2 0x184c20684528787 0x255c2888647132e) (w 0xf6c1ec83c30b6e 0x14dc29d83d70782 0xd244ab43c18af6 0x1754321864b03d6)) (q (w 0x168c10481cd04f2 0x19842db85bb0b3e 0x12ac31886331042 0x1cdc04e857b0782) (w 0x1cf43a087070e5a 0x57c29b853b0a62 0x17341a88998813b 0x1cec28a89950b8e))) (q (q (w 0x1b1429d85370e72 0x11ac236846f0e86 0x157c298873d013a 0x135a04ec4a5077e) (w 0x3ac222415f86be 0xd261af844483d7 0x1ce21e0c4bb12e1 0xf661e083c38a76)) (q (w 0x14dc39d873f0556 0xddc1ba855287b7 0x189c1e08738881b 0x113c1df87430a76) (w 0x1cc429b873b1336 0x1552229c09d0e7e 0x1112254c55906f6 0xa34086461381ca))))) (q (q (q (q (w 0x5413385730fe6 0x139c26e81fd104a 0x154c1b580e90416 0xeb4210884d0ab2) (w 0x23541de839506a6 0x20cc25d83c10a0e 0x114c2da853b0e72 0xefc29b873b07b6)) (q (w 0x27439f8731089e 0x266c3a0844d0d4a 0xa362098442821b 0x29a229c2570ab5) (w 0x1374340801b002a 0x2134255836b07be 0xe541d983ad0c62 0x12ec2c88507106e))) (q (q (w 0x10841aa853b0e72 0x4341ed83bd0826 0x14c439e809d0e7e 0x14c439e873f07b2) (w 0x2592086c983013a 0x43439843d98976 0xf6e25d8506821b 0x1cea2c8c4130ae1)) (q (w 0xefc29b86270782 0x266c04e873f089e 0x276086846d0e86 0xf0a086c5850b21) (w 0x15ca04ec731013a 0x18222c8c2630b0e 0x18760b886098312 0x19042cf899f0b45)))) (q (q (q (w 0x2c41a2434d869a 0x21a4058c5650ac6 0x187c2bd834d0cba 0xf041de43458c22) (w 0x18f40cb434d883a 0x25321a2c617068a 0x189e2308465073a 0x190628b83910a0d)) (q (w 0x10442b18355096e 0x197443486270816 0xdac46484da8ce7 0x11941ce8129109a) (w 0xfe42ab48c988c2 0x7f40bd820b0d02 0x11c092812f0dce 0x145c1c8850d08ce))) (q (q (w 0x137c464841106aa 0xd141b986730b3e 0x11dc23a857b0d8a 0x1cfc235872d0e6e) (w 0x1cf429b873b069a 0x1ccc29d87390a62 0x14544ae8994868b 0x1d0c239834486e7)) (q (w 0x1cf439d834d06e6 0x14ec29885370e72 0x11ac04e87330e82 0x4b442643458e62) (w 0x155e2308467083e 0x29a339c30d0015 0x3a44a448c98766 0x2562415c82b01e2))))))) (q (q (q (q (q (q (w 0xdcc39d4905883a 0x252629885370e7a 0xd021a2c4a70689 0x19fc446494b84ae) (w 0x137c2ad845312d6 0x156233fc59f0b46 0x16dc4a3851112d6 0x19fc32f88210b76)) (q (w 0x1cf41eb83df0d02 0xd2c05843d78af6 0x17a4323819712ae 0x6842e885d30c2a) (w 0x168c10481cd04f2 0x19842dd85b70b3e 0x18c431988691042 0x15ec1eb84ab0c5e))) (q (q (w 0xd3439f87070e6e 0x14ec39c85370e76 0x7120e6c7330e7a 0x1fd41568209803e) (w 0x139426d87f9039e 0x145424284a906be 0xd340e687431292 0x14ec29b87390e76)) (q (w 0x73639e87330e82 0x9e645f812d0945 0x7321a5c35f087d 0x27439883450a62) (w 0xbec1308896839b 0x4b409a86c50e52 0xe7439384690226 0x110c307884d01d6)))) (q (q (q (w 0x15ec22686a512ce 0x255c32880b0869b 0x18f4324861f032e 0x24c2058c6170c22) (w 0x3941c086e707fe 0x136c07581c5005e 0xd7c27287e9088a 0x104405883a706aa)) (q (w 0x1cb439b84fd069a 0x1a9439984490896 0x13242bd8543089a 0x2c61e1873f1306) (w 0xe741a7835104f1 0x21344c1841d077a 0x107448289670c1e 0xd1425285b50162))) (q (q (w 0x73404e87330e62 0x73c1ab40b18e82 0x12a43f4844509b6 0xdcc242835f09ca) (w 0x8340fe42798a2a 0x11942e682e7068b 0x10344af844085cf 0x2652173c2e7090a)) (q (w 0xe74173841108b6 0x9e425f85070a12 0x1a9439889830a2a 0x1ccc3a081cd089a) (w 0x9e60588743013a 0xaec24489390dcd 0x1d0c13c841d120a 0x27439987310162))))) (q (q (q (q (w 0x1d040e6844d0d4a 0x1d40b4409d9336 0x1b1434080e1024a 0x24b40c481910d4a) (w 0x2c63ff872b0dce 0x5f40b889890e55 0x13741bb84d8839b 0xf6c1d788d484f3)) (q (w 0xdac22242e78976 0x1454206843e869b 0xdce2b585c886af 0xe9e07480df1099) (w 0x10a21b9c37311a9 0x12ca1ebc4670186 0x2421343df91e6 0x23cc25a44498742))) (q (q (w 0xd441ba893c8947 0x17a640389928ba3 0x1cd2308c351127d 0x12d204ec09d0bd2) (w 0x2744cd45e98ba2 0xd3c272871a813b 0x1cec27287f88c2b 0x185e29d85370e72)) (q (w 0x43c08880b301a9 0x14c430b873c8c3f 0x1b1424188e08c2f 0x138c3ff872b0312) (w 0x121c24183548c5f 0x143c1dd88ea8c8f 0x3c41a646498a0e 0x243c1bb88e08cbf)))) (q (q (q (w 0x25742228391073a 0x262c072862708ce 0x1b9c49680b10d4a 0xf0a313c09d077e) (w 0x189c4cd809d0c5e 0x16c2313c7350e62 0x84c412862f83aa 0x138c2e685550b1a)) (q (w 0x266c33fc5151146 0x1b12383c3c3013a 0x189c38384890c12 0x18264c187330e6a) (w 0x136426b80230389 0x19bc21888e08c4f 0xa94313472989c6 0xa9626c896f0b62))) (q (q (w 0x154c0ea81170809 0x118428081178aaa 0x1ca41a883530b1e 0xa9433788e10b62) (w 0x14c439c873d09c6 0x1cde04e83bf0a76 0xd52446c5170a0d 0x20ac222489789da)) (q (w 0x1cde39b873291d7 0x147c482c04703f9 0x135a487c5070a1e 0x13a40af493189d2) (w 0x24fe07a834c82bf 0x138c337843511c1 0x24161768904928f 0x25261a884ed11c1)))))) (q (q (q (q (q (w 0x16b24a6c8dd0999 0xb3408880cd0b32 0x1cac2418647005a 0x5f436286810d4a) (w 0x2740b8817b02ee 0x1ccc30487370e6a 0x25660ea88248e6f 0x17321ebc3d708c1)) (q (w 0xd524afc51d10be 0x241428749678a36 0x16c2482c46712be 0x1c1c39b495f859a) (w 0x1c1c24489388e0f 0x182439a87330e6e 0x1c1e09484648c13 0x2382304c6091305))) (q (q (w 0x182239bc35106f6 0x1cdc25a49398962 0x1ccc49c847b07c2 0x1ccc40f809d0c12) (w 0x1464412447b8c12 0x16c42c78117059e 0x138c337894911c2 0x14ec29887390e7a)) (q (w 0x138c4704609877e 0x182439c873d06a6 0x1cd44a8853b0a62 0xa2c2cc4609813a) (w 0x207e18c85cc8e7b 0x93447d49398a3a 0xed408b882507fe 0x154c2d8858d03aa)))) (q (q (q (w 0x19fc271866f0aaa 0x27439a83bf0a2a 0x155208bc6091336 0x182628a84ef0c5e) (w 0xf0a317c02b021d 0x82c12c4117822e 0xd441a983e084b3 0x14ec298883e8787)) (q (w 0x19fe47987f887c3 0x11ec22785e91325 0x209208bc1170e62 0x260a23dc3170632) (w 0x25bc3134117822e 0x23ee127855c907f 0xa0c23d89731049 0x25ae1da83549293))) (q (q (w 0x209446d82c7129d 0x253e415844291b7 0x1ce439d84bb0549 0x45c29d853707c2) (w 0x15c052409d813a 0x156c28c8958822f 0xc2c24d42a58aa6 0x25662bf87df0b92)) (q (w 0x25244b8c5230b91 0x1fdc2b948db91b6 0x12ec0af47f78ae2 0x2526152871a82bf) (w 0x206425f888d0f99 0xd4c1eb4973871a 0x1ce24c1c9030c92 0x1cec29a885709c6))))) (q (q (q (q (w 0x262e1b284d69313 0x7f24c6c38d06a9 0xc8402189938422 0x12fc395850f0a0e) (w 0x265e1e888191252 0xd9c1aa84b91099 0xe6c1d3844506b2 0x25cc49689970d4a)) (q (w 0x265e04e872f1312 0x59c1d380ef01ed 0x11141e984150032 0x17fc308836506aa) (w 0xd9c3f0844481df 0x213420a894e874f 0x17fc4a487cc8fc3 0x23842c7843106a6))) (q (q (w 0x1cbc4cb85a90b62 0x162c27b48e1813a 0x141c28d851506aa 0xf3440c8359097e) (w 0x162c48681fc9293 0x13b428483550416 0x1f343fc85150ab2 0x25241cd80ef097e)) (q (w 0x262c39c40ef92e6 0x1cec26089890a6a 0x1cbc47080ef121b 0xf52077c44f013a) (w 0x242c46d48e180e6 0xe1426e48db8b5a 0xd944c584eb088a 0x1e4039884c870b)))) (q (q (q (w 0xf541cd882a9293 0x105433784091292 0xd9449e84450862 0x113e22787350bfe) (w 0x1f3404e897b0e5d 0x27439780ef089e 0x274397890d0e6a 0x113e28e85c881df)) (q (w 0x24ea077c0ef0e61 0xe5c1ea894902ce 0x254249dc09d0e5e 0x111449d84c1070a) (w 0x1cc42ff8365083e 0x1f6a1c2c09d0e5e 0x1cd24a7c4350862 0xe160778733070a))) (q (q (w 0x7f420f82ed08d1 0xe9c1e88043109a 0xd5421a895c92a3 0xedc43087371266) (w 0x16fc1bd85a892bb 0x25444ae8905090a 0xe5c283850f0422 0x2743978731121a)) (q (w 0x263c1aa49058e66 0x12fc482490d890a 0xf4a077c0ef070a 0xd9440c83a71282) (w 0x24161cb8982870b 0x11124aec64708cd 0x17fc1b28385017e 0x2743978731070b))))))))) (q (q (q (q (q (q (q (q (w 0x167c2a285b692e7 0x260449149838af6 0x25241ea83830a02 0x10242178415096e) (w 0x1844205893d0cda 0x1cfc3a085ff06ca 0x1cbc4b987310e66 0x26063e680ef013a)) (q (w 0x19c42db83ab12ad 0x65c2b189230caa 0x15042f386450bd6 0x10c445187430af6) (w 0x17fc49e840b085e 0x1cbc27e84c906ca 0x150c39f8733013a 0xd441ac893c8757))) (q (q (w 0x13f602183d08993 0x1f842a0c39b0a1e 0xe9c469851706aa 0x25ec25f809d0e5e) (w 0x1cbc3a083ab0992 0x1cd44c08731013a 0x107c49d43ab81de 0x1cbc1b285ff088a)) (q (w 0x150e3e684c9813a 0x18cc41086611305 0x1cc2255c4ab0c62 0x150e1d587350a86) (w 0x2542264c4c90e69 0x143c28c897b072e 0x1cd426484bf0a0e 0x27439783ab072e)))) (q (q (q (w 0x1cba1d5c7310a86 0x2232264c09d070a 0x30c22f4543871a 0xe5c3ed846708bf) (w 0x1a0443987348ac7 0x3bc1b2866d07e6 0x13044c584c906f6 0x3be04e872f0756)) (q (w 0x16ea264c0cb018d 0x3bc39845e78af6 0xf341cc88ea81df 0x18c629a87388bd7) (w 0xeac07786338e76 0xeae1a8849a81df 0x15242db88750b3d 0x12ae2bd84ab0a8e))) (q (q (w 0x12242a3c3150b95 0xd641de45498d8a 0xef420d83548b6f 0x19161b4835b109a) (w 0x1ce6190832d125d 0xf9c1f6872106a9 0x1f8643983850d02 0x56c0b885490669)) (q (w 0x1b1424487068a93 0x1f421186e702e2 0x1f8439848759292 0xf423f0c09d0e5e) (w 0x16042b8488d8736 0x10fa491c41311d7 0x1f843e645b78b6e 0xf323f0c0ef0e6a))))) (q (q (q (q (w 0xf9444a492f871a 0x17fc2b5898a912b 0x1c6a49dc4e30cde 0x25461aa83eb09da) (w 0x14341f283a7068d 0x108420982ab06aa 0xfac46542ab8b6e 0x232e2108442868f)) (q (w 0x255e03989491056 0xe3c41588cb1099 0xa92415c95707a2 0xa962d485b10b06) (w 0x2134276839b0555 0x16dc21083a7054a 0xa962db8413112a 0xe9c439882b0d01))) (q (q (w 0x2542415c09d0e5e 0x12f441589519246 0x1cbc3a0893b054a 0xf944a8482b813a) (w 0x24ec15284bd1056 0x1cc43a0809d0e5e 0xa963f080ef0e6a 0x236a415c1d50ab5)) (q (w 0x1cd43a082a50afe 0x1372152c7e101de 0xef23a0c84d0036 0x225246dc3550826) (w 0xe162ff83850826 0xaae155838d11b5 0xe9c1e989410799 0x108415583eb06b2)))) (q (q (q (w 0xec427042ab8b6e 0xfcc4ab88d307a2 0xe142ce88730d02 0xe1604e872f0556) (w 0xfac1ac87c70e11 0x1cbc1558385069e 0x1d041e942ab813a 0x15041aa86450836)) (q (w 0xe161de84bb0a86 0x24621dec27d04e1 0x18940b044e189ce 0x1cc22dbc11f08ae) (w 0x1f8407787350556 0x4341aa42ab854a 0x234a312c521097a 0x22a21c2c515070a))) (q (q (w 0x19161e989490842 0x19141b2862511a5 0x1a0439883f3070a 0x167449688730d4a) (w 0x12a21c2c09d0e5e 0x1c2412b859d8a2a 0xf4c49488750e56 0x1cc2312c3eb069e)) (q (w 0x21cc340862506b2 0x1f8415282ab070a 0x3bc39a809d0e5e 0xa961d788dc81df) (w 0x240a155c4e90b51 0x641a684bf121e 0x155c097836707aa 0xf521c2c39708ce)))))) (q (q (q (q (q (w 0x1024426894906d2 0xf5c25f80c3025a 0x1f6c1cb890508ce 0x108c38343d78ac6) (w 0x111405f85fe8aaf 0xb3c2d8462586ca 0x24c23a0c4eb0c8b 0xedc1aa47db86b6)) (q (w 0x207422f84608fc3 0xd942f5445f8716 0x3bc23687330e62 0x17ae04e872f0e6a) (w 0x10661aa84190e0d 0xf5a2f5c5eb0e85 0x18ca1c2c857070a 0x1ccc23585630bd6))) (q (q (w 0x1cd4077874308da 0xe121ebc09d0e5e 0x21cc34083d707e6 0x1ccc235809d0e5e) (w 0x1d0c23b86c508da 0x1c8a1c2c73501de 0x17ae1e883d30732 0xf1442687e90e61)) (q (w 0xd5420b84611086 0x1a9434083e707da 0x1b141c28557125a 0x1ccc04e872f08ee) (w 0x11ac39a874308da 0x1cd443983d701de 0x564027813e870b 0x1cac067831502a6)))) (q (q (q (w 0x56c0bb817d0d4a 0x1cc41b2861287af 0x1ce435283d70dce 0xfb41aa846b125a) (w 0x11bc362897307ce 0x1cd41c280ef0e66 0x5a21ebc09d0e5e 0x12e439846338242)) (q (w 0xd541eb892d0d4a 0x1cd44b983e707da 0x1cd4495809d0e5e 0x29c0eb847a87af) (w 0x13c0aa847b8152 0x11ec2e647079186 0x12e41aa83b10766 0x1cc41ac8367109a))) (q (q (w 0x11ee1e883d30e0e 0x2ec383c0950211 0x1b9c18a81cd02b2 0x252403e872b0192) (w 0xf5c3e641cd9252 0x24b423d86a487af 0x11bc36283d707e6 0x3bc23583850e66)) (q (w 0x73439a809d0e5e 0x1b14235809d0e5e 0x1a94077873308de 0x1a0439a8385125a) (w 0x17aa0e6c73510e6 0xf5e1e9835b0832 0x3bc235856310ad 0x10660e6809d0e5e))))) (q (q (q (q (w 0x5644a7821d0a4d 0x1ffc18a85610a92 0x1a941aa80cf12aa 0xe64426447b925a) (w 0x5a4058846701ba 0x1cac19a817d024a 0x10641f383ed08f6 0x24b4352873912aa)) (q (w 0xe140e6809d0e5e 0x2c639a80ef08d6 0x1cac09480c9130d 0x2c420cc9291292) (w 0x1a941c280ef08d6 0x1cbc39a81cd125a 0x1cd430e86c5013a 0x1cec1eb86308163))) (q (q (w 0xf5e04e872f0ac6 0x1b1449684190d49 0xfcc22f83d70c3a 0x1b1404e872f0162) (w 0x11ac1c281cd0c3a 0x1cd4495873501de 0x3be186814e8163 0x10fa0e6c80d05bd)) (q (w 0xf0c4a2438586b2 0x276058809d0e5e 0x172a058c81b0961 0x17cc47943c38b0e) (w 0x106616585b087af 0x19b222fc11908a9 0x2fc0cc447b8976 0xd9c2224549803e)))) (q (q (q (w 0x158e090870a8ac3 0x158a2f5c4bb0a1d 0x47400045638246 0x12341aa411b8236) (w 0xfe441e411d8922 0x34005870a8be7 0x18c60be87468c3b 0x1ba4336c17b0d05)) (q (w 0x1876003861c8d03 0x1ba2391c1790dd1 0x18c43a6473382fa 0x20c1ea46318dd2) (w 0x1a0c39187468e6b 0x1ce61d683a48e47 0x29c05481d71235 0xc44186861c8e77))) (q (q (w 0x55405a81588e87 0x77c1bf8010816b 0x85c2e64011815a 0x74c0e3481d8426) (w 0x1e4039870a838f 0xf6c25d88ee907b 0x99c2c185729087 0x21ce1098558909b)) (q (w 0x17243ac3bb11a5 0x22a60a881530432 0x236e16182c90c39 0x23be36a816f0ded) (w 0x240e1b3807907a5 0x1112482c2610ac9 0x214a487c43f0a92 0x1c62429c1a9047e))))))) (q (q (q (q (q (q (w 0x2f40ce492981e2 0x119c217896a9257 0xa04138492d88d2 0x24ee2bb85711263) (w 0x15da39cc73907a5 0xa042bb4941883a 0x15da4a8c41d0ae2 0x254620e895104e2)) (q (w 0x7124aac0f10ac1 0x255e26b84dd03a6 0x5a24b5c3650889 0x61436a49738246) (w 0x324085497b8d22 0x1a460c586909303 0x218a444c1331111 0xd7c4ab4085810a))) (q (q (w 0x228645082dc9307 0x141a4c3c3bb0a55 0x1a8a4c4c50f1326 0x13724c7c6af01da) (w 0x62431d499386ca 0x26661ba892c932f 0xd524cdc3d507a2 0xd944ab499d86be)) (q (w 0x17241dd849a933f 0x98414b49a18b96 0x26961bb84449347 0x13724d3c5c30e79) (w 0x262200dc01b003a 0x2407c49a98796 0x10bc21440f98006 0xd761ae88b48853)))) (q (q (q (w 0x4ea45ac4e309b1 0x12c425a89ab891a 0x26be1d783d0935b 0x199c28e83090b91) (w 0x16b4485863504f6 0x15fc2b98571018a 0x14241d8850e9363 0x19c036867c9367)) (q (w 0x1bc4032868a80cf 0x60c365406780ce 0x1bc40be8764936b 0x5ec34349b78f0e) (w 0x14224dcc76b0dda 0xdb44ab49bb8a32 0x4224dec3a10006 0xda426e8549002a))) (q (q (w 0xb444de839b033a 0x105c219832b0642 0x26ec27b83551246 0x18d40f8850f1366) (w 0x242c2d6827b0cce 0xb462b98571018a 0x26f605687ed1371 0xb44274832b0f99)) (q (w 0x199c31a81f11376 0x16a448585ad04f6 0xb462b98571018a 0x18b22d7c37b0b5d) (w 0x1c324dfc00b000e 0x18ea4e0c00b000e 0x27024e1c00f030e 0x10bc21549c1801a))))) (q (q (q (q (w 0x2c30549c588ba 0x1bda4e3c00d000e 0x3438749c98322 0x1fca4e5c0070016) (w 0x1a1a3f9c5730dca 0xb4a4e6c6cb030e 0x7460e8827b0542 0x13724e7c27906d9)) (q (w 0x12ec26c49d18976 0x2756217842693a7 0x42245cc8b90b2d 0x22e42ca49d78052) (w 0x11b423786e08b2b 0x1b7c226869e88df 0x22e6479855a889b 0x1eb24ecc5150aa9))) (q (q (w 0x1b4e23786d308ee 0x1eb634e857b0d31 0x276e25888f50941 0x17a4eec57f0b91) (w 0x277e05280ab0772 0x2162293c3bb0a4d 0xd4425048598af2 0x1b4c42e49e1869e)) (q (w 0x172429385ca8da7 0x1dc038860a8a4f 0xfdc1fe835490bb 0xdec2a6840287ef) (w 0x8444e349e3876e 0x206c242849a93cb 0x279e21a8301076a 0x119a4f4c1ed1375)))) (q (q (q (w 0x27b61ce89eb825a 0xcbc4f7c5330dcd 0x27ce0ea855493e3 0x27d603980790c15) (w 0x21424fbc6c30959 0x13c426c84d706ea 0x93c12a89c693f3 0x27f6016810893f7)) (q (w 0x18561a888f30c29 0x17324ffc6e506a9 0x1bda4f3c5c913ce 0x138c2aa4a018312) (w 0x1bdc12688ae9407 0x12a41ff867d07f6 0x61433e48af8a46 0x1bb418c8a058d82))) (q (q (w 0x148c45789e70626 0x281c2008a00940f 0xc6418986c10dda 0x22be29188af13ce) (w 0x2806350818f0dd9 0x1bb2503c18f0d41 0x6343504a098642 0x224e44986a09417)) (q (w 0xd52506c38708ad 0x141b74a0f87fe 0x16b2508c42b127a 0x14041688573053e) (w 0x12ec4ba82d09427 0xf6c02582e492eb 0x27c437f4a159066 0x285e23686f493e3)))))) (q (q (q (q (q (w 0x9c450cc0091311 0x271c50dc1bb0372 0x15c42bb858312a6 0x286c26c4a1d8976) (w 0x8444a989c709ce 0x12ec1ed850f1086 0x86c0ab86c09437 0x1444295871d043a)) (q (w 0xd9437941578e0a 0x287e221836c8e3b 0x271c0fe81b904f2 0x2886025871d0976) (w 0x7b43138377143d 0x9b405e8a210352 0x12ec00280c504d2 0xdac3794a218e3a))) (q (q (w 0x12c510860b1447 0x288451187f09443 0x142134a218096 0x10843054a2386da) (w 0xe445114a2586d6 0x108c3054a2386aa 0x288c1a7836311aa 0x28842bb86e5144a)) (q (w 0x1c7425d85050096 0x108c1ce860a9443 0x145441144238892 0xd7c1b1842312ca) (w 0x26cc284871d06a2 0x287a224c4bb1442 0x13ea50fc005017a 0x6f431181a91376)))) (q (q (q (w 0x161450f860b06d6 0xe7420b85710b12 0xd5437285090e3a 0x12ec51089b30892) (w 0xcac1358626943f 0x26ec27d81570dd6 0x1b943618509138e 0x55e25d89b306aa)) (q (w 0x6e4135c53f0dcd 0x6a429584e709b2 0x15c42c4843902ae 0x1241b68413021a) (w 0x287c37a83a10006 0x14244d9844906aa 0x1bc425d83831442 0x162450d41578e3a))) (q (q (w 0x1b94209810d0ae2 0x9aa224c4bb06a6 0x143c38e86f103f2 0x2592135c4bb02ae) (w 0xdac512844912ce 0x1bcc0ab83db0976 0xd7c379415784d6 0x271a0abc15704d7)) (q (w 0x143c108844992de 0xd3c1b1842307b6 0x160c2c0871d0976 0x13ac4f2436382ae) (w 0x288c31189b307b6 0x12ec512836306aa 0x55c2c185810e3a 0x13640118a1c86c7))))) (q (q (q (q (w 0xf6c10889c709d6 0x208a311c1570976 0x188c1d683b1093e 0x160438e83551366) (w 0x9ac25d81570b06 0x2894379426b86c6 0x9ae25d826b0ae2 0x7cc2848a130a1d)) (q (w 0xd8e25d815704d6 0x13a413c82a10b61 0x26cc1b1858106aa 0x98c4bb89c703e6) (w 0xd8e25d815704d6 0x13a4311c32b107d 0x9c44a989b306aa 0xc25d85810b06))) (q (q (w 0xd8c0ab826b0012 0x55c25d836305a2 0xd541af842286c7 0xc38e850f1366) (w 0xd8c372857704d6 0x7cc22444238976 0xd8c2b985830846 0x55e25d815704d6)) (q (w 0x145c135c4e506a9 0x13ec1a7884286c7 0x160c211c58706c6 0x271c13185730dca) (w 0x7e40f983db12ae 0x13740e980030096 0x11260ab87d70976 0x7f406281c10c15)))) (q (q (q (w 0x160c42685710ae6 0x182c0e081fc8e3b 0x15c42b980c504ce 0x20fc2c48422907f) (w 0x84428289c70e3a 0x1f5c25d84dd03a6 0x7f2211c44902ae 0x218a426c1bf0652)) (q (w 0x14fc37f86f1112a 0x1b9c4ab801b0a66 0x6b441f8589109a 0x12ec0ab84dd0892) (w 0x182c21086f292a7 0x161c4b289530382 0x6b438e883f0b12 0x11240ab84bb09ba))) (q (q (w 0x138c4f889568e3b 0x10c4213859b000a 0x74c38e89c703da 0x12ec0ab84dd0fae) (w 0x130e261860a907f 0x243c41f4953818a 0x166c27483550722 0x11244a985730dca)) (q (w 0x16d40f8842307b6 0x13740e9871d138e 0xe460ab87d70976 0x130c002826d12ad) (w 0x22bc2ac44c389ba 0x20fc29986fe907f 0x130c2bb83910e0a 0x82c0f681f10dce)))))))) (q (q (q (q (q (q (q (w 0x1124211871d138e 0x1f5c25d84dd03a6 0xe6c41141ed82ae 0x14cc37381c10c16) (w 0x55c26e85150dfe 0x12ec0f685090a1e 0x6fc19582708723 0x166c2b989ef035a)) (q (w 0x13740e984fb06a2 0x6b437f81570fae 0x14241c889b30a56 0x1bca1c8c4bb03da) (w 0xe4427483551246 0x7b44d981570fae 0x104c37943918976 0xd8c4e385890ae2))) (q (q (w 0x13740e983911376 0x7b428481570fae 0x9a437243918976 0x74c4dd8363138e) (w 0x14240ab87d709ba 0x108e1c884bb03da 0x11261a8858108f5 0x11244b284e906a9)) (q (w 0x9a42b889c70a3a 0x1f5c26e81d3018a 0x7b44d9850902ae 0x31621183910976) (w 0xe464e3851d0b35 0xe440d685870a55 0x15cc372835509d2 0x14244d98423018a)))) (q (q (q (w 0x1f5c26e81d303da 0x1112062c4bb02ae 0xe5c1e84157855a 0xe461bd84fa83db) (w 0x16e2211c2c10b61 0xddc26644498ca2 0xdf401844c3887e 0xc4418689c68dcf)) (q (w 0x94c12689c68e3b 0xfbc2008066907f 0x2f4154893080cf 0x1b9420984430ae2) (w 0x17be2f7861a915f 0x19f230dc3790061 0x18723f6c7ed1392 0x1c9a491c253049a))) (q (q (w 0x19b2498c7510a66 0x14cc3a8466d84ae 0x19b63a6866d12a7 0x259e12582510c39) (w 0x14324bbc47f0961 0x24c24e4c3ad076e 0xc2491c3251246 0x42c05189318026)) (q (w 0x278425084370222 0xfdc12e40a3876a 0x5ac353425d91e6 0x123423c86c70146) (w 0xc9425a825d0916 0x248c0d681ab067e 0x442051c3270dd2 0x248e016825d819a))))) (q (q (q (q (w 0x19b24a9c25712a5 0x1ba419287270146 0xc9c34040a3864e 0x5c4374466d8e9a) (w 0x1d32340c74d064e 0x1ba40bd89e58962 0x28c4f8c32713df 0xc9439389530d06)) (q (w 0xa0c0b2814e8147 0x596066825d0212 0x254e06e80e10e15 0x284e27c837f0221) (w 0x27124d3c435134d 0xc8c05149c58186 0x252603f89488147 0x236a1f0c53f07c1))) (q (q (w 0x1fb44dc42bf857e 0x236e03e89f48fdb 0x25fa071c0e312a5 0x14fc30b49538b0a) (w 0x199e00686668c2f 0xaba4bfc15b1379 0xc04842af909a 0x125431b408f811e)) (q (w 0x1ee40b886e08123 0x1b942cd85728c6f 0xc00281368b37 0x1f5c25d83dc826f) (w 0x8c26981c687bb 0x71e1b784448047 0x134e26c827909f5 0x1424283804b03f9)))) (q (q (q (w 0x12c10581fc909b 0x182a4dcc83307b6 0x179a4dec0870106 0x26cc29549f585f6) (w 0x343264a1b8a12 0x137250ec0070016 0xe6c1b849cf939e 0x15ec3d243718006)) (q (w 0x16544b84a1f8f42 0x15ec4df45958a46 0x2c006864d1026 0x340cf464d800e) (w 0x662510c0070016 0x10c42cc4a23801a 0x10cc218828e8b33 0x261e4c3850c944b))) (q (q (w 0x1b02513c0410c15 0x645134a298302 0x115442c85ba944f 0x28ae29786fa90b3) (w 0x1c04516c0c50df9 0x28c61308298945f 0x1a7a224c4490ac9 0x3c44c74a33830a)) (q (w 0x14cc2988834931f 0x245648a85ca906b 0x3400580070c9d 0x34003819a946b) (w 0x2c0038710946f 0x17042aa4a39801a 0x94c1a045c18b56 0x17242a785aa9477)))))) (q (q (q (q (q (w 0x14f429c87ba947b 0x28f651e8340947f 0x2092520c4e30c4d 0x227c51a824d0a72) (w 0x3400580070336 0xc9451e858d1442 0x28f61a0824d1476 0x14e4412c3251049)) (q (w 0x28840cd889f146a 0xc4c006800b000e 0x1702521ca3d061e 0x28f4521825309de) (w 0xb1429188248b83 0x28d429c85c10596 0xb2c16285150a46 0x14f43104a358b82))) (q (q (w 0xb2c1628007147b 0xb14165800b0b82 0xb2c162800d0b82 0xb041108a410b82) (w 0x170416282cb1442 0x170416582c5104a 0xb2e46e860e8583 0x17042aa85a712e1)) (q (w 0x28d41608313049a 0x3400387188583 0x1c4e145a78016 0x1722e0c00b001a) (w 0x20960ac81530076 0x188246ec00b001d 0x25c6005800d000e 0x156a4dfc00d137d)))) (q (q (q (w 0xddc3e349c387e6 0x29061ba87c6946b 0x1aca521c92b0885 0x66a522c6f702ea) (w 0x1262523c0df01d2 0x29260a9814f00b2 0x9ae313854304d5 0xa1c525c4e30b61)) (q (w 0x164c44a87f8949b 0x150c267892e949f 0x293c28a88b706aa 0x9aa45bc593112a) (w 0x293445b84bb0646 0x16ea135c3250356 0x208416e856708a2 0x1e2a228c6010ca6))) (q (q (w 0x96a497c53f0a72 0x24138425b83aa 0x28e2172c2e5149b 0x115a167c2c7059e) (w 0x85c05441cd839a 0x11cc30c4457843a 0xe74287447388ea 0xadc15985d4873b)) (q (w 0x293e027814e8c33 0x24163d08a1f1209 0xb6a528c07910c5 0x24d2331c5650cc6) (w 0x6c40db879b0976 0x1cc1cc83d0836f 0x16ae27185aa926b 0x24822e9c5d312c1))))) (q (q (q (q (w 0xe0c1cb8795023e 0x145c1c6850c9243 0x2586200855a871b 0x47c20588bd0f29) (w 0x21a416e85670226 0xfc425a4a538fb2 0x12c424683f694ab 0x1a343688a57896a)) (q (w 0x5f43cb817902de 0x296e3b386f314b3 0x109a52ec3f70969 0x296a52fc5770dca) (w 0x20dc42c4a5b8666 0x203c0b048219042 0xc9452d42df85be 0x97400980fa901f))) (q (q (w 0x9a413f827b0216 0x424016864684f7 0x2f405b855704ff 0x276205bc27b04e2) (w 0xdf42ad455789ce 0x12a4242483786fe 0x19740e585a090b3 0x296e09d84ac8397)) (q (w 0xcd2530c3130e29 0x3743194a63901e 0x1f41e8839b1002 0x1abc34683f314a2) (w 0x6240c781910da2 0x1e7c3ce879b0f06 0x14cc29c853d0a7e 0x1d9c40787970e62)))) (q (q (q (w 0x137c4e1480194c6 0x1e7c3fe878294c7 0x299639885330a7e 0x2002533c4010969) (w 0x166a400c80f14ca 0x12ec372857304d6 0x20b6416829684d7 0x97c130826b0f41)) (q (w 0x14cc3cf874b105a 0x14f43cd85390f3a 0x16f2534c53f0f06 0x144401a800108e6) (w 0xf6c4c4844b01b2 0x19ac49085a50532 0x1f644b686610bae 0x137c16d86070c06))) (q (q (w 0x12ec13584d904be 0x1d2c38987990ef6 0x1e7c3d288010eae 0x1e6c29c879d0a66) (w 0x1cc429f87830a7a 0x21ea000c7a3101e 0x12dc30184d90cc2 0x287c130866305b6)) (q (w 0x1d5c3a580010f42 0x1cc429e879b0f2e 0x103a000c7a3101e 0x6d400042998896) (w 0x1d5c3a58a690362 0x640787311002 0x97c4908871052d 0x103e3d2826b0bd6))))))) (q (q (q (q (q (w 0x1e54089840b1179 0x194c22888b10ace 0x9844d185f70c02 0x1e9420787a1143e) (w 0x40f182290f46 0x1e5c40087570e96 0x14e43ce85330f3e 0x14fc3c1853d0f36)) (q (w 0x2a2000c80f0e62 0x1a3401e825707e6 0x18c03285eb1312 0x17644b6822f1242) (w 0x97c16d86050c0e 0x1d5c3d284bb04d6 0x14e43ce85330f3e 0x14fc3c1853d0f36))) (q (q (w 0x364289444b8e62 0x8bc14e806900d6 0x180c31e85d90bae 0x198c16d81970c0a) (w 0x112c3d08a1f04c2 0x1d5c3a587130ef6 0x1cc429e85391002 0x9aa034c7a3101e)) (q (w 0x5ec482868d016e 0x1e54368863f032e 0x47c08a811b0caa 0xa5416d82df0c06) (w 0x1a40da822d0526 0x20043ab87130ef6 0x1e74299879f0f2e 0x1e0c29e879b0a72)))) (q (q (q (w 0x1abc40787310a7e 0x1e8c37980010572 0x23e43ca40698e96 0x97c49083970c56) (w 0x1ae3d2826b0bd6 0xe2433584750b75 0x2414130844910d2 0x65c03587a1143e)) (q (w 0x79430c863f0c96 0x1e64000806903c6 0x20043ab874b0e26 0x1e7c3d287970de6) (w 0x1e6c29c879d0a66 0x1cc429f87830a7a 0x8ba000c7a3101e 0x83c4dd40698be2))) (q (q (w 0x9ec067871502b2 0x2dc0bb86ae816f 0x6dc13c83550d86 0x1bcc3a580690362) (w 0x1e6c25d85430f2e 0x1e0c299879f0a7a 0x97c29c879d0a7e 0x115c01e81fc816f)) (q (w 0x95c1f980a90ab2 0x194116868d081e 0x1d2c13580b700c6 0x1e74299879f0f2e) (w 0x1e0c29e879b0a72 0xbec36882f10a7e 0x200437987a50002 0x2de3ab880f0e62))))) (q (q (q (q (w 0x19742d182990b41 0x190c0cb890510d2 0x1c4c3cc85d50c7e 0xbdc17c853d0a72) (w 0x298a08aca1f0f4a 0x197434685a104ae 0xa5c03485f500ca 0x287c13081150366)) (q (w 0x1d2c3ab80b70f42 0x1e7c3cb86f31002 0x1cc429f87830a66 0x19600087a3101e) (w 0x95c034c17b0d19 0x19405bc2b10682 0xbc4299879f0f2e 0x1cc440086f30002))) (q (q (w 0x2dc2074065901e 0x36406d8810816f 0x176c3298161120a 0x1c4c3bd85fb0bee) (w 0x36c15b85ce8237 0x46c14e89a301b2 0xb6416b80b70f42 0x78c115822903ce)) (q (w 0xbc417c82f700ca 0x1c4c3cc877b0002 0x20043d2874b0eae 0x14cc3cf87970de6) (w 0x14f43cd85390f3a 0x203c398853f0f06 0x248450c40018f46 0x17ec1a0896d0c6a)))) (q (q (q (w 0x97c416829705e2 0x1d5c3d2874b04d6 0x14cc3cf87971002 0x1e7425d853f0f06) (w 0x1cc429e879b0a72 0xb940354065901e 0x9ac1a082f104fa 0x20043ab80650562)) (q (w 0x1e74299879f0f2e 0x1e0c29e879b0a72 0x19640787310a7e 0x20b42fa81cb0229) (w 0x287c11382251346 0x1862035c7a104c2 0x65c2dc863f040e 0xbc452986630cd6))) (q (q (w 0x98403582b10682 0x89c03287a1143e 0x1e8c000823b044a 0x1d5c3a587130f32) (w 0x1e943cb86f31002 0x1e0c29c879d0a7a 0x640787310a7e 0x1a4032c2571385)) (w 0x1e7c3c180011076 0x1cc4299853d0a7e 0x1e5c3798801101e 0x3))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9298167937126372917406),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,8597119583838369095820),(13,127008760782983),(17,128106460790951),(50,1085495067438227601),(51,8892344068353730928655),(66,1040445877024710791),(71,927837191354318991),(72,9335146994218279608473),(78,1425454),(81,12953460790),(88,16980385992),(90,990895282651816076),(98,1094503917570736158),(113,716156463526002742),(119,7121258450306439741580),(124,963870386017198219),(134,1139544311555875029),(139,6494033123002691993736),(142,123709890822301),(155,837756402579759239),(156,981886983952629915),(157,123709286916303),(171,118210789040295),(175,9187573052624927908041),(178,6678437513345541177480),(201,80273610948643),(202,10994736874783114616842),(203,194620672491619),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,14905419600110310195234),(209,92918531571846),(210,95117554827398),(211,99515601338502),(215,1090000867430719627),(222,623993417178057513059625566343),(226,819750800968704134),(227,8486470661089399062662),(228,1035927981531652230),(230,27808651491857247890653210),(232,1116998273120755879),(245,118210789040281),(246,1058466322915647630),(251,1062978718233223343),(254,837765199746654346),(255,1053944578930204810),(260,819750800968704151),(300,7084346957107501006992),(301,8855301948225745174700),(302,828761847775830152),(312,837769598330101906),(313,1089973376620331187),(314,1089971177462849682),(315,1089973376620322962),(316,127008761258150),(319,66801231914761810890358929),(326,133605092925590),(337,837771247530205330),(338,121510196502728),(341,136905574113481),(343,571983915489858026226276548746),(349,118211594150041),(351,869296444452053046),(352,139104932995265),(357,995413728840712327),(359,9187406391946964574286),(360,9187577560622870315190),(367,18136064199188363872485390),(371,73450951463264434129682638),(384,139103053611165),(417,12175328513094859710474),(418,851282595832750218),(419,1085485721589465289),(420,127008023060630),(421,127008023134409),(422,127008022642823),(427,9335137998014275797193),(430,1085481323139809415),(433,8892398125847945208020),(440,8671005660219421343883),(441,5132051339918259620950751416254652),(450,118211594543305),(454,1085496716705767594),(456,1117024664621293736),(462,1058470171944239243),(465,8634067138824709456076),(467,118211460325511),(469,8265136760399987286172),(478,851282596369686674),(480,8966203116541158547657),(481,1139544311153000629),(491,132506252435665),(492,76171477315286115515269330),(493,1094504467595583690),(494,73450914556265487358607560),(495,132506252443860),(496,136904835448911),(507,123709286916241),(516,1080987070167130256),(518,132506990485703),(524,136904768495785),(529,136904768495799),(532,1089992620221554834),(548,37783212025555599678210098),(550,9150287705671201398812),(551,1139544861915447469),(553,1085495067505336465),(559,12765561280206010277917),(567,1134992874514653275),(573,74962367014719950362837190),(578,139103053766856),(590,1135030266232520860),(591,1121528814205984976),(593,16175079636),(596,132506990485680),(597,37783396492999085485949016),(604,118211795427475),(606,15705358563),(607,16242229475),(608,16242262243),(609,1049465171444646094),(610,15101239453),(612,64383048328715367900954771),(614,1035946125889749192),(617,9150666051479267508390),(624,1085497268072095913),(633,136905573867689),(635,1121530463741853896),(638,936862535503929483),(649,14942159955973048975366),(659,9335151511563211866284),(672,1058470171206344843),(675,1139544860908855453),(676,116009685147786),(683,9335137998015349260457),(688,118211392749703),(689,6715331001493094449206),(712,1139544311555612853),(714,76473708765689468830515373),(716,1135041812513841332),(717,9298276039463032750258),(718,1139543212648112304),(723,1008905284121591904),(725,1121530463808970936),(727,1121530461661241528),(731,27808651491856696255627278),(736,6641602578040793202785),(744,1089990971021205705),(745,2271899778577775211286597128749090),(749,3514655),(750,3547451),(751,37782916774058281973399612),(753,2547999),(754,9150593972441799458873),(755,14020088512500852293692),(756,1089994819513278665),(757,1094503917571096746),(758,139104933011640),(759,2711851),(761,1139543210634641553),(764,121508719665298),(766,3547447),(767,127008023134415),(768,3416379),(772,1139547611097555113),(773,711649014735487006),(774,3547457),(775,14430126215),(776,1089998118048161993),(777,118210788843673),(778,9298244509318174744777),(779,1139525068424331343),(781,896308694488260742),(782,819754099772031030),(783,7822248248550802792584),(784,1035908187906162790),(785,9187523510829667803318),(786,127008023109779),(787,8560329705972183711912),(788,136905573802167),(790,1089951383434608754),(791,828755250437603473),(792,1008911881862365238),(793,716158662482223246),(794,837771247731761298),(795,1135030261869674527),(796,1080944184179867760),(797,702641815480746012),(800,1085496717980950733),(802,136904768299161),(803,121510733349021),(804,9298240006267967611082),(806,76171477310752275358351477),(807,1053922586415644778),(808,3121523),(810,3449203),(813,11585118278274758623261),(815,127008022716551),(816,3449209),(819,98968060395688),(820,1085489020191482032),(822,1008912431618064438),(823,136905574195431),(825,7121294487350735511691),(827,136355885326525),(831,9335137998015416770772),(832,1008912431617327133),(840,1008885487811174425),(849,684627416971264024),(865,133605831188693),(873,1135030266030686301),(882,133605831123122),(883,941344690761965702),(899,5645379307872820781197),(900,8634058125577939419334),(901,819735405792378934),(902,837749804301860922),(903,864771402066083904),(904,927821796849270862),(907,981864992377716826),(908,1008886590141939808),(909,9298244509318241714380),(910,7121294485151041167390),(911,8117274542246028501131),(912,1094501717474189519),(913,864791194617643062),(914,1135006073687965820),(916,9298280542513911357651),(921,819742000110116918),(922,932356186829086859),(923,1135044011537080521),(924,70730204160228680669446282),(925,7674741834561635860620),(926,1135041812513849533),(928,136904701190297),(929,7121294492848293650486),(982,9298248963432396005392),(995,133605361377478),(996,15436726385),(997,113813011112078),(998,16108011694),(999,1080950779504500801),(1000,1035914782559707201),(1001,1116979577060335681),(1002,6420237140058287759494),(1003,1094503917638443206),(1005,1121523315976560841),(1006,1053925882802741313),(1007,1139547611231781084),(1008,130306356682952),(1009,116562259992721),(1010,954876934080757899),(1011,9039999100585275711690),(1012,118210788794503),(1013,16108011627),(1014,123158188507280),(1015,932354533937168400),(1016,1094477525801844870),(1017,9298276039463032791218),(1018,118211527385238),(1019,9003105606939157643476),(1020,1139543212648366288),(1021,7490080713748104462364),(1022,16175079631),(1023,12952387614),(1024,117660630597814),(1025,968361341327933576),(1026,7674750867052342616200),(1027,16175079625),(1028,114363102478471),(1029,3383643),(1030,2842939),(1031,1753263),(1033,1134987379708313724),(1034,123709890977999),(1035,16980385999),(1036,1040449725382910154),(1037,139103322218696),(1038,139102986313901),(1039,1139540462862180509),(1040,1032515441575152628765896966170),(1041,131955221053470),(1042,66498447197157976588845200),(1043,120410952876179),(1044,7084265876919165763648),(1045,1085495067505270953),(1047,18136064257745605194104854),(1048,1139547611231699122),(1049,1094504467595583658),(1050,716155913233113112),(1051,132504641470601),(1052,139104933011688),(1054,7637771781922016583734),(1055,8892199937224012447774),(1056,62871780463815627174445190),(1057,76171292834334579537576138),(1058,131957100101662),(1059,126457662914590),(1060,128656686170142),(1061,113262583988288),(1062,8707921672960638042284),(1063,118211795402899),(1064,132505111175335),(1065,9150670557827942441133),(1066,16108044391),(1067,16108044462),(1068,9335137998564434337968),(1069,128657894260832),(1070,6457072074813548388382),(1071,129206173802669),(1072,1135039063399211180),(1073,1040445877024571527),(1074,94905289007684416478355482),(1075,792727552393306248),(1076,3383667),(1077,9298244509318241452204),(1078,1116998273120780461),(1079,7084382987553988771984),(1081,1085497266528559277),(1082,74962293182699961126068424),(1083,37783396497499936804012088),(1084,3121463),(1086,1008885487810895901),(1087,3121467),(1088,9298275992726473170974),(1089,3088755),(1090,936862532081139847),(1091,13651153631026661179442),(1092,8265127720761850642528),(1093,9150422825756194070571),(1094,1058460275534053515),(1095,927847086824366158),(1096,1008889885857407005),(1097,711654513232846878),(1098,132505379938511),(1099,1121528814004502732),(1100,129207784136843),(1101,1058466322848465038),(1102,129207784038539),(1103,1139543212648317098),(1104,18136064262251954405949466),(1105,1139544862318485724),(1106,7084261359569871495198),(1107,1008892084880662553),(1108,66498447057536491931697290),(1109,711654512695975966),(1110,1008893187614048281),(1111,1094498968695120058),(1112,11585073225236054728730),(1113,7121204400513036157064),(1114,1121528813870399654),(1115,614092315121309640780655788239),(1116,1085495068646342832),(1117,132506252443855),(1119,1094495120404332698),(1120,1040449725315760270),(1121,114363102093451),(1122,968390482010407111),(1123,123709890977992),(1124,7674768884196946591880),(1125,133605092409491),(1126,8560154010057016500288),(1127,128108205932745),(1128,15101239507),(1129,9150670557827942711496),(1130,8707921672962785788108),(1131,986406529518493846),(1132,123709823754443),(1133,932325396946477086),(1134,54408008319304680359378960),(1135,8154429270512010625174),(1136,932356186828841099),(1137,118207903088787),(1138,15101141191),(1139,123709488251081),(1140,7084382990303103352984),(1141,1121529913046376658),(1142,1135043461982617789),(1143,1008893188419354689),(1144,123709488275606),(1145,132506252378321),(1146,1843405),(1147,15638208713),(1149,8892393620597372199057),(1150,932353984919879819),(1151,932353985188380811),(1152,133605361377430),(1153,968388282986668167),(1155,1058466322915647686),(1156,1013430326775750810),(1157,16712106153),(1158,9335174027361318961352),(1159,118210788909194),(1160,127007620407462),(1161,1099011915513651410),(1162,139104597278893),(1163,1135037413930541228),(1164,1085497268139204777),(1165,109412682498185),(1166,1121528813870252208),(1167,702645114417438744),(1169,7416419879479015579793),(1170,900821639964467334),(1171,936862535235395729),(1172,67707778714526292569571424),(1173,98416425255046),(1174,986403230916870298),(1175,15705161775),(1176,900812294585450633),(1177,1121530463809020113),(1178,986402681496150155),(1179,1085494518957400233),(1180,1139539913106366621),(1181,8966135548799832473746),(1182,1089990971021230278),(1183,127008022913159),(1184,1094498968963571890),(1185,6789090952341408063623),(1186,15101231311),(1187,9298280542513911357661),(1188,932325396946477102),(1189,1085473625686343825),(1190,8486497687635368706248),(1191,1103511116020621519),(1192,73450582456316567458594962),(1193,1139544312226996437),(1194,118211392823431),(1195,8523413684433464967302),(1196,5132066197314388150353245138157755),(1197,932356186828890247),(1198,986399382491603098),(1199,136904768495769),(1200,1085495068646047889),(1201,7674534665130284777607),(1202,9298276039463033012434),(1203,7121262966551994310710),(1204,130307229122760),(1205,127008023109782),(1206,3514715),(1207,136904701657257),(1208,1035926881885814886),(1209,716158662482182283),(1210,9187577560622870356153),(1211,15101288605),(1212,1121529913046130869),(1213,1008892088102420545),(1214,1139544312227045589),(1215,67707520608741791831752735),(1216,828748653367836819),(1217,69823804979450584575099014),(1218,8670983144970466771151),(1219,76171182131344440615600298),(1220,8670987639222433071242),(1221,1044962122311327951),(1222,1058462474557808840),(1223,7932816107608877383704),(1224,14429634643),(1225,1040455773166624934),(1226,9335169527061367455956),(1227,5756041752418271895617),(1228,986403230916862106),(1229,986402131404865678),(1230,1040449725651321031),(1231,69823804979453883109982342),(1232,76473561110659443088392348),(1233,11437499272096421175334),(1234,128107534688406),(1235,134706416558269),(1236,581900130410785320858819879050),(1237,1013431426220679325),(1238,15101190301),(1239,995409880751382670),(1240,9335174031210683580598),(1241,129207784546474),(1242,864776896872185881),(1243,1008919579114848334),(1244,73450951463264431780536494),(1246,7637740263321761865758),(1247,1089970077414260850),(1248,837768498281513018),(1249,1085495067438088337),(1250,133055739748507),(1251,810742502202261534),(1252,129206643695786),(1253,864790096045736000),(1254,864776900026572864),(1255,8523413693231168536710),(1256,1094503917571063974),(1257,1094503917638443174),(1258,995415378779332754),(1259,905307647808536711),(1260,1139543212648366256),(1261,1135030815786959004),(1262,1139547611231781052),(1263,53199082445646305766228104),(1264,1135028616763613340),(1265,1067481219825541326),(1266,120958493655094),(1267,1139540462124204220),(1268,1085496717980590253),(1269,990912328102027403),(1270,1058466873409249419),(1271,990891984183279633),(1272,990898033107845137),(1273,1085497268139139241),(1274,114852565094406981989916701),(1275,1094498969366208720),(1276,1085494518957547689),(1277,8892141388778314014750),(1278,905307647808536721),(1279,1094498967956816050),(1280,864778000075071518),(1281,1121528814205984944),(1282,711654512695713822),(1283,711652310518341662),(1284,102814940921886),(1285,711652310518054929),(1286,12765628834750780792858),(1287,1085484072456257681),(1288,599232500292500700848365093064),(1289,74961998034774438123348116),(1290,73450951463264431981879470),(1291,8043492053604476100638),(1293,9298240006267967209642),(1294,1116991675178483832),(1296,124806650757288),(1297,6641602578041531351174),(1298,7859263338288086687922),(1299,5829869268257387700254),(1300,711654507393826841),(1301,126454441320478),(1302,1094501713648107550),(1303,1040418382992457758),(1304,11437499272096421175318),(1305,702645109115781137),(1306,1094502817254269129),(1307,810742502403670154),(1308,927840490828922958),(1309,1085473625686343849),(1310,1035908187906162735),(1311,15705358383),(1312,1094495120404390089),(1313,968389380619190406),(1314,1008893188150919233),(1315,968367938397724810),(1316,5111721883152100232445456947511441),(1317,136905372786872),(1318,837769598330101899),(1319,6936682921528617214091),(1320,1040445877024596103),(1322,15101190289),(1323,15100780689),(1324,14361829407),(1325,123709823811791),(1326,15101231249),(1327,8966135553199758000274),(1328,9335016377732847534248),(1330,15101247662),(1331,16175079569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a615b81b3052d 0xc9c4078a650001 0x285437240019002 0x1564254889513ce) (w 0x1e0c28a84bb1372 0x14e429f879f0f3a 0x440787310a66 0x2de2c5889480d7)) (q (w 0x298206cc4bb1361 0x10d445b40db861e 0x138406d85cd0b92 0x1e7c3ce87830a2a) (w 0x14cc29c853f00d6 0x2004000880f0e62 0x65c2be856480d7 0x1e6a06dc63d0342))) (q (q (w 0x203c398853d00d6 0x456155835480d7 0x1e7c40785330e61 0x2004000806b0582) (w 0x1ae28a85588003 0x206a08dc4930961 0xdec40d4197900e 0x201c05841a1896a)) (q (w 0x1bcc19880008367 0x72e25d89ce836f 0x143c44e80471335 0x82c10b850c83c7) (w 0x156c292889683cb 0xfe450741e78ab2 0x2a20f3c1e7040f 0xa0c2e4420f80ae)))) (q (q (q (w 0x19044864225850e 0x8ae25d8590844f 0x8be27283ff0ab5 0x6de3b38a59036d) (w 0x972135c48d0945 0x15c0ac427b857a 0xa4e1fe84b4850f 0xa563f588550f75)) (q (w 0x28aa14bc4e71385 0xa6642286ff018a 0x1432155c46d0b75 0x31442342bd8a3e) (w 0x15bc16840c59092 0x84c50142d78ada 0x7c415e42d98436 0xaf629f878683e3))) (q (q (w 0xb9629b852d0f19 0x1e2217bc37f0061 0x1f3217cc53f0a7a 0x28da1c4c4ef09d6) (w 0xb1c2d643fd8016 0x14543b7440f8b1a 0x112e29985390ee2 0x14e437f85150df9)) (q (w 0x14cc3c644518a66 0x285c38244578a7e 0x128e51786fa88e7 0x4663c281190d9d) (w 0x552107c24f041d 0xac05244eb80ae 0x1c00688dc8a3f 0x150e14086668a4b))))) (q (q (q (q (w 0x15b63e684bb10ad 0x13aa2b7c05902a1 0xb4056457d8632 0x169621a81528b23) (w 0x120c2e7c0cf02a1 0x175e06681068bab 0x1766066831702a5 0x17c609681290e21)) (q (w 0x27722fac88b0f81 0x42a2fdc51d0632 0x95414b4605819a 0x4ac0938718852f) (w 0x18f602780a68c33 0x19ea31fc02b020d 0x422320c1890322 0xad43c84643886e))) (q (q (w 0x33c088464b8e92 0x1c006863a8ca7 0x3431c46638016 0x21aa346c00b000e) (w 0x542357c5550436 0x1b2a10cc31d0432 0x82c1fe471382e2 0x1cc618985948e2b)) (q (w 0x1d5e37881710d9d 0x1e5636481710dd5 0x1e5e37e81710db1 0x1e66189830f1441) (w 0x1e6e0b8817b0cf5 0x1c123cec1c509a5 0x1e6c45546378c6e 0x1bdc43e86d48f37)))) (q (q (q (w 0x5ec34547a38f36 0x5dc35547a58de2 0x5f450347d982fa 0x2c00387168fd7) (w 0x5c434f4801801a 0x1382407c89302ee 0x95c34648118a2a 0x5ec505482d8496)) (q (w 0x19f40bb86789077 0x92c1a0483b9076 0x21ae18689be90ab 0x21c6188830d1001) (w 0x2132398c1ad0e61 0xebc026487b8a2a 0x2156188885490fb 0x118a339c3110ce5))) (q (q (w 0xe6c470488b825a 0x225e0fd850e9127 0x22ae00580071445 0xd52227c313089d) (w 0x19cc1a048b78702 0x23760b886da917b 0x26f2470c0c9020d 0x58c51340898112)) (q (w 0x23e6072898e82c7 0x1cc2416c2511059 0x6b42ca47318582 0x131e26385d28b2b) (w 0x79a0b1c0bb02c5 0x8441fe41e7849e 0x24160b9867a8ba7 0x1b82486c91f0d41)))))) (q (q (q (q (q (w 0x1b6a48fc70502d6 0x169a490c6ff02d6 0x11e452e498f861a 0xc341a049b98962) (w 0x24340b589049377 0x1ef429d878c920b 0x14ec3c3478d8f92 0x20dc01847bd8f5e)) (q (w 0x12d437381108f93 0x20de49086b88dcf 0x1182226c44d0da9 0x23c41fb4461883a) (w 0xd2e1a5835491e3 0x243622288f51339 0x12d2238c47113e9 0x5fc33e406780ce))) (q (q (w 0x241648286c10d42 0x15ca3c4c5370f11 0x24862278a210cce 0x286a4cec2510681) (w 0x5dc37549bd8336 0x1f6450049cf8d52 0x6360c686868fb3 0x27d63a9818f0d51)) (q (w 0x280631c852f0c41 0x25723e7c7cf0ee1 0x1cc446495d825a 0x280e0c686aa911b) (w 0x32503c3971311 0xc042be8153062e 0x282e064802b005a 0x2a389c7130dd9)))) (q (q (q (w 0x7e41ce4a0f8056 0x28562098574873b 0x1c4c0c4817d0d81 0x285e24484648e27) (w 0x182a3e8c7d10ed9 0x29a50cc70f02fa 0xd440e34a1b805a 0x12c27e41c78856)) (q (w 0x188429a864e89fb 0x71e0e38442943f 0x69c0ce889f0b35 0x234a511c19f0336) (w 0x1c241e6834f0762 0x214e28c8852944f 0x1d5242cc5c510b1 0x1eea515c75b0a76))) (q (q (w 0x22541e647898f12 0x14d429d878a8f77 0x14d437e47898f12 0x63c33c45358df6) (w 0x14f43e84a2f8322 0x28de191809d0662 0x1262529c3f31119 0x19044e64a618d86)) (q (w 0x27361978a368c83 0x158249ac3f31269 0x161450a40f581ea 0x28de02283d2942b) (w 0x15da531c28d0275 0x1a8a532c26d0842 0x10442664a6982ea 0x29b6219810894d7))))) (q (q (q (q (w 0x264a537c737080d 0xd94312890f033e 0x29c61e980450c4b 0x20641cd83a70c49) (w 0x8cc00a81c494e7 0x156c26d838110a2 0xa94324423389ca 0x13da53ac6c312ca)) (q (w 0x4ec21784350bfe 0x19e253bc3ef07d2 0x1a7a53cc181030a 0x29e653c867b0316) (w 0xe8e1a984170745 0x105e0c0818b0cf5 0x232a53dc08102d1 0x6944de4a7d81da))) (q (q (w 0x29fe1b08440937b 0x15ca4dec19f1379 0x23a62d6890b11d2 0x12c2540c5010799) (w 0xdd421f4a83823a 0xe8e46383a2950b 0x2a1e26684bb1275 0x424087828501a9)) (q (w 0x2a2628a88d481ab 0x1d763aa85370eb9 0x1d92545c3af073d 0x1efa546c76f0a6e) (w 0x28ca3dfc2e50a62 0x642224417882e 0x5bc33d401d803a 0x47c22a467b82f2)))) (q (q (q (w 0x1ec43ee876e9467 0x1a2c0c887648fbb 0x1e943c34a8f8f0e 0x20ec45686b28f4b) (w 0x1ec40be876e9077 0x2a460be8768915b 0x1c14549c17d0eed 0x2a4437a4a958f72)) (q (w 0x2a5e45686fc9523 0x1bb254cc17d0dd5 0x5ae36586ab02d6 0x2a6e37e816f0db1) (w 0x27254ec1750d3d 0x2a861998a9f925e 0x12ec1dd86c30941 0x27417c8aa385ce))) (q (q (w 0x2a961358aa10666 0x2a8c266842f13b5 0x35c03382de954f 0x25b422f840b0886) (w 0x27443281e90c0e 0xbec0b78765064a 0x1bc436781190f16 0x2a6a033c7930f0a)) (q (w 0x2a9423580670a6e 0xc9454f4067951a 0x278455380670233 0xd4424c406784d6) (w 0x1a4435942df869e 0x29f454342fb945e 0xeec17382f888bf 0xcc422f842f0932))))))) (q (q (q (q (q (q (w 0xb7c16a8333013a 0x212a22fcaa100ce 0x14fc04e46918666 0x1e12517c33310cb) (w 0x1fb23d4c7a90a6e 0x126253ec06708be 0x15642ba83b5085e 0x92412f85790a22)) (q (w 0x27416e85bb0b7a 0x202c0f485dd0cd6 0xe1c50681cd0c56 0x73623588ad023e) (w 0x26da0f4ca910f4d 0x2a3417a80c5039a 0x117c0338a7d0f52 0x12ec1dd8a60839b))) (q (q (w 0xed4334425f85ce 0x1d9429d876c870f 0x211c3de817d0b77 0x117c0e6825f0cd3) (w 0x14dc45641cd80ce 0x272062c0c5136e 0xed443a47a9864a 0x21d621784cc908f)) (q (w 0x97c16f88470932 0x97c17c87a8915b 0x19c0e68a0d8232 0x19c54987b8839b) (w 0x28340e6845f0e0a 0x1efc3c5406780ce 0xb9603381cd85ca 0x192420583830bbd)))) (q (q (q (w 0x12ec28886c312ca 0x117e235878d05ce 0x1dc22efc76505ea 0x177c22f853105ea) (w 0x1e3222fc2e500ce 0x6a410445df84be 0x29d413c8325121a 0x123417384bb0a56)) (q (w 0x108413842098922 0x1e341048aa28f17 0x117c17280670646 0x82603382e50bbe) (w 0x19c3d585310f09 0x124408a42098412 0x47412f4115891a 0x824172815f1546))) (q (q (w 0x1b3a0afc0670f1a 0x15ac26b420982de 0x4741a584e906be 0x4562468491022a) (w 0xb9622288e50239 0x1e2a151c0bd0545 0x16b42b88573058a 0x744b1434b8c52)) (q (w 0x18a629c809c88bf 0x57c3e285310f25 0x5bc54e406780ce 0x1e16199809c82bf) (w 0x1e2e3ba87d30f6d 0x1eae3ec8a450ed5 0x184a0cbc19700cd 0x65c0e647bf86ea))))) (q (q (q (q (w 0x1f4e1498904832f 0x1e1a472c3610fd1 0x23bc3b54963911e 0x2f42bb48ef8e26) (w 0x3124b2c4431276 0x1ec2062caa1032e 0x37c08441978a6e 0xcc44c14a0d8192)) (q (w 0xeec086833306aa 0x260e17384bb0cbe 0x12ec1dd810d0935 0x14c43d94a4585ce) (w 0xf063c383c114c3 0x1e121d5c34f0755 0xc5c5104a7d85f2 0x214c121837311aa))) (q (q (w 0x27428a83570b3a 0x126a429c2f90f1a 0x206c2668847085e 0x126c40383aa8937) (w 0x1f5a24dc51505ce 0x12d440d837b06ea 0x19c24d878d148a 0xf043de4a87818a)) (q (w 0x19c54384930602 0xbec50143c1818a 0x7540eb82550222 0xc5c0a683191442) (w 0xd541ab859d06e6 0x125c252851511aa 0x248c3334a91892a 0x1f643eb81d303a2)))) (q (q (q (w 0x14742df85730fda 0x12ec4c1835f09ba 0x28620e8c4a505ce 0x7443c6492380e2) (w 0xf045438a910602 0x16a21e0c067018a 0x25d20d0c57f0342 0x217c18d49758afe)) (q (w 0xeac4d082a50506 0x17b42bf82d50342 0x280c3b5431b885e 0x13b43c6498385f6) (w 0x25d4261831b0602 0x15fc2d485ed018a 0x464062c0670782 0xf060b885a68637))) (q (q (w 0x255a261c24d0ab9 0xd7c13c8445003e 0x126c22b49758976 0x31418d8325013a) (w 0xd5c1aa449b80ce 0x115c1abc51506e6 0x126c24b8495062a 0x31418d8325013a)) (q (w 0x224437b431b80ce 0x10fa1b9c80f0daa 0x13a42678355085e 0x113c4ee84bd0776) (w 0xd2c1628a210f32 0x15fc2f685a91216 0x19c16a80c50636 0x31619988ee80cf)))))) (q (q (q (q (q (w 0x23ba16ac5230985 0x6043b5431b864a 0x276c24e434b8daa 0x1d4c20b86848937) (w 0x155220bc0f7065a 0x134030821d042a 0xcac17582e9011e 0x100420b82bb0eba)) (q (w 0x2f4267871b0552 0x110c21f84cd1256 0x10d436182cb0aea 0x19c24d8353085e) (w 0x18624e8a8b13c2 0x5ac0af8a290d41 0x18603081cc811f 0x126a0afc8471299))) (q (q (w 0x27840308aa310ea 0x278424e8aa70232 0x124430a835480c3 0xccc3754119891a) (w 0x5ae3a9875902fa 0xcac03380610232 0x9ac0304119953e 0x46608c8788842b)) (q (w 0xc84154c0670eb9 0x49c0cf41198232 0xdac0e084dc85d7 0xbae09582ea86d7) (w 0x5aa08cc1190399 0xc94030826b00ce 0x9ae298875e82d7 0x2194033875502d6)))) (q (q (q (w 0x7da0b5c0670eaa 0x5aa0fbc3bb075e 0x25d453a44178656 0x105c10a878d0976) (w 0x8560b583290232 0x1eba20bc119115a 0x1ccc3a6449b8fa2 0x105c2ef8118893b)) (q (w 0x5e43424215842a 0x1bac20bc4b507ee 0x14f404e44c38666 0x130e3a984c30bbf) (w 0x1d6c26183250bbd 0x18408a848d00ce 0x4ac18382ee822b 0x23541d0852b0422))) (q (q (w 0x16a421f856b0c92 0x124425a837b06ea 0x46408a811d100e 0xb5c473411580c2) (w 0x46410a811d022a 0x105c3a9411580c2 0x18419886eb091a 0x108a1bdc067022a)) (q (w 0xca41bd441791ee 0x18408e8115082e 0x1f9c27b4115842a 0xa14524437b899a) (w 0x9641fe85830b5a 0x143427782e305da 0xed41c3855303e2 0x12640fb83af0776))))) (q (q (q (q (w 0xeec10a806106f6 0x21d424c816b075e 0x46408a82df04be 0x184190816a80c3) (w 0x1d4c54c875880c3 0xccc0b786ea822b 0x1d4c364875510ca 0x46603380610926)) (q (w 0x274033853f0ea9 0x46608c816b864a 0x7c63ac81890d91 0x4640f841f78ea6) (w 0xc020f8c0670ea6 0xc020e8c06103a2 0x744030849710a6 0x4643ac82a903e2))) (q (q (w 0x4040a741d180ce 0x9661928864842b 0x27d20b5c16b03a1 0x13cc51085ed058e) (w 0x1d640fb83010bf6 0x13da0e8c9b10afe 0x97e160857f0756 0x13cc2f682c51241)) (q (w 0x3640e8825f0602 0x464154816b0afe 0x73206cc06100ce 0x466030881b100e) (w 0x5ae06c832d11dd 0x25d41aa41198232 0x2914086848f0656 0x73606c80610976)))) (q (q (q (w 0xc2433f84f11441 0x57c1ab88d5060a 0x184245848f0a2a 0x36408c81cd0f1a) (w 0x1b6c0c487b28233 0x46608c816a82bf 0x26dc0cb817d1091 0x46424980d9065a)) (q (w 0x25d417c419780c2 0xc040cb832b013a 0x466030811901b2 0x36408c832b1095) (w 0x68408cc0d90642 0x364190816b00c2 0x674095814e82d7 0x9bc4d288e50202))) (q (q (w 0x12f410e883111d2 0x13a427685ed0a4e 0x65e2bf830b0b52 0xcb40a380110fd9) (w 0x99c163825b05de 0x14742818a210656 0x17b427981971362 0x16a4276849313c6)) (q (w 0xc8418583010afe 0x125c24a849312b2 0x18406c811902d6 0xd7c0f589f481b3) (w 0x124c1808759139a 0x364030806703e2 0x18419480d880c3 0x19e05287ec80c3)))))))) (q (q (q (q (q (q (q (w 0x18606c832300c1 0x100406cc67b1409 0x21d45084119896a 0x196a0a3c061099a) (w 0x179a0b5c47110fe 0x51a0cbc2dd10fe 0x13bc20c4147918e 0xc9c0b68700833b)) (q (w 0xa7c31a41a18dba 0x14640f28558839b 0x7960b9868683a3 0x20f5c807118d) (w 0x2352000c3210646 0x18920f8c3f50a9a 0x12d43da421d803a 0x12c4217890c84bf))) (q (q (w 0xa7e027815084cf 0x1dca154c47d0ba1 0xc9c3b942c5864a 0x3ac133844285c7) (w 0xbb603983d284cf 0x21ca182c21b02a9 0x162c33743578a46 0x127c10b891c86f7)) (q (w 0x1f429f878e842f 0xccc39f812102d2 0x62436e81910d32 0x18b21c3c17d0e02) (w 0x29a1d5c07500de 0x33c0a083f5840e 0x14cc3e144178212 0x18b401384170833)))) (q (q (q (w 0xe1c1d581690246 0x64434c83330e7e 0x63c35d81890dba 0xfd21c3c17d0e02) (w 0x286a1d5c0ff019e 0xfd624a8301040e 0x1aec1c380e50f41 0xe1e0be818f0e02)) (q (w 0x22cc4df42e385c6 0x516188830d028a 0x29442a8251137d 0x105e07f8101019a) (w 0x10663b982570831 0x29401581031179 0x104162873f0832 0x1a6435d8773009e))) (q (q (w 0x106616189be858b 0x92c211c2510222 0x108a238c417014a 0x108e36e814100ae) (w 0xd0420cc2c90831 0x51423880570846 0xb1431680190026 0x1a6435d87730176)) (q (w 0x4c08841458dba 0x18b406f87a0858b 0xd040a482c50847 0xb1602b8419009e) (w 0x94404f825d137d 0x1b7402b8419058a 0x26fc128851e858b 0x105c0a78311061a))))) (q (q (q (q (w 0x1cfa162c6dd058a 0x81c038807308ae 0x44405980cf0c5a 0x108a059c019015a) (w 0x26fc01580b30072 0x106400c8341061a 0x26fc06680ee8167 0x2ce059809704a2)) (q (w 0x15c188821510a9 0x1b740a282c50166 0x5ec0b886bb0d32 0x1dcc171870102ee) (w 0x1fd43d040b3870e 0x41405683b506aa 0x21540aa814f086e 0x3be12580570622))) (q (q (w 0x1064066862f137d 0xac435414581de 0x10640a28107029e 0x26744df414581de) (w 0x85620c80cd0292 0xac04f89bb137d 0x10640a28215020e 0x5c434c86dd01de)) (q (w 0x1dcc193870102f6 0x1e82077c0b3070e 0x294020862d003a 0x1e820a2c1050192) (w 0x5140ac89c50886 0x92c02b831110aa 0x50c31f89be828b 0x26fa0a1c419061a)))) (q (q (q (w 0x50c1a082510c0a 0x1a6436e81450832 0xe1c3b9817b02e2 0x1c02059c0ef0166) (w 0x1dcc05980ef864e 0x5dc07740b3870e 0xe1c3b980b30d76 0x3be08981608167)) (q (w 0x6820a1c0b304bd 0x100434c84b1023a 0x2cc3da88070286 0x516299873e8287) (w 0x50e0a187c3064a 0x68605984b10f69 0xfa43e185310f1d 0x1b7408e8807096a))) (q (q (w 0x1dcc05987b5030a 0x51210ac6990286 0x1b740b787010666 0x1dcc05987b514ae) (w 0x1f0a0a1c2150286 0x2cc3da814314ce 0x13c2e740b3842a 0x2ce05981a08287)) (q (w 0x516027812302a1 0xf520d0c1ab09f5 0x5b434342158e72 0x3c4076870e84bf) (w 0xb8e1d783a0858b 0x20aa1c3c5e31461 0xcc43f6441789de 0x108e13088a08833)))))) (q (q (q (q (q (w 0x2c2238c0610bd1 0xccc04640b18526 0x23cc24f408d82d2 0x89e28a8226891f) (w 0x1912248c523103d 0x182426044c389de 0x13ce277883912de 0x79c547837b091d)) (q (w 0x13cc1bd8a390a46 0xd52247c66f0b1a 0x127c51085210fb6 0x16342478895042e) (w 0x85e337837b09e6 0x340058007143d 0x148c20b858d06f7 0x1fe42a985b10b52))) (q (q (w 0x148c28a837a882f 0x287a1bdc41709de 0x2c00383fd113e 0x105c2778a21001a) (w 0x123e51f809c87fb 0x277425f889f047e 0x15641fe820b06ae 0xccc247420b86f6)) (q (w 0xa0c2e58301011e 0x1454276858d0b5a 0x89420b820b081e 0x85c105858d0b5a) (w 0x13bc4f985b28417 0x169c18085c0847f 0xff64bd876a86f7 0xfac1bd82830b59)))) (q (q (q (w 0x170c11f83f307de 0x19041fe437b8b8a 0xfbc1bd831907fb 0x24cc4f3437b87e6) (w 0x14544f34417816e 0xfac1bd8416893f 0x2dc49985c686f7 0x235205bc20b06f6)) (q (w 0x1212105c507075a 0xdee2d485c709da 0x1e2417c89e90e5d 0xdec0308782882f) (w 0x145425f857f0fbe 0xdee05b82170f12 0x89c11284ed0b65 0x228c11f82e31472))) (q (q (w 0x2762113c5150a0e 0x163451c84ef0486 0x105c44f81f9044e 0x1e2417c872f06f6) (w 0x1d9205bc217016e 0x17bc0ca42178c96 0x80c01b83a90686 0xb8416e8a3308b2)) (q (w 0x196432b85dd12da 0x156201bc11f0ad2 0x9c055419587e6 0xcb4379420380ee) (w 0x6de19b8a59036e 0x60db80010ecd 0x4220dbc8071505 0x139c2ad42278032))))) (q (q (q (q (w 0x1641fc80ac847f 0xd0e06481508487 0x206a010c0210701 0x30c213437b8526) (w 0x27fa1d4c42f08ba 0x105e3eb84bb06ea 0x1dc222ec0f10001 0x13be37f869702f2)) (q (w 0x1d4a279c16f0db5 0x227bc761056a 0x171448b451f81be 0x5d433e45278436) (w 0x14140ff41758cf2 0x8c11c84fd0422 0x270c0ca83d107a6 0xfcc197824900fe))) (q (q (w 0x12144a788a28047 0x17a0ffc3eb112a 0xe5c0f143eb8072 0x15a61d688c883c7) (w 0x422262c4c50805 0x49c0a7457f804e 0x182c0be87188b1b 0x5dc35a45a98e1e)) (q (w 0x22d9c6fb0f5e 0x10c421540f381e6 0x170e23986f68b83 0x23bc3f6812b053d) (w 0x173e45386b28b8f 0xf4a2f1c8c10001 0x1b3a2f4c3d5075a 0x1e41ae45ed82da)))) (q (q (q (w 0xbb6176884086bb 0xd022f7ca1711dd 0x1bb22fdc2510592 0x97e06c86cb04be) (w 0xbb205bc2c1016d 0xd4426242ed8006 0x7c61f781f0898b 0x1a262c3530989)) (q (w 0x1ba2302c2c90586 0x1f8c4814609914a 0xd94001890e8c2b 0xf42316c99f1326) (w 0xf0a317c7cb0fc2 0xeb41cf43c3861e 0x104022892c873f 0xa8e1518574875b))) (q (q (w 0x1bda2e7c80f0b9d 0xec0ac463f901e 0x54a01dc13f0272 0x29340fe41398432) (w 0x108413785768433 0x190602b80ac84df 0x23ba322c041027d 0x1824381464982aa)) (q (w 0x13de27b87448c13 0x31a325c0df11c1 0xec0a9465781be 0x119c21484688077) (w 0x141c2e9850e8853 0x141e1cc895c88d3 0x4c609981310e1d 0x21a2c3450a19))))))) (q (q (q (q (q (q (w 0x25bc23445d38886 0xc943f6465b8976 0x160c4bc82d08cf7 0xd1a2c1c46905a3) (w 0x19f61ac8895146e 0xc041aa85210b99 0x19fe19287aa8a43 0x45a2c6c0c90b19)) (q (w 0x10042624699804e 0x206235dc4b507ee 0x17fc217813b146e 0x99c37946dd86ca) (w 0x3644b086fe84cf 0xce426f823b0a96 0x99c04740d98b42 0x46211dc11d0646))) (q (q (w 0x1ffa133c299023a 0x99c3768a2d0a72 0x4ec40c842484cf 0x1096463842f054a) (w 0x5aa2a5c5ff0de5 0x10942a5416b84c2 0xbf4504442584ce 0x1096212882285fb)) (q (w 0x1bac44080d91411 0x1b0411d86e902d6 0x183446386f5023a 0x179c33886610cea) (w 0x251c381846b0e02 0x206c382842504ce 0x152e190860881b3 0x156426f851110ed)))) (q (q (q (w 0xbf406c46098ab6 0x1c0c0b586eb0a96 0x99c3808425128e 0x231c37a823b0dd2) (w 0x474360881b0e0a 0x1bec29786fe81b3 0x1ff40a3423b81b2 0x36611d80d90de6)) (q (w 0x440d847d08e1 0xa14084423b902e 0xfac0554267821e 0x8261048764850b) (w 0x206217ec4f30dfd 0x1821d3c3a714e2 0x290c37243eb917e 0x63c4da44258826))) (q (q (w 0x1acc0c486aa88e3 0x11c41a544f38d3e 0x77c17b434b89e6 0x11c61cd873485ef) (w 0x5a22a5c62506ca 0x552338c07501c2 0x2402780d30512 0x1bd6191876681a7)) (q (w 0x289a380c0191109 0xeec0aa471b912a 0x202dc05b043e 0x23c425a421f8ac2) (w 0x1cce477825f0e5f 0x4191808f01d6 0x14427e804c8e73 0x14603988c3071e))))) (q (q (q (q (w 0x134a27ec5190a19 0x1b3a0eec4d903ba 0x14c436c86d70a96 0x4da269c52d0a5e) (w 0x1b1436884d30666 0x1fec233832b0a66 0x14cc298852d0d8a 0x1b4c2da846f08d6)) (q (w 0x134a09bc6d50b6a 0x1b3c36b896b01d2 0x14cc298852f0d8a 0x12ac22686d108df) (w 0x4de36f86d5026e 0x29cc4aa83f11209 0x1b1436c846f09a6 0x1b5c29886cf0a66))) (q (q (w 0x14b409b86d10a5e 0xef433b8574826f 0x11be03084b0889b 0x12ae091806f02d1) (w 0x134e4558a211169 0xe9a33bc5e906a9 0x1b4603086c586ca 0x18436887211129)) (q (w 0x110c15185ac8da3 0xd1c1aa84130b02 0x5ec3d742a38736 0x1b6654284cc868f) (w 0x3233bc3650ced 0x259236fc30d0622 0x9ba390c43f099e 0x1c8621f8721099e)))) (q (q (q (w 0x281a0f5c1eb0961 0x52c088473f83c6 0x1ac2ce849e8e8b 0xd9c04383d4893f) (w 0x73c26d4087872e 0xb2c31241d983b2 0x12d425884070dba 0xc8c197872a8597)) (q (w 0x16760f286ec86cf 0xc72312c3f10f55 0xcac35446dd85b2 0x19f61a8867c8d53) (w 0x12c43fe8807028d 0x10d421785748e57 0xfbe1f786c48eb7 0x5ac353818506cd))) (q (q (w 0x1a7c29f809d0d52 0x1ab435e84b1091a 0x19e4479872b07de 0x1afc05984b50802) (w 0x1a7c4a384b08d3f 0xf5c358469f8e56 0x11ba1ebc4b50d3e 0x1b0c25843a38746)) (q (w 0xfec1eb83a30976 0x1cac1f784b511e6 0x290446343a38366 0x2742a586ac87af) (w 0x14cc29886b70d6a 0xc1f7c52d0a5e 0x1ae21fdc3a30d72 0x23e40b483a3106a)))))) (q (q (q (q (q (w 0x14f435a469f87f6 0x110c06186a30cbe 0x1e1434f83fb11f2 0x1ac4130803687f7) (w 0x21c20586a7096e 0x1ab4307893f06d6 0xfbc35b86b5013a 0x14b429785330a62)) (q (w 0x21e52b808e806f 0x1a8435581790cf2 0xf5c03043ef87f6 0x29bc154840687af) (w 0x14c435642a9876a 0xf8c1f882ca87f7 0x1ae41fd83a307d2 0x14bc35a42cb8746))) (q (q (w 0x12d41d186b90596 0x154c28084d88597 0x133c2a785088747 0xcb405581fd0746) (w 0xcc414b891b038a 0x294403e83d1041e 0xe8e1f9892714a6 0x1ae435a86ad0d6e)) (q (w 0x14cc29e853f0a72 0x2ca1f1c3330d4a 0x34c0a243e993a2 0x17a402c873a81a7) (w 0xd6449343e787ce 0x13ca1fdc7e306aa 0xbec3f5833707c6 0x88c16d43e38d66)))) (q (q (q (w 0x2ca111c2611346 0x5ec3db44f39282 0x251a307c7030d36 0x11920a3c14707ae) (w 0x15dc059467988fa 0x1a7e4c580008aef 0x1c6a316c62d0001 0x13e627c835106ee)) (q (w 0x1a8e2ac84a913cd 0x1ba2352c5bf0959 0xb9c05946a9864e 0x1ac64a5883a85cf) (w 0x97a359c8cb0165 0x26e423746b794aa 0x1adc3b2446f94aa 0x97a35ec8ef0a62))) (q (q (w 0x11be00088ef08de 0x24743a3816b0ee9 0x212c29f824906ce 0x1ddc52a87650b76) (w 0x7ac3b484010162 0xd9e36588ef04be 0x2cc1b386bd0ee1 0xcac04e436788de)) (q (w 0x1c6e1f186aa8d7b 0x42a1b3c3670ea5 0x974066837d1262 0x5e4350472b8356) (w 0xf720bac1750316 0xb721eec4bb03e2 0x244a350c11f05ea 0x222a2c4c3d90b12))))) (q (q (q (q (w 0x2ca39dc3990c8e 0x1074059475d9066 0x98e13180b2883b 0x2ca134c2690165) (w 0x15cc05945878b0e 0x15c62b880b28ae7 0x2ca2bac5750165 0x157c2c944bb8976)) (q (w 0x165e2af85968b27 0x13023afc7f10165 0x15ac05944c18abe 0x9d62af82748ad7) (w 0x2ca215c55f0855 0x104c05945858b0a 0x106e20d80b28827 0x2ca216c55f0859))) (q (q (w 0x157c13b44218842 0x9ce2af827284ef 0x2ca2c0c5810165 0x157c0d7426d84da) (w 0x1d8645f80b2835f 0x2ca25fc55f097d 0xf64059476792fa 0x1da62af899487b3)) (q (w 0x2ca3b9c55f1279 0x1f5c059410d821a 0x24604880b28eeb 0x2ca361c6c30165) (w 0x254c05946e58dca 0x1e262af89468f07 0x18421edc3db0165 0x1f1c05946118abe)))) (q (q (q (w 0x1cde2af87368f1b 0x2ca2e8c55f0ba1 0x11ec059478f8fee 0x1e664a880b288f7) (w 0x1cf23d0c8430165 0x157c4d3473d8abe 0x1ede2af89c48f6b 0x2ca3e1c9f70165)) (q (w 0x157c3d647c78fe6 0x166e2cd80b28f5b 0x19322cac55f0b29 0x22bc059464d8abe) (w 0x1f4649d80b28f97 0x2ca3ebca410165 0x28d405947db9202 0x8ae11580b28fbf))) (q (q (w 0x2ca3f3ca5f0165 0x17ac05947eb9042 0xa6614c80b28bd7 0x2ca2b6c56d0165) (w 0x157c39847f19226 0x1fce53280b28e63 0x2ca3fbca150165 0x298c05947fb9446)) (q (w 0x71e2af81c6903f 0x2ca030c0610165 0x1184059482192ca 0xb5e16b80b288c3) (w 0x1662394c55f0e51 0x105c05945998abe 0x20ae4e980b2882f 0x2ca2e0c55f0b81))))))))) (q (q (q (q (q (q (q (q (w 0x157c214483191d6 0xfae1f580b28853 0x2ca32dc65b0165 0xb4405943c38786) (w 0x9be13780b285a3 0x2ca2c1c5830165 0x113405946d18da2 0xa8e15180b2889b)) (q (w 0x2ca212c4250165 0x1c84059428d851a 0x72e0e580b28e43 0x2ca3adc75b0165) (w 0x157c15443d787ae 0x11be23780b28553 0x2ca1eec3dd0165 0x63c0c640b38b12))) (q (q (w 0x10ac51288aa831b 0x90411e800a8abf 0x2d409f8154847b 0xf8e0c783e28483) (w 0xa1e18a8287057d 0x1d1a2c4c1830d8d 0x20d63748833864e 0x1a0a2c4c5890e99)) (q (w 0x28c1a048398162 0xc9c0c587468147 0x1d1c16680a28317 0x210e0bb817d0d4e) (w 0x1b1c3a183890b61 0xc9c19286e902e2 0x1fd21c4c2cd0682 0xedc14383550202)))) (q (q (q (w 0x2444b385cd0682 0x165a1e1c3150786 0x172c16182870872 0xc541e188430146) (w 0x1d1c36386a70d06 0x12740b8817702f6 0xf0e37484b10e9a 0xdd421cc77300c1)) (q (w 0x122424a83010fc6 0x5c40bd86c70d06 0x165e11d86e90e9a 0x200c22080b901a9) (w 0x206c245837506fa 0x20ca220c0e50236 0x1efc18086c70312 0x11062cb84410e9a))) (q (q (w 0x122e180881b0b11 0x16260bb818f1069 0x1b1c0bf82930d05 0x122c2c4874d0926) (w 0x20e43a6448b8d4e 0x1efe0c481850b2f 0x1aa40b8816d0b2d 0x20d22cbc7bf0e8e)) (q (w 0x124c3a6817b0322 0x1c2a3dfc5970d8e 0x39450684ab11ca 0x13c0714833805a) (w 0x241ac169014e 0x1d2a419c3011066 0x259c02b80ad0882 0xc5405182c3057e))))) (q (q (q (q (w 0xb4419849d0e8e 0xc0424987bf0d06 0x110624585970d8e 0x15c05683c30e95) (w 0xa1c15f8967020a 0x1d1c18a80a30586 0xa1e0588441093a 0x1d42b183430e15)) (q (w 0x204cc09900de 0x122e0b483c381ca 0x96c08747bf8132 0x48c0718333103a) (w 0xc9c06782070f7e 0x18740ea810684b7 0x51418b831901c6 0x264052825b02b2))) (q (q (w 0x96e0a0857e828b 0x13c07181690ac6 0x15fa04cc099028a 0x13c2b1814101c6) (w 0x26604c80a7106a 0x38c38580c90211 0x26604c806f00ea 0x158c2be85d90c39)) (q (w 0xa1c04c80270056 0x165c36340998882 0x2c43a640998132 0x26435386c70306) (w 0x46e08d874c828b 0x1a9c1938747031e 0x46a0c1c1450132 0x5140c186e902ee)))) (q (q (q (w 0x27ba04cc0990d4e 0xc9c04c86830882 0x1d1c0c8811a828b 0x46e04c8683028a) (w 0x46c363818713c9 0x26622080990d06 0x1b1a08dc5330f09 0x14c43a841458d02)) (q (w 0x295420081838e92 0x5b43418187896a 0xc9c37486c7028a 0x10bc15d8000828b) (w 0x1a9c4dc84b113b6 0x2640b786e90302 0x6243a681850d06 0x51636381450e8e))) (q (q (w 0x18c20b7c745095d 0x3340a08967106a 0x29c055816f0222 0x19c424e416f828a) (w 0x3241a0870b0e8e 0x51402781490282 0xfda050c0a10222 0x2860a280a10ca6)) (q (w 0x122c09180e3021d 0x3344b38747093a 0x2840528a570222 0x1c2a050c14502de) (w 0x60a0a4c06f00ea 0x33c0b7c7e3040e 0x643854287828a 0x442220c0410176)))))) (q (q (q (q (q (w 0x1aec24e4287850e 0x13c05689670e8e 0x33414380190e16 0x444064883d0292) (w 0x28608780a1028a 0x1c2a143ca570939 0x42406481410ce2 0x15f60a2804f01c6)) (q (w 0xa1a2bfc0e90001 0x15c15f87470afa 0xc722bec0a1028a 0x5940a785978426) (w 0x1bc09180a5065a 0xcdc0c3849d01c6 0x4042be81450132 0x11040a741658142))) (q (q (w 0xb244b38743014a 0xcde08081450586 0x28419b81650e8d 0x5bc05341658afa) (w 0x59408480cf0afa 0x524143416f828a 0x59408480c902de 0x74000416f828a)) (q (w 0x5bc3a38967014a 0xa1e0b2857d04ce 0x16c1aa87f50001 0xa1c38580430082) (w 0x259c3a180ad014a 0x5bc3a382c9057e 0x42413380cf0192 0x514050857d02ca)))) (q (q (q (w 0x1c2c021805a8143 0x53c06780c906aa 0x3744c0405b828a 0x1d1c169849d0292) (w 0x5140d6805b0e86 0x52406e810a80b7 0xa0c1868747093a 0x16c30e80cd029e)) (q (w 0x30c2e9405b828a 0x16c020870b0176 0x26c0158027005a 0x1d3a02dc0a1012a) (w 0x42a0b2c85f0a72 0xb8c0b2861d058e 0x1c9c0a781510c8e 0x1f42b180dd0192))) (q (q (w 0x12740a4807b00de 0x1d3402d83890e8e 0xac013802d028a 0x295c05080950136) (w 0xa0c169405b828a 0x12742b1848a80f7 0x9c0a287430e8e 0x61c02d80a10056)) (q (w 0x3fc52780e28137 0x9c0a2856302d2 0x38e04d805b0142 0x12743a381030145) (w 0x28404d818701c6 0x1edc221874a8293 0x26c0a2814f0292 0xbac060863482cb))))) (q (q (q (q (w 0xd5421a86c30aea 0xafc12580a9076a 0x53c1d4810b028a 0x1f8c4d740c1828a) (w 0x304030828d06aa 0x26c02d802702ca 0x61c071849d0e8e 0x28401681450c8e)) (q (w 0xafc085405b8292 0x1d1c0a2805b00ae 0x5240c380e3093a 0x4144b3834080b7) (w 0xd02060c145019a 0x56402b809f057e 0x12743a380c100b6 0x2840c3809b01c6))) (q (q (w 0x27c4341405b828a 0x6444f2409b80b6 0x16c341809b0e8e 0xdf440180008137) (w 0x6443a6811d096a 0x1a0c0a287470e46 0x1aa204fc09b00b6 0x6dc050c74d02f6)) (q (w 0x16c34181450306 0x26ac33640c1813e 0x26c02d81450182 0x12d4050409b813e) (w 0x16c341809f0136 0x27e22280008137 0x407282e50961 0xc9c3a381910e9a)))) (q (q (q (w 0x28602d8683028a 0x28c1ba8101013d 0x12c425a814d023a 0x5ec3a687230136) (w 0x16c34180a10dd2 0x62c374405b828a 0x16c353868302e6 0x16243a6409b830e)) (q (w 0x16e02d86a70136 0x10fc1d384130275 0x27e23f80608137 0x28610388f307f9) (w 0xb542ae824f07f9 0x121400087df0fae 0x28e23e84890a46 0x124418980a106ad))) (q (q (w 0x148c3c180a30b9a 0xff41ff88fa8143 0x11f4291848509da 0x28e05087310912) (w 0x1cc424881e707f9 0x24542c580a107be 0x6cc3ac40a38146 0x3063a986c90312)) (q (w 0x17d415a82230671 0xb6c2fe860d013a 0x312071c2610bba 0xc6439880c58366) (w 0x51605080a30b2a 0xad448a85790b41 0x18a433287c110b2 0xc24178814501c6))))))) (q (q (q (q (q (q (w 0x84c291855509be 0x38e05080a30b2a 0x1dbc29c80c50139 0x165418c873101c6) (w 0x1cc406080a10146 0x28c2ca83190612 0x14fc4b140c18142 0x51404e81b3018b)) (q (w 0xc641ab80c103fe 0x28439880a30b2a 0x42c21982ba8143 0x21cc1a5820701ca) (w 0xc6429183fd11de 0x6a40d6831305a6 0x1a8a051c2910366 0xf4a060c523049a))) (q (q (w 0x154c4d2840d02ce 0x93c44a88d30fda 0x1a8c03086d10b0a 0x148c2ca85cd0b92) (w 0x405181b30182 0x14e43c240a18142 0x1dcc00040a38ede 0xb450680008183)) (q (w 0x38e3d587ed0602 0x2aa0a2c24f0c81 0x13c41bf84f90126 0x1484103822f08a6) (w 0x1412b8325093e 0x52618a82c10012 0x42c16182c90019 0x3240a780bb02cb)))) (q (q (q (w 0x2840a4883b00ba 0xc8c16083150132 0x1254244849701c6 0x16441aa40e38012) (w 0x17ca0a4c257040e 0x147c0b2416f84ae 0x173c0b2c1490196 0x243d1816f00be)) (q (w 0xc8c04c82c10142 0x203a0c1c0e311de 0x17c0c186f702ca 0xb0404c80a102de) (w 0x38c47787a30646 0x9c08840e38012 0xb2400541658c0a 0xc3c50741838586))) (q (q (w 0x182c0c183410222 0xa120b2c43702ca 0x81c1aa8149005a 0x38c37b880f02ca) (w 0x2843d1816f04ae 0x23bc19180990582 0x61e0ef811082cb 0x17e418785550016)) (q (w 0x62e0c183410b8a 0x6ce38c81710c75 0x524321801913bd 0x62c02f81b3004e) (w 0x26405081650b9e 0xc8c160825702de 0x17e07188ef0f46 0x18140a4c5390c9d))))) (q (q (q (q (w 0xc9424f8341013a 0x5ec007416584ae 0x28ec003416f8e32 0x53c066816f0c0a) (w 0x38c09f816500ba 0xc8418a84970912 0x26416080a100be 0xde43b9413f8646)) (q (w 0x3ec33e811100c2 0x94c00580cd0216 0xc0c1818b06aa 0x122424a80e3027e) (w 0xb04050805f092e 0x15ca09fc3230132 0x16fc25e83770182 0x81c351822f08a6))) (q (q (w 0x73424b849506aa 0x95c24f86b101c6 0xc5441d83210912 0x4fe09f80c180be) (w 0x13c50c801913f9 0x38c4bf80ab0296 0x1fb43d5802d00be 0x444225822482cb)) (q (w 0x95404e89cb019a 0x5140be81650492 0x17c3f687ab005a 0x424074871882cb) (w 0x19120efc14b009e 0x99c0a780e90c32 0x9542d38317019a 0x12240ef897f07ea)))) (q (q (q (w 0x5943d5802d028a 0x38c1aa87ed040e 0x4fc02f8495092e 0x3ec2a7802083bf) (w 0x9ec133825d044a 0x51407182550b4e 0x1c62010c05f005a 0x52c02781090032)) (q (w 0x77c010897f0156 0x81c0b287ab005a 0x125c07183550fda 0x8609f805f092a) (w 0x236c42e82270125 0x2b4055814b009e 0x9742288224827f 0x4fc12489fb013a))) (q (q (w 0x1fb43d58207005a 0x125c010835501c6 0x10e209fc05f092a 0xa41bc80fb1082) (w 0xb0c12e810b0e56 0x91c12b883f019a 0x182a014c32306aa 0xa40c583410c0a)) (q (w 0xc5406080990142 0x8409f83230582 0x125c244849501c6 0xd7c3b9402180be) (w 0x1bfc1aa852f0df6 0x125401082990002 0x272014c4970912 0x266192805f8a66)))))) (q (q (q (q (q (w 0x843d580a18f66 0x173a060c15b0926 0x38e0ad890506f6 0x30607181770181) (w 0x8406085330d71 0x124c3d58325013a 0x1a42010c15b01c6 0x1c6c3b5818d07f6)) (q (w 0x125c24a84930f56 0xc9c01440c18002 0x24a2014c4930042 0x10ac22140e381da) (w 0xccc2e88616827f 0x63c1aa83fb0f0e 0x1eac38d80c105f6 0x122424b80010052))) (q (q (w 0x1a1a014c493092a 0x1aac40d817f0526 0x306014834b0d96 0xd2c06080b114f1) (w 0x30619380b18052 0x8406087d301b1 0xc9c31f40c18052 0x2c401080290182)) (q (w 0xff419387a28043 0x282014c37b0476 0x26436d40b182e2 0x1bfa058c0b10183) (w 0x62436b41458132 0x17ba0adc7af0eda 0x2f43ed41658cf2 0x9aa05ec79909e6)))) (q (q (q (w 0x13dc51587551496 0xa7414d82610562 0x6364cb870e8317 0x3c38c81910e1d) (w 0x35c077816283bf 0x1cc2d440ef80c6 0xfc40ba41638fda 0x1bb44a2842f095a)) (q (w 0x79e37980eb0646 0x79c07583230f55 0x1f943dd41e78de6 0x1f8c1e741ff8cfa) (w 0x29a4387421380e6 0x28fc1cd86208447 0x79416542258a7a 0x79c19187ed02ea))) (q (q (w 0x2fc11141e581d6 0x3ac07a81e70646 0xc8c31283d281eb 0x3d40f2807301d6) (w 0x23c52b817481d7 0x295400740f58f56 0x5e407a80e70e32 0xc8c05f86f502fa)) (q (w 0xf52073c0eb03ce 0xe6439c897702c6 0x54207ac0030646 0x58c3f6804f11fa) (w 0x796191846f0006 0x79e01f804902a1 0x10b421984b103c9 0x39c07a89d5084e))))) (q (q (q (q (w 0x2073c0bf01d6 0x1e8a073c0e7087a 0x10bc45440eb9152 0x8944a440f586a6) (w 0x185436283d3079a 0x104c21e80bf0fc6 0xf1c45b41e58002 0x1fec28789b309ea)) (q (w 0x88e0cd81a3033e 0x22740ff80830ad9 0x255a111c4130446 0x1432112c54b0976) (w 0x1f541cd837d0fc2 0x5ba113c08b1082 0x2fc044c0890106 0x91e29987b28477))) (q (q (w 0x2fc11d82270445 0x3a411281e50826 0x88e0738001087a 0xd542d782cd0fd9) (w 0x2274286856b076e 0x22c42087d50736 0x2fc11180890826 0x407481e5087a)) (q (w 0x22e0b7860a8113 0x3a404483d50736 0x794000843d017e 0x1c7a044c1e51076) (w 0x22c1cd83d50082 0x2fc41d80e90f46 0x2243b9842f0866 0x277a045c001087a)))) (q (q (q (w 0x113c2e5833d062a 0x3dc3d580130032 0x6cc2a38a188027 0x4c074860b0e32) (w 0x1c3403185b68027 0xfcc190838307a6 0x11b40cf89bd0a1e 0x1c6438b8a191026)) (q (w 0x35c0748a470c16 0x1dcc217808b0026 0x404485c1087a 0x1ae2009c0bf01ce) (w 0x1eac0a28177006e 0xdc19089ce806f 0x3dc48183f30f56 0x39c05f808b0026))) (q (q (w 0x17a01bc0010112 0x203422c40638656 0x1d64178811f1162 0x1ecc2e780630076) (w 0xe0c01b86f70f4e 0x240c00c83f307aa 0x102c02d801301ee 0x10bc21980e7017e)) (q (w 0x421e80890ee6 0x10f404588930116 0x12243d140138002 0x24440e281a910c2) (w 0xeb425f84670a1a 0x78c23880410086 0xde483889b072e 0xdc0cd819f0a1d)))))))) (q (q (q (q (q (q (q (w 0x241c00c87bb0fc6 0x1074208889b072e 0x10f407380bf0026 0x3a441d40138002) (w 0x15244c98294806f 0x4c20e84c100c7 0x421e84110f76 0x22e1a386928113)) (q (w 0x1eec044873510ad 0x4c0008411087a 0x2241cc80628113 0x420e80130982) (w 0x2254380816e80c7 0xe6420880bf00c6 0x287a031c0010112 0x2fc031829506ba))) (q (q (w 0x264c208838b06aa 0x130404483990a92 0x14d4000841d0026 0x2241cc85491326) (w 0x4c000841d0982 0x226009853480c7 0x152410e89110ced 0x21120d9c43d074e)) (q (w 0xe9c0098413112a 0x7960008089087a 0x876204829f0635 0x8741f987ff0fd9) (w 0x267c11087350092 0x10bc4c9890f003e 0x7943b984c10866 0x10f40738089074e)))) (q (q (q (w 0x22603180130002 0xfcc260867b133d 0x79433d81c883cb 0x1dcc1a9870907e6) (w 0xc6c4cf81c883cb 0x1cc1ea8049053e 0x7c38481e50812 0x4c26080e7121e)) (q (w 0x1dcc217843306a6 0x7e0318001087a 0xc940f2c1e711dd 0x10bc219848f0e6a) (w 0x264c031843d0ee6 0x4c2608001003e 0x264c4ad8a1e843b 0xd4c1d284c1003e))) (q (q (w 0x4c000843d0ee6 0x7e03180bf043a 0x1f8c3f6832510ad 0x7c20981ff0026) (w 0xbb20ffc001087a 0xd5210ec7ed064a 0x84c1c7803f1436 0x7fc10e807380e6)) (q (w 0x421e801f0826 0x39c05f800301ee 0x1ce3f1807281cf 0x22405f803702dd) (w 0xf4a01bc00101ce 0x104c01b87e3087a 0x28f2044c001003e 0x2fc04e80890032))))) (q (q (q (q (w 0x7c20980e70366 0x1fc10a401f8002 0x18c0738037003e 0x4e000843d0026) (w 0x7e25a88d10275 0xde07980138026 0x4c031c3330bbd 0x18844cf800080ff)) (q (w 0x4c199803700fe 0x4c22e80bf033e 0xa9421981e680ff 0x260c1a583ed07f6) (w 0xf541e985e9064e 0xdc00f80f9087a 0xf0c009807f0102 0x7e1c280138026))) (q (q (w 0xde25f889d147d 0x33c0a8844d029d 0x12f41c683550546 0x10401c80371042) (w 0xc842ff83230086 0x14f404586fa806f 0xdc1e883f3013a 0xde2ff809d135a)) (q (w 0x4c2ff83250f99 0xe6191800301f6 0x17fc19280370f99 0x3ec07b8013003e) (w 0x246200fc3230006 0x149c0c1800b030e 0x53c0a8830d0622 0xe433e8355019e)))) (q (q (q (w 0xe6c024838f007e 0xc07d80f7003e 0x115c3d4401f8646 0xa3a01cc01f006f) (w 0x1e3413b84890b26 0x1fe2158060807f 0x552044c4570139 0xd5202ac05510fa)) (q (w 0x1b640f08413005e 0x1012045c4170392 0x1842017c02f0056 0x5340e4835513da) (w 0xbc08881e1019e 0x1abc2ad85170116 0x6dc00183231232 0x94c1a08315064a))) (q (q (w 0x139c17c402f8592 0x6ac1908271005e 0xbe192809d0646 0x22e00182f704b9) (w 0xc6001803104b9 0xde421f803f00fd 0xd3c1a888250222 0x33404585b10062)) (q (w 0xc8412b824d0016 0xc63398323117a 0x12402384fd125d 0x4040c18053029e) (w 0x27401786730062 0x3dc00f8039064a 0x7e191800301f6 0x3a4017c8650e21)))))) (q (q (q (q (q (w 0x1e92018c325003e 0x181408b81b70a7e 0x27401880fb0032 0x660818323064a) (w 0x20fc00381b702dd 0x7c00c8257049a 0x14f44b840198586 0x22ac51080fb1326)) (q (w 0xc61618323000e 0xc400080e90349 0x7c00c8325013a 0xd4c243807e8033) (w 0x18a429e84a28063 0x4c4b54039813a 0x5e4344403f8bfe 0x22e01f877a80a7))) (q (q (w 0x2fe323812902a5 0x1b340b68a670d11 0xc943b140e7836e 0x39e073877d02fa) (w 0x1cb4045853f0ef1 0xf1442840e781ce 0x139c4fc836d1056 0x86433389570bd6)) (q (w 0x145425d859b037a 0x1de2079c5190a2e 0xccc396853f007e 0x39e07386ef0ef6) (w 0x14ec3bc802300a5 0xc9419587630dde 0x14e073877f0666 0x1dfc029853d0e59)))) (q (q (q (w 0x14bc3bf405381ce 0x22e04580530f02 0x1e0404585310ef1 0x1c54035405380a6) (w 0x12ec49b822b113e 0x98c3e382ae8117 0x16041c840e7835a 0x14641d088630276)) (q (w 0x199c234875d1366 0x15dc3e8828105d2 0xc3ba81d30ae2 0x70c25d801b000a) (w 0x7c423d401b87d2 0xd4437287c305ae 0x12c207bc7750976 0x3dc213803f00c2))) (q (q (w 0xfa40e180050036 0xd5403088ce8037 0x8d43e589b3007e 0x255c3ba83e90656) (w 0x20c207cc01b0976 0x4ec0f883910836 0x74c0cc83a107a6 0x1f4407b842681f7)) (q (w 0x17ac4d980fb0012 0xfa41958235046e 0x6c25d89570eea 0xa9c2bb40f781f2) (w 0x1b9207cc3e90976 0x3dc1f484bb054e 0x3ec0ab842681f7 0x2407b83e901f2))))) (q (q (q (q (w 0x6b440b859a81f3 0x26240fe826d0742 0x13ec1a783290332 0x6c3ba81d30976) (w 0x3e41f480f7037e 0xd5415288d881f7 0x13a42c182a70aee 0x166a0a6c1d30976)) (q (w 0xab4153808b01ce 0x12ec0a680fb03e2 0x3e407b877507d2 0x1b9413681988117) (w 0x128452b884081cf 0x1e3c52d83310b7e 0x26cc1d0809b0276 0x39c045875d0bd6))) (q (q (w 0x6c07b81bf01f2 0xf6200dc4bb07d2 0xa842a185b10a3a 0xd5413c875d0376) (w 0xf62045c4bb1366 0x22c3e886a50c46 0x1e3c00487e7084e 0xdd41bb835f0742)) (q (w 0x17ac3ae835506b6 0x22e00d84bb1366 0x12ec04586c30961 0x16fc030878e8117) (w 0x12ec40b84b10d86 0x39e09d820a8137 0x12ca07bc35b1319 0x39e07380f705ce)))) (q (q (q (w 0x12ec04d876707b6 0x12ec073409b8036 0x12b2073c3db0036 0xd4c36188d5078a) (w 0x6c25d83db01ce 0x3de25d87c281cf 0x3dc1ee82e90f95 0x1b9436187a11176)) (q (w 0x26c25d835106a6 0x3de04580e70a0a 0x12ec0d582630c4d 0x11a40dd827081f3) (w 0x3e625d882b01f2 0x3ee07b896901cd 0x1f9c194800903f9 0x73c11885430c4e))) (q (q (w 0xd7c3d088b90f1e 0x12ec1a7827906ee 0x844282809b0036 0x6e07b808b01ce) (w 0x3ea045c3650001 0x10840cd401b8036 0x39e20a84c88137 0x110a07bc3f31205)) (q (w 0x1aaa07dc499085e 0x1a720a6c1750b3a 0x5dc0b987b914ae 0xd520abc705123e) (w 0xd3404d41738692 0x146c1ed83950886 0x12ec08681731366 0x108421283d88137))))))) (q (q (q (q (q (w 0x3e2086c4bb0012 0x1e7207cc2710342 0x7e407c859b0356 0x5cc1a789b30762) (w 0x26f425d87d10826 0x5ca07cc34d021a 0x225c07c4173851a 0x12ec28b89bd0762)) (q (w 0x3e61a6810d02e6 0xc8c00d831d0c91 0x15cc476864882eb 0xc8c198817504c6) (w 0x150401e83eb01f2 0x7cc0fd83db076e 0x4340cd80470096 0x5cc4d98353069a))) (q (q (w 0x196a00dc01b0976 0x12ec0b9839505a2 0x86200dc09b0036 0x9a411a81c50352) (w 0x1fcc39085771056 0x6c0cd842104de 0x12ec0b989b3069a 0xd44535401b8fb6)) (q (w 0x161c3f8403d8e7a 0x1f8c446404b8166 0x2ce0bd86fe8137 0x32450681db0215) (w 0x1ecc4dc869681f3 0x1b6c37f817102da 0x5ce29f86bc821b 0x110a0bac3270ee1)))) (q (q (q (w 0xccc4ab417981be 0x66603e8168830f 0x1f32044c3330111 0x57c0ba41a192d6) (w 0x22419981a082eb 0x195a0d0c79f01da 0x14c28941b38842 0x5f419686fe80a7)) (q (w 0x8a0dbc7b30ee2 0x2400f40238656 0x6ee25283e2803f 0x11ba03fc07f13a9) (w 0x1d8400041bd825a 0xc8c19881bd0732 0x6fe35b88ee837b 0x23bc0e1c9b904bd))) (q (q (w 0x1cea0e4c3230662 0x1fd41e641cf870a 0x73c009850706b2 0xe6400484290732) (w 0x6f60e4812d037a 0x4b40998325037d 0x20e04183991336 0x10cc53689250215)) (q (w 0x7261cc899a837f 0xfc25f873f147d 0x2400181630642 0x7240408083013a) (w 0xe1cc80010ec2 0x118c25984110275 0xe640008003102a 0x218449a87a28007))))) (q (q (q (q (w 0x12043ad8271035a 0x18bc230841d130a 0x14340f68371097e 0x6f41cc800903c6) (w 0x4d4020812d008e 0x27451f80030266 0xc02085e30106 0x107423240038732)) (q (w 0x18dc00f8776808f 0x20e38284a502fa 0x92c39286050bad 0x9c02c80a504a2) (w 0x5ec0be869d0eee 0x4d638287b90c6e 0x204c472835511ea 0x1acc0ab86bf051a))) (q (q (w 0x1acc00e8812837b 0x10ac22341bd837a 0xac36f80b48393 0x1ddc09a80a51026) (w 0x1640bb86bf02fa 0x1c143dc817b0d3a 0x9643bb41358c6e 0x23d438287b902fa)) (q (w 0x2a41da8134839f 0x1ee40bd869d00b2 0x1e4a09ac6370e0a 0x17c3e241cf839e) (w 0x74e3bb8257048a 0x2d40a787b70885 0xac40980c90dbe 0x74c09a80ad00f2)))) (q (q (w 0x1641a981bd0fc6 0x1afc31b817d0eee 0x1ee40bd869d02ee 0x1e60e7870511ea) (w 0x2e41aa83611025 0x12e44094135819e 0x27f40848355002e 0x18dc2228443026a)) (q (w 0x55c35f872f00f2 0xdd450681c8802f 0x11fc08e848d06fa 0x1b843dc84b1096a) (w 0x5c34e816d02f6 0x1c140de81570d7e 0x2f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,214),(1,14698537099),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,8597119583838369095820),(9,14161666199),(11,9298127373940984725628),(12,4888538615254234703797827417596050),(13,1058472920454709362),(14,14429577351),(15,869281600038428811),(16,139103053217907),(17,132505044115601),(20,139103322218652),(23,927837190548963462),(24,66801084584032741841150098),(27,16107815105),(28,95668115750942),(29,544759510679549846363074363538),(30,623995834992771735022223204467),(31,15503909071),(35,990912328974418034),(37,9150643533480057020530),(40,936862535705043083),(41,1823976541990764550),(42,61964384996719718646792331),(45,1490998),(47,1425521),(48,995415378846400626),(49,1302631),(50,1085495067438227601),(51,67706930240863943617773704),(52,11437526291494759424041),(53,1139543212648169648),(57,7822351841237635571851),(61,9150449855604658192552),(63,8154442781860782784658),(65,9297870664913195597921),(66,1040445877024710791),(67,1013415479879073937),(68,16107815071),(69,15503843527),(70,62265546468405657786728582),(71,105563720745112),(72,9335020892325443477618),(76,1581169),(77,1058462474557333643),(78,1425454),(79,8302030246898272804978),(80,131956429299808),(81,128655746654272),(88,1080987068824518687),(89,1080950779504500753),(90,990895282651816076),(91,139104932995150),(94,8338914727845095194738),(95,8080574727574888022163),(96,131954348621852),(98,1008919579114831919),(105,544757696220778661555605741707),(106,7822122132917426733192),(108,1013431425616298014),(109,549957784193497929607120731413282958934050),(113,8265109706363072757856),(115,64987621918987124745617555),(117,554663636046912403246366720138),(119,157240565883023),(121,337600155786456954053610983942687011750002),(122,64383085127627922809684106),(123,1085485721588998279),(124,7932861146354064474259),(125,76170591772482038731997334),(134,1080984317696639088),(138,1008911882130800698),(139,6494033123002691993736),(140,1085491215858892865),(141,1302641),(142,123709890822301),(152,8080538682834816122944),(155,9150287690829002579996),(156,623988277804297955955510034580),(157,123709286916303),(159,8043748806615549231219),(161,66498779098929819039178891),(162,131954348638238),(163,5111783787105867728239913338519752),(164,1053922586415644719),(166,105563720712336),(173,1035951072483704934),(175,1080987066341130305),(177,67707483715243749210710150),(178,9335038905077034369178),(181,37783396492986988307603485),(183,8264798949741574537247),(185,1531983),(186,1080987066542817392),(188,118211594100883),(193,869296444452053131),(195,8523413684433464844422),(197,6288057066463505758112884468269078),(198,7084252366119948566625),(201,80273610948643),(202,1085497266461343889),(203,309521584070553912365539541018),(204,932332544376094865),(205,94018043199622),(206,136905372475561),(207,124804368777350),(208,131952066846832),(209,92918531571846),(210,95117554827398),(211,99515601338502),(215,1062974317032202355),(217,64986330538815023928729714),(219,1080987068757663856),(221,10201342017),(223,64383085321282157165019270),(225,1013430325567799452),(226,819750800968704134),(227,569518312461471699435135221875),(229,71032915262005098922950770),(230,102266997989522),(232,1085496716772851885),(236,127006882013353),(238,9150666051479267647654),(239,8265006116424347893894),(242,67707963380147954063147147),(244,1008926176184615002),(245,16175079643),(251,1008911882130784314),(254,837765199746654346),(257,7674638264415126954119),(259,132505379938449),(260,927847086824210463),(261,8707921672962785812686),(263,8892267487368790024334),(267,9150512907648506642489),(271,13892763783),(279,1085494517279621265),(281,8892371089404626256054),(286,810745251450986635),(287,1085494517749383337),(288,544759510679549846363074297994),(289,8892253978219175354504),(291,131956428505135),(300,1581135),(301,47456057599670261159927943),(303,105563720745104),(307,99516071198856),(312,837769598330101906),(313,837769598330101875),(314,819754100241612915),(315,837769598262722675),(319,66801231914761810890358929),(326,118211795402866),(331,1085494517682217105),(335,8117274542246028517515),(340,5050914270538354700687120524247155),(341,14020088509750865256508),(349,118211594150041),(350,123159127523375),(354,7932964730244871307328),(357,123709487775768),(359,9187406391946964574286),(364,1121528813870096557),(367,1135030266232520905),(369,995415378242396298),(379,128102769434758),(382,1080950782457413697),(384,139103053611165),(386,8744747577974642131084),(417,8117274542246364078220),(418,71335294236808805858263178),(421,123158188490904),(433,8892398125847945208020),(435,864793393640996928),(437,1040455773166362759),(441,123155906789528),(451,10588949044705781800982),(454,1085496716705767594),(462,1058470171944280203),(463,1053962173599563979),(465,4888642616121620519405597616177297),(469,596734554919356978718689050764),(478,851282596369686674),(480,8264952087524080345117),(481,10671562903),(491,8302030246898474532978),(496,136904835448911),(499,7637875370761229836430),(503,1013428126544494616),(506,626470505813202230350223360140),(507,123709286916241),(509,7933054828629254725777),(510,123158188490896),(519,139104932503705),(521,118211795902578),(524,123158188712080),(526,120410953375858),(529,34758831188952601950732314),(533,981901281160478835),(548,37783212025555599678210098),(555,16107814959),(559,7933036784539971715207),(568,1058459725174530187),(569,9298140884736309698590),(589,1035951072483721318),(591,1139543212648005808),(596,132506990485680),(597,716158662482206859),(604,118211795427475),(605,129208120270962),(607,15436898419),(609,136905372278937),(610,1080981022584717469),(611,277331515939561726010775109666),(614,1035946125889749192),(617,9187564043223227007144),(624,1085497268072095913),(629,8117414164280441520273),(631,1080969474289565808),(658,810742502202146832),(683,9335137998015349260457),(687,36225742939086399965909053313461141619),(688,118211392749703),(692,923349533773119624),(695,8117490716677812420753),(697,134155586650226),(703,10268893319),(710,6936818031167041331340),(713,1135043461982617715),(715,9298023808194401697969),(716,1135041810433212531),(717,9298276030114096889970),(722,9039863966202940571796),(723,1008905284121591904),(724,8265006123021551878278),(725,1121530463808970936),(729,1035951070201970790),(733,126457663193152),(736,1103501769634365555),(737,9298167939323516395550),(739,67707963330605609383002251),(744,981902930294153331),(746,8080633257327412322444),(749,3514655),(750,3547451),(751,1425511),(753,127007486197902),(754,9150593972441799458873),(755,14020088512500852293692),(757,1058472919582457970),(758,927827290380034065),(760,8080601732130087682126),(765,869298093518168209),(766,3547447),(768,3416379),(770,869296444452053127),(772,596749969571990183645884940344),(773,711649014735487006),(775,1117015863494574200),(776,1040451375120064627),(777,118210788843673),(781,896308694488260742),(783,7822248248550802792584),(784,1035908187906162790),(787,8560329705972183711912),(788,1425515),(790,1040455772629549230),(793,716158662482223246),(794,837771247731761298),(795,1135030262004154492),(796,1080944184179867760),(797,702641815480746012),(798,7674552679528794251400),(801,995412625906122888),(802,8043618172539877081231),(803,121510733349021),(805,7932928700348475007112),(806,76171477031524700146016371),(807,1053922586415644778),(808,3121523),(809,959367886237016200),(810,3449203),(811,64987511238522682488291475),(815,127008022716551),(816,3449209),(817,810742502202245148),(820,1035951073423523998),(823,136905574195431),(824,716157013416091783),(825,869298643206905995),(831,123157047656600),(838,1080962878159519856),(840,113262583865408),(844,53199119343642451060572295),(847,127558852821199),(848,94905288935630121780789279),(859,1013423728498032796),(865,124259646742642),(866,127008023118031),(873,1135030266030686301),(878,623997044324473749823011897524),(879,869298643206906003),(883,68008866511830876163276934),(896,114363102060679),(899,5645379307872820781197),(903,864771402066083904),(904,927821796849270862),(905,105563720745057),(906,98967926169768),(908,1008886590141939808),(909,123158188458008),(910,7121294485151041167390),(914,1135006073687965820),(916,9298280541963484291187),(917,7711567784658368405648),(921,968379483605401750),(923,1135044009322422387),(926,1135041810500395123),(927,8670987648569691291822),(928,136904701190297),(939,927828395126693966),(941,121510330515570),(943,842271545871089778),(944,986406529451376754),(948,9335169523761758765171),(964,9298280541963484373107),(965,1117015865776390264),(970,837756402579284026),(971,1053929184693141601),(973,86871888756833),(981,123158188507288),(982,9297807598024261525520),(986,134705007009907),(987,121510196109427),(990,126458871267424),(996,8892123369431062618246),(997,1017931727581429874),(999,1080969474289303649),(1000,8338874179505261527154),(1003,986406529921523826),(1004,105563720712289),(1006,1053965470993154154),(1009,116562259992721),(1012,118210788794503),(1013,1032495794575179479632694444058),(1014,123158188507280),(1015,932354533937168400),(1018,118211527385238),(1019,1139528917520367730),(1020,1139543212648366288),(1022,16175079631),(1023,12952387614),(1024,981883686357368922),(1026,7674750867052342616200),(1027,16175079625),(1028,114363102478471),(1029,3383643),(1032,9335137998015349399721),(1034,123709890977999),(1036,1040449725382910154),(1039,8302003222002040750194),(1041,131955221053470),(1043,120410952876179),(1044,7084265876919165763648),(1046,869293696008462448),(1047,18136064257745605194104854),(1051,1080950782457741424),(1053,123155906756752),(1055,8892199937224012447774),(1056,62871780463815627174445190),(1060,128656686170142),(1061,113262583988288),(1062,8707921672960638042284),(1063,118211795402899),(1064,132505111175335),(1066,869295894763380881),(1069,128657894260832),(1074,1425487),(1075,792727552393306248),(1076,3383667),(1078,1116998273120780461),(1079,7084382987553988771984),(1080,8043649714780571410522),(1084,3121463),(1085,76473450479738993033724076),(1087,3121467),(1088,9298275992726473170974),(1089,3088755),(1091,13651153631026661179442),(1092,8265127720761850642528),(1095,927847086824366158),(1098,132505379938511),(1100,129207784136843),(1105,1139544862318485724),(1109,98967590600871),(1112,11585073225236054728730),(1122,968390482010407111),(1126,8560154010057016500288),(1131,986406529518493846),(1134,1080949679992872991),(1135,8154429270512010625174),(1137,118207903088787),(1138,118210990121095),(1143,123158188507292),(1146,1843405),(1148,968361341193633816),(1151,932353985188380811),(1154,86871888822416),(1156,1013430326775750810),(1166,1121528813870252208),(1169,475421871420022898149662179425),(1171,936862535235395729),(1173,98416425255046),(1175,15705161775),(1180,1139539913106366621),(1185,6789090952341408063623),(1188,932325396946477102),(1191,1103511116020621519),(1198,986399382491603083),(1199,136904768495769),(1205,127008023109782),(1206,3514715),(1208,1035926881885814886),(1209,716158662482182283),(1211,15101288605),(1217,123158188458128),(1219,76171182131344440615600298),(1220,8670987639222433071242),(1223,67706967192906584519057504),(1224,14429634643),(1228,986403230916862106),(1231,69823804979453883109982342),(1233,11437499272096421175334),(1234,128107534688406),(1236,581900130410785320858819879050),(1238,15101190301),(1243,1008919579114848334),(1244,15101288593),(1246,9298240006262598221958),(1248,837768498281513018),(1251,810742502202261534),(1252,129206643695786),(1259,905307647808536711),(1260,1139543212648366256),(1264,1135028616763613340),(1265,1067481219825541326),(1269,990912328102027403),(1278,905307647808536721),(1280,1080990364205138054),(1285,76470351061902905220145289),(1286,968360241816297608),(1289,74961998034774438123348116),(1292,7084261373319203307617),(1294,1116991675178483832),(1296,124806650757288),(1303,1302607),(1304,11437499272096421175318),(1305,12765561280206010277919),(1308,927840490828922958),(1316,5111721883152100232445456947511441),(1320,1040445877024596103),(1321,1085496716705276043),(1322,15101190289),(1323,15100780689),(1326,15101231249),(1328,131956428505167),(1331,16175079569),(1334,959382729375531144),(1339,9187491980133980053711),(1340,85772108693569),(1341,932332544376094859),(1342,15436726431),(1343,968389382095683719),(1344,8744815161659289624774),(1345,15101132957),(1348,76473450479738995181469900),(1350,128656686448704),(1351,1008919579114733646),(1354,1135030264285872252),(1355,1053965470993203306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1eca03cc89902d1 0xbf4277817d14ae 0x19fa09ac7710dfe 0x55e07e84a50666) (w 0x18240d380bf0b85 0x13c06882b914a2 0x271c44087050e06 0x4428c83630e3a)) (q (w 0x16c117806b123a 0x19412b8195052e 0x1bfc2d9832307e6 0x20ec1b986fd0de2) (w 0x18a407e87ab0072 0x27429e85330a7e 0x5dc0ab83270023 0xe8c3b64065894a))) (q (q (w 0x212c1a587710fba 0x18a40c780fd00ca 0x4404e853d0a66 0x196252817702ae) (w 0x4403283271305 0x129407e817702ae 0x19605986968023 0xa3c05d85a50b25)) (q (w 0x4c495816f0096 0x334161810b003e 0x1492025c83b061a 0x3aa035c2c30592) (w 0x190c17080350226 0x2bc11481b500a6 0x268c44380db01ae 0x177443480691462)))) (q (q (q (w 0x1684332865d0bfa 0xf9444a84df019e 0x1c1444085590aaa 0x1f2424f82010a32) (w 0xb3419f89c70e06 0x14f441d82b10586 0x14fc37886e30df2 0x98431486fd013a)) (q (w 0xc8c02d83210dd6 0xc9c38e83250072 0x2ec02e814e806b 0x7c0fe860b071a) (w 0x93441f80cd0216 0x20ec19080350682 0x1bf404e853f0de2 0xc9c38e83250c52))) (q (q (w 0x14e3f48000806b 0x20ec01a805d86d2 0x14f437d853f0de2 0xd61928327013a) (w 0xbc422484b70d3d 0x1c1444085110682 0x155c27082c9033a 0x98401a825309ce)) (q (w 0xe437e86fb0dd6 0xc84191805b0de2 0x14fc193883b0c52 0xd6192809d0a7a) (w 0x112425b87ef09ad 0x14f434982610af6 0x1a1404e853f0d16 0xfc07940698d3a))))) (q (q (q (q (w 0xd0430782f100d2 0x138416485b10a22 0x6ac12984e70aae 0x20ec190832300b6) (w 0x1a4c3148695064e 0x27429f868b0a7a 0xc342924069864a 0x1c0408540af8622)) (q (w 0x153c42684cf1082 0x202402540b38aa2 0x1fe42a9850112be 0x33405986270e56) (w 0xc8c1a0824d0a4a 0x1682025c0af1076 0x9843d685651106 0x137c31684b70976))) (q (q (w 0x183c24f85190aaa 0xac4166833f00d6 0x1a1403480af0096 0x5ec34a86930d16) (w 0x14cc29e8065006a 0x274314883b0a7e 0x129419283270642 0x27201ac32300b6)) (q (w 0x1e6a025c2db0452 0x1dc201ac035064e 0x46c34b40658236 0xd43f680650322) (w 0xccc3f64069894a 0x61c0ed861a80d7 0xcc425d810b0212 0xcc44d48186815f)))) (q (q (q (w 0x21bc2ad40b3865a 0xf241e584cf03a2 0x136c17b81088177 0x3460e2810b0176) (w 0x22541aa835b0465 0x7f4063838d01ea 0x3440d581a904e6 0x3240b480af0166)) (q (w 0xcc400780dd0242 0xe6c2f140af865a 0x1a4c31486950102 0x27429f868b0a7a) (w 0x129401a87ed00d6 0x41c436884c81b7 0x135c00a84e30a9a 0x174057401589ba))) (q (q (w 0x1a54345869301b6 0x274314853f0a7a 0x1fb4008871b00d6 0x1a4252803507fa) (w 0x31c07a889480bb 0x6ac0ec8273047e 0x484064816901a2 0xccc25d821f033e)) (q (w 0xcb41fe87ed11fe 0x1ae3f686910832 0xf2408381d7047d 0x3240b480d10176) (w 0x1fb41fe83330242 0x20a44b940af86d2 0x1ac1b480af0e1e 0x1fb434883bf0832)))))) (q (q (q (q (q (w 0x20403c406b87fa 0x484059816880f3 0xccc1b480790e1e 0x20634887ec80f3) (w 0xcb444a80cf0029 0x1e40c38333010a 0x1fb403580810832 0x18c3b6401587fa)) (q (w 0x28c1e1801480c7 0x1a402e819100c6 0x129401a871b0fda 0x2dc36e40158022) (w 0x53c085828300f6 0x42202ec0c90e0e 0x18cc02e80638056 0x1b3c09080c90662))) (q (q (w 0xccc04e853f065a 0x28bc388405d81ba 0x28c443c85e680d3 0xb3a035c2170f22) (w 0x1ed403585ab05b2 0x2142035c46b05e2 0x72c36181c5040e 0x1d543c9806b0976)) (q (w 0xcb406b80e507ea 0x12ac1d5814f02a2 0x14fc3678123009e 0xccc198809d00b6) (w 0x1c6c02e806900de 0x93c133800680bb 0x292035c02704aa 0x14fc367806b04b6)))) (q (q (q (w 0x9c1998671013a 0x62402e807501c2 0x1294008871b0d22 0x12ec3e8405d802a) (w 0x17602e808880d7 0x203ac3c30955 0x1d431c83690c26 0xccc04e85330342)) (q (w 0x1d408d815e80eb 0x1294008871b00ca 0x249a03ac05d002a 0x17403a83f30116) (w 0x294450c405d802a 0x9203aca5307e6 0x286401381c10afe 0x4438d808b08e2))) (q (q (w 0x1f3c299809d094a 0x252402e801500ea 0x5403a87cf0a66 0x1dc491402580ba) (w 0x157c178844880eb 0x111421f88cd0206 0x1d4c3bb82610002 0x294008871b02fa)) (q (w 0x9dc25b81b900b6 0x2764197832b0976 0x14044ae85190a22 0x7e411c84d10aaa) (w 0x1d402780a907fe 0x14c43e782490e26 0x944db853f013a 0x1de02e8015094a))))) (q (q (q (q (w 0xbd416e887f0b79 0x1bac382847304c2 0x13408980770dda 0x2764288850112ba) (w 0xcac25d84d10aaa 0x7e4197805b0472 0x1c4c02780a907fe 0x14fc04e824900ea)) (q (w 0x26dc29887cf002a 0x1de02e84a5004a 0xe7410589e309ad 0x1c4c02780a900ee) (w 0x14c43e7824900ea 0x944db853f013a 0x1de00a805d094a 0x20c2de88790315))) (q (q (w 0x11ac07d82f101ae 0x2a2414f814f0a22 0x1f2c1ce88990416 0x33c03b836d09aa) (w 0x6c41fc83ff040e 0xcbc11c80a900b6 0x1c6c50c81f9009e 0x1d419587130022)) (q (w 0x5429887cf0492 0x944db853f013a 0x203bc05d094a 0x14fc04e807706d6) (w 0x1742528025136e 0x1554267805280f3 0x70411c80790a06 0x1f3c124807500ee)))) (q (q (q (w 0x26dc29f8531013a 0x4438d8015004a 0x276200ac05d094a 0xc640ac40258492) (w 0x13c50c405380ae 0x1c4c3ec80a90406 0x17625287ed00ea 0x19bc261858f09a5)) (q (w 0x1fb4103805c80eb 0x95411f405d894a 0x3a4013826680ef 0x176124805c80f3) (w 0x27429e803f0d69 0x1ee12c86ad064a 0x1ea02fc24500bd 0x51c154407b8022))) (q (q (w 0x2a044cf40818e6e 0x3dc0ca836507e6 0x14f43c387b30f5e 0x216c04e853f0a66) (w 0x263a042c3230107 0x212045c34110aa 0x28e52b807b064a 0x28c12b8a57048d)) (q (w 0x1ee192809d00f6 0xdcc04c8a67106d 0x12d203dc32700f6 0x27c08e847f0ba2) (w 0x20ec48280a3935a 0x20ec258832700f6 0x27a03dc32700f6 0x12c204fc11d0ba2))))))) (q (q (q (q (q (q (w 0x4dc36d40a38146 0xc8434240af8dc2 0x1a6c347869d02d6 0x101c53b80af02da) (w 0x12d447a89e101b2 0x16c05184b10052 0x14c434540b38646 0x204057882302da)) (q (w 0x12d40598815021a 0xa605184b10052 0x27429f85ed0d15 0x201c3fe80d9064a) (w 0xa605184b10052 0x73413881ab0dcd 0x10dc3ad83230642 0x207c09d80df01d2))) (q (q (w 0xa425a84b107ae 0x295401b402980f6 0xa601484b50802 0x43c074801f0345) (w 0x1ec01582c90c96 0x1643fa8354806f 0x41408080a50156 0x2061a0803b019e)) (q (w 0x14e06480530019 0x13c1aa83590125 0x1914222815500b2 0x2040678101003a) (w 0xd0416180530076 0x1c92029c315064a 0xd040aa82c300ae 0xc341888724815f)))) (q (q (q (w 0x10406f80168167 0x2d404040b78c8a 0xb0c39280b700ae 0x14c0598341015e) (w 0x202057c07b006e 0x55412080b50082 0xb0c400804180ae 0x10205ac8710682)) (q (w 0x22c16185a70622 0xa405780b508da 0x106235803700f6 0x2802045c01d0349) (w 0x414056820703ba 0x3ba057c159019e 0x50408480d7070e 0x22ac05e80af012a))) (q (q (w 0x22c51086051382 0xb0c16682b10646 0x25609681290682 0x193c00c88d71311) (w 0x27429985390c72 0xb0c5108605064a 0x2be096812900f6 0x25405786990349)) (q (w 0xc8c02d8129025a 0xd04020846b006e 0xc94049409580f6 0x11141ba83590156) (w 0x414080860506aa 0x16402b804f019e 0xd0404a815502a6 0x131a049c46b00f6))))) (q (q (q (q (w 0xadc27f8545040a 0x168c2cf85b90566 0x177432e866b05b6 0x1934443865910d2) (w 0x16642d68261143a 0x253c39e40958816 0xf842d6864f0be2 0xc54192895f0c52)) (q (w 0x132c26c8970815f 0x19342cf856509be 0x198432a80af143a 0x119408988b10c06) (w 0x64c253833b012a 0x169c23a80bd04c2 0x28844e080071156 0xc4433986df0166))) (q (q (w 0x24c1788315061a 0xc8c02d846b0082 0x10601b802900f6 0x177414e83250095) (w 0x65c33a815d0bfa 0x134c01e404b8bce 0x1cf4327894f137a 0xb3404e85ad0a72)) (q (w 0x287201ec007064a 0x2f4130803d0096 0x1b7c0598a211382 0xc34188871d0ce6) (w 0x16c03d82f1062a 0xf602080370646 0x193c39f853f1471 0x2740038a210a72)))) (q (q (q (w 0xb0c01b8183064a 0x12e03d803d0682 0x694013808b022d 0x4143fa80ac8117) (w 0x4b40aa814f0c8e 0x12c02b808b003e 0x12e01e834100f6 0x37c06489fd017d)) (q (w 0xf603d803d0096 0x3402b88e3029d 0x2a2025c0df0192 0x1f8c02c8a490c8a) (w 0x10bc03f83550602 0x22e01d844313fa 0x52c03f87e30159 0x19142758a208127))) (q (q (w 0x24c02980810b36 0x33c08284430856 0x12c31a82cd0116 0x14e19183410586) (w 0x640d280990d19 0x12c02980e9003e 0x1ec01483410586 0x27200cc03d006e)) (q (w 0x176c0b08325045a 0x22c41308607105e 0x4c388404b823e 0x2740b0806d0fa2) (w 0x12c3f583250bc2 0x1c510832301ae 0x15ca009c9c1023e 0x19ac45882ab0af2)))))) (q (q (q (q (q (w 0x28cc315880b0bba 0x26444e0811f1442 0xef405985a70026 0x1c7433986df10e2) (w 0xbc418a830d0622 0x16c020803d0032 0xc8401b80290646 0x6607489428027)) (q (w 0xde06680df0215 0xdc0d3801f0215 0x7e16180cd0032 0x1ec00f85331059) (w 0x4e0098245013a 0x7e33183c1138d 0xde06a8a6d0885 0x5c4192824b0109))) (q (q (w 0xa400985fb003e 0x14640ca403d80f6 0x1b6c3cb86cf0083 0x27429985390a7e) (w 0x92c01e86d5064a 0x4c03d85fb003e 0x104378403d8052 0x14cc29f86fd0dfe)) (q (w 0x92c192809d0c52 0x1ec2fd801f007a 0xcec01ec0130052 0x179c32885648083) (w 0x10fa025c7031102 0x257c2d684cf0b32 0x142425b84bf0096 0x9843ff85390dfa)))) (q (q (q (w 0x12c19280388097 0x86c31b879508ee 0x16c18982ff041a 0xf4178807b0646) (w 0x4c36080290dee 0x32c1de40398082 0x12e30f81110fee 0xc8418f802b0646)) (q (w 0xe401e8013138e 0x12fa020c07b0082 0x514029c87b1022 0x1ffc02085390dfa) (w 0x271c190831f064a 0xe601e80130072 0x10601480130162 0x14c29c87970f61))) (q (q (w 0xc94190809d063e 0xa4009801f0082 0x9643c34053807a 0x5c412c86ce80db) (w 0x92c01c819500da 0x14c00980290436 0x5c40604053807a 0x28402980390026)) (q (w 0x12a01cc02900a6 0x7c18f802b0592 0x10fc26784cc803f 0x156410384130f96) (w 0x86c0ca85550952 0xc8412b8039007a 0xe4190801f0082 0x4c03d8323007a))))) (q (q (q (q (w 0xd8c497401f8052 0x15642ad8a130d8a 0xc9404e85ad040e 0xd040d5828b0512) (w 0x7c03d82c304ae 0x1b4c208843a8073 0x1d5c041403d88d6 0x14a452980418a7e)) (q (w 0x10404e404b813a 0x12e40d3804b032a 0xa2400c803906a6 0x95c1a08325061e) (w 0x6b401480130646 0x6603d801f0586 0x20c00fc8dd0dfd 0xc8c192809d0a66))) (q (q (w 0xe600c80130052 0xe200fc01f0f65 0x4c00c801f00be 0xfc3c340138052) (w 0x27429e87af0a7e 0xc9400980350052 0x6607489d68027 0x1eba009c3270025)) (q (w 0x7e3b686930322 0xa6078856114f9 0xd605583b90149 0x1b2a014c65f0051) (w 0xe653c868702fe 0xd5400383611009 0x1fb2003c05900ae 0x4c22f8041896a)))) (q (q (q (w 0x12d43d5404b8052 0xa4009804b00a7 0xa400980528097 0x4740a5801880a7) (w 0x33c0034019895e 0x9c03c810f0212 0x14c07480190fda 0x1e01480130096)) (q (w 0x4c00384b511dd 0x295c0a640078052 0x12e3d58019811e 0x4c3f68a8304bd) (w 0x14e003837d0052 0x14c01380870f55 0x62013c0290026 0x29fa00cc0290026))) (q (q (w 0x12c423f811d00fe 0x1c00280cf0276 0x9c00c80e90212 0x1400c80e9006e) (w 0x143454b4005804e 0xedc2b4852d0033 0x1e408781d50e2a 0x744728355006a)) (q (w 0x4240678207026a 0x23bc3d5802701d2 0x1400987ed000e 0x4a423140058052) (w 0x27ac2d44007883e 0x4c4778005000e 0xd7c1038380800f 0x14c43de87b309ca)))))))) (q (q (q (q (q (q (q (w 0x26dc3f687ab005a 0x17404e401d8026 0x74298853f0f9e 0x120c00989b70fda) (w 0x16a400380030c8e 0x7600988ef000a 0x9e06f80c904fd 0x23bc3d58007003a)) (q (w 0x5a003c0130fda 0x37c20f812902ca 0x4c47787ab0012 0x29411e8864802f) (w 0x33c4db8355005a 0xc0228393019a 0x16a4244804f03ca 0x1eac0028017152a))) (q (q (w 0x1c00987ed11de 0x5540668596802f 0x10fa00ec04f053e 0x2941ba801d08b6) (w 0x17541aa802d014e 0x1eac02780450726 0x16d400987ed11de 0x54c13e81388053)) (q (w 0x32420f8657004e 0x1eac00280290b52 0x16d400987ed11de 0x4b409485a8804f) (w 0x23bc0038017004e 0x25dc003c0050026 0x5c00981c2802f 0x3b44134007800e)))) (q (q (q (w 0xfdc53c8064802f 0x12c425a847903d6 0x110c07289090026 0x60415d83ee804f) (w 0x4cc09281310c76 0x5c0028013004e 0x10743db84b0804f 0x26e42924029804e)) (q (w 0x69c0d281a3030a 0xd600b80050c76 0x11422289990969 0x29e201bc0e502d2) (w 0xd601a803714ba 0xb2c0bf8a5d0d0d 0xd4365870f006e 0x25dc00b80050026))) (q (q (w 0x9e01384110052 0xba014c53f0e21 0x3c47c83330332 0x1c643878191031e) (w 0x9c00b80050026 0x14fc547400f800e 0xc00980e50956 0xaf2017c333013a)) (q (w 0x27438d80358022 0x3c01780030666 0xe00380270026 0x5a4037818d0e31) (w 0xc1a583fd01ca 0x9c00b80050026 0x6344444003800e 0x9c0018133024a))))) (q (q (q (q (w 0x140098007002e 0x4c15d834a8007 0x1e001813d0186 0x27400381990189) (w 0xd2c07283fd0666 0x25ac0ad40078026 0x27429f853d111e 0x4c1a580e50666)) (q (w 0x3143f183d0801f 0x5a40248333013a 0x3941fe800700de 0xf200bc0130696) (w 0x5d44b684551146 0x102c21784330862 0x110c3d885330c0e 0x5c14685391162))) (q (q (w 0x1dac3d386d505e6 0x5a402d8113001e 0x274003806f0662 0x7dc1fe80e50666) (w 0x1e00180130696 0x1ecc4b58a5301c5 0x14f429987870f5e 0x216c199809d0a7e)) (q (w 0x6ec162400f8666 0xa200bc01301ca 0xccc04e82bb082a 0x213c3874027800a) (w 0x4c00b80270376 0x1c6a013c00f000a 0xbe07280118022 0x1c00980270956)))) (q (q (q (w 0x4c0174027801e 0x177c310400f801e 0x12ac4b586330666 0x9c03e800f005f) (w 0xba007c007000a 0xfea013c07d000a 0x9c00b87e300a2 0x2a40eb8032805f)) (q (w 0x48c0694033814e 0xb7c1da8032806f 0xdc03080210932 0x39400b806f009e) (w 0x4c0084017800a 0xce09083428023 0xccc04e80050051 0xbc25580590066))) (q (q (w 0x66c28581488053 0xd144974037833e 0xdc09080c9029e 0x27401482e30776) (w 0x12ac00280110666 0xc007802f002e 0x115a008c00700b2 0x2e40a880970ab6)) (q (w 0x110c3fa89a5013a 0x18cc09083550666 0xde001813e8053 0xbc002802900d1) (w 0x3c01780170956 0xa600880070006 0xdc0908a0b1419 0xa403084990042)))))) (q (q (q (q (q (w 0xc01780170022 0xaf2008c00f000e 0x44199809d004e 0xf9c1fd4011800e) (w 0x3940b3871b006a 0x3c199809d0022 0x29ea007c0070026 0xfc00f40118246)) (q (w 0xccc04e80130a7a 0x14090808c802f 0x260c072800503be 0xc415d40218026) (w 0x11141af830101f6 0x1840108009038e 0x260c0728005002e 0x28bc54740178026))) (q (q (w 0x7a010c00f0026 0x6fc1aa401f8a7a 0x14309844306b2 0x206400f402781ca) (w 0x77c01983b30772 0xccc008809d004e 0x260c07280170042 0x140098007001e)) (q (w 0x3e47a80078006 0x464d6809f0961 0x5e07288df0575 0x4400b80390595) (w 0x3c25a84b10026 0x222007c0070006 0xfc4003800f0802 0x1e003800f096a)))) (q (q (q (w 0xbf441185310411 0x1c0098367001f 0x4200bca570802 0x1c00b825f0006) (w 0xd0c21540178026 0x7e1a983b50772 0x5c4db832f10c9 0x100a010c013000e)) (q (w 0x10ac2e083531146 0xa629b8a96804f 0x19ac35085c30bcd 0x159c32c88690bba) (w 0x6c20582610af6 0x1a82017c2f50886 0x542fb86f70c02 0x1ac15a82611462))) (q (q (w 0xbc06b80df087a 0xc0f481150f56 0x4c0038a9500b6 0x100c28c8074805f) (w 0x50a018c3b706aa 0x19a019c2070f12 0xa7c00e804301fe 0xcc20183b51392)) (q (w 0x13c3d5820b035e 0x16a403587ed11de 0x1e2c01880df087a 0xdbc0018021005e) (w 0x4c3d58375000a 0x10aa00ec007002e 0x100c1a9801f0186 0x74221801b0e52))))) (q (q (q (q (w 0x23bc3d5802f0f16 0x841ba800506de 0x1c00b80130006 0x4c00b89b70052) (w 0x2884105401b800e 0x103c01889390e82 0x94262401d8602 0x12ec2678769066a)) (q (w 0x14dc54b801d0416 0x141b789b70602 0x1eac47787ed06ea 0xc00380170026) (w 0xedc28a8402803b 0x8429b8a97003a 0x6c0098007136e 0x108a00dc01706ea))) (q (q (w 0xec0d885e505e2 0x10bc11c80270e52 0xffc124805b0826 0xcbc1d5811f040e) (w 0x111421f86f70f66 0x27400a81f900e2 0x14dc29f849b152e 0x4543d585310a76)) (q (w 0x6c4db800303d2 0x23bc00285a9009e 0x4c00380170fda 0x7406f8444803b) (w 0x1c00b87ab0036 0x14c43b8401b8026 0x81c00d89b70026 0x4c00380170fda)))) (q (q (q (w 0x7e00985ba803b 0x12e4010c0151519 0x4c3d5876b003e 0x5c00d801d000e) (w 0x126c29787ce802f 0x1eca00dc013007e 0xfc24d801b0a5e 0x1c00987ed07e6)) (q (w 0x26b412f401b802e 0x4c00b801b07e2 0x4c0204017800e 0x7600b84b48037) (w 0x14f409a80230139 0x126c00b801b0a5e 0x19a40098007003a 0x6e009801d000e))) (q (q (w 0x98404e832f00b5 0x2b411e85de803f 0x8e02780cd01fe 0x110c1aa80c30add) (w 0x9606f80c90972 0x3410685370031 0xac061814f0506 0x37c50684430216)) (q (w 0x1c00989b70192 0x1641dd83af007e 0x6c25c811d06aa 0x32406f89fd004a) (w 0x111430d8a0c8033 0x37c002801901f2 0x1c00980df0e66 0x963c48a608033))))))) (q (q (q (q (q (w 0x1e2c0cb853f003d 0x7a40be811f004a 0x45417a846b136e 0x1843088301152a) (w 0x23bc00d8003007e 0x7e0098007003a 0x7c37b80151091 0x7400d803f0032)) (q (w 0x1daa00ac013000e 0x7400c80150042 0x5600d803f0026 0x26dc00fc5310269) (w 0x6c01f8013003a 0x19141824021800e 0x96127820f0ab2 0x1914054824910c9))) (q (q (w 0x1dc005402782a2 0x840128027019a 0x13c01f89b7002e 0x23bc00280190b52) (w 0x4c003801d0fda 0xe00d8003002a 0xac05681d5021d 0x1c001804a802b)) (q (w 0x11431e40038026 0x191c2d4802d0fae 0x1074023876102f2 0x23bc3d58005025e) (w 0x1e00180130fda 0x26c027806102a9 0x6ca00bc0030256 0x16a43af81270192)))) (q (q (q (w 0x23bc3d58003000a 0x14cc09a40198026 0x2743f680a7040e 0x81c01180148037) (w 0x14342f5852b0936 0x171c027801b008a 0xac185809b00c2 0x5c18383030016)) (q (w 0xcac3f687ab000e 0x640fd801311de 0x14f424d40158006 0x27400a83950bd6) (w 0xc00c81fb0656 0x294c4c340158026 0x53c03083070736 0x5406780910b8e))) (q (q (w 0x4ac00387ab03f6 0x23bc00c804f0006 0xa400ac0130fda 0x140268163136e) (w 0x64027812b0012 0x4c47780030fda 0x334181814e802f 0x1f8c29f89b68037)) (q (w 0x29c0ea8111019e 0x274005802b10ce 0x6c0f781f50086 0x6409587ed009e) (w 0xc00987ab11de 0x75432987e2803b 0xac05380a5073e 0x33c46280728043))))) (q (q (q (q (w 0x5540a7805500c2 0x114010800b060e 0x5400d801d002e 0x1c00c812b009e) (w 0x1fb447787ab0006 0x9d417740078026 0x16a409581ef0652 0x6b402b83070b1a)) (q (w 0x23bc3d58003000a 0x1e00380130fda 0x26da00ac2550485 0x2a5c04d801782e6) (w 0x6dc1a987ed0a5a 0x2c3d5802b002a 0x4c47787ed000e 0x58c4db40158006))) (q (q (w 0x75404e80670a7e 0xac00481110656 0x1ca004c7ed0f56 0x33c1aa801706b2) (w 0x1fb400280150012 0x23bc095801b0016 0x1c00180130f56 0x6c031800c8013)) (q (w 0x16a409380df0192 0x1eac00180050012 0x1c00987ed11de 0x3413280e68013) (w 0x3244fe802b06aa 0x16a4506812701be 0x1c004804f00b2 0x4c3d588ef0fda)))) (q (q (w 0x12d4002c003000a 0x100400f8764800f 0x4c002800707e2 0x264bb8010800f) (w 0x1400380a304bd 0x26b435b40078026 0x3a005c0050026 0x1400980070232)) (w 0x1425a80090016 0x8003065a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h43 h55 h95 h97 h108 h114
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1076,Z2057,Z3591⟩,⟨Z341,(R u82 Z1323 82),Z2361,Z3900⟩,⟨Z594,Z1530,Z2732,Z3978⟩,⟨(R u16 Z789 16),(R Z1850 u108 108),Z2994,Z4095⟩⟩,⟨⟨(R u65 Z129 65),Z1129,Z2106,Z3704⟩,⟨Z395,Z1369,Z2380,Z3919⟩,⟨Z645,(R u127 (R u95 Z1583 95) 127),Z2793,Z4012⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1900 u97 97),(R (R Z3093 u59 59) u64 64),(R Z4121 u43 43)⟩⟩,⟨⟨(R u65 Z231 65),Z1214,(R (R Z2218 u108 108) u111 111),Z3794⟩,⟨(R u65 Z449 65),Z1427,(R (R Z2539 u97 97) u114 114),Z3940⟩,⟨Z702,(R (R Z1658 u80 80) u128 128),(R u55 Z2829 55),Z4032⟩,⟨Z962,(R u55 Z1961 55),Z3221,Z4160⟩⟩,⟨⟨(R Z299 u66 66),Z1248,(R (R Z2323 u111 111) u125 125),Z3860⟩,⟨Z543,(R (R Z1473 u31 31) u61 61),Z2670,Z3960⟩,⟨(R (R Z750 u31 31) u47 47),Z1781,Z2922,Z4063⟩,⟨Z1021,Z2031,Z3462,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1094 18),Z2063,Z3596⟩,⟨Z346,(R u82 Z1331 82),Z2365,Z3904⟩,⟨(R (R Z613 u80 80) u108 108),Z1535,(R (R Z2748 u119 119) u125 125),Z3982⟩,⟨(R u16 Z793 16),Z1875,Z3001,Z4108⟩⟩,⟨⟨Z176,(R u55 Z1142 55),(R Z2114 u97 97),Z3739⟩,⟨(R Z403 u80 80),(R u95 Z1379 95),(R u16 Z2453 16),Z3924⟩,⟨Z651,(R u127 (R u95 Z1592 95) 127),(R Z2804 u114 114),Z4018⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4128⟩⟩,⟨⟨(R u65 Z238 65),Z1218,Z2235,Z3816⟩,⟨Z486,Z1437,Z2594,Z3945⟩,⟨Z714,(R u34 Z1719 34),(R u55 Z2865 55),Z4038⟩,⟨Z969,Z1991,(R (R Z3225 u125 125) u128 128),Z969⟩⟩,⟨⟨Z314,Z1271,(R (R Z2328 u111 111) u125 125),Z3868⟩,⟨Z547,(R u95 Z1484 95),Z2681,Z3964⟩,⟨(R (R Z772 u80 80) u111 111),Z1791,(R (R Z2938 u59 59) u61 61),Z4069⟩,⟨Z1038,Z2042,Z3491,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1109 82),Z2091,Z3632⟩,⟨Z351,Z1341,Z2370,Z3909⟩,⟨(R (R Z617 u80 80) u108 108),Z1540,Z2753,Z3994⟩,⟨(R u16 Z797 16),Z1886,Z3010,Z4112⟩⟩,⟨⟨(R Z190 u66 66),Z1156,(R u98 Z2151 98),Z3759⟩,⟨(R u1 Z426 1),Z1394,(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3930⟩,⟨Z657,(R u127 (R u95 Z1598 95) 127),(R u63 (R u55 Z2814 55) 63),(R Z4023 u43 43)⟩,⟨Z917,(R u98 Z1937 98),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4136⟩⟩,⟨⟨Z277,Z1225,Z2283,Z3833⟩,⟨Z504,Z1441,Z2624,(R Z3950 u43 43)⟩,⟨(R Z719 u80 80),(R u98 Z1736 98),Z2904,Z4046⟩,⟨(R u82 Z998 82),(R (R Z2008 u111 111) u119 119),Z3325,(R u82 Z998 82)⟩⟩,⟨⟨Z329,Z1282,Z2339,Z3876⟩,⟨Z556,Z1500,Z2692,Z3969⟩,⟨(R u16 Z781 16),(R Z1796 u97 97),(R (R Z2959 u123 123) u125 125),Z4075⟩,⟨Z1058,Z2046,Z3539,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1119 82),Z2097,Z3641⟩,⟨Z383,(R (R Z1364 u31 31) u59 59),Z2376,Z3915⟩,⟨Z628,Z1546,Z2783,Z4000⟩,⟨(R u82 (R u65 Z859 65) 82),Z1893,(R Z3016 u114 114),(R Z4116 u43 43)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1178 u119 119),(R u98 Z2163 98),Z3765⟩,⟨(R u65 Z441 65),Z1404,Z2511,Z3936⟩,⟨Z667,(R (R Z1628 u31 31) u64 64),(R u63 (R u55 Z2821 55) 63),Z4028⟩,⟨Z950,(R u98 Z1944 98),(R (R Z3199 u61 61) u64 64),Z4140⟩⟩,⟨⟨Z288,Z1229,(R (R Z2302 u47 47) u61 61),Z3841⟩,⟨Z524,Z1455,(R (R Z2642 u119 119) u123 123),Z3956⟩,⟨(R Z723 u80 80),Z1777,(R (R Z2909 u119 119) u128 128),Z4056⟩,⟨(R u82 Z1009 82),Z2013,Z3335,(R u82 Z1009 82)⟩⟩,⟨⟨Z333,(R u18 Z1299 18),Z2356,Z3895⟩,⟨Z562,Z1509,(R Z2697 u114 114),Z3973⟩,⟨(R u16 Z785 16),(R u98 Z1829 98),Z2965,Z4079⟩,⟨Z1065,Z2053,Z3575,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1081 18),Z2058,Z3593⟩,⟨Z342,(R u82 Z1325 82),Z2362,Z3901⟩,⟨Z599,Z1532,Z2733,Z3979⟩,⟨(R u16 Z790 16),Z1852,Z2995,(R Z4103 u43 43)⟩⟩,⟨⟨(R u65 Z130 65),Z1130,Z2109,Z3733⟩,⟨Z398,Z1370,Z2381,Z3921⟩,⟨Z646,(R u127 (R u95 Z1586 95) 127),Z2794,Z4014⟩,⟨(R u82 Z901 82),(R Z1901 u97 97),(R (R Z3094 u59 59) u64 64),(R Z4122 u43 43)⟩⟩,⟨⟨(R u65 Z232 65),Z1215,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3800⟩,⟨(R u65 Z450 65),Z1432,(R u34 (R u18 Z2551 18) 34),Z3942⟩,⟨Z703,(R u34 (R u1 Z1666 1) 34),Z2859,Z4033⟩,⟨Z963,(R Z1980 u47 47),Z3222,Z4162⟩⟩,⟨⟨Z300,Z1265,(R Z2324 u111 111),Z3861⟩,⟨Z544,(R u95 Z1475 95),Z2678,Z3961⟩,⟨Z761,Z1782,(R (R Z2933 u59 59) u61 61),Z4065⟩,⟨Z1023,Z2039,Z3463,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1103 82),Z2064,Z3613⟩,⟨Z347,(R u82 Z1332 82),Z2367,Z3906⟩,⟨(R (R Z614 u80 80) u108 108),Z1536,(R Z2749 u119 119),Z3984⟩,⟨(R u16 Z794 16),Z1880,Z3003,Z4109⟩⟩,⟨⟨Z184,(R u55 Z1145 55),(R Z2115 u97 97),Z3741⟩,⟨(R Z404 u80 80),Z1381,(R (R Z2456 u47 47) u64 64),Z3925⟩,⟨Z652,(R u127 (R u95 Z1594 95) 127),(R Z2805 u114 114),Z4019⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),(R (R Z3119 u123 123) u128 128),Z4129⟩⟩,⟨⟨(R u65 Z239 65),Z1222,Z2240,Z3817⟩,⟨Z489,Z1438,(R u55 Z2595 55),Z3946⟩,⟨Z715,(R u34 Z1723 34),(R u55 Z2866 55),(R Z4039 u43 43)⟩,⟨(R u18 Z983 18),Z1997,(R (R Z3226 u125 125) u128 128),(R u18 Z983 18)⟩⟩,⟨⟨Z317,Z1274,Z2329,Z3873⟩,⟨Z548,(R u95 Z1485 95),Z2682,Z3965⟩,⟨(R u16 Z778 16),Z1792,Z2946,Z4070⟩,⟨Z1046,Z2043,Z3495,Z1046⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1113 82),Z2093,Z3633⟩,⟨Z352,Z1343,Z2371,Z3912⟩,⟨Z618,Z1541,Z2776,(R Z3995 u43 43)⟩,⟨Z830,Z1887,(R Z3012 u114 114),Z4113⟩⟩,⟨⟨(R Z191 u66 66),(R u95 Z1160 95),(R u98 Z2152 98),Z3760⟩,⟨(R u65 Z434 65),Z1398,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3931⟩,⟨Z659,(R u127 (R u95 Z1599 95) 127),(R u63 (R u55 Z2815 55) 63),Z4024⟩,⟨Z922,(R u98 Z1938 98),(R (R Z3123 u108 108) u128 128),Z4137⟩⟩,⟨⟨Z281,Z1226,(R (R Z2297 u47 47) u61 61),Z3835⟩,⟨(R Z509 u66 66),Z1442,Z2630,Z3951⟩,⟨(R Z720 u80 80),(R u98 Z1739 98),(R (R Z2906 u119 119) u128 128),Z4050⟩,⟨(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),Z3327,(R u82 Z1000 82)⟩⟩,⟨⟨Z330,Z1283,Z2341,Z3878⟩,⟨Z557,Z1503,Z2693,(R Z3970 u43 43)⟩,⟨(R u16 Z782 16),Z1799,(R (R Z2960 u123 123) u125 125),Z4076⟩,⟨Z1059,Z2047,Z3540,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1120 82),Z2100,Z3670⟩,⟨Z385,(R (R Z1366 u31 31) u59 59),Z2377,Z3916⟩,⟨Z630,Z1547,Z2787,Z4006⟩,⟨(R u82 (R u65 Z862 65) 82),Z1894,(R Z3017 u114 114),(R Z4118 u43 43)⟩⟩,⟨⟨(R u65 Z225 65),Z1182,(R Z2166 u108 108),Z3767⟩,⟨(R u65 Z443 65),Z1413,Z2525,Z3937⟩,⟨Z668,(R u95 Z1633 95),(R u63 (R u55 Z2823 55) 63),Z4029⟩,⟨Z952,(R u98 Z1948 98),(R (R Z3200 u61 61) u64 64),Z4153⟩⟩,⟨⟨Z293,Z1230,Z2307,Z3854⟩,⟨Z529,(R (R Z1469 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3957⟩,⟨Z724,Z1778,(R (R Z2910 u119 119) u128 128),Z4059⟩,⟨(R u82 Z1010 82),Z2016,Z3337,(R u82 Z1010 82)⟩⟩,⟨⟨Z334,(R u82 Z1316 82),Z2357,Z3896⟩,⟨Z564,Z1510,(R Z2699 u114 114),Z3975⟩,⟨(R u16 Z786 16),(R u98 Z1837 98),Z2966,(R Z4081 u43 43)⟩,⟨Z1069,Z2054,Z3578,Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1083 18),Z2059,Z3594⟩,⟨Z344,(R u82 Z1328 82),Z2363,Z3902⟩,⟨Z605,Z1533,Z2736,Z3980⟩,⟨(R u16 Z791 16),Z1854,Z2997,Z4104⟩⟩,⟨⟨Z139,(R u55 Z1133 55),(R Z2111 u97 97),Z3735⟩,⟨(R Z400 u80 80),(R u95 Z1372 95),Z2435,Z3922⟩,⟨Z648,(R u127 (R u95 Z1588 95) 127),Z2795,Z4016⟩,⟨(R u82 Z902 82),(R Z1903 u97 97),(R (R Z3096 u59 59) u64 64),(R Z4123 u43 43)⟩⟩,⟨⟨(R u65 Z233 65),Z1216,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3810⟩,⟨(R u65 Z452 65),Z1433,(R u34 (R u18 Z2557 18) 34),Z3943⟩,⟨Z705,(R u34 (R u1 Z1668 1) 34),(R u55 Z2860 55),Z4034⟩,⟨Z964,Z1985,Z3223,Z4164⟩⟩,⟨⟨Z308,Z1267,(R (R Z2325 u111 111) u125 125),Z3864⟩,⟨Z545,Z1478,Z2679,Z3962⟩,⟨(R u95 Z762 95),Z1789,(R (R Z2934 u59 59) u61 61),Z4067⟩,⟨Z1025,Z2040,Z3465,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1107 82),Z2070,Z3619⟩,⟨Z349,(R u82 Z1334 82),Z2368,(R Z3907 u43 43)⟩,⟨(R Z615 u108 108),Z1538,(R (R Z2750 u119 119) u125 125),Z3986⟩,⟨(R u16 Z795 16),Z1881,Z3004,Z4110⟩⟩,⟨⟨Z185,(R u55 Z1148 55),(R Z2116 u97 97),Z3756⟩,⟨(R Z405 u80 80),(R u95 Z1384 95),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3928⟩,⟨Z653,(R u127 (R u95 Z1595 95) 127),(R u63 (R u55 Z2808 55) 63),Z4020⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4132⟩⟩,⟨⟨Z244,Z1223,Z2242,Z3818⟩,⟨Z497,Z1439,(R u55 Z2601 55),Z3947⟩,⟨Z716,(R u34 (R Z1729 u2 2) 34),Z2897,Z4041⟩,⟨(R u18 Z985 18),(R (R Z2005 u111 111) u119 119),(R (R Z3227 u125 125) u128 128),(R u18 Z985 18)⟩⟩,⟨⟨Z320,Z1277,Z2332,Z3874⟩,⟨Z551,(R u95 Z1487 95),Z2690,Z3966⟩,⟨(R u16 Z779 16),(R Z1794 u97 97),Z2948,Z4073⟩,⟨Z1053,Z2044,Z3496,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1114 82),Z2094,Z3635⟩,⟨Z380,Z1349,Z2374,Z3913⟩,⟨Z621,Z1542,Z2781,(R Z3996 u43 43)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1888,(R Z3013 u114 114),(R Z4114 u43 43)⟩⟩,⟨⟨Z194,(R u95 Z1166 95),(R u98 Z2160 98),Z3763⟩,⟨(R u65 Z437 65),Z1401,(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3934⟩,⟨Z664,(R u95 Z1600 95),(R u63 (R u55 Z2817 55) 63),Z4025⟩,⟨Z934,(R u98 Z1942 98),Z3177,Z4138⟩⟩,⟨⟨Z282,Z1227,(R (R Z2299 u47 47) u61 61),Z3837⟩,⟨(R Z510 u66 66),Z1447,Z2636,Z3952⟩,⟨(R Z721 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2907 u119 119) u128 128),Z4053⟩,⟨(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),Z3328,(R u82 Z1007 82)⟩⟩,⟨⟨Z331,Z1285,Z2343,Z3879⟩,⟨Z558,Z1504,(R Z2695 u114 114),Z3971⟩,⟨(R u16 Z783 16),(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),Z4077⟩,⟨Z1063,Z2051,Z3572,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1121 82),Z2102,Z3686⟩,⟨Z389,(R (R Z1367 u31 31) u59 59),Z2378,Z3917⟩,⟨Z632,Z1548,Z2788,Z4008⟩,⟨(R u82 (R u65 Z864 65) 82),Z1898,Z3071,(R Z4119 u43 43)⟩⟩,⟨⟨(R u65 Z226 65),Z1211,Z2211,Z3773⟩,⟨(R u65 Z446 65),Z1423,(R (R Z2537 u97 97) u114 114),Z3938⟩,⟨Z669,(R u95 Z1634 95),(R u63 (R u55 Z2824 55) 63),Z4030⟩,⟨Z953,(R u98 Z1950 98),(R (R Z3201 u61 61) u64 64),Z4154⟩⟩,⟨⟨(R Z296 u66 66),Z1231,Z2309,Z3858⟩,⟨Z539,(R (R Z1470 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3958⟩,⟨(R u16 Z725 16),Z1779,(R Z2911 u128 128),Z4060⟩,⟨(R u82 Z1011 82),Z2019,Z3339,(R u82 Z1011 82)⟩⟩,⟨⟨Z335,(R u82 Z1319 82),Z2358,Z3897⟩,⟨Z565,Z1516,Z2700,Z3976⟩,⟨(R u16 Z787 16),(R u98 Z1838 98),Z2969,Z4085⟩,⟨Z1070,Z2055,Z3579,Z1070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z1089 18),Z2060,Z3595⟩,⟨Z345,(R u82 Z1329 82),Z2364,Z3903⟩,⟨(R Z612 u80 80),Z1534,(R (R Z2747 u119 119) u125 125),Z3981⟩,⟨(R u16 Z792 16),Z1866,Z2998,Z4105⟩⟩,⟨⟨Z172,(R u55 Z1136 55),(R Z2112 u97 97),Z3737⟩,⟨(R Z401 u80 80),(R u95 Z1378 95),(R u16 Z2448 16),Z3923⟩,⟨Z650,(R u127 (R u95 Z1589 95) 127),(R Z2802 u114 114),Z4017⟩,⟨(R u82 Z903 82),Z1905,Z3112,Z4124⟩⟩,⟨⟨(R u65 Z237 65),Z1217,(R (R Z2222 u111 111) u123 123),Z3813⟩,⟨Z455,Z1436,(R u34 (R u18 Z2560 18) 34),Z3944⟩,⟨Z706,(R u34 (R u1 Z1669 1) 34),(R u55 Z2862 55),Z4035⟩,⟨Z967,Z1988,(R (R Z3224 u125 125) u128 128),Z967⟩⟩,⟨⟨Z310,Z1268,(R (R Z2326 u111 111) u125 125),Z3866⟩,⟨Z546,Z1481,Z2680,Z3963⟩,⟨(R u95 Z767 95),Z1790,(R (R Z2935 u59 59) u61 61),(R Z4068 u43 43)⟩,⟨Z1037,Z2041,Z3488,Z1037⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1108 82),(R Z2086 u43 43),Z3620⟩,⟨Z350,Z1337,Z2369,Z3908⟩,⟨(R (R Z616 u80 80) u108 108),Z1539,(R (R Z2752 u119 119) u125 125),Z3988⟩,⟨(R u16 Z796 16),Z1882,Z3007,Z4111⟩⟩,⟨⟨Z187,(R Z1150 u31 31),(R u98 Z2148 98),Z3758⟩,⟨(R u1 Z421 1),(R Z1391 u123 123),(R (R (R Z2483 u80 80) u108 108) u111 111),(R Z3929 u43 43)⟩,⟨Z654,(R u127 (R u95 Z1597 95) 127),(R u63 (R u55 Z2811 55) 63),Z4022⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1936 98),(R (R Z3121 u108 108) u123 123),Z4135⟩⟩,⟨⟨Z275,Z1224,Z2276,Z3820⟩,⟨Z498,Z1440,Z2623,Z3949⟩,⟨(R Z718 u80 80),(R u98 Z1735 98),Z2898,Z4045⟩,⟨(R u82 Z997 82),(R Z2006 u111 111),Z3317,(R u82 Z997 82)⟩⟩,⟨⟨Z328,Z1280,Z2333,Z3875⟩,⟨Z554,(R Z1498 u125 125),Z2691,Z3967⟩,⟨(R u16 Z780 16),(R Z1795 u97 97),Z2958,Z4074⟩,⟨Z1057,Z2045,Z3525,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1115 82),Z2096,Z3639⟩,⟨Z382,(R (R Z1363 u31 31) u59 59),Z2375,Z3914⟩,⟨Z622,Z1545,Z2782,Z3998⟩,⟨(R u18 (R u1 Z840 1) 18),Z1892,(R Z3015 u114 114),(R Z4115 u43 43)⟩⟩,⟨⟨(R u1 Z213 1),(R u95 Z1172 95),(R u98 Z2161 98),Z3764⟩,⟨(R u65 Z440 65),Z1403,Z2488,Z3935⟩,⟨Z665,Z1606,(R u63 (R u55 Z2820 55) 63),Z4026⟩,⟨Z935,(R u98 Z1943 98),(R (R Z3198 u61 61) u64 64),Z4139⟩⟩,⟨⟨Z287,Z1228,(R (R Z2300 u47 47) u61 61),Z3840⟩,⟨Z512,Z1452,(R (R Z2641 u119 119) u123 123),Z3955⟩,⟨Z722,Z1746,(R Z2908 u119 119),(R Z4054 u43 43)⟩,⟨(R u82 Z1008 82),Z2011,Z3333,(R u82 Z1008 82)⟩⟩,⟨⟨Z332,Z1287,Z2345,Z3881⟩,⟨Z559,Z1507,(R Z2696 u114 114),Z3972⟩,⟨(R u16 Z784 16),(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),Z4078⟩,⟨Z1064,Z2052,Z3574,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1126,Z2103,Z3697⟩,⟨Z391,(R u95 Z1368 95),Z2379,Z3918⟩,⟨Z634,Z1551,Z2789,Z4010⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1899 u97 97),(R (R Z3092 u59 59) u64 64),(R Z4120 u43 43)⟩⟩,⟨⟨(R u65 Z227 65),Z1212,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3774⟩,⟨(R u65 Z447 65),Z1426,(R (R Z2538 u97 97) u114 114),Z3939⟩,⟨Z670,(R u95 Z1637 95),(R u63 (R u55 Z2826 55) 63),Z4031⟩,⟨Z961,Z1958,Z3220,Z4158⟩⟩,⟨⟨(R Z298 u66 66),Z1235,Z2320,Z3859⟩,⟨Z542,(R (R Z1471 u31 31) u61 61),Z2647,Z3959⟩,⟨(R u16 Z726 16),Z1780,Z2912,Z4061⟩,⟨(R u82 Z1012 82),Z2020,Z3341,(R u82 Z1012 82)⟩⟩,⟨⟨Z336,(R u82 Z1322 82),Z2359,Z3899⟩,⟨Z593,Z1528,(R u55 Z2704 55),Z3977⟩,⟨(R u16 Z788 16),(R u98 Z1841 98),Z2992,Z4091⟩,⟨Z1074,Z2056,Z3589,Z1074⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
