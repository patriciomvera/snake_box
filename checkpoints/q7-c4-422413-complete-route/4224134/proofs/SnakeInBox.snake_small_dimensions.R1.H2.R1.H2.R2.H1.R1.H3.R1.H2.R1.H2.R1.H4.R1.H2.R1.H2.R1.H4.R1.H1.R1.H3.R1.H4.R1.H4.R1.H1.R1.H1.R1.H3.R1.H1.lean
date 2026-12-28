import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2404612 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 123159932829786) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831894059) (lf 118761685827734) (lf 3178801)) (node (lf 25839664226311) (lf 2039961) (lf 123709890928797) (lf 3260781)) (node (lf 30238247673863) (lf 14564270279) (lf 13355938164705535475754) (lf 95667980976156)) (node (lf 990878240020267148) (lf 12396576851988690042896) (lf 1990843) (lf 11677769774))) (node (node (node (lf 4764852231) (lf 16644874360) (lf 4764852231) (lf 4764852231)) (lf 1417387) (lf 136903762043093) (lf 3547567)) (node (lf 113811198713999) (lf 138550948757660) (lf 6375989279) (lf 3391869)) (node (lf 118209782145171) (lf 129206509478091) (lf 16980484301) (lf 95668115193886)) (node (lf 53328528793629) (lf 8265082710607389065360) (lf 1056831) (lf 16241836086))) (node (node (lf 900812294115631238) (lf 11745443982) (lf 9150593986187843141784) (lf 3244369)) (node (lf 936828446616682632) (lf 696393) (lf 827491) (lf 102264245534736)) (node (lf 972861642219094152) (lf 13758980237) (lf 16309313715) (lf 11678277678)) (node (lf 1859747) (lf 5973385299) (lf 3293443) (lf 13826023502))) (node (node (lf 13624369291) (lf 7852171285) (lf 53332555817045) (lf 3318163)) (node (lf 14161207443) (lf 12027664485213765386246) (lf 15168225446) (lf 100065759117336)) (node (lf 102815008792731) (lf 100949364644900102929465358) (lf 7986667575) (lf 1876131)) (node (lf 12282355879) (lf 9003002018649834406036) (lf 3522845) (lf 117661569302606)))) (node (node (node (node (lf 1597575) (lf 16242131034) (lf 1597575) (lf 1597575)) (lf 129204361732267) (lf 66526426882133) (lf 3326259)) (node (lf 43433863553039) (lf 1414164371814629418) (lf 9298167940976811344028) (lf 3482023)) (node (lf 47830836371463) (lf 15638077641) (lf 130307900334251) (lf 13087506460)) (node (lf 86441664369572614550798358) (lf 123709085573321) (lf 1135040162709586106) (lf 136351119769646))) (node (node (node (lf 10134610055) (lf 136355146301546) (lf 10134610055) (lf 10134610055)) (lf 1941677) (lf 123709622509721) (lf 3260741)) (node (lf 96217938911367) (lf 4228309039) (lf 106390194929471084095537184) (lf 3383707)) (node (lf 118209782145159) (lf 129206509461643) (lf 7449960527) (lf 13087522846)) (node (lf 18143888220177) (lf 12470386349580669698066) (lf 909407) (lf 13087752250))) (node (node (lf 2885787659) (lf 26941189333009) (lf 51133398278171) (lf 3342675)) (node (lf 1204243) (lf 1745091) (lf 1876195) (lf 117657408552976)) (node (lf 50029725442067) (lf 14832738445) (lf 2007157) (lf 12483584058)) (node (lf 1384611) (lf 7852466261) (lf 3514795) (lf 14631329882))) (node (node (lf 9887797121270329483274) (lf 65424633258007) (lf 68725718605909) (lf 3490145)) (node (lf 1220629) (lf 14430101703) (lf 2040041) (lf 113259898847256)) (node (lf 120407194820755) (lf 114912858267791) (lf 113643749955258445950943320) (lf 1982627)) (node (lf 1384489) (lf 48934106587159) (lf 3473695) (lf 128656685744206)))) (node (node (node (node (lf 1335443) (lf 128657893703776) (lf 1335443) (lf 1335443)) (lf 129204361715851) (lf 66526426882121) (lf 3522871)) (node (lf 87420906365067) (lf 12550758555) (lf 6510338135) (lf 3342711)) (node (lf 118207768879251) (lf 15638012041) (lf 1062978719843958954) (lf 123155772080156)) (node (lf 87421577519247) (lf 14027448465) (lf 1711438235534524508) (lf 13087719478))) (node (node (node (lf 13355901063) (lf 138555109113976) (lf 13355901063) (lf 13355901063)) (lf 61026049810471) (lf 136904298930389) (lf 3211591)) (node (lf 6420178585566483398790) (lf 581699) (lf 123709823844560) (lf 3506559)) (node (lf 1253401) (lf 1679437) (lf 1933544) (lf 123155906297886)) (node (lf 1335331) (lf 133605361361107) (lf 8658067577) (lf 123157785346106))) (node (node (lf 5033385995) (lf 32439284424723) (lf 12765570287405265141786) (lf 3490135)) (node (lf 5570224147) (lf 1745101) (lf 15638225095) (lf 128652524994576)) (node (lf 50029859659795) (lf 61028331806795) (lf 13724936101521842143284) (lf 13825064995)) (node (lf 1876141) (lf 14832804051) (lf 3244301) (lf 1876163))) (node (node (lf 112710479126669) (lf 12282388647) (lf 68725987057741) (lf 3342691)) (node (lf 116558434312338) (lf 7896134315035445444742) (lf 16712016073) (lf 10201374744)) (node (lf 8043618171440365453450) (lf 113813011087502) (lf 16712016089) (lf 100067235512366)) (node (lf 15637749927) (lf 103367511432038939215151126) (lf 3227941) (lf 119861129461846)))) (node (node (node (node (lf 2617319431) (lf 15704342629) (lf 2617319431) (lf 2617319431)) (lf 3020251149) (lf 66526963769417) (lf 3473723)) (node (lf 96216999387271) (lf 2072763) (lf 6376087631) (lf 3506553)) (node (lf 118207768879239) (lf 50033081278475) (lf 13429720636300764741676) (lf 16241623068)) (node (lf 10671538318) (lf 15101206729) (lf 2072813) (lf 123157516910646))) (node (node (lf 40133852274697) (lf 91277957943849737030778894) (lf 123709622395033) (lf 3408207)) (node (lf 114908697059469) (lf 1630403) (lf 1859683) (lf 86871082516496)) (node (lf 10268893321) (lf 7315496973) (lf 16443662563) (lf 16241639454)) (node (lf 811043) (lf 8043744303020015894674) (lf 3187075) (lf 16241868858))) (node (node (lf 10403045515) (lf 837769598262853778) (lf 14832853147) (lf 3440987)) (node (lf 10134659219) (lf 1630279) (lf 15571108038) (lf 85772107743256)) (node (lf 50031738707987) (lf 61028331806735) (lf 1135041812513980628) (lf 14630469667)) (node (lf 30239724199943) (lf 16443449557) (lf 3490073) (lf 1982659))) (node (node (lf 1171471) (lf 1499289) (lf 139103322218715) (lf 3359083)) (node (lf 30238247673875) (lf 5973352521) (lf 61030211084331) (lf 136349643374616)) (node (lf 121506572230805) (lf 53331750412361) (lf 2072795) (lf 113261375242286)) (node (lf 1400875) (lf 119311441649815) (lf 3440943) (lf 128657222615126))))) (node (node (node (node (node (lf 1138823) (lf 14630559834) (lf 1138823) (lf 1138823)) (lf 90068884478223274941366282) (lf 118211594469526) (lf 3162419)) (node (lf 43431850270727) (lf 136351657033880) (lf 139103322218701) (lf 3309933)) (node (lf 47832447000599) (lf 15638012103) (lf 13355938164705535279146) (lf 100066027552796)) (node (lf 1302559) (lf 123709085573325) (lf 1925339) (lf 15369355310))) (node (node (node (lf 9597689991) (lf 16912449637) (lf 9597689991) (lf 9597689991)) (lf 11611234445) (lf 119311441764505) (lf 3178821)) (node (lf 96217938911371) (lf 4228341815) (lf 1843297) (lf 3416479)) (node (lf 100615985488007) (lf 113813212455051) (lf 16980484269) (lf 100066161770526)) (node (lf 18144022437905) (lf 1728595) (lf 974959) (lf 136351656640566))) (node (node (lf 900812294652502150) (lf 11745411214) (lf 9150593986187708924056) (lf 3162451)) (node (lf 114358941237388) (lf 11953940565911115726914) (lf 860261) (lf 9664225296)) (node (lf 1269787) (lf 14832771277) (lf 16309182643) (lf 12214255651)) (node (lf 434217) (lf 6241820755) (lf 3326211) (lf 14362001475))) (node (node (lf 13624500363) (lf 1499191) (lf 53332555817037) (lf 3375457)) (node (lf 12013756563) (lf 118211393167559) (lf 1908841) (lf 102264782405656)) (node (lf 120407194837147) (lf 100949364644900102929432590) (lf 1684412239320891446) (lf 15704342563)) (node (lf 11745419399) (lf 1761367) (lf 3359007) (lf 119860592590926)))) (node (node (node (node (lf 1204363) (lf 136354072559706) (lf 1204363) (lf 1204363)) (lf 129204227498123) (lf 53332287348809) (lf 3359031)) (node (lf 43432789794827) (lf 1414164371814629402) (lf 9298167940976811278492) (lf 3309941)) (node (lf 47832447049751) (lf 14027399305) (lf 15906726059) (lf 113260167282716)) (node (lf 86441664369572614550798350) (lf 14027448521) (lf 2072701) (lf 138550143057966))) (node (node (node (lf 11208351879) (lf 138554169589866) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 136903762043081) (lf 3293509)) (node (lf 113810124955783) (lf 4228309023) (lf 106390194929471084095471648) (lf 3408255)) (node (lf 6715326495144419672198) (lf 8043708269824413548682) (lf 7449960495) (lf 113260301500446)) (node (lf 53328528777241) (lf 120410953392339) (lf 909375) (lf 113262180548666))) (node (node (lf 1812062219) (lf 1369121227708629008) (lf 12765570287955625001034) (lf 3359063)) (node (lf 1812111379) (lf 1679561) (lf 1908965) (lf 119856431841296)) (node (lf 50029725442059) (lf 15906480269) (lf 68727597867093) (lf 1597475)) (node (lf 1417379) (lf 6241820693) (lf 3547567) (lf 15033172035))) (node (node (lf 95117487743115) (lf 11437512784544503578646) (lf 68725718605901) (lf 3514795)) (node (lf 15944596496403) (lf 118211393151111) (lf 1908937) (lf 117657945423896)) (node (lf 102815008776331) (lf 114363102478534) (lf 13872528070710259515496) (lf 16644333688)) (node (lf 3288670247) (lf 65426915254295) (lf 3490079) (lf 16242032718)))) (node (node (node (node (lf 1597587) (lf 16242180192) (lf 1597587) (lf 1597587)) (lf 8633913990596238000266) (lf 66526426882073) (lf 3359035)) (node (lf 96216999387275) (lf 1532075) (lf 6510338127) (lf 3375481)) (node (lf 87421443301511) (lf 1663051) (lf 1941613) (lf 10469810204)) (node (lf 87421510402190) (lf 15101206733) (lf 1711438235534458972) (lf 113261912113206))) (node (node (lf 13356032135) (lf 91277957943850287122169894) (lf 123709622493337) (lf 3424585)) (node (lf 7600770206283894702214) (lf 614467) (lf 15101296856) (lf 3539327)) (node (lf 48930482233367) (lf 5436448843) (lf 1933520) (lf 10604027934)) (node (lf 319523) (lf 133605361377491) (lf 8658067553) (lf 12483076154))) (node (node (lf 9597722763) (lf 11289650596080848748562) (lf 121510733439179) (lf 3539287)) (node (lf 3422773267) (lf 1876173) (lf 15638225063) (lf 16241524752)) (node (lf 32437673615371) (lf 44535523139599) (lf 139104933028083) (lf 13825761358)) (node (lf 125355869667490) (lf 16443416787) (lf 3178773) (lf 15704342595))) (node (node (lf 112711552868493) (lf 12282290327) (lf 68725987057693) (lf 3178857)) (node (lf 116558702747794) (lf 5436416071) (lf 16712016041) (lf 15369175064)) (node (lf 1286173) (lf 1712209) (lf 136905574121688) (lf 102266258800686)) (node (lf 1384585) (lf 103367511432038939215052822) (lf 3162407) (lf 123159664394326)))) (node (node (node (node (lf 4764803079) (lf 15705350250) (lf 4764803079) (lf 4764803079)) (lf 7315234859) (lf 53332287234073) (lf 3506491)) (node (lf 113809185431687) (lf 1417373) (lf 6376087583) (lf 3187075)) (node (lf 118209782161559) (lf 58829174300683) (lf 16980484331) (lf 136349911810076)) (node (lf 87421510402190) (lf 123709085524113) (lf 1056887) (lf 12214640694))) (node (node (lf 40134926016521) (lf 96218744414351) (lf 136904298930329) (lf 3457359)) (node (lf 114908697059465) (lf 1663171) (lf 1594329250314862626) (lf 10939924496)) (node (lf 14563877015) (lf 14027432139) (lf 16443662547) (lf 136350046027806)) (node (lf 1368227) (lf 8929188018558074372242) (lf 3195139) (lf 136351925076026))) (node (node (lf 11476787339) (lf 1089973376418857106) (lf 14698569931) (lf 3473755)) (node (lf 10403094675) (lf 47834058006599) (lf 15571108006) (lf 86871619387416)) (node (lf 50031738707979) (lf 61028197556295) (lf 1135043461982748884) (lf 14631067738)) (node (lf 10846892702916925472774) (lf 14564368533) (lf 3522841) (lf 16643981379))) (node (node (lf 17043571204107) (lf 2039991) (lf 123709890977949) (lf 3391851)) (node (lf 17044108140551) (lf 5436416009) (lf 59930564976683) (lf 138548666662936)) (node (lf 10537361549) (lf 44535523123217) (lf 2072763) (lf 117659421818926)) (node (lf 32438747504683) (lf 118211661586583) (lf 3457327) (lf 16242098262))))) (node (node (node (node (node (lf 1204359) (lf 15369715802) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 1777753) (lf 3277107)) (node (lf 25840603766799) (lf 1531963) (lf 123709890863261) (lf 3342701)) (node (lf 30238650327059) (lf 13490512009) (lf 13355938164155175485482) (lf 102265050841116)) (node (lf 18144022454287) (lf 14027448525) (lf 1925307) (lf 128654538260526))) (node (node (node (lf 10134560903) (lf 16913309820) (lf 10134560903) (lf 10134560903)) (lf 15906218155) (lf 123709622509769) (lf 3195205)) (node (lf 113810124955787) (lf 4228341807) (lf 53332555735073) (lf 3539325)) (node (lf 118208171532423) (lf 129207314800843) (lf 15906480301) (lf 102265185058846)) (node (lf 53328528793625) (lf 50033618231379) (lf 974943) (lf 138550679928886))) (node (node (lf 1138699) (lf 96218677297294) (lf 1794139) (lf 3277139)) (node (lf 114358941237384) (lf 1646787) (lf 893029) (lf 13087408144)) (node (lf 32437673631771) (lf 15906513101) (lf 133605898215603) (lf 12215148598)) (node (lf 434221) (lf 7852433491) (lf 3449251) (lf 14362894422))) (node (node (lf 15944059559947) (lf 30239992635415) (lf 68725987057755) (lf 3408225)) (node (lf 14161240211) (lf 13893181639) (lf 66527500509225) (lf 10201096216)) (node (lf 120407060603019) (lf 100949364644899552838074382) (lf 2039929) (lf 15704809578)) (node (lf 12282290311) (lf 48934106587207) (lf 3408159) (lf 123159127523406)))) (node (node (node (node (lf 1335435) (lf 138553095848026) (lf 1335435) (lf 1335435)) (lf 102816082649227) (lf 66526963769431) (lf 3424567)) (node (lf 43432789794823) (lf 1414164371814563866) (lf 9298154428528259072156) (lf 3342709)) (node (lf 47832446984199) (lf 15638143177) (lf 15772442827) (lf 117658213859356)) (node (lf 86441664369572614550765582) (lf 15101206735) (lf 14020102025498824900700) (lf 102266795671606))) (node (node (node (lf 13355835527) (lf 16644980856) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 119311441666201) (lf 3342661)) (node (lf 113811198697607) (lf 4228243487) (lf 106390194929471083827036192) (lf 3441023)) (node (lf 7896026202252887867526) (lf 8634004080183119200394) (lf 7449731119) (lf 117658348077086)) (node (lf 53328528777233) (lf 133605092925651) (lf 778303) (lf 117660227125306))) (node (node (lf 2885804043) (lf 1466419) (lf 12765570287955625000986) (lf 3408215)) (node (lf 3422724115) (lf 1745097) (lf 1941733) (lf 123154966773776)) (node (lf 50031738724379) (lf 1695823) (lf 68727597867061) (lf 1335363)) (node (lf 1417385) (lf 7852433429) (lf 3383707) (lf 15033983072))) (node (node (lf 95118293049483) (lf 11437512784544503480342) (lf 68725718605853) (lf 3539297)) (node (lf 10182981059645553156114) (lf 13893165191) (lf 1908905) (lf 119856968712216)) (node (lf 120407194820747) (lf 114363102478478) (lf 13872528070710259515480) (lf 16912449571)) (node (lf 7046766601) (lf 65426781003799) (lf 3522847) (lf 136353267253326)))) (node (node (node (node (lf 873787397950750854) (lf 136354475212896) (lf 873787397950750854) (lf 873787397950750854)) (lf 8633913991695749628042) (lf 66526963769429) (lf 3391803)) (node (lf 113809185431691) (lf 1532077) (lf 6510338079) (lf 3424633)) (node (lf 100615985504407) (lf 50033081294923) (lf 68726792478797) (lf 15369207836)) (node (lf 10671571094) (lf 123709085556881) (lf 16980549853) (lf 117659958689846))) (node (node (lf 13745036271623) (lf 91277957943850287122169870) (lf 136903762026649) (lf 3293515)) (node (lf 7600842263877932630150) (lf 680003) (lf 15101296848) (lf 83572547584016)) (node (lf 10330573015638421454868) (lf 7315497035) (lf 1900752) (lf 15369224222)) (node (lf 352291) (lf 120410953375891) (lf 8658034785) (lf 15369453626))) (node (node (lf 10403029131) (lf 11289668610479358230546) (lf 121510733439131) (lf 3359067)) (node (lf 5570256915) (lf 1876181) (lf 15637995687) (lf 136349106503696)) (node (lf 50029859659787) (lf 61028331806791) (lf 136905641320661) (lf 14362001443)) (node (lf 1368103) (lf 14295916693) (lf 3375385) (lf 15705071722))) (node (node (lf 918828891648401546) (lf 100617260679318) (lf 123709890978005) (lf 3211625)) (node (lf 1237015) (lf 5973286983) (lf 1925227) (lf 128653061865496)) (node (lf 10478164982626875818004) (lf 53331750412365) (lf 2072819) (lf 11677491246)) (node (lf 1908905) (lf 103367511432038389123694614) (lf 3309867) (lf 14362124374)))) (node (node (node (node (lf 1543626759) (lf 1982565) (lf 1543626759) (lf 1543626759)) (lf 7315267629) (lf 66526963769369) (lf 3522875)) (node (lf 96217938927759) (lf 2072749) (lf 6376054863) (lf 3219847)) (node (lf 100615985488019) (lf 99740291179273090748661770) (lf 15906726093) (lf 138548935098396)) (node (lf 18144022470681) (lf 14027399313) (lf 1056879) (lf 15369420854))) (node (node (lf 84122371432583) (lf 96218677297294) (lf 9150593986187843240136) (lf 3490127)) (node (lf 79724123619464) (lf 1728707) (lf 16309379299) (lf 95667175669776)) (node (lf 14563877013) (lf 14832738507) (lf 134706483716307) (lf 138549069316126)) (node (lf 1400995) (lf 8929206032956583854226) (lf 3227907) (lf 138550948364346))) (node (node (lf 13624270987) (lf 3557187605) (lf 990912328639266970) (lf 3490139)) (node (lf 10403111059) (lf 47834057990151) (lf 127558517047462) (lf 10939990040)) (node (lf 87421711769747) (lf 61028197556239) (lf 8121147479) (lf 15033720928)) (node (lf 96218610196615) (lf 16443482325) (lf 3391773) (lf 16644595832))) (node (node (lf 25839664226315) (lf 1384601) (lf 121510733455517) (lf 3457387)) (node (lf 30238650343447) (lf 99135754527527676485877768) (lf 61030076604459) (lf 86871887822876)) (node (lf 14832345243) (lf 53331750412305) (lf 1990891) (lf 119858445107246)) (node (lf 58827831877675) (lf 118761685926086) (lf 3506479) (lf 136353804124246))))) (node (node (node (node (node (lf 1335431) (lf 128657491050586) (lf 1335431) (lf 1335431)) (lf 96218878664843) (lf 53332287348821) (lf 3309875)) (node (lf 43432789811215) (lf 32439015923739) (lf 9298167940976811344076) (lf 3285391)) (node (lf 30238650327047) (lf 14564335817) (lf 15906726115) (lf 10469531676)) (node (lf 17044242358287) (lf 114912858316945) (lf 1794235) (lf 16241770542))) (node (node (node (lf 13355786375) (lf 16242262122) (lf 13355786375) (lf 13355786375)) (lf 1417357) (lf 136904298930391) (lf 3227973)) (node (lf 113811198697611) (lf 4228341791) (lf 106390194929471084095537232) (lf 3359103)) (node (lf 118209782210711) (lf 120410416439435) (lf 9298226494919463764140) (lf 10603749406)) (node (lf 53328528793617) (lf 50033618214931) (lf 974911) (lf 12482797626))) (node (node (lf 1006739467) (lf 26941189365777) (lf 52233044189259) (lf 3293523)) (node (lf 114358941221000) (lf 1679555) (lf 958565) (lf 113259361976336)) (node (lf 50029859676187) (lf 15906611405) (lf 1099011914909499570) (lf 12482723875)) (node (lf 10773348927599370633250) (lf 5704933397) (lf 3482023) (lf 14630469699))) (node (node (lf 42333143965709) (lf 65424633258023) (lf 53332555816989) (lf 3440993)) (node (lf 14161436819) (lf 14430052551) (lf 1621353596925313064) (lf 13087473688)) (node (lf 102815008776339) (lf 114912858300559) (lf 66528440393817) (lf 1982499)) (node (lf 6715398561535624495238) (lf 65426915254355) (lf 3440927) (lf 15369617486)))) (node (node (node (node (lf 1597579) (lf 15369764960) (lf 1597579) (lf 1597579)) (lf 129205167055019) (lf 53332287348761) (lf 3506487)) (node (lf 43433863667727) (lf 11584834533905444192282) (lf 6510338139) (lf 3252619)) (node (lf 87421443301523) (lf 14564270217) (lf 15772442795) (lf 119857237147676)) (node (lf 86441664369572064459407374) (lf 123709085573265) (lf 1711438235534524524) (lf 12214362166))) (node (node (node (lf 11208417415) (lf 16913416316) (lf 11208417415) (lf 11208417415)) (lf 26941189349415) (lf 136903762043033) (lf 3162439)) (node (lf 113811198828687) (lf 1597507) (lf 123709890961617) (lf 3473791)) (node (lf 7896026205551422750854) (lf 8634058123378647646346) (lf 15839592656) (lf 119857371365406)) (node (lf 53328528744465) (lf 118211795902611) (lf 14093888997944969642046) (lf 119859250413626))) (node (node (lf 2885902347) (lf 32439284441139) (lf 12765570287955624935450) (lf 3424599)) (node (lf 3422740499) (lf 1876169) (lf 2007269) (lf 15369109520)) (node (lf 32437673615379) (lf 44535523139655) (lf 13724918087123332661300) (lf 1597603)) (node (lf 1876137) (lf 14564368595) (lf 3178765) (lf 1597541))) (node (node (lf 95118293082253) (lf 93696104730988573316399126) (lf 68725987057749) (lf 3309923)) (node (lf 117108525703317) (lf 14430036103) (lf 16712016041) (lf 123155503644696)) (node (lf 120409073901723) (lf 114363102445710) (lf 13872528070710259417176) (lf 16912769148)) (node (lf 1384615) (lf 103367511432038939215151174) (lf 3178789) (lf 138552290541646)))) (node (node (node (node (lf 1006706695) (lf 138553498501216) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 53332287332377) (lf 3440955)) (node (lf 87420906365063) (lf 1532061) (lf 6376087639) (lf 3449251)) (node (lf 118208171548823) (lf 58829979639883) (lf 68726792478765) (lf 128653330300956)) (node (lf 10671571086) (lf 14027432081) (lf 16980484317) (lf 119858981978166))) (node (node (lf 22541666230281) (lf 91277957943850287122137102) (lf 136904298930377) (lf 3359055)) (node (lf 1187857) (lf 811075) (lf 15101264080) (lf 85771570872336)) (node (lf 10330573015638421454856) (lf 6241787981) (lf 15839592656) (lf 128653464518686)) (node (lf 417827) (lf 133605092909203) (lf 3162371) (lf 128655343566906))) (node (node (lf 13624254603) (lf 133602945163411) (lf 14832853195) (lf 3391835)) (node (lf 5570453523) (lf 1026937276964864194) (lf 15235342503) (lf 138548129792016)) (node (lf 50031738740763) (lf 44535523106831) (lf 1135043461982863588) (lf 14362632278)) (node (lf 30239724216359) (lf 14832836821) (lf 3424537) (lf 1982531))) (node (node (lf 918828892453707914) (lf 1499305) (lf 123709890977997) (lf 3342697)) (node (lf 17044108140563) (lf 7047028807) (lf 61030211084363) (lf 16241590296)) (node (lf 10478164982626875817996) (lf 44535523155985) (lf 2072811) (lf 13087653934)) (node (lf 15637749897) (lf 119311441748119) (lf 3326251) (lf 15369683030)))) (node (node (node (node (lf 2617368583) (lf 1982693) (lf 2617368583) (lf 2617368583)) (lf 7315234829) (lf 123709622509781) (lf 3350935)) (node (lf 113810124972175) (lf 2072733) (lf 6376054815) (lf 3375485)) (node (lf 118208171532435) (lf 120410416455883) (lf 15906726061) (lf 10940039198)) (node (lf 18144022470673) (lf 15101206673) (lf 1056863) (lf 128655075131446))) (node (node (lf 110512261177481) (lf 11745444006) (lf 9150562459341049888920) (lf 3539279)) (node (lf 936828446616682632) (lf 1859779) (lf 8929278099347788546210) (lf 100065222246416)) (node (lf 14563877001) (lf 15906480331) (lf 16309313747) (lf 11677319203)) (node (lf 1466531) (lf 1744981) (lf 3260675) (lf 13825065027))) (node (node (lf 11476885643) (lf 7852171315) (lf 1810525) (lf 3539291)) (node (lf 12013723795) (lf 12027628456416746422278) (lf 15570878630) (lf 95667712540696)) (node (lf 87421711769739) (lf 100949364644900102929465414) (lf 8121147447) (lf 1335397)) (node (lf 11745435815) (lf 14832803989) (lf 3490077) (lf 16913031292))) (node (node (lf 43431850270731) (lf 2039977) (lf 139103322218709) (lf 3244397)) (node (lf 47830836387863) (lf 14027399367) (lf 13355938164705535475786) (lf 10940022812)) (node (lf 14832345229) (lf 53331750363153) (lf 1990875) (lf 123156980039726)) (node (lf 32438747488267) (lf 118761685926038) (lf 3522863) (lf 138552827412566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb5a419c3b307f9 0xdcc1b64835860e 0x178e35485e2906f 0xdb22fcc6970bf1) (w 0x1a5c34a4839870e 0x20f60ab87b09077 0xb5a41fc4bd09b1 0x1a5c333442d885a)) (q (w 0x178c33146958d2a 0x173435385ae9083 0x210e35486928b9b 0x198c353c6a90d4d) (w 0x12b4423c5af108b 0x184e35486129093 0x182a353c6a70d25 0xa41b7460b9086))) (q (q (w 0x213619d88349097 0x172c2f6484f86de 0x214e35885ae90a3 0x17b42d785cb0d65) (w 0x215616c836e8bdb 0x215e24784910fe1 0x215c3f984971001 0x21660ab818a90af)) (q (w 0x216e3c4855d0ef5 0x21762ae85610f45 0x21743fe855f0f29 0x213e427837090bf) (w 0x218624784950e5d 0x2184400849b0e61 0x218e100823490c3 0x17bc301c69b0c05)))) (q (q (q (w 0xdaa432c1c704a6 0x163a191c3850646 0x14c2433c5b10a9a 0x1002434c535068a) (w 0x632435c2ff060e 0x21b615581a501fa 0x14c2437c51b0a5d 0x10e425b487189d2)) (q (w 0x1a84351866490e7 0x21de1c684b690eb 0x65243cc1170331 0x1c843bd887b822e) (w 0x45408b879490fb 0x2bc0cb487f832a 0x1f143ab80149103 0x1dc405787929107))) (q (q (w 0x1d140518014910b 0x19a2443c7710f22 0x1a2431d48898cd6 0x222e1cc84b68c77) (w 0x183231ec66b0c79 0x210425545c58b8a 0x223e24b872e911b 0x1952448c2a30e49)) (q (w 0x224e33186558d52 0x185244ac5c90c35 0x22662f288978d46 0x5244ac8950cb9) (w 0x1a7a3adc7c90eb6 0x1f7c00a489b8caa 0x1f3400a489d8ede 0x1d2400a489f8eba))))) (q (q (q (q (w 0x5740af88a18f52 0x11fc1c482d69147 0x229625984b70906 0x16ba453c2e906d5) (w 0xe0c25a46ad8d5a 0x10e421982d70906 0x11fc16b48a9914a 0x9f40e944838906)) (q (w 0x10b6211842c9157 0x1fc2456c1e1047d 0x1f8a457c499093a 0x17ea458c75b014a) (w 0x2943f245c78b8e 0xe0c16b45fb913e 0x1cac24f87e09167 0x128424e872c916b))) (q (q (w 0x125c40248b5916a 0x1d8400a48b78fee 0x183a45cc2d70ec3 0x22ee2f5826d0b92) (w 0x179c327c6970c9d 0x192a45fc3f3117b 0x1574418464b8d52 0x17142f348c18ffe)) (q (w 0x1fb42af87929187 0x1c8c2b0872c918b 0x1e443a28014918f 0x17fe2e585fe9193) (w 0x9d2465c2070481 0x10343d148cd83c2 0x198a467c7990f2a 0x1a8c35048d18c96)))) (q (q (q (w 0x17ae2e485ea8d43 0x234e3f9855d1029 0x17262e486690955 0x5ac334c0a5032d) (w 0x1d1414a88aa91ab 0x9023a2c78d0f3a 0x1d5c0e948ab815e 0x188c16147578fee)) (q (w 0x20943b781d291af 0x209614e81d28edf 0x9f43a487b50f7a 0x1eb42ae87ba8e93) (w 0x10a421d885e91b3 0x1c8c2af873a91b7 0x237e051819691bb 0x59c470c10f0329))) (q (q (w 0x127c248873091c7 0x6ec0df827491cb 0x23a6051819a91cf 0x23ae15c82bd0805) (w 0x2052476c0af0335 0x652477c7990abe 0x1aa431b48f182d2 0xd8c47ac66311e7)) (q (w 0x23e6351865691ef 0xdba47dc5b10e79 0xe343f748fd85d2 0x240631d85e891ff) (w 0x16c440a490386c6 0x13b426f49058b66 0x209440b490783be 0x1832412c75d101e)))))) (q (q (q (q (q (w 0x17405845f98bf2 0x1fda306c36f06d6 0xb5a484c735093e 0x12d41b582bb067a) (w 0x243645f818c9217 0x243e39082a70ee5 0x243c15682a50e49 0x223e447872c921f)) (q (w 0x223c24f849b0fe1 0x1ca424f87c4911f 0x1cac29487369223 0x24562c087389227) (w 0x245e15c82bf09c1 0x24663a087770029 0x239e47588e70029 0x36c1ef817901e5))) (q (q (w 0x1f043a9801481e7 0x1fcc24a872c82f3 0x1254407475391ca 0x125438f48e58e6a) (w 0x51c400475d8eba 0x834120491b8e22 0x108c1d783fe923b 0x1ac633586b0923f)) (q (w 0x14d22f6c5ed0319 0x1e22490c307061a 0x2042491c77b081a 0x2002492c77f0a56) (w 0x249e388881708da 0xdba33cc6a90cf1 0x80414646a985da 0x24ae0e682829253)))) (q (q (q (w 0x14d429883450a4d 0x15ba496c1cf03ea 0x47c00a492f8d26 0xdcc1b74931824a) (w 0x24d61b985329267 0x8e249bc4cd0a4d 0x126440045f98bf2 0x1a6c2db49398fca)) (q (w 0x71c00085ef1277 0x1c9404f86c0927b 0x10742b6493f8f56 0x250e10082389283) (w 0x16de2dc85b70001 0x15ba2dcc03106dd 0x1e22305c26d0c16 0x1faa4a2c7bb0402))) (q (q (w 0x1f8a4a3c8130926 0x24e649c848f0926 0x18724a4c38b05ad 0x2ac0cc45cb8b96) (w 0xc9619283708c3b 0xe824a5c2ed06e1 0xe8629885330612 0x1caa34ac6950add)) (q (w 0x1cc24a6c493092a 0x25364a687e50942 0x253e3cc84950e45 0x1ca24a8c38b06d5) (w 0x1d7400a889f092a 0x19f6344867c8ebb 0x88412046898c32 0x255602f824492a7))))) (q (q (q (q (w 0x1a2628186890519 0xa2233dc6a30cf5 0x123c45849578b96 0x24e41a680ab0bf6) (w 0x22c6289852e8bf7 0x188c321c69b0c85 0x256e1c684b092b3 0x257605580af1231)) (q (w 0x31a4afc4e30add 0x7541364961861e 0x2596174837092c7 0xb5a4b3c47705ad) (w 0x21ac1ff896987ae 0x2bc1b6496b8686 0x25be171836a92db 0xb5a31bc8430c6d))) (q (q (w 0x100a421c41f084a 0xe34299497185d6 0x25d621b82d692e7 0xb5a4bbc8430801) (w 0x15642b9497987a2 0x25ee23a89668ab3 0x185630a86a30c71 0x22ca281c67d0a05)) (q (w 0xe341b548b38712 0x25fe057837092fb 0x26063ad84971105 0x1b7637386dd0029) (w 0x260e3f384991009 0x188a4c2c0910185 0x188e16180011276 0x24ee12782511279)))) (q (q (q (w 0x5e20e4c1c90029 0xb5a49ec75b0932 0x2440cb49878732 0x1e5c24c87929313) (w 0x12dc1a184b29317 0xb2c168843f131b 0x1f8c24b87e0931f 0x3740cc48af915e)) (q (w 0x1f9a4c9c1971323 0x220a4cac7f7093a 0x12ca4cbc179093a 0x1f024ccc4b5060e) (w 0x1c324cdc7c5093a 0x1df24cec7f1029a 0xb5a4cfc77b092e 0x122a01fc1cf007e))) (q (q (w 0xffa244c48905a2 0x2104254448b8766 0x25062af89409343 0x268e24f80ff0311) (w 0x12d24d2c6a30bc9 0x1a9c2b649a7872a 0x211c25446a78b5e 0x26a647c86aa908f)) (q (w 0x4da4d5c5af0896 0xc643114037806e 0xbfc26f49ad862a 0x109c1ff49af8612) (w 0x9ac461818c9363 0x149e1a385269367 0xf861fd83f907c1 0x7cc01383050085))))))) (q (q (q (q (q (q (w 0xc162748534804f 0x26d61f988d10959 0x26de0ab82a70311 0x26dc32bc9a50cad) (w 0x188a4d2c157089e 0xb5a4dcc3a7074a 0x25d24ddc4390866 0xe4c4c349758862)) (q (w 0xc5c0a3844e937b 0x5410381d2937f 0xb5a4e0c1e303be 0x210425649c38a4a) (w 0xa9c0a28188938b 0x3fc20788be938f 0x67c36c49c99346 0x8c02149cb8d6a))) (q (q (w 0x100a4e6c0c70186 0x119422749cf85d2 0xdbc015860c93a3 0x18402c836c93a7) (w 0x113444984a893ab 0x275e0b181969127 0x6324ecc8c304d5 0x6224edc3f1117a)) (q (w 0x22fc0c449dd938a 0x277e155810b117f 0x6ac390815f0e01 0x13b426d49e1834a) (w 0x27961bc84ac93c7 0x1b7a4f3c41d0951 0x1ac432849e9834a 0x16ba358c3f30b5e)))) (q (q (q (w 0x11cc42346ab8d56 0x27b6232884693d7 0x2f2316c62d0585 0x19ac32849ef8272) (w 0x42c15586b08ca3 0x27c61b9835e8d63 0xa3c4f9c5cb0d65 0x21040c449f58b5e)) (q (w 0x1846310861093ef 0x27e62d7826b0d66 0xc41ff49fb8206 0xdcc1b549fd87fa) (w 0xbac014837093ff 0x21040c54a0192e2 0x42c0c44a038956 0x18ac330868a940b))) (q (q (w 0x136a2a8c2c30aa2 0xb0a503c4ef03de 0xcc17846278c4e 0x1382504c4d909b6) (w 0x13a42b94a0b85da 0x27a64f48720941b 0x1d0400a89310222 0x55c14747418eee)) (q (w 0x283e0ab844e9263 0x28461f988d1094d 0x16ba315c62b0585 0x23d42554a138936) (w 0xb0a50ac08706c2 0x23dc256495992b2 0x1976335865c91ef 0x1dca4f9c9f30b5d))))) (q (q (q (q (w 0x27cc1454a178546 0x284c42284aa93e7 0x26a4226484588ca 0xf5c25b49a98b5e) (w 0x138c2984a13896a 0x286e17483fc9433 0x62a50ec2d906c5 0x96a481c0871206)) (q (w 0x6ec0f3425b837e 0xee615e83b883cf 0xbc225fc1c1097d 0xaf41de42f18572) (w 0x84e0de8212877b 0xeea195c2bb0655 0x133c2ab43bb857a 0x9660df82588aaf))) (q (q (w 0x8522adc4cf0ab5 0xaec1974215837a 0xcb615d832c865f 0x2182426c2bb1099) (w 0x2944ae45fb8bf6 0x80e0da820292bb 0xb82273c4c309cd 0xacc18e42e18562)) (q (w 0x153e263854e863b 0x94a12ac1b704a9 0x131428c4253836e 0xea615a83a88a33) (w 0xb7a0edc1b303b5 0x6e425d42df8562 0x12ee13c87448373 0x247a3a2c49510d9)))) (q (q (q (w 0x16d44a0486d8222 0x250624d89b6923f 0x28124dbc48f13a1 0x6dc43249d18556) (w 0x25ae475896a90cb 0x26ca4e0c1bd1381 0x12444da49b38556 0x26b615989ac936b)) (q (w 0x27224f6c48f13d9 0xad44dc49c9892a 0x28162488a109373 0x224a4eec49513b9) (w 0x15843584893891e 0x240e25089028d63 0x27ea422c4951089 0x170400049fb8ac2))) (q (q (w 0x170e2e180008b83 0x22ddc5bb0001 0x16fc00045bd8b7a 0x16fe2f781c68003) (w 0xb0a0e3c5f1038d 0x18a416145ef8c4a 0xbf631982fc8587 0x16ba2b1c6910ac5)) (q (w 0x1abc2d745f18d66 0x177635185dc8b5f 0xbf22ebc6970bad 0x19ac2ec42fd8d2e) (w 0x177e33585de8bb3 0x17822edc6210bb5 0x1a6c31745e18c42 0x17ce34d85f28c43)))))) (q (q (q (q (q (w 0x17ba2ddc69d0b75 0x1a3c2de45ef8d3a 0x71e34781c68b7b 0x1a02312c68f0c4d) (w 0x1a1c00046278d0e 0xb0e34382c28003 0x191a314c6610c69 0x19842e0462f8cc2)) (q (w 0x18ae330862a8b83 0x18222fbc61f0bed 0x187c2e146098c3e 0x6ee0dd80148b87) (w 0x520e0c1c10029 0x6f400a41b18362 0x6fe0df8014837b 0x520e5c1cb0029))) (q (q (w 0x1d7c00a461f8e9a 0x18d638f80148c67 0x52323c7690029 0x1dac00a46618dfe) (w 0x1a063b280148cd7 0x74a00ac6bb0029 0x340e94007800e 0x4600881d2801b)) (q (w 0x6e20e9c74f03a5 0x1d820dcc4c1056e 0x132425f44c18fa2 0x70615f81c0897f) (w 0x187a0d8c74b0361 0x1f3c319461f855e 0x74e3e881d28c67 0x191a31ac7290c69)))) (q (q (q (w 0x1c2433046478fb2 0x19ae3ee866a8cc3 0x52340c7d50d01 0x127c4e840158d8a) (w 0x1a3e15289288d0f 0x27b2348c49b1349 0x6944e446978b66 0x1a7624f86b08d37)) (q (w 0x18e2351c5b31089 0x9ec3b846af91f2 0xa2a359c2a30d63 0x15d43c546bb829a) (w 0x3400381be8dff 0x1d2e1a385328e3f 0x94c1d4862f0c0d 0x181e2e086068e9b))) (q (q (w 0x62a3a7c1470d0d 0xcba3afc3651202 0xdbc1b5876180ba 0x1da650d87788ecb) (w 0x1dae1d883ad133d 0x4541f884130dbd 0x1fc0cc89b901ea 0x1af416e82db00f2)) (q (w 0xdcc1cf835f06c2 0x243c15184b70ee2 0x1e043bd885b0d56 0x1f3e3c487730e7e) (w 0xb641af8373096d 0x145450687cf07fa 0x18ec327869f0b26 0x196c32c88f90caa))))) (q (q (q (q (w 0xf74380814d089e 0x117c1eb848107a2 0x1f3e18b85290ee6 0x5342c9889b089d) (w 0x155450647d188da 0xb7416d86228aab 0xd840758047108b 0x18ec0ba817706be)) (q (w 0x113c32f865b0bc2 0x11e236814d0352 0x1640ae81e50375 0x226e0cc819504ea) (w 0x57c0cb80530301 0x48c08e81c09203 0x1a44dc5411136 0x95c0df84ed0536))) (q (q (w 0x240444d85471412 0x1f4428a80469137 0xe7c35e889b0e02 0xa8c25a877106e6) (w 0x1e043c18777121e 0x15d43c5873f0eea 0xc5c29485810ee6 0x1e142bf877d0ef2)) (q (w 0x26e2023c77b0afa 0x50c227845108d6 0x21c03f8721032e 0x1af416e82db00f2) (w 0xdcc1cf835f06c2 0x18f439f8781096a 0x11c355885311f2 0xf643bd885b0dbe)))) (q (q (q (w 0xf6c1e7843312ea 0xc5c3e784b3083e 0x15f43c287790a52 0x1ddc3c182d7077e) (w 0x1df42c085750f16 0xe3425a40478afe 0x11c43b83d708d7 0x11e3bb878305ae)) (q (w 0x267c24c841f0ed1 0x15fc3be80470ed6 0x11e3bb878305ae 0xee23b4c46d137d) (w 0x364078476b81c2 0x19c2078c1950302 0x269a3e7c1b90b86 0x1c48c489b890a))) (q (q (w 0x137a494c00d0022 0xb644cfc4e303aa 0x272616d89b8934b 0x11a4e8c00502e1) (w 0x257c29a49ed8726 0x287e1a1874a9423 0x27b425a4047808e 0x15fc3be4047808e)) (q (w 0x2886177840293db 0x1e24511c4310aa9 0x1e0c16b86ff0b62 0x1e22512c0470eee) (w 0x1e2c2d88a27860a 0x1e0c3bb84831453 0x12d40238a250726 0x622023ca250726)))))))) (q (q (q (q (q (q (q (w 0x1642512c8530bd6 0x11c3c34a2b8d3e 0x28be32b844c945b 0xfc2359c6b30ee5) (w 0xac0dd4a318206 0x3fc0d189da9467 0x170c33b49db8826 0x146431586828cef)) (q (w 0x19d633a84e6946b 0x66251bc05d1231 0x1e442a4a39812e 0xe8c1ff485587e6) (w 0x51c236844c9477 0x28fe0168402947b 0x29062b484e30a5d 0xea2494c7831251))) (q (q (w 0xc5c4d5495992b2 0xd3c25349ab8a52 0x23e444483ef0896 0x1ab435588530c9e) (w 0xfbc1aa84a69487 0x196447c864f0cca 0x129c46883ee86ab 0xd54225835106b6)) (q (w 0x8417043559486 0x196608b83fe85c3 0x1c82521c27d1251 0xd842558659030a) (w 0x18f444483a3089e 0x1aac42989ab11f2 0xb841af4a45862e 0x15d43c342e186c2)))) (q (q (q (w 0xef2524c78b148f 0x292e20083fd01c2 0x136233fc67f0a31 0xea2526c2e709d6) (w 0xb0c39081510c8a 0x23e41ba8659089e 0x26ac3558a450746 0x1dd43c08529062e)) (q (w 0x293e06a83a8948b 0x14ba528c57d0f0d 0x14c2529c30305fe 0x1e1252ac5330612) (w 0x10145228a578afa 0x248c20a840d0832 0x1e2420e86df0f0e 0xea4317866e948b))) (q (q (w 0x112c27f80d50372 0x1a7c32a8679136e 0xc5c37f862f8b1a 0x1e1c289857d0f0a) (w 0x26dc527844a8dff 0x18ec49a82e0949f 0x18c43228a4f0cb6 0x18bc28a85ef0586)) (q (w 0xb0e18b87750f02 0x1bfc2be87851492 0x106452285a30ace 0x1e243c38415081a) (w 0x1634290878a8dff 0x1ddc1df83c505ae 0x256452685130f06 0x35425c837906ea))))) (q (q (q (q (w 0x222422784ff094e 0x214c47c867b0d42 0x14a418b89ab0d56 0x1e042898a510f0a) (w 0x2902522c3e30eea 0xde41ba8959078a 0x113c25380d506e6 0x214c41d88f91112)) (q (w 0xc5c4d586ad0d56 0x291452887850a52 0x1e243ba878107c6 0x741b24a418dfe) (w 0x1412522c2dd07e6 0x16dc0278a4f8372 0x18ac46b866f148a 0x113c253837906ea))) (q (q (w 0x23e433d863d1112 0x1ab435588530c9e 0x29443c28529062e 0x1dec1aa83a7074a) (w 0x1cfc3ba87811482 0x3543e74a418dfe 0x112c27f804b0042 0x19e41af8361089e)) (q (w 0x129c33188f30caa 0x3c43904679862e 0x1f440ab887d0e02 0xd2c3c585810ee6) (w 0xefc16b8521068e 0x112c0a180d512b2 0x1e043c18777089e 0x148628987870eea)))) (q (q (q (w 0x2924315854b0b19 0x1a7c27f81b90cde 0x148432d86550cfa 0x1e143c487750f02) (w 0x13fe28987870afa 0x13fc290c4eb0a69 0x19e41b9837906ea 0x1bfc39f87750a26)) (q (w 0x1e1418b855d0b46 0x1e1c52087890afa 0xea416082e089ff 0x42dd86450c62) (w 0x112c025802101aa 0x19541af8361089e 0x86253866311e6 0x1e1418b84ff126a))) (q (q (w 0x29042d1855d0afa 0x1e2439f87750dfe 0x119452442c18f0e 0x15fc3c342c18582) (w 0xb0616082e18efa 0x1d04092811913d1 0x16ee0948a2089ff 0xc0e270830309b5)) (q (w 0x21ba318c2ef0801 0x622322c307061a 0x44448c4679911a 0x26f425a46ff8232) (w 0x14864de85208e83 0x11c16687830eee 0xb06160877f0f0e 0x12ca437c0ff0bd9)))))) (q (q (q (q (q (w 0x28b2446c741083e 0xb9c52549e98732 0x3d451d4a21859a 0x29260a589b89483) (w 0x1b7a517ca2f0311 0x6bc35e4a4b8502 0x65c27f86df0122 0x1dec390819510fa)) (q (w 0x17262e4885290fb 0x11cc25588750b25 0x3c61ea80f090eb 0x136c26c803303cd) (w 0x96e12d827487ab 0x287252cc12303ca 0x28760cd840100f2 0xb5a52dc3cf1099))) (q (q (w 0x18c2215c42b0842 0xc045044a5d8252 0xf742ac4a5f89b2 0x20d22acc4e9141a) (w 0x14ba41ac3d70686 0x3fc4da451d8a3a 0xb345164a61834a 0x29961b9853494c7)) (q (w 0xb0228ec9bd0a39 0x281c1ea4a6789d2 0x20fa503c27b097a 0x82534c301061a) (w 0x168c39f877514ca 0x1e1418b83e30043 0x29ae5338465080a 0x15843b8827b0581)))) (q (q (q (w 0x1e2c5358a6d8ef6 0x29ae523877f14a2 0x11943c283170041 0x144c16140218f16) (w 0xc5c20d84170c5e 0x168c0108a4b08ca 0x299c2b9854907c6 0x29b416087850f16)) (q (w 0xb0e2a98a0c8043 0xb043c38a6b0042 0x1e1c4f68a510efe 0x26dc0a1887c8043) (w 0x214c34b865d034a 0x15f43c28529062e 0xb041f1842f0dbe 0x1014010877f0f0e))) (q (q (w 0x13c3378a4e8aa7 0xde41ba89b90c56 0x19ec2538a45136e 0x198c31e86510cba) (w 0xc5c2e688530d56 0xe9452887850a52 0x11942a9877b06aa 0x1dfc39f87750f02)) (q (w 0x1e2c4f684050042 0x13e3c385750f0e 0x129c2c683731161 0xd5623286630d3e) (w 0x17342a9c52914ad 0x13a4506854906aa 0x13c01087870582 0xbd41af462f8efe))))) (q (q (q (q (w 0xf0406a895906f2 0xc5c4d58515136e 0x15242c6857d0f0a 0x1a7c31e865d0ae6) (w 0x1dd43c085cd10a6 0x13c01082c10f0e 0x299c317877f08ca 0x3563c587870aa6)) (q (w 0xbd602785730581 0xd5429783e513e1 0x119434f858d0a26 0x29443c283171356) (w 0x214c31e82f50a92 0x1dfc23280210b9a 0x281c3c2402194ce 0x35453380210a52))) (q (q (w 0x27b43c582c10f0e 0x1e1c02782c30f0e 0x13c429a40218582 0x1e0c3bb89bd009f) (w 0x843c3804714c6 0x27c0cb40218582 0xb060ae895c81ab 0x662161c2e909b1)) (q (w 0x1af44f0809f09fe 0x6940d7872110fa 0x212c20042f587c6 0x103c518435585d6) (w 0xd5451b836e89e3 0x100227fc2e9114e 0x286c17484ff01c2 0x145614e892889ff)))) (q (q (q (w 0x79a2a9c10b0319 0x1a2c2a7458d8056 0xcf44b4462b8c56 0x1a2e27184de8c5f) (w 0x113a3c0c99f0add 0xdb2425c8530cba 0x4841ff487d8652 0xc8441c4969876e)) (q (w 0x229c19f852e9073 0x10ac4cfc38509d2 0x843bc87830eee 0x1dec2b086b093c3) (w 0x258c26f46b193c2 0x1b7c08183f305b2 0x184432582810ef6 0x9ec33686630ee2))) (q (q (w 0x258e274877f0952 0x1af44f6c3910a69 0x27c63bf86df035e 0x27c421a886905ad) (w 0x1e0c3bb892112c6 0x1ac44f080210ef2 0xc841b546b189d2 0x25261c2894892c7)) (q (w 0x278616b838b009d 0xffa4b7c38b12dd 0x15544f049f1876e 0x1ac418289e1870a) (w 0x843bc87830eee 0x278451346b18f0e 0x1e0c3bb86b1080a 0x1e2401087790f0e))))))) (q (q (q (q (q (q (w 0x246401584e08d63 0x1bfc4e783b70a7e 0x1ddc174884f0646 0xb4422182d10f06) (w 0x159401087790596 0xdba37fc7870d62 0x1d8617488a70ec2 0x1e1c2bf857d0dfe)) (q (w 0x9b237fc0210ef2 0x49c3b8855f0f02 0x273c07a89410e42 0x15fc3b9877d05d2) (w 0xbd401087790b02 0xeb442886111076 0xb5c33686670dbe 0xe141c584a7085a))) (q (q (w 0x1e0c3bb86ff06e6 0x843bc87870efe 0x10f217ac4050d62 0x6021c5c2cb05a2) (w 0x246449489d500da 0xb040ca406d84ae 0x1dc408587210332 0xfcc38080f500da)) (q (w 0x934309864b0d76 0xbb42688547125e 0x138c276876505b2 0x15f401087790a6a) (w 0x15fc3be85810ee6 0xb06030819680db 0x257448c86ff86e2 0x25043908113021e)))) (q (q (q (w 0x42c4a0478181ea 0x1c0427b88749233 0x25740a1815d089e 0x1c863908199032a) (w 0x9e44aec7711232 0x16043b9878b0f02 0x15f43c2857f0efa 0x19b442880210ef2)) (q (w 0x129c33185cd0caa 0x94a3c0c40506e6 0x13dc302828f10ce 0x1ec227800109fa) (w 0x642c81570212 0x1cfc3ba82630e42 0x21443c580210ef2 0x198c32a866d0b96))) (q (q (w 0x101425386650d42 0x3d4068895d01ea 0x1e0416c8a0507de 0x1df42c087730f16) (w 0x1af42be87850afe 0x214401087790722 0x173432a864b0cda 0x10141b984a70cc6)) (q (w 0x1c0414d8a4280f7 0xe4435e807b035a 0xf5c1e783db00da 0x248421e844107b2) (w 0x843bc87870efe 0xe2c42d877b080a 0x1b6358856505ea 0x286c27f83ad1291))))) (q (q (q (q (w 0x1d9203dc7830eee 0x1ec3bc410985c6 0x144c2c9407b8042 0xcfc29942f58a5e) (w 0x14ca220c36b087b 0x8a429944ff8a4a 0x14d427689290a4b 0x110622087648d7b)) (q (w 0x1594491885b12bd 0x14c411489368e43 0x199c41d83850e42 0x1de435e8373094e) (w 0x1594491857d0042 0x1c8618983708d7b 0x1af239fc4ed0a61 0x1e1c3bf806d00f6))) (q (q (w 0x1b63c385750d62 0x282a03dc4e90585 0x119417046b183ca 0x1b6036877f0f16) (w 0x286a170c3cf0779 0x1af6174840101c2 0x1dd607280dd139d 0x12d2036ca4700d9)) (q (w 0x1de40368a631166 0x1e063bb87830042 0x1e1a3c2c11d0329 0x11ec3b2830d107e) (w 0x121451684b70602 0x1b453188b30f02 0x1ddc3c180210ef2 0x216e44a828c8f03)))) (q (q (q (w 0xc34180883f0ec9 0x22cc24684b1107f 0x1e0c010877914c6 0x11c16587810eee) (w 0x1e1c2bf806d0f0e 0x11e18087648043 0xb2c18086450ec9 0x86523802080db)) (q (w 0x14522b8c5710a61 0x14562cc853109e6 0x1e22322c3dd05ad 0x16cc3c585b50a2a) (w 0x28a401045158efe 0x86010851513d2 0x8228ac0fd1365 0x172c1464021948e))) (q (q (w 0xd1e1a3852e8f03 0x274c270478b85ae 0x248e27484d890cf 0x14d24aec38312e9) (w 0x27c0cc495f89da 0x27860a6844c9367 0x281e01780e10375 0x1e4a505c1e30485)) (q (w 0x1e4a513c79f0a52 0x5744644a298a5a 0x1b8251bc0591463 0x107434b4a43822e) (w 0x233c20e8a42948b 0xcba521c4a30f46 0x9021c3c371070e 0xf3c4274a4783f2)))))) (q (q (q (q (q (w 0xbae4b882eb0802 0x170a4b8c15f1461 0xb5a518c14f02a6 0x2322525c4850902) (w 0x293e3ce8011001a 0x1d92528c3b7139d 0xb5a52bc2d10afe 0xdac3d08a57087a)) (q (w 0x1e4c490879d0f22 0x293a52bc79f0a52 0x15f43d04a4f800e 0x90a52bca5714cf) (w 0x18c19740998132 0x1e41b88a6b8482 0x16ac2bd878d10b2 0x11141c2852b0ee2))) (q (q (w 0x69c256866d10a2 0x10142d483910d7e 0x14a43c9838d0f32 0xdcc2ce8a670f3e) (w 0x1e43904a6d94ae 0x16043c68859141e 0x1e4c2d485ab0f42 0x1e94232879f0a52)) (q (w 0x2144331865514da 0x16742d484ad0cda 0xe4435f81a706e6 0x1e4c52b838d0f32) (w 0x1014533879f0a52 0x283e03182408e43 0x1c8c4428a6b12fd 0x14ac3b884450e42)))) (q (q (q (w 0x1e7c2948793070a 0x12fa390ca5714ce 0x15fc3d04a578afe 0x1c84536c79714d7) (w 0x29be05383708e43 0x1174538c05f0481 0x24841c282d7079e 0x1e74053836d106a)) (q (w 0xf3c1dc4a738f22 0x1b8421a87a294eb 0x34453081a70002 0x1a840cd83ef0e46) (w 0x21442e5864b0caa 0x19b4331866501ea 0x1e9423284a7140a 0x167420287430f1e))) (q (q (w 0xb642d485a30b56 0x1e343cf87970e42 0x10d62ba87a08003 0x844106805f0002) (w 0x1c8417487950482 0xe343cc8373014e 0xe1416b83910d7e 0xdb43c8879d1242)) (q (w 0x29c5078a73014e 0x283e533879e940b 0x281650287710a56 0xb5a4b3c3d712cd) (w 0xf5c41a874b8e96 0x29ce490879d0f22 0x1e4416887410715 0x29cc39082e90f3a))))) (q (q (q (q (w 0x24dc2bd82128717 0x14cc26a823f044a 0x2814390838b0a6a 0x299c3cf852b0ee2) (w 0x90c26b85468717 0x1e842c0800101c6 0xba43ca852b0ee2 0x29ac50282ed1192)) (q (w 0x1e64390836906e6 0xf641c886bf071a 0x1e7c1c282d7079e 0x1e443ce892114ce) (w 0x3fc4864001886a 0x4182838a886b 0x10c428e89748003 0x1e4c2948a0e8717))) (q (q (w 0xf3c3b540018002 0x1dae19d832e8e43 0x24360b581671191 0x12d2502c79d149d) (w 0x2841214a4f871e 0x29ae14d8a0494cf 0x31c0fb83111399 0x29ce0ef823e83ef)) (q (w 0x1d253bc2951409 0x1a3a03ac181044e 0x9f45024a79829a 0x51c24d818a94f7) (w 0x29fe0d686fc94fb 0x2a0622e80dd0eb9 0x1d4c09081290eb9 0x1d4c5008a808243)))) (q (q (q (w 0x1172094c861129a 0xdac1b8883500b2 0x20d40944327864e 0xff450384008253) (w 0x28062bf87388ebb 0xc8c16b4a8190c2 0x138c0ea860a8647 0x295c305c4d909c2)) (q (w 0x16b42cf8421102a 0x101407a85830b4a 0x286c1938121129e 0x2a0424a87cd05d2) (w 0x1d4c4e788e510c2 0x15fc4304121929a 0xc7c09488a68843 0x12fc26c830d05ae))) (q (q (w 0x160c19381210842 0x239417489cf1436 0x1f34430894d0ea6 0x204a090ca81092a) (w 0x1d4c43081210766 0x1002090ca81092a 0x49444f412985c2 0x37e06f81be85c3)) (q (w 0xdba193c57f1025 0x16964bf84218ed6 0x1d4e1b78a5b0801 0x204a3b5c15f032d) (w 0x23c2430c8170aea 0xcb422e48e5823e 0x253624887fa91e3 0x9160de81bb0489))))))))) (q (q (q (q (q (q (q (q (w 0x253e15c82bb12fd 0x1d6a37fc0a50dfd 0x17ea52bc125023e 0x295c0cc81950eea) (w 0x24e417481210dfe 0x7c40f34a5790ae 0x6520f3c4d909c2 0x66252dc11f0eea)) (q (w 0x17ec44f8a81824a 0x48417486ff14b6 0x295c24788571272 0x215e25c85048bf7) (w 0x652193c3270bf5 0x47c36e4939823e 0xba42704a578dd6 0xae415d837094b7))) (q (q (w 0x15fc4a683269507 0xba40f343278bf6 0x2940558646929b 0x17ec19388e50afe) (w 0x17ec2bf89470242 0x5b40928646928f 0x23944a381970332 0x4842fd857f064e)) (q (w 0x8ce2ff82328243 0xc9e26484cb0585 0xba44b28753139d 0x1d4e17484de8bf7) (w 0x251e26584cd0a5d 0x14bc529830d0801 0x16f42e880688a5f 0xac01684e08b7b)))) (q (q (q (w 0xebc1eb83fe8ba3 0xb2c435810894a7 0xed61da89ce8213 0x2a16091811d1105) (w 0x2a1e001800b0259 0x2a26151824f0511 0x2a2e25b84811165 0xcba546c57d1011)) (q (w 0xe340904a8f8a1a 0x1aa2549c8af1523 0x4744c04a958156 0x13824c0c88f0246) (w 0xc343a54a8f951e 0x1f2445b874b8a6a 0x2a4c25b84b507ae 0x5d224bc121092e))) (q (q (w 0x1ae2075c14901d6 0x1b1a45bc089011e 0x22de45b872b010a 0x1c2a549c08f0bd9) (w 0x2a5e3d5872b028a 0x17c254cc4730951 0x17042fa495792ae 0x3400386468beb)) (q (w 0xa9c25d4a9b903e 0x238c39a4a9d8556 0x8fa54fc0110f6a 0x74c0068007037a) (w 0x2a8600680070376 0x1ed400680071141 0x2a860e98aa09547 0x24a45508581103d))))) (q (q (q (q (w 0xaac54f8aa30552 0x9f413c8a050546 0x2a9615188a0953f 0x65c08980a3110e) (w 0x662553c22d032a 0x2aae0898aa98152 0x1e5a552caa51191 0x2a92556c7af0546)) (q (w 0x2a9e5538aab02da 0x2382448c8910e45 0x22445538aaf82d2 0x285a553c279153a) (w 0xa943b84a178552 0x2ac613c8a170976 0x113c559c6af06c1 0x283a55ac5ad0b56))) (q (q (w 0x8a449a8ab5062e 0x534110824100f2 0x1c0c3d2888508da 0x8b414e829b0976) (w 0x2ac413c82210482 0x15f43dc4ab7852a 0x24d455a83170f6e 0x1eac0ca846d0286)) (q (w 0xa8c08787490e0a 0x2bc0518ab7154a 0x2ab4555824100f2 0x2ac454e8aa71122) (w 0xa5414d82210452 0x14c23a4ca9f04f2 0x28ca54ec4cb099a 0x28ce120823f00b2)))) (q (q (q (w 0xaac54fc5810f41 0xaac153878c954f 0x2ac60088aa2955b 0x2a82448caad1121) (w 0xf441de4aa18022 0x3431a445588aa 0x1cd40088735000e 0x14d41a28936956b)) (q (w 0xc0c17849378a62 0x2ae625e84e0956f 0x138255dc4bd09b5 0x38c13a4abd85b2) (w 0x1194233871c957f 0x5ac0b3889e9583 0x1ed40084ac38f62 0xecc0b84ac582ce))) (q (q (w 0x233607188cc958f 0x2b263bf82a51585 0x2d2565c1270331 0x29941b14acd83c2) (w 0x119c254866311e6 0x1c143d7893f159f 0x1e42d685ab0b42 0x1c04567877895a3)) (q (w 0x168456882a50efa 0x1de603c85ad0b56 0x1c0638081ab0dbd 0xa9437181ab0e09) (w 0x2dc20287790e02 0xe5403980c68ef3 0x1ce3da8ac51086 0x2b2403982a51459)))))) (q (q (q (q (q (w 0x23ac0c184d50ef2 0xffc180816902ba 0x2b343a4802705b2 0x2b2c0f789cf03c2) (w 0x39420180e304ea 0x110a039c12711ce 0x135429a4779879e 0x1bb2516c4010efb)) (q (w 0x662562c80b083a 0x1ce093807300b2 0x23da564c9bd0a69 0x16b42d585a106fa) (w 0xcb422e858891ef 0x1ec420e88f6865b 0x1b8c3d586c10f76 0x49c0398194959b))) (q (q (w 0x9d42a284e080e7 0x29640f285bb05de 0x1ce0398005024e 0x151605189550335) (w 0x1cc2a28aa91549 0x2a40518aa48a8b 0x2a8c1518a0492ab 0x2a9409285449547)) (q (w 0x2554551823d040e 0x1c122a2c07304fe 0x1ed2554c7b108ce 0x2b3e0088a050546) (w 0x2b3c568c221047d 0x1516039827f0a8a 0x100c20282d911ed 0x109c3cc88f787fe)))) (q (q (q (w 0x39438183ff0352 0x221435f8195146e 0x47c1208079013a 0x2b4e151822d000a) (w 0x1b8456989550481 0x88403982a30e92 0x1cc13f82a3140a 0x2b561db87b895a7)) (q (w 0xffc47b84271585 0x65438280e50352 0x1b0408f8acf0536 0x2bc04e89550f56) (w 0x2a9256bc0790152 0x47c0178aa31196 0x2b4c3718ad70332 0x1cc13f87490a8a))) (q (q (w 0x1acc152878c8a8b 0x15160398545142e 0x47c0928a711549 0xa943b88199032e) (w 0xd82552c2a300e6 0x146c2984ad391e6 0xa8453982130a37 0x65451b828303ea)) (q (w 0x2a444380a3023e 0x15143a4892b154a 0xa8c03982a50ee2 0x90403c88f6946f) (w 0xb6428784e091ef 0x28c11d8acd0426 0xa0a287c079015e 0x24ac287824303de))))) (q (q (q (q (w 0x2dc039878d142e 0x1d2451b85450946 0x47c56a88f68a1f 0x90405789550f56) (w 0x1cc3c68a170a1e 0x11fc564450f946e 0xc5c1af48f7911a 0x2a9618b836086bf)) (q (w 0x23de3d487b511ed 0x23dc564c1f50505 0x1cc51b85450e92 0x2b360ae893891ef) (w 0x7bc12182a112aa 0x1d242a2892b0506 0x1cc51b878d142e 0x143c3d888f70a8b))) (q (q (w 0x23dc3d8450f946e 0x1d24371850f035e 0x84a287c545146e 0x29c4450454580be) (w 0x6640cb811f024a 0x285c28786c1013a 0x143e0398a370f1a 0x5247bc1671271)) (q (w 0x24e6054809d0146 0x1a0cdc0a90335 0xa4c287495584fe 0x74a51bc241142f) (w 0x8fc53981bb052a 0x28dc05180a9142e 0x239a50bc50f11ee 0x28de0938091012e)))) (q (q (q (w 0x239c01681290b75 0x2032538c16b02de 0x2b06560870f08e6 0x2b56259898d0919) (w 0x16043c382a90f41 0x272616e89c895af 0x2b6618c83151371 0x2b5c56dc0a91415)) (q (w 0x2b7e3a486e095bb 0x2b7c15587490db5 0x65a56ecadd15c3 0xa4c5394ae382d6) (w 0x1bcc14a801115cb 0x1d2456b80a30dba 0x90a573cadd15c2 0x59c0cb4ae983de))) (q (q (w 0x1d2457186dc95d7 0x2bac5738add15c2 0x281256ecae115ce 0x4b2570cab50556) (w 0x2b5c0548195142e 0x285e0cb8add0262 0x2450b82911465 0x29cc5504add95ae)) (q (w 0x5ac2608291052a 0xa4656b8a1715ba 0x132416784cb1411 0x282600981ef0022) (w 0x123250bcaeb0521 0x249a56ec2cb059a 0x2b744cc49279582 0xa54504823e95c7))))))) (q (q (q (q (q (q (w 0x2b5c50b80af11ee 0x24da148c2930522 0x2b840fa8a73041e 0x2b5c14882950532) (w 0x7760ee80988523 0xa4e1ca839b05ad 0xa41cac02f0485 0x90c02d82129413)) (q (w 0x7bc0e68a73142f 0xb34162852095c3 0x2bae4de84b095cf 0xb5a576c317089d) (w 0xf7456a4aef873a 0x8042804af18966 0x2bd6232872e95e7 0x278a277c4ef09b5))) (q (q (w 0x13a449549e383be 0x16d44184af78a62 0x212a482c905102e 0x1b8a425c2a5029a) (w 0x1b8257cc7bb0826 0x283257dc7a30826 0x222c57ec2d707ba 0x1e443ce898d0966)) (q (w 0x143e287879495ff 0x101457f8799081e 0x2c0615182851122 0x22445808afb0a1d) (w 0x143e15182850dc2 0x2a14466c8cd0f09 0x1cc05480a31106 0x17c139823c9603)))) (q (q (q (w 0x6640cb8a85047b 0x2c0614280731602 0x8f40be845902e1 0x12cc0cc8197023a) (w 0x104c335423d880a 0x4744664b038dba 0x2a4051827b1606 0x143c1428b01047a)) (q (w 0xffc1398ad0847b 0x1cec209872d156a 0x1b6c16b83d104f6 0xa9c11e87290e6a) (w 0x1014259898d0a1e 0x8f620284b70732 0x233620684130ddd 0x233437c840f1029))) (q (q (w 0x1cec03987fc919b 0x1fcc20e86ea9603 0x2c1620e86da9607 0x2c0458180730e62) (w 0xa1411e827b119a 0x143c13b850f054e 0x47455f878480e7 0x5a40b681ba847b)) (q (w 0x233458187fc957f 0x1ba420787e0919b 0x2c0e47388829603 0x2c1e408840f0de9) (w 0x2c2637b840f1025 0x8fa585c2291541 0x884456405b80b6 0x1dec093886a961b))))) (q (q (q (q (w 0xb5c13d87890826 0x1014531898d096e 0x1e223bbc7830eee 0x1ddc3bf841d0d66) (w 0x143c039890f0dbe 0x1ce3a482a5050a 0x90a287c29b1569 0x26ec445405b80b6)) (q (w 0x13a446e46b38596 0xe341cf88b68eef 0x21ae13f8ab48f07 0x24da531c57d0e71) (w 0x4434044f389e6 0x9fc40d8955001a 0x2c3e051891c92ab 0x22ca588c39312e9))) (q (q (w 0x12da589c4b5083e 0x14ac4314b159086 0x2c5e212896690c7 0xd3424e898b0f2a) (w 0x262e090879d0f22 0x2c6608781131191 0x125a25fc2bf097d 0xaf4503449787c6)) (q (w 0x1c861fb8720940f 0x1152553caa71559 0x1334293445581ca 0x2a160938a848a4f) (w 0x18ba53dc27914f5 0x45458c462f8576 0x1c7e008871e955b 0x2a8a58cc1131471)))) (q (q (q (w 0x12644df4aa3959e 0x28f624d8a3c937f 0x13c23b4c4990ed1 0x126c42c44f18ac2) (w 0x1b6183806c90b3 0x25622a9c49f0aa5 0x1452c4959856a 0x18ae263862a94b3)) (q (w 0x13ca530c40f14c1 0x127c4ed44f3839a 0xbae00482ea93b7 0x182a21ac49f0869) (w 0x74c38f460b8abe 0x124624884f08e3f 0x154a153c2a710b1 0x14ac57944f18556))) (q (q (w 0x216624c89aa8aa7 0x21d24d5c55d13b5 0x2bc2d248758b66 0x205c0d0871c8b4b) (w 0x2ac63da8ab093b7 0x2b7a51fc029147d 0x16b42d084ad035e 0x1dc404e86bf00e6)) (q (w 0xa8c1428891054a 0x2bfc1148570959f 0x15f457082831546 0x2b3c3cc87a10e92) (w 0x198c15182a50ee2 0x254c2a24571850a 0xa943b882410afa 0xa1444881970546)))))) (q (q (q (q (q (w 0x151615187a10ae2 0x1dc457489531545 0x15c61518285054a 0xb640fa81ef09bd) (w 0x23cc2d585ad06c6 0x8a457b45458a8a 0x1e43a485451546 0xa1444882a5110a)) (q (w 0x27422a2c2a30ae2 0x1df41b745718006 0x14d40fa8b0a8efb 0x1e742a283730a66) (w 0xa8e15182a50ee2 0x132c1148aa11251 0x9dc2a2c5350a66 0x23ce1b982a3054a))) (q (q (w 0x1b5a4e8c8890951 0x84a567c7ef06fa 0x2b7e11f805b044a 0x24a2579c2771541) (w 0x28642b74af784ee 0x1e2425686671076 0x9ec57b82290e02 0x16b42d385a10e92)) (q (w 0xa9447982a300e6 0x1c0614d8af680e7 0x2a745508b0d0545 0x1ca3c4c2a304ee) (w 0xa943c482a30e02 0x9dc4f4854480e7 0xa8e3c482a3054a 0x1e2415180730efd)))) (q (q (q (w 0x15042e84073854a 0x5743c242a384ea 0x151631784b4854b 0x19aa380c0110489) (w 0x1dfe003800d0022 0x2adc27047899042 0x220c54288ea91e7 0xc5c28249e98012)) (q (w 0x1cc48a8724956f 0x2bfe104823e95ef 0x2a9c579cb0d15e5 0x1cfa553caf7153a) (w 0x282a57bc5930a26 0xd2c03b4a0b815a 0x90c26a836e8697 0x2c6e14a8aa09617))) (q (q (w 0x160439c82ad0f0d 0x210a487caa7121e 0x114c1fe4aa7890a 0x207c0088a9a88a7) (w 0x3400881c0963b 0x6ea58fc4c9000e 0x11b44054b218022 0x11b44044b238e36)) (q (w 0x2bec3ca4b258e32 0x252e056894a95f7 0x5da593c0fb0b85 0x18d2032c05100ca) (w 0x28aa594c02900b2 0x15f439b4a2b8b9a 0x1b8a596c7391657 0xb5a597c0730522))))) (q (q (q (q (w 0x11d423b8b3195ce 0x11dc23a89869667 0xf8c0928a56930f 0x3400886dc94af) (w 0x2cd637980070de6 0x4400680070d01 0x1c0de4b379036 0x1c0bc4b398022)) (q (w 0x2cee3f38011001a 0x2cf600482b903cd 0x2cfe01080730ee5 0xa9c5a0c1450e1d) (w 0x13a41ea4b438316 0x442ba8a9a87ab 0x80429586889537 0xc5c400468980e6))) (q (q (w 0xaa43c64b458fca 0x55c5a04b4780e6 0x2d2618b86909683 0x9fc26685231535) (w 0x9ec11683d49537 0x2a825a5c27f163e 0x2d2c4948b4d953a 0x27f25a7c27f1697)) (q (w 0x21c24bcc00912f2 0x2243f54a9b9536 0x42c07e86ea96a3 0x1e34100879e96a7) (w 0x16d420e884696ab 0x2d5e09088130dee 0x340088007113d 0x6b40d586b496b3)))) (q (q (q (w 0x2d76109824096b7 0x2d7e0a681570df9 0x2d8624c849b0e55 0x1c121afc52906bd) (w 0x3fc3d64b63828e 0x1e525b2c6e30e4a 0x2d9e5a986e101fe 0x2a963cf8aa50f25)) (q (w 0x1b322ccc5990a61 0x525b4c1a3034a 0x16d42534b6b801a 0x203c5ac4b6d883a) (w 0x2d662958826901f 0x20ca119c2330be1 0x1d7a183c2ff060e 0x42c136475f8942))) (q (q (w 0x27ce03989f29067 0x6525b7c3d90ab5 0x8c41364b718052 0x225c2e28853051a) (w 0x8c62f285e70bd6 0x94c2a786090d19 0x2ec020454f84be 0x36c0a080bb8616)) (q (w 0x36e0878199032a 0x133e26784cb0ae5 0x1656259859515e1 0x1826296852b0fd1) (w 0x113a346c09d0481 0x2140c5485b90b6 0x11bc3164af182ae 0x10644f2446f88e2)))))))) (q (q (q (q (q (q (q (w 0x26e04d86a893cb 0x76a354c09d032d 0x84412041db8be6 0x2476049891c8be7) (w 0x26225b9c0a70481 0x159c2c84b7582be 0x54e0a985b68acf 0x19fa277c1df09dd)) (q (w 0x51438641c7838e 0x21c411289368cff 0xe7c2994b7789d2 0x1e063c085f096f3) (w 0xa4a5bdc38f096d 0x2df625b84b30902 0x2dfe202845f12b5 0x114432484690751))) (q (q (w 0x13427e85c3089e 0xa9c1468105020e 0x178c30986551282 0x113a026c15700e6) (w 0x256227dc59309f6 0x12ac19983c105f2 0x198c4db844d0952 0x17942f180c911f2)) (q (w 0x29c05682a71106 0x16a42ce87f500f2 0x26f227ec46502ae 0x1d5a2d4c3051446) (w 0x1e452346498536 0x1cc0c5828d148f 0xa6c13e87569703 0x2c2e58585349707)))) (q (q (q (w 0x119427e84ab06e6 0x1fe429487e10b3a 0x164c5bf856e89fb 0x138c27485130ffa) (w 0x1fcc1c685350a66 0x198c349869f09fa 0x16743aa87c3009a 0x1fe429487e10b46)) (q (w 0x172c5c0404d8f2a 0x152450644fd90a2 0x12a42c8885f080a 0x13f433686a50be2) (w 0x55c03985b308ca 0x2dfe1c683048d4b 0x1f825c0c27f0c91 0x2e04386876916fe))) (q (q (w 0x1ff25c3c85f170b 0x2e1c2f885b1170a 0x1a943f984fd0cbe 0x1340ab87f900e6) (w 0x223c2be857f0fe2 0x13639687ad0afe 0x13f65c189530541 0x1fea352cae10c91)) (q (w 0x2e0c375404d809a 0x2e160d081a50e1a 0x1f842be85290ff1 0x1c340cf86c90142) (w 0x14d25c3cb8309fa 0x2dfc5c38ac99592 0x1fe429487e1071a 0x1fec5c287f30afa))))) (q (q (q (q (w 0x2dfe026872d0b16 0x214c3f0865d137d 0x223c3fc80a108da 0x15fc2be84fd0fe2) (w 0x217c0cf85b10d92 0x2e0c140870d0ffa 0x1343d6858b00e6 0x1a9227ecb7f0e5a)) (q (w 0x1bac0ce870d0afa 0x1fec026872d09fa 0x13f61108756809b 0x13f2352c2ff05e1) (w 0x2bc120824303be 0x15f43fc85290fc2 0xd8227ec04d0ff6 0x113c32d863b126a))) (q (q (w 0x2bc3f088af062e 0x8a44a9846d00f2 0x19243ab870d133a 0x15f43f887f915c2) (w 0x13f43fd87ad0afe 0xa4c25b404d809a 0x196e08385b689fb 0x19e25bfc3831375)) (q (w 0x1254039815708ca 0x15fc4474b838b66 0x55c2bf87f0970b 0x146e276851a970f) (w 0xc46188830b0a69 0x27825c4c9bb0965 0x1e41204b8b88ce 0x1d0421884b2971b)))) (q (q (q (w 0x12d421982928863 0x15d43fd4b8f8966 0x1722026c04d0ffe 0x1d5a5c8c07308ce) (w 0x1fdc2d44b93853a 0x6e42a94b958f8a 0x14da5cbc5170aa7 0x15f43fd4b9983ee)) (q (w 0x1fe25cdc52b0ff2 0x2e7e2958b9d8afa 0x2e863fd804d0ef6 0xa325cdcb9b0ef5) (w 0x1fe41008073170e 0x1343bd8ba38afa 0x16cc42f85f10b96 0x1cc09087ff0fe6))) (q (q (w 0x2e8439687fb0f5a 0x2e9e14086ea974b 0x1cc2f885cb1745 0x16cc3d6804d0ef6) (w 0x1d145d34ba38ffe 0x17f62fe8ba78bd6 0x99c1448ba70c35 0x99e03985fd0472)) (q (w 0x1b243f084e913d9 0x1dec133808f010a 0x1e545d187ad009a 0x53e0a7815284cf) (w 0x99c0a9c2011739 0x484026877b0f5a 0x1cc4ab42678fe6 0x2e9413387fa8513)))))) (q (q (q (q (q (w 0x25ca133c72d1742 0x2e1435545fd8a26 0x2e6c039828d112e 0x1eb43968b87009a) (w 0x1ffc3fe85b110be 0x196e082865a92e7 0x1343bd815312e5 0x75c49d49738f5a)) (q (w 0x2e160fd81ff03b2 0x1fec1338b9512e5 0x16fc28b859284cf 0x11940ad81590b6e) (w 0x1d543fa87c30fe2 0x15f43fc857f0b66 0x7640eb828d0fe6 0x2a245cf80730472))) (q (q (w 0x25ce20c84a68a2f 0xa3403c8143032d 0x1aac35088970a2e 0x4845cf85f10bfe) (w 0x145e03987f30b66 0x1343bd81530f59 0x1343bd87950a2e 0x217c3ff82670f5a)) (q (w 0x2e044ce45178ff6 0x2e1e28b87ad0afe 0x2e6e2c9851310e1 0x2e6c2398b810e19) (w 0x1cc14686130d3e 0x2e1c3bd81530b66 0x1fcc3ff804d0f5a 0x8044ab45178a2e)))) (q (q (q (w 0x1fea4abc0730a56 0x19c45cb45178a2e 0x75c2e1893b1703 0x8044ab823903b2) (w 0x19ec2ff857d0ff2 0x1fd43e186ab0be2 0x56c5cf80730eaa 0x20fc25b4b8782b2)) (q (w 0x1d424088b305ae 0x220c06c810f131e 0x2e1c45780d5014a 0x1f143fb87f1133a) (w 0xa403c87fd0b62 0x15fc0a18197032a 0x225c0a9828c8fef 0x16c45cf80730d56))) (q (q (w 0x145c42f87f70ffa 0x1343bd87ff04ce 0x164a0a9c7ad0f2a 0x184c34f8689088e) (w 0x17f40398201051a 0x1ffc3fc87f1115e 0x1fdc0a9857d0afe 0x99c28b87ad0f2a)) (q (w 0x16c442f804d0ef6 0x222a026c7ff0ffa 0x25d425b415392ea 0x145c5ca804c84cf) (w 0x12dc2428974809b 0x1343fd4447896a 0x12d2026c7fb0aea 0x2d9c3964517873e))))) (q (q (q (q (w 0x1a261eb874a8bfb 0x12ca3a5c38d0a69 0xe5c577477b8906 0x13ac1ce85348f2b) (w 0x1fde04782a6873b 0x2bc241fc9750965 0x16cc03984651342 0x12410f85bc9107)) (q (w 0x164c07b80fb0672 0x1a844e38177051a 0x199442885e10b96 0x3ee0a280730cda) (w 0x87e02682770c91 0x16f602682771725 0x25d641385290fd5 0x952577c55d1059))) (q (q (w 0x119440546078c0e 0x13b44f64b879062 0x2e4e295884693db 0x2e5615882b507e9) (w 0x181e0db80d30c0d 0x276608589d90d0d 0x224c25483ed13ed 0xf9c1f58a2e87db)) (q (w 0x15f448943e787da 0xfb6114887087d7 0xb6c20583791369 0x28be2968a9293ef) (w 0x12b4232837d0fc5 0x11945154a938952 0x2d9c08186da9457 0x23c0c64b9787c6)))) (q (q (q (w 0x1faa5cfc0ff1737 0x3459c4ba18a5a 0x119c4d04b3983a6 0xfa4226474f8e9e) (w 0x211c4298a250cba 0x11241f843e787ce 0x214c4238a250ca2 0x2e8e2718a6487d3)) (q (w 0x2e9636b84650d95 0x29f257acaf50e79 0x55c1f34ba790a2 0x2ea60ab8a2487cf) (w 0x2eae3f1814d0e15 0x130e26384c30ad1 0x172447c8333089d 0x2daa2b4c4630d56))) (q (q (w 0x1e325b5c0070022 0x3bc0c04bad82ae 0x19041c0447d88fa 0xf0c17984630c4a) (w 0x2e541f883f30952 0x20ec32786630986 0x25044ee85e70bc6 0xf9a1c0c157081a)) (q (w 0xf0e405883108ca 0x2cf2261c9451051 0x17e41374625857e 0x17e657787fa84df) (w 0x502320c37912e5 0x6024a2c3d707be 0x443304973906a 0x2162577c00d000e))))))) (q (q (q (q (q (q (w 0x24da1f2c35f07ca 0x201a59ec5310452 0x26e25d7c82b08ca 0x75455e4bb186ea) (w 0x24c61008930957b 0x1c125d9c2290a61 0x2e9c32f4bb58342 0x20ac54d8828974f)) (q (w 0x1cac57886c6976f 0x23c0d08b429773 0x1ebc3f1872f0e1e 0x29ec2af87889777) (w 0x157c3cb4bbd84fa 0x69c35b4bbf9016 0x29e44054bc18342 0x2f0e3dd88290e36))) (q (q (w 0x1cec5e2c1450d1d 0x2eea5e3c7bb0e36 0x276c39e4bc994fa 0x1e942af883093b7) (w 0x2e9e5d387689797 0x29fe5e08a7f0d71 0x2f063d5808f0e49 0x2d1e1488b47167d)) (q (w 0x271a5e6c37d0da5 0x2f243824bcf8342 0xd825e8cb431793 0x157c3dd46378c6e) (w 0x67c3884bd38f1a 0x2f5e2ae87ec97ab 0x1d3a33fc67f0f59 0x69c441474f8342)))) (q (q (q (w 0x3341e3854e9107 0x5d435d8a3d0b22 0x177444b88f90d42 0x2140cf8a7d0bca) (w 0x1b8c3fb86da8a9f 0xfa25ecc6e90dda 0x1d6a1f4c40f01fe 0x2f6e008800d000e)) (q (w 0x2f760d281a10db1 0x2f7436d81ab0df9 0x1ba420e87ec97bf 0x2f464878bd097c3) (w 0x1eea5edc80517b5 0x2f643fb8be3883a 0x1ad25eccac517c2 0x2f841be86d5083a))) (q (q (w 0x2daa5f2c4a90956 0x6bc35b4b6b8d9e 0x2bba5adcb5b0db2 0x23625f3cb350356) (w 0xf8c2d1855d0786 0x63404286c08787 0x1bec20e883097d3 0x1c945e08bc897d7)) (q (w 0x2f8e5f186e29793 0x1fba5f6c4730e35 0x1ad25f7c70b08e6 0x2fc60ab8af11346) (w 0xf8c5f88b6517d1 0x12a42328ace97d3 0x3fc5174acf895a 0x1fbc3a880fa97e3))))) (q (q (q (q (w 0x19b442887f70e16 0x2f942328bea8ea3 0x1bec20787fe97e7 0x2fb65f6883097eb) (w 0x1ad2567cbf3159d 0x268e0c589a3010a 0x2c065808bef0951 0x1b6a5f7c55d0ead)) (q (w 0x1ad25f9c1a7035e 0x2fce5f986b9034a 0x1fc25ebcbd70fc1 0x1fe25fbc80b0aba) (w 0x1b2a5fcc70d14f2 0x2fe25fdc7e30112 0x2fdc46c8bc30aba 0x1ba40d5870a97f3))) (q (q (w 0x1bb423286fa97fb 0x1c525ffcba5035e 0x2f9e5f38b350356 0x3006271856f1059) (w 0x268623289a11281 0x2ad2601c57f0fd5 0x1822602c90f17e2 0x2fc437e4c078b06)) (q (w 0xa6c59d4bf1921e 0x2c0609883e31602 0xf8c604c57f0bf1 0x2fc414d8c049817) (w 0x11cc13d8b011816 0x300c5cf8a009603 0x2e7e3368851121e 0x193c42a4b019602)))) (q (q (q (w 0x219a42ac6ad0bda 0x1b44042843505b2 0x2152433c90f045a 0xe443684bf181fe) (w 0x214c1b7852b1807 0xb6403c80850b06 0x222407f8a61031a 0x2986256866d10a2)) (q (w 0x2cda602c27b1815 0x160c605c7170536 0xdcc4878bf10a56 0x2c04602847314c2) (w 0x143a530ca01121e 0x2984580cbdf034a 0x2e7c2544a618262 0x300c1b74b9f94c2))) (q (q (w 0x2e4c1f982d9064a 0xc9625486630c96 0x214192827b1811 0x243c07f818d00f2) (w 0x12a4336885107c6 0x2c045008b9f14c2 0x15fc41743258262 0x69451787ee9403)) (q (w 0xdcc42a4a6181fe 0xc9450048559092 0x243c13d83c2864b 0x280614d8bda8787) (w 0xf0e0d283250785 0x2c063d589a10fc5 0x21542958a8d100d 0x119407f81a5121e)))))) (q (q (q (q (q (w 0x243c1e18a2f1602 0x2a3619281a501fe 0xf8c13d85750bf1 0xf0e13b840f0786) (w 0x9ec1f185810bf1 0x28bc58043c38786 0x694487832514c2 0x29861e180ff081e)) (q (w 0xfa44238a8d1019 0x1edc441838087d3 0x14ac41588071052 0x69448783e8973f) (w 0xfa620783250786 0xd341f4857d173d 0x694487832514c2 0x9ec1e180ff081e))) (q (q (w 0x2fa436543e98aea 0x21416c836f0722 0x192c0c683f300f2 0x243c336866310a2) (w 0x12a4546882e973f 0x3fc0d28131173e 0x103c19283e90786 0x28bc3f5432594c2)) (q (w 0x3fc0d2890f14c3 0xe02546c3e90786 0x20a43db8867016e 0xdcc2bb84bf100e) (w 0x2e7c42a84ad0a56 0x3fc20781a50262 0x243c1e18579069a 0x9ec1f48325151a)))) (q (q (q (w 0x29821c0c581064b 0x209a1f4c0ff034a 0x2154433c52b0b0a 0x694487838107d2) (w 0xc941e180ff081e 0x23c54b432584ee 0x2e721c0c18d0312 0x1fdc2f288f915da)) (q (w 0x1eb43f0815708ca 0x1a421e1c7f10ffe 0x2f6c3b78ab108ca 0x2fac5c18ac487d3) (w 0xc5c1f4485597c6 0xfa65ed8b3b166e 0x2a4a530c3130d21 0x2b3c5d2880d158a))) (q (q (w 0x279c5e14a8d97ca 0x17942f188970cc6 0x224a4f3c4a3124e 0x2f645e48bbb02ae) (w 0x243c251892713ce 0x224a549c1a50262 0x1e242328157083a 0x6945ed876f1562)) (q (w 0x1fbc5f08b009127 0x2eec0428750952f 0x1d4615a8bd11792 0x2b1613983fb09c1) (w 0xb5c20084d510d1 0x2b3e0e88a4d0886 0x14fc4498ac504ea 0x128c15e83a3075a))))) (q (q (q (q (w 0xc942bf83c30262 0x279a562c27b034a 0xfa4047818d0536 0x694098890f152e) (w 0x110c1ec854687d3 0x100c1ff82e709ae 0x4c42518ac504ea 0x3d40d283250786)) (q (w 0x15fc2be827b07d2 0x2a4c3a884a885cf 0x1c7c14d892713ce 0x136c1ff84cb080a) (w 0xb9c2a0854304e2 0x128c13d83e901ea 0xc942bf83c3121e 0x9c613b857d034a))) (q (q (w 0x35c20b841b12b1 0x198c498844d0952 0x178c199889711f2 0x25043488b830bca) (w 0xb9e0ab8465034a 0xf0e3de81571019 0xdc43658a610d81 0x279c0c68079010a)) (q (w 0xf660d284a3124e 0xfa63b0843d114d 0x150c4e7443d8722 0x1eb417387f88a83) (w 0xb9e3f887ff0fea 0x2c7c21e829b07b1 0x9cc13d82e914b6 0x9c42be80f505ce)))) (q (q (q (w 0xb9e48783250afe 0xeb444981d11291 0x1c321ecc2bd0746 0x220c25480fb0536) (w 0x1eb43ab88cd08ca 0x1fc43ff87550f86 0x3ee0d281310946 0x10f41ec89d304e9)) (q (w 0x15f44e7854105d2 0x3ec1738271045a 0x9c6192857f04f6 0x10c013830f0801) (w 0x7342be892c804f 0x1b2c0ab86c085cf 0xc3e0c68189010a 0x9c62c082e704e1))) (q (q (w 0x23342c189a10fe1 0xb9e25187ff0f5a 0xf66254841d1059 0xdcc0c688551389) (w 0x15064b288a700f2 0xf623a8c29b1639 0x178c3318751124e 0x128c54b808f031a)) (q (w 0xf660d28131121e 0x160c52d850d0a81 0x4c4487858307b2 0xb9c13980f5034a) (w 0x9c419281a50262 0x1f82173c27b01ea 0xe022a0c5f9145e 0x2f1c4144381921e)))))))))) (q (w 0x1f8604285ec8eab 0x17e410f867f1449 0xf844e18532843f 0x2c7425680e906e6) (w 0x117c2ab80f5026a 0x178c2eb86630952 0x2c7414d83810bce 0x74c0f5034a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,119309226336310),(3,125355869667463),(6,125355869667467),(8,125355869667475),(10,657604719695413264),(16,95663820357678),(19,7932856640005456601222),(27,84628054184646193696653329),(31,7822338328240803946633),(35,70730204205267426326708425),(38,117660227911766),(39,16711811273),(45,11745411211),(50,85837127731335800146763787),(54,1139530567056482505),(57,516155),(58,66498447057536491931697290),(61,136904366022863),(76,96218408689799),(77,114363102011527),(93,941344690694856838),(106,113810125045905),(109,65289705754904944868221062),(111,873796744135131270),(116,56998266269499772413268052861570657022619019356600326553257436798234183065625),(117,85837127803393394184757267),(120,544757393989323757898312097932),(121,14832328853),(125,23021416377128123335867346005626006506407274471449),(132,8634058129426230091926),(144,1835103),(148,73148055835491134084399250),(167,117570471193471488694116358),(169,9187505493131147157698),(188,927821796849270862),(205,788217356300238983),(216,80273610948643),(220,2900067),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,124804368777350),(227,269902968788123804504984715298),(228,873791246241448070),(229,873793445264703622),(233,13087637672),(237,1751925546499235846),(238,96218610016391),(243,1017922379652120710),(251,1049453072588349580),(257,10994736874783114616842),(265,1053944578930204810),(266,1053944579064422538),(271,2765621833509598470361739408776066018446663702),(280,47688650789395385670011039955244236822),(281,2596440616365613470547852388548646),(286,100616455315603),(290,7158124910807975280774),(297,1378131176279400466),(298,1378133375302656018),(300,102266796662930),(301,8929061901822569136274),(307,9187505493131415617730),(311,19608344156405100255370743221156233230),(312,41875610945892349023510283760074743833),(324,38689980154717169061871658),(328,12550848575),(329,8412728724089973784721),(337,8965941869824183492743),(338,100615985537171),(339,10551947470165694996494),(352,111611101692043),(353,127558517186767),(367,1468216364308684806),(368,67707778714526292569571424),(371,23021271378723038797345011437089181483768737947673),(373,8412683685340961161351),(376,963883583378350214),(378,14020570445490609430620),(382,127243279833567804797796360),(385,15168250022),(386,2040016),(387,1094495120404390089),(391,47524322875161557932398246693529968662),(392,1646729),(398,12175328513094859710474),(401,68916594069876203125751947),(402,3712072185209875187153845235212313),(403,15369691343),(405,981897982156300426),(406,41875590789771370754909655534960590986),(407,1053962173263995018),(419,127558181585101),(421,1067447680156934282),(426,972895730972352647),(431,100949253964441708053258310),(451,579421832554398342737652990090),(453,75264303285685782591512770),(458,96217402032263),(462,1646737),(464,1062972671187845264),(468,1522263958689046546),(474,986406529786888339),(476,981902380739747986),(477,1089988771796639890),(478,1089990970819895442),(481,9298140900131283918875),(490,1121520564244431016),(492,1544941102932361024234280411797325470931713021125463318550),(498,3724398692334760973545394090608715699998810174),(499,174242850716089027976749459371851147116575),(500,1053962174002233551),(501,1094487969752801310),(502,2039981),(528,70730204160228680669446282),(533,9187505488733838868674),(534,8412692696941886718105),(536,1121521666642116802),(538,2393542236974530736983432948293646),(542,1053962174002225297),(544,1053962173532463302),(547,9187505493131415535773),(553,8154447287659701821638),(554,133055739748507),(565,15101296847),(567,123315045737123898500644930),(574,8080633257327412322444),(577,9335079445721964413122),(580,1135030266232520860),(581,1094495120471548054),(584,12618009843415447429145),(587,14630510679),(605,10268131382),(607,16242262243),(608,125903880405126),(609,9150639005139001606187),(615,16711983320),(627,197919140020264),(631,136904365695145),(632,10551929453568162258958),(633,138555177124009),(637,63145347830456800377844449370605707290),(638,8412728726289198366865),(639,13960323245),(641,15680227917992938782762),(647,92369581219870),(650,292182261057477734345484738574),(651,15101296785),(652,1639370194860736556),(653,16980467881),(654,71032952218554089573294274),(656,1026944424327323842),(658,1704109),(659,1135037413930541228),(663,1062967723519713430),(672,2765621833510004118548976443650086630026633238),(674,8412728726838685819080),(679,11693407058572955599430609969902205123538729517073),(680,307044494512725194975226642484),(681,13357037043014613557295),(682,136905506881749),(684,9298280542513038860504),(685,138555110105300),(689,1837534626651488310),(691,114852675792889123103801433),(692,21270041529268013425878009734276317210),(696,981886983818403975),(710,819750800968704143),(714,1103505618395398300),(716,2072808),(722,70730204160225930347012234),(724,1121529913180692674),(727,15643415500136571977790),(731,14351864145614343323654),(732,936862532081139847),(733,118211594346631),(734,139102583734358),(735,14315123789751604543522),(736,14942159955973048975366),(737,15089733908562725388294),(738,3449143),(739,3481903),(740,2596440616365724295151674192281632),(741,3547451),(742,15237587130514961842238),(744,15167774855),(747,3449113),(748,3514649),(749,3547417),(750,3416349),(751,3514653),(752,3547421),(753,3383583),(757,3514655),(758,2596440616365613470539055221620750),(759,14499591248083033849922),(760,15938563405315924803646),(761,129204361478283),(762,11031450212346624032774),(763,3350827),(764,136355683942519),(765,1026938926433222798),(766,7896026205551489368087),(767,3547439),(769,3186995),(771,19949416080169151672434694),(772,128656685785135),(773,559608744307974275205781970966),(774,62871780463815627174445190),(776,3547447),(777,3383611),(778,2744635),(782,113810125013127),(783,80273610948675),(784,3187015),(785,2028448957264014187361744988487686),(786,13087719598),(787,3285357),(788,3318091),(789,36272091504896278249619508),(790,15052993570294320398402),(791,1026942225639629000),(792,118761685434503),(793,80273610948709),(794,711649014735487006),(795,113945317205757366557556750),(797,3481935),(798,3514703),(800,871548477747684348347361648713),(801,3187027),(802,9039931538342447481026),(803,133050705985670),(804,117659019747414),(805,3383639),(807,3449175),(808,3514711),(810,3383643),(811,2842911),(812,972895731106177177),(813,117570471175457090184601610),(814,3514715),(816,702641815480746012),(820,113810125045899),(821,1116972981198831736),(826,215511326064680),(827,13318846477486608433158),(828,21269615559050743809752956564605714454),(829,3416427),(830,3481963),(832,1053922586415644778),(835,10551929453568162258970),(836,1026942225639669954),(837,13288915049),(838,96218677239953),(839,1414189110826229786),(840,27808651491856696322809878),(842,13023977843319620042840),(843,309520677191744295699076333600),(845,292183168932524154519998906393),(846,38689684907728950354436127),(848,3416445),(849,2535593387554769270362435278340127),(850,963885233048445062),(851,316949224417054772338388303934),(852,96217939001489),(853,15348267594957219151934),(854,15495841547546895564862),(855,2842959),(856,124258706972807),(857,1026944423589068953),(861,11584965139944509423645),(862,118761685901459),(878,684627416971264024),(895,113812742332555),(896,564559297273519852171732009094),(911,125356339462312),(912,119861331779735),(927,1933481),(928,1026944424864284866),(930,10551974489564368805902),(932,1253439),(933,15571099855),(934,25995004548547369836634130),(935,2596388618048149642768378994352157),(936,16241721501),(937,127557778923686),(938,777501306705948902544131424303),(939,117659288272982),(941,981864992377716826),(942,7969961822627082592394),(943,2231260673295601322999361935982606),(944,8634058129426297249996),(946,8634058125577939419334),(948,104576695564619044209549341),(949,87421711663243),(951,138550009200764),(954,118211392790675),(955,1049438779339628574),(956,9150593986187641815192),(957,9335079445721628868802),(958,114363102191758),(959,1117018063457550456),(960,316948317427443050604724043802),(961,1013424825727049743),(962,100615985512595),(964,136350985945208),(965,70126110248358183530201282),(970,1026937277300359313),(999,3652752582862803386374),(1000,316950432973840415854866948125),(1008,21270041529267105550723494920287600657),(1019,86441553765684210439553055),(1031,123156846411872),(1042,123156577615968),(1049,93696104843582412626903071),(1050,1026942225639678146),(1051,113813010628689),(1052,1058459725644046478),(1053,3449209),(1054,8264979067335235330075),(1055,9187505493132220924098),(1056,2892063),(1057,8412728726839155589314),(1058,16617114724944771795730637837180223498),(1059,2596440616365724295151674729152544),(1060,2596440616365724295149475169026080),(1061,21270041529267106657726320818088435741),(1062,1026940026280878283),(1063,68916778559838786648817806),(1064,3547423),(1065,15790989452726248390718),(1067,13356465086961449254954),(1068,316948317316753594907674402878),(1069,232760536037143350028437635098),(1070,136351656632407),(1071,136353804632183),(1072,15033401440),(1073,91277847263391892245962766),(1074,30225137972940911122120722),(1075,133053457227823),(1076,1900749),(1077,136900741677086),(1078,118211795427475),(1079,21270041529267106473128252600175763470),(1080,2040044),(1081,123709018415257),(1082,37782916796577929243131933),(1083,15101264079),(1084,118208171548814),(1085,118208171557017),(1086,1058460275534053515),(1087,716157013415608374),(1088,113811198828698),(1089,2535541389237194631481143540834321),(1090,6715330993791345016878),(1091,55011991514685236757053486),(1092,3514721),(1093,15101264073),(1094,1026944424864309442),(1095,119861130018911),(1096,102266796490815),(1098,2842939),(1099,3416379),(1100,2580767),(1101,123708816728209),(1102,1134987379708313724),(1103,1008886590141939808),(1104,837749804301860922),(1105,6862904954082770862138),(1106,9335079445721628926146),(1107,118211460325578),(1108,9335079445721024839833),(1109,113811198918815),(1110,12282355882),(1111,119861130412127),(1112,15570960493),(1113,8412728724089973891266),(1114,117661569892447),(1115,927828394320977935),(1116,64080595611984007657504902),(1117,10588962557153864106006),(1118,2810143),(1119,19608019702233996015977962838052519958),(1120,1135043459901522039),(1121,2547999),(1122,1117005969500332110),(1123,963870386419589150),(1124,819735405792378934),(1125,96218878427275),(1126,1117015867252736089),(1127,9150593984536427307062),(1128,2892119),(1129,1117015867252465760),(1130,113812004135051),(1131,14315123807345938333762),(1132,1117010367815278650),(1133,1013429225385042039),(1134,1116992773750186014),(1135,96217939001483),(1136,87421510426771),(1137,102815008759955),(1138,120410952949907),(1139,7932924192900087103622),(1140,788217356300238987),(1141,14430003350),(1142,932341340804694166),(1143,1117015865104982112),(1144,579422437386256546727319519370),(1145,1017931177355690118),(1146,2892111),(1147,118210050646163),(1148,3416411),(1149,1134993976173994014),(1150,118211460325518),(1151,1135030815182258254),(1152,990879339733221515),(1153,2231263150686837168278198202613777),(1154,138555109933185),(1155,13288988841),(1156,125908443971679),(1157,68917073707744516361486534),(1158,6899902026121131114550),(1159,1294399),(1160,117660831694943),(1161,1053955573106466846),(1162,12550651934),(1163,1597606),(1164,86441553801713007995387935),(1165,8265123215508995563547),(1166,102816082436235),(1167,13872496542762679066649),(1168,1777865),(1169,16711958726),(1170,1053965469784858720),(1171,1135030266030686301),(1172,95669055717422),(1173,136351657074840),(1174,138554169983145),(1175,15200693644017347133528),(1177,113812742193233),(1178,1933393),(1179,138554170474668),(1180,788217355763310608),(1181,16616688732438838669006218255830958086),(1182,8043708237934213775455),(1183,6862832853051513225232),(1184,10551947470165694996502),(1185,747749033136291575730863915022),(1186,995412625906122888),(1187,1876176),(1188,1026937277300465858),(1189,113813010899079),(1190,8338896709048270700678),(1191,113812541137055),(1192,113813011112134),(1193,11745468558),(1194,136904902541418),(1195,38689980141206370179760175),(1196,30226318708694410943070226),(1197,123709823844559),(1198,75264044999737504878420162),(1199,1704105),(1200,977395481838755980),(1201,1058460275534569670),(1202,118211393175694),(1203,68917073748282960992862402),(1204,1094493471136735379),(1205,8412710711340798976150),(1206,936862535503962271),(1207,118211393175753),(1208,6715331001493094449206),(1209,564566249851460306447029665932),(1210,133056612122735),(1211,68917073721253115616313494),(1212,68916926151810173283926151),(1213,8412728729038447247554),(1214,123708951314630),(1215,932356186829086879),(1216,8043744287073070301279),(1217,125908712800351),(1218,936836143399403659),(1219,8412728729038447321282),(1220,87421510361227),(1221,8154438261760695328822),(1222,15101264077),(1223,1117016417008984216),(1224,87421577486478),(1225,10671513742),(1226,125908444364895),(1227,7896134285344537362527),(1228,15101296841),(1229,117661570195551),(1230,8043744272225300602907),(1231,136903627759821),(1233,47522984132125641791178723186801106970),(1234,7047012391),(1235,123709823754385),(1236,2596440616365613605679483058634778),(1237,299607786669183913019509448718),(1238,2028466290842674116885172300431366),(1239,14027399334),(1240,1121520016703504534),(1241,113810125013137),(1242,2596440612436383308479007469862934),(1243,12765709902292852490266),(1244,2028466291749516060052333485178886),(1245,8412728726838417309849),(1246,1026944424327389378),(1247,104576031414278396255133725),(1248,8412589092158009827474),(1251,86441664356061815668711446),(1252,2028466291749516073565333873770506),(1253,5756068777307792465944),(1254,7674746346957826039948),(1255,118211594543254),(1256,129662016957052695708631072),(1257,62871780463815627778539664),(1258,114363102093451),(1259,120407194837134),(1260,292180145695570353670171385882),(1261,9298167906338033598497),(1262,2596388616234354967852985130106902),(1263,2393557092557860841790336626057242),(1264,104575551798932480008347677),(1265,15168037033),(1266,871548477747684348346489184288),(1268,7195054434899507363926),(1269,21270183525946208735744790596692475933),(1270,13892919441),(1271,689133765847531660),(1272,1094493471136465043),(1273,38689980154717169061871642),(1274,2596440616365613470553899903827994),(1275,316948316947796188837672386582),(1276,316948317427443050604455673878),(1277,316945898985476485790009016345),(1278,118761685926023),(1279,113813011087441),(1280,119858043002970),(1281,21269615559050743809752956564605714446),(1282,100067102228534),(1283,116009685147786),(1284,11745288327),(1285,13892968583),(1286,16712106200),(1287,12214681654),(1288,13872888362528941195352),(1289,15101239504),(1290,174242850716089027976343594980027775836177),(1291,8633913992245572624550),(1292,1933417),(1293,118761685926095),(1294,55499650356856903830861492215396040783),(1295,1810637),(1296,1089990971088363721),(1297,136905506955477),(1298,2596440616365613470539055221653526),(1299,1053955574717079606),(1300,927841586245976111),(1301,2596457949944826978039925849153598),(1302,972895730972024982),(1303,2596440611529356789766573640638486),(1304,123615100291544634567647238),(1305,873794546387083410),(1306,269902968788159846498022473772),(1307,7932924197847889485967),(1308,87421241925767),(1309,118761685434451),(1310,12765709898993713274909),(1311,118211594018951),(1312,118761684885527),(1313,74960116147105199498666038),(1314,2535600817613336264246904549015577),(1315,11744403471),(1316,16617195862012035563948715911860674566),(1317,8412728729037172129949),(1318,15168364745),(1319,123709823770769),(1320,1094492920843780243),(1321,995413729444282515),(1322,1933513),(1323,7932816107608877383704),(1324,1089973376687267975),(1325,124259244040358),(1326,118761685704839),(1327,8560307183028392280258),(1329,15771877406),(1330,1900625),(1331,113811198886033),(1332,133606435135689),(1333,100066833702966),(1334,12214550582),(1335,932356186829086859),(1336,4908875494824631247585896018624655),(1337,11745444009),(1338,981904030141407378),(1339,102816552386614),(1340,11585037213481465929757),(1341,11543978038),(1342,86441553689108172293513230),(1343,711654512695975969),(1344,118208171458695),(1345,13893132430),(1346,824246153117778006),(1347,963870386017198219),(1348,1414162722278776874),(1349,68917073748281311054282909),(1350,479159448337125967234458777065634606596128),(1351,8043699262075067220106),(1352,14027448415),(1354,114363102126215),(1356,871548477895258300936769241117),(1357,2072825),(1358,229),(1359,12550848566),(1360,125356071026856),(1361,837769597793140799),(1362,55500015417953798553689371923616022542),(1363,68917073748281861346967709),(1364,8264979100320718872634),(1365,96217938993287),(1366,716156463526002742),(1367,120407194804371),(1368,102266125484090),(1369,104878373558647647747260430),(1370,94569275572254),(1371,109411845440759198718222378),(1372,133606434980006),(1373,133606435258534),(1374,15167184935),(1375,8080547694432385982598),(1376,1135026963334570077),(1377,8264857502583775559738),(1379,601703846640862854327546560650),(1380,136353401979032),(1381,118209782210702),(1382,118208171581587),(1383,41210652248564942522481761119953420438),(1384,11745468582),(1385,124825649582289029129912334),(1386,9298172442927037055132),(1387,102816552435775),(1388,2028466291749516073564784185065478),(1389,11745353863),(1390,1135028616763613340),(1391,1067481767030939814),(1392,128655344132265),(1393,1135030815786868892),(1394,12550791337),(1395,15302664393),(1396,11745435790),(1397,8412728728488490205378),(1398,104576031423286146071388186),(1399,1026915284316028956),(1400,5801001906877113450976767297970193),(1401,15302320303),(1402,9298140884736309698590),(1403,1711460775724294236),(1404,9150422813659485626426),(1405,9150548930945954291766),(1406,75264044981722556277522626),(1407,129204361732262),(1409,6752183951195412414550),(1410,5829855740962542395422),(1411,8634085116382599127127),(1412,1089994265327247447),(1413,114363102257294),(1414,12282355885),(1415,102816082550923),(1416,9187505493132019638466),(1417,68917073743778261719703746),(1418,8412728725739174199490),(1419,68917073748282960992985282),(1420,87421443252359),(1421,125356876357800),(1422,16241754280),(1423,15235121320),(1424,68915929829445968357048454),(1425,9150566931049000927325),(1426,1089990967061094493),(1427,1012654900665982928595003260938),(1428,5829869268257387700254),(1429,133601266843678),(1430,10604068894),(1431,100065759191064),(1432,1026944424327348418),(1433,1026944424931451074),(1434,94569275523096),(1435,128654404550762),(1436,125355869692072),(1437,113261241761870),(1438,16913350888),(1439,102266259095598),(1440,981870484633411611),(1441,5801308935653081399160779732934670),(1442,8265123242997524987979),(1443,100067235840063),(1444,264946977058585753522872246294),(1445,16711516328),(1446,11745460392),(1447,2039980),(1448,1089984362675576847),(1449,963853886832238615),(1450,8633913996085943459883),(1451,4908897767164949881865371312963616),(1452,133056611344431),(1453,702645114417979425),(1454,8633913992245572386954),(1455,711654509138894875),(1456,113260301639771),(1457,6862891406993494630427),(1458,7896044219949998620695),(1459,963870386016215063),(1460,1008885483583037465),(1461,94569275457552),(1462,106389936675054052161749017),(1463,138555110105305),(1464,87421510344839),(1465,113811198918795),(1466,87421711687819),(1467,138555177124011),(1468,15839535249),(1469,123709555335313),(1470,8412728726287990104209),(1471,68917073730263064254103705),(1472,123323789606410322788605997),(1473,309514329630138465305336471574),(1474,2028404386284037923464322595741730),(1475,9298276025712023183453),(1476,8412728728487684751513),(1477,104575662488404121520398365),(1478,11745443855),(1479,8412728728487013326993),(1480,21270041529268013425878011383342432285),(1481,21270041521840373190170237731823018016),(1482,12618104422856248549398),(1483,6715326495140123959319),(1484,1062963871470461068),(1485,708130115142863273691581767702),(1488,133054732296239),(1489,860241),(1490,9298140877039728304144),(1491,2535566147130843135409465820684302),(1492,21270041529267106620702220033326309398),(1493,8043708243427744768027),(1494,6863008500583537827867),(1495,9298212975316300472413),(1496,136129065503738978077645951747797083570182),(1497,1900717),(1498,6862891410292029530143),(1499,128651182932074),(1500,389317258583422336307220360116642202902560),(1502,136350985822327),(1503,1117012566570098778),(1504,7600896314764337471503),(1505,777501306706093033125370069039),(1506,11585037195888474447901),(1508,3189303323845227978463814813855142347509456928),(1509,1135043457754038391),(1510,1089950281171083343),(1511,86441775194167088290963478),(1512,3189303323845227978463814813855134099427287054),(1513,1116994974384054330),(1514,8264843959342521901073),(1515,1117010369157455950),(1517,119858311528538),(1518,702645111263338527),(1519,711654513232846881),(1520,9150512885652569923662),(1523,6346436651865592307745),(1526,9298275991627162722397),(1527,963864889532555383),(1529,711652313672720417),(1530,9298122867041077305433),(1531,1117012568717582426),(1532,6369290704536314253480316262866991),(1533,8043708236831480209423),(1534,7600761203479598972961),(1535,76170370100764090078830625),(1536,113648177718834913879179352),(1539,120410348576815),(1541,128654135607324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404612,get4 s2404612 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404612 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6c0c688990ea9 0x10745f0877f011e 0xc0c27084cb01d2 0x4c448784db122e) (w 0x150425f80f5034a 0x3a607a81a5121e 0x296c3fc852b043d 0x69448780e9043f)) (q (w 0x12fc13d80f5064a 0x3a6139827105ce 0x1faa0b2c16508b9 0x61c14742e7979a) (w 0x21442e58bd11792 0xa6c288866d03f2 0x13441ec832b095a 0x14cc29889cf06e6))) (q (q (w 0xb54168871f0a3e 0xffc18084050886 0x2c073824d0806 0x243c251825b04ea) (w 0x3a413d858301f6 0xc9409881a504e2 0x21443a88bd0849b 0xc0e54688b70cda)) (q (w 0x274c20083cf1291 0x23ac4e782e9064e 0xc0e11683030703 0x134c05e805d0a21) (w 0x1ac105851f0a62 0x100a105ca9d001a 0xe5c26a82d7075e 0x4428f85330a62)))) (q (q (q (w 0xe74013820b0376 0x82e54e88eb03ca 0x160c07d824d0606 0xc9413880e904f6) (w 0xcb207dc131034a 0xf5c16884bf14b6 0x100c1ff83010886 0x9d400580e301ce)) (q (w 0x21d438c40e784b6 0x14c41b98513105e 0xeac20184d50a6a 0x128c58e8acf0536) (w 0x162447584bf0262 0x1fec251813101ce 0x9c4074827b01f6 0x20aa073c1a5064a))) (q (q (w 0x2c0a074c7bd0402 0x39a07dc25b03ca 0xa5458e40e784ee 0x9dc0738271049b) (w 0x198c1be8ad281cf 0x9c6174840084b7 0x340e980071641 0xc5c0ab875e8607)) (q (w 0x1fac4138809011e 0x1734497432d8c12 0xcb619687b8872f 0x9cc27082d9043e) (w 0x12fc54d890f01ea 0x87e2bc85750aee 0x1fdc36a83910fd9 0x12b4336885115e2))))) (q (q (q (q (w 0x202c291853306e6 0xeae54d87bb0f12 0x23ac58e83cf159d 0x17e427084010806) (w 0x1824196839705b2 0x10f41c0432d897e 0x14ac1cb438194b6 0xcb41c085f90ff2)) (q (w 0x1664271821f0756 0x128c11682770af2 0x15dc25f8a9b121e 0x138c1cb421f8aea) (w 0xc9410f80e6865b 0x39c2bd8131034a 0x2a6c2ba882c843f 0x39e073821f083a))) (q (q (w 0x23c5e081570fc5 0x87e487818d0312 0x2594192c2bb109d 0x274430d43ab85d2) (w 0xf6655487ae875f 0xf865ef82770a1d 0x1d9226dc1cd1259 0x136c2874523867e)) (q (w 0x172c53c86fd0a83 0x1cbc57a84a90cda 0x1c942be857f0e6e 0x39c13d873b083a) (w 0x4c41f080e70e72 0x39c39c857501ce 0x2daa073c0e7122a 0xc941b843e1834e)))) (q (q (q (w 0x1c140a387ae864b 0x202c0a2854e8aaf 0x20c43dd86d50e36 0x19fe14d8b348a9f) (w 0x1d56073827904ee 0x222434f85670951 0x1a3c3c0861b0c26 0x159e239852b0402)) (q (w 0x1d7e37a857d0ded 0x2f7436c81450ace 0x1b8c37d86f90eaa 0x243c13c827b0db6) (w 0x15d437b456781ce 0x1c3a2b3c56701ce 0x159a3aac9c71282 0x160437b456784f2))) (q (q (w 0x39e13c80e70ace 0xeba2b3c71515dd 0x128c4938bf9119a 0x1c5603987b8875f) (w 0x1fe23bfc55d0ff1 0x57c33447f1960e 0x1b8c20787ac8feb 0x2440b68196909f)) (q (w 0xb0604882c090ab 0x2b2a449c1231471 0x11945c94899946e 0x15f42bf86810eb6) (w 0x22743358a850aba 0x2e4c2be8680922b 0x58c2ae875b08ca 0x1cc48a81951606)))))) (q (q (q (q (q (w 0x228444e841d035e 0x9e436e866b002a 0xa9607382a504f6 0xa6c48aca9d0019) (w 0xa8a497c277125b 0xa9409181990056 0x2e4a015c0e7125e 0x2ecc5588b3700e6)) (q (w 0x20ec5e1856f09c6 0x12a433686670b96 0x128c49388cd075e 0x1dd400280b48547) (w 0x6540cc805902e2 0x15f42bf82a3024e 0x9dc13d80e7045a 0xae13c802b16b6))) (q (q (w 0x16405a877511cd 0xa9602c81708547 0x14ac039855d0659 0x302c5588789126e) (w 0xcb60b9829b0c92 0x20ec5fc856f1785 0x129c33686670b96 0x8a4271853306e6)) (q (w 0xcb415089271766 0x2eca196c4a3119a 0x8f4008840309aa 0xcb40938899076e) (w 0x9e42be8a9d0afe 0x39c015827704f6 0xcb60b487848057 0x2f4061830b0085)))) (q (q (q (w 0x2fb41b98a108087 0x173442388490d26 0xebe2c18b588617 0x2c723c2c2770ea1) (w 0x15bc271892f9766 0x12a4333883b105a 0x17e418583af124e 0x1c5413b84a3119a)) (q (w 0x9e413d802b16b6 0x65415181988617 0x1e1418542a3824e 0x39c0158a590546) (w 0x245c0e5430b845a 0x20b2139c11d04e6 0x23345d085f9072e 0x82c2c443af8946))) (q (q (w 0xebc44c88e5047a 0x24404f82730e2a 0x2ecc11384e30086 0x9ec13c87850542) (w 0x39c449802b04ee 0x2243f6402b8616 0x2d4436940e78daa 0xc2e115834a84e7)) (q (w 0x2ca2011c0230175 0x45c52b40bb8322 0xebe1318b968697 0xa2a3c2c2811779) (w 0x1cc146428b80e6 0xa3e039828e851b 0x2b9a35dc0730d75 0x3c4f44893859e))))) (q (q (q (q (w 0x218e0398862922f 0x2e2a1afc49906bd 0x12545e74931891e 0x1476169851c9343) (w 0x20ca162c2c50d65 0x124c4f246b38ac2 0x19062da86409067 0x2d0a4e1c4c51469)) (q (w 0x1cc42d49c580e6 0x36e00280da90b7 0x71a4e8c2ad15e1 0x123c44141c7898a) (w 0x27960db8b849107 0x277a4ecc2ab13b1 0x123c3a749df893e 0x279e03989f48e9f))) (q (q (w 0x24ea24ac4950cf1 0x16cc5154679836e 0x27a62508a2e9277 0x9ba3c0c0730f01) (w 0x12741f2426f8552 0x8c6154823087cb 0x2d1a05dc0dd0175 0x4c48b49f58b5a)) (q (w 0x1476163851c922f 0x1aca162c2cf0589 0x16d441946b38556 0x124e24986409067) (w 0x2742320c49915d9 0x15844ec49d18936 0x277e2b089de93b3 0x24ea344ca9d0d11)))) (q (q (q (w 0xab44f4448f891e 0x27a613b8b1c9277 0x28ae2c08a11852a 0xdf41b0402b8056) (w 0x6545388198945f 0x4a251ac12711ee 0x2ce2094ca3f005a 0x6bc3714225844a)) (q (w 0xa7458e4a378d82 0xac530c27714af 0x2242ae86c894e3 0x20a2073cbd701ce) (w 0x2fbc3c4477f8efe 0xac2ba8a709527 0x21ba538c8130057 0x21be35b86d9010a))) (q (q (w 0x25f44e9850d09c1 0x14ac3f58827071a 0xb6442885f11276 0x21407f8435031a) (w 0x8b439c86d30dee 0x1bda07fc5f9121e 0x3fe3fd80ff0826 0x10d6116857d1249)) (q (w 0x15fc3928a790e5d 0x1f84360493b8b02 0x17ac4d1814516ca 0x1f86487885310de) (w 0x12dc437ca13087d 0x274e0a6871c9347 0x2a5e3d7846d0e09 0x21ba562c0590169))))))) (q (q (q (q (q (q (w 0x28641cb486f9242 0x268c1c687eb0a5a 0x1cc14d822915c6 0x20b43dc8b1d0826) (w 0x9dc2fc86f70ff6 0x28665388a2b04f2 0x174565c3cf08b9 0x5b423a81970966)) (q (w 0x2b3e3d488a1137a 0x5b40cb805d08b9 0x14dc18689a295a7 0x2b2c2594ae7896e) (w 0xd840b684750626 0x9cc3f5863b137a 0x17e42d787d90c8e 0x2b3c039838d06e6))) (q (q (w 0x2964603839f15ce 0x7441148ae7071a 0x28ac50c832d163a 0x2866538827704f2) (w 0x1cbc36581a30dd9 0x2b3e0d186b69597 0x1e22576c19f14f9 0x272c36d4aef8536)) (q (w 0x2bc614a87889397 0x3fa580c9bb096d 0x1ae428786fd0352 0x2c1e13b8a190db6) (w 0x2b3e4e5819d159d 0x3fe5838a1901fe 0x1cec36a81a30fc1 0xe7c07f87fd0df2)))) (q (q (q (w 0x27a414d822915ce 0x17e401588131422 0x10cc3a045f99432 0x9e42fc47e18966) (w 0xe7c43784b68bf3 0xc04003860c90df 0x21dc1c689a3059e 0xb3e437829b1676)) (q (w 0x21bc16780ff1059 0x2864015822d1026 0x9e42fc852d04ee 0x2b140ca40ff84f6) (w 0x298407f42cf8332 0x12dc02389a281ff 0x25844e64047931e 0x18dc2b745f9896e))) (q (q (w 0x2ecc3d784e3062e 0x1b043d580890afe 0x2b9c1b9839f071a 0x9e45588af90452) (w 0x23643d887bb0f6e 0x16042be802b0f5a 0x1c42306c0ff04ee 0x203c400829b14f2)) (q (w 0x6ec47946379022 0x74c003800d0022 0xf945d548d9963e 0x218c3c08bfb133a) (w 0x16bc31d85c70402 0x104c37a43e580e6 0x92435a49618ff2 0x34c4ce88650826))))) (q (q (q (q (w 0x8041f2825f0f02 0x12cc22f896112ae 0xe5c2b58405098e 0xa6c5d98bc309c6) (w 0xdcc1c688d9042e 0x18dc449886f1346 0x1a4c44b857f153a 0xac13185cd0d56)) (q (w 0x3fc2be82770b02 0x34e13c860d00e6 0x18ec1b083170efd 0xe3430c8bd701ce) (w 0x268c5fb8bf906e6 0x224c437829b0afe 0x9e406988d31526 0x9dc2c0857d0056))) (q (q (w 0x1a2425a40d381fe 0xf9643b838d01cf 0x14ac21a86090faa 0x3fc015857d01a6) (w 0x3fe23c84b481a7 0x10d63d6840d0f61 0x15ae59f82951251 0x1cc2020c3110081)) (q (w 0xc4653f86cd17aa 0x15ae13b8b4d0ad5 0x15ac14a8b0d167d 0x10343ff460d81a6) (w 0x6743884637902e 0x1eb60a2828a8eff 0xa8c44c81690b11 0x219652c8127032a)))) (q (q (q (w 0x1640028ac7147d 0x135c5b7854690df 0x8f44b482570806 0x1644378b03076e) (w 0xf8c09381950332 0x21be2ff886284af 0x28ea469ca590545 0x2f1441348d9880a)) (q (w 0x2bc2494c7190f72 0x23f445b496984ee 0x25f245bc0790f06 0x267618988fd85d2) (w 0x1d324f4ca71167d 0x28f42c8854b0a9a 0x160c404846d01d6 0x23e435089290f5a))) (q (q (w 0x62c2f285dd112e 0x1c643dc8739028a 0x8f22a5c82f0dee 0x219446980fb0416) (w 0x66413c8059146a 0x9dc1f18127032a 0x22dc567854a81f7 0x1ce413c83e304c6)) (q (w 0xa82105c90f1456 0xe7c4e685330456 0x9e4105822b873a 0x3ec13b8a2b13d2) (w 0x39c25b420b8c1a 0x82a2a5c783073b 0x153a105c2770ea2 0x25a413182790456)))))) (q (q (q (q (q (w 0x18344468b3308be 0xac40a88210fba 0x84105873b15de 0x183413b80fb121e) (w 0x1b040428a7c81f7 0x2ee2105c7af0e0a 0x17ac189831711fa 0x2d7c236861b10b6)) (q (w 0x1cdc39782011276 0x153e39286fd0e7a 0x1da4227899d0f55 0x82c0a385e511f2) (w 0x1ebc54b87050f6e 0x189c302420b8f7a 0xce413082530a32 0x3ac2c9859103f6))) (q (q (w 0x11b4146817702ea 0x20ac38b86f50f5a 0x1a3c40340eb8d1e 0x225c3508b4101d6) (w 0x82c4e285e50bba 0x179444b868e81d7 0x2c0c58f85d082eb 0x95c0ae80590536)) (q (w 0xf8c09381950332 0x2742105c57d09b6 0x17ac21e86cd0622 0x80442d861b168a) (w 0x2004493891b14f2 0x1ec439887111022 0x153a130cb3f0056 0x1bf436d86b90352)))) (q (q (q (w 0xce456780ea8673 0x98413c822b116e 0x2cfc2be84db04c6 0x5d2075c90f0afe) (w 0x55c347417582ae 0x8e455e83648457 0x8ac30c85c70c76 0x3d41c08b3b062e)) (q (w 0x152c0ab8175031e 0x203c5ed852b0402 0x143c58f8b3703a6 0x243c075829b1562) (w 0x15fc59f802b0416 0x3ec2be858109b6 0x2a7457940eb8c1a 0x2c41b840eb81d6))) (q (q (w 0x2415c800f0576 0x1bf40d486b88163 0x8fa07dcacf1396 0x1034407420b942e) (w 0x1eea115c7570f12 0x2d043974261886a 0x5d43fb433996be 0x74c241888c8703)) (q (w 0xac069829d101e 0x132c13b857b167e 0xae075859909d6 0x132c015829d1541) (w 0xae075859904ee 0x10a069c0930be5 0x662111c2410446 0x253c122443d813a))))) (q (q (q (q (w 0x59c0b086608997 0x25604a887c8a97 0x171e0b48a8511cd 0x2dba1afc6af06bd) (w 0x19aa2eec5470aea 0x19aa2f9c16702d6 0x24c120460596ea 0x183618989fe8127)) (q (w 0x171a313c94906d5 0xcaa2e3c3e302da 0x1904395432b86ce 0xe4404a43678e6e) (w 0x1ac625f86b0812b 0x2d8439784a10fc5 0x1d362bf8a588d73 0x48c3a6816f0329))) (q (q (w 0x160c2bf86b08247 0x1382091c123116a 0x16ec17783b3097e 0x48e2c1812303ca) (w 0x223c45789810c39 0x2012358c1230006 0x4a23a6c7350936 0x12644044129800a)) (q (w 0x14fc27044998fd6 0x2974177841f077a 0x48c35881e50b76 0x132a091c121000a) (w 0x126c3ad41e5815e 0x1741b743bd8c6a 0x16ee465800c8997 0x128639c84a10fd5)))) (q (q (q (w 0x126e404849b0e71 0x1ac615c82bb06d5 0x1eb615e82b907f9 0xef600780130779) (w 0xb5c4b782e308a5 0x3c009899688a7 0x22de293853290cb 0xf3c1968ad3132d)) (q (w 0x22bc23a88b50246 0x165c29748b58242 0x482297c1210906 0xae44be4597896a) (w 0x165c4a384571666 0x29443e44578242 0x254428684d890fb 0x10fc02384eb05ca))) (q (q (w 0x48443b8a1304f2 0x12d2023c30508ae 0x22bc4ca88651666 0x11e0918121008e) (w 0x1af43ae81c114b5 0x18bc44642e585d2 0xaec02e82e5084a 0xc9c45382e906de)) (q (w 0x10fe02381230242 0x66407280591279 0x251c4464457832a 0x48402383e3122e) (w 0x147426a823c89d7 0x1642c4840311ce 0x66451a884308aa 0x48c25b8a13032a)))))))) (q (q (q (q (q (q (q (w 0x13ac093852f1666 0xf8c48b8121128e 0x135413a4455808e 0x9d61ff84010a86) (w 0x9d4421848504ad 0x11542c08535060a 0x49c48b84eb0a5e 0x4844a3804707c6)) (q (w 0x15fc21f84a1008f 0x11e21f80470d72 0x95e090838d0941 0xe3435c857f008e) (w 0x286a13ac0470242 0x171c0ca443f875a 0x115613a81270246 0x1640f0823d1279))) (q (q (w 0xa4c0ca81990546 0x11c0918121083e 0x9d41f18917024e 0x48c22b423d9306) (w 0x8f41ff82a384ea 0x115613a812708aa 0xe0c19382e912ed 0xf8c093891708aa)) (q (w 0x115613a80470242 0xeec4cb816d08b9 0x48c45a832d109a 0x22bc4ca8275008e) (w 0x12cc090432d88aa 0x21944578987065a 0x11c0918121132a 0x11c090838d08aa)))) (q (q (q (w 0x8f425941238afe 0xe340918121115e 0x25aa11ec0470242 0x260c45781270546) (w 0x11c11e812304ea 0x11e0908047071a 0x48e00580dd11e1 0x229c15d831f1085)) (q (w 0x8f609084a1128e 0x8f4026849f0e71 0x12845488587008e 0x8f6250812112b6) (w 0x229c15d83211085 0x8f611e849a84eb 0x8f2151c0090779 0xebc2fe423d8afe))) (q (q (w 0x4841c68596865b 0x242a11ec23d0d72 0x11dc21288430572 0x114a1d7c94708ea) (w 0x11dc4a383af0f5a 0x128411e812108ea 0x20843ee82d6875f 0xeba1dec427084a)) (q (w 0x95e2bf82570afe 0x11d423b89091661 0x95c4888121047a 0x229c19e876084af) (w 0x114e19e88a6875f 0x484229884310ed 0x223c151874d047a 0x4841c682570d72))))) (q (q (q (q (w 0x24f211ec2570d72 0x95e004800f0026 0x1e4a151c1251471 0x182a229c0471316) (w 0x12fc0ca80f507f2 0x16b42cf857f08b2 0x11dc1de8405047a 0xfe62c18121083e)) (q (w 0x1a2222ac1250329 0x165c22983f904ae 0x114e25b812087f3 0x25ec25a43f987f2) (w 0x4844ca899b08af 0xebc1fcc3f9115e 0x27c222cc121096a 0x9d41fc445d823e))) (q (q (w 0x116422989470242 0x4844b384b484eb 0x114c13a83f90d62 0x114c2bf881e88a7) (w 0x1604026427584ea 0x1fec0238275092e 0x115a13ac275092e 0x9d41fc81210d62)) (q (w 0x44c30e4275928e 0x1fec24e87ea87f3 0x1166449812088a7 0x1a3c3c6427584ea) (w 0x13a452f44978f3e 0x127627983d48937 0x11c24fc4db0505 0xb5c1e886590906)))) (q (q (q (w 0x12bc457823d04ae 0x9d41a189830242 0x260c57e404788b2 0xd0c09084af04ae) (w 0x4841cc804704ea 0x2234090404784ea 0x11c12b8983115e 0x8f62138554808f)) (q (w 0x95e1e883dd0a8d 0x9d4090838d008d 0xe644bd888c808f 0x15fc3ec82750242) (w 0x11c2bf881f008e 0x116649582a087bb 0xf74023857f08a5 0x11e13a8121071a))) (q (q (w 0x11c2c184990afa 0x7fc0fd8678808f 0x4841c6804687bb 0x47c529404784ea) (w 0x1e7a090cad502e2 0x5f409042758abe 0x17c0058a328243 0x1edc1af864080bf)) (q (w 0x20320bec7af0f56 0xd7e41587ef0c82 0x66443c8127093d 0x15f42ba812100b2) (w 0x14ec1fe41218b02 0xc2618482ff0ae6 0x133c184823d05ad 0x48625b83430242)))))) (q (q (q (q (q (w 0x49406f81c104ad 0x15d40ca8ad5023e 0x13044de43098242 0x12dc0ca811f024a) (w 0xc2609083090902 0x2cf2229c9d31019 0xff412c825709a2 0x65456a812707a2)) (q (w 0x2c2c0857d0aea 0x26f2090c1210612 0x48424084b7153a 0x49e56f85328243) (w 0xc2601680290801 0x10062f288970519 0x12660238b410eaa 0x11c39d85b10055))) (q (q (w 0x18ec1b187e8893f 0xc3c24c85e90402 0x15d43c186090a9e 0xe7c1b985810afa) (w 0x135c12b430f808e 0x37e06f80b30486 0x96412b84d700b5 0xc3c59f80df0016)) (q (w 0x3d44c682d512f2 0xe7c2c0889107fe 0xf441fe82d915ba 0x48425b857515aa) (w 0x2ecc58f40df808e 0x96413e825709a2 0x160406f80fb0222 0xf441fe83ff0242)))) (q (q (q (w 0x15d456a84b7073e 0x1c140a3817c81bf 0x22b20bec7250f5e 0xc3c24c8b3f03f2) (w 0xdcc0be8073093e 0xc3e023857d0b02 0x114c36b85291205 0xc3c39e882b0fde)) (q (w 0x15d41cf823d01f6 0x16041b9817d00e6 0x5f406f811b0afa 0xff41ff82d901ea) (w 0x12dc56a837307a2 0x16042be857508be 0x216439b40df8242 0x113208dc72f0e56))) (q (q (w 0x292a0bec04702ae 0x190211ec7b51126 0x14a418b80871566 0x1cd440d86cf02ae) (w 0x26f41cf88050fce 0x117c25b804706e6 0x37c090857d0902 0x37e2c080df047a)) (q (w 0x1cc2090c29b116d 0x8f65f986ef16d2 0x1c7c1a182571171 0x1c58f800d14aa) (w 0x24dc0fa81210022 0x15d414d8a9d0a4e 0x15d406f84890afa 0x11c0a6885a81bf))))) (q (q (q (q (w 0x1a22187c3170243 0x127e06f8499895e 0x127c24383430d11 0x37e06f83d70aea) (w 0x1a2213ac2751051 0x11c015449f906a 0x128430588c88943 0x3d403984270b62)) (q (w 0x1ea424383bd080a 0xb1c3ef87ad11d6 0xae4164800f0026 0x160406f82bf0012) (w 0x222c52540df8aea 0x1306100830e890f 0xdf4044825b0955 0x14a43f1425b808e))) (q (q (w 0x195c32044eb900e 0x5f444a828c8a5f 0xa6c407417d82ae 0x1a022a1c27f0a77) (w 0x2dd4340454f8122 0xd0c1a481f68b2f 0x11c01588ee83ef 0x20043fb87308057)) (q (w 0x16b61cd84b68b3f 0x171e3f285291021 0x17a602388bb0311 0x17f640785b50f11) (w 0x2042305c19f0029 0x2cfc10084c30b6a 0x120a347c047050a 0x80442b46b9884a)))) (q (q (q (w 0x12bc4a386b88d7b 0x1c2c0ce86e88d73 0x1c2c51e872a8d9f 0x1c5c51e87368e9b) (w 0x11c225874d062e 0x14b418b825a8897 0x11c1be8a1484b7 0x2660f180988e9b)) (q (w 0x14be023852f0315 0x13823b0c41512b1 0x1d32177c2ef03c6 0x11c4d4474d834e) (w 0x20162af882c8fcf 0x206e3f685291051 0x21363f785291055 0x11c1ae83511405))) (q (q (w 0x62c1ac84aa86a3 0x197c32a88510cc6 0xd460238351089e 0x6320c4c0470311) (w 0x11c1f7418d808e 0xd7602384ac86b3 0x62a1f7c0470951 0x11c0c7418b808e)) (q (w 0x113e023844e831f 0x12aa226c0470899 0x11c25344a9808e 0xfce02383f2894f) (w 0xfc21fac04707e9 0x11c22843f1808e 0xd86023836088a3 0xd921b1c04706c5))))))) (q (q (q (q (q (q (w 0x11c2f64365808e 0x12b602388468957 0x27e22f6c047138d 0x11c4fd4847808e) (w 0x173602385cc90af 0x17c2353c0470d4d 0x11c35645f1808e 0x1aae02386aa8d5b)) (q (w 0x16ba429c04710a5 0x11c4f345af808e 0x222e0238a2490cb 0x28723e8c0470fa1) (w 0x11c43a488f808e 0x86023802090eb 0x212a424c0471091 0x11c4f0484b808e))) (q (q (w 0x172602385c89123 0x271244ac0471549 0x11c59f48ad808e 0x22d602389f2915f) (w 0x216a118c0470461 0x11c5b6485b808e 0x13ee02384fa916f 0xa2245cc04712ad)) (q (w 0x11c5c84289808e 0x8ce02382329197 0x15a21f3c04707cd 0x11c3c04569808e) (w 0x234e0238b948f03 0x28ba28ac0470a29 0x11c3aa48e7808e 0x23c60238a988eab)))) (q (q (q (w 0x15aa47ec0471519 0x11c1cb456b808e 0x87e023821e872f 0x3aa481c04713d5) (w 0x11c45f40eb808e 0x24260238ba8917f 0x214a023c0471735 0x2a6c417490b8cba)) (q (w 0x245e13f87509223 0x246e13f83ed1639 0xfca494c51f10e1 0xcb4391493b8ca2) (w 0x74c24d432d96ce 0x12d45d9838d163e 0x15d421384e909b6 0xae4491449b8afa))) (q (q (w 0x133c5758923857e 0x126e48d8a230936 0x14de0e685270a6d 0x2832027c399009d) (w 0x2b521ccc29b0b2a 0x1c7c0e982571496 0x9fc2678399163e 0x246c24d8575009e)) (q (w 0xc12027c91b0afe 0x13e24d804f095e 0x13a413f8bb31541 0x126e13f8aa08733) (w 0x12be0c4894116c5 0x21c22cac0870319 0xa409445078a0e 0x1c7e232882e8253))))) (q (q (q (q (w 0x18b249ec30905c9 0x20124a8c4170836 0xfb449b48059236 0x1e8248dca9b09d2) (w 0x12da4abc80504f6 0x255c25046898d12 0x201640287a10b36 0x255e1ba84630951)) (q (w 0xd724adc1450315 0x198c1ae49679112 0x32c31149698bc6 0x57432340cb8796) (w 0x24432343cb832a 0x14b42e64623812e 0xe4425387eb0cc6 0xeea4b5c80506e6))) (q (q (w 0x2224253447d88fa 0x25de2da840d10a6 0x25dc4bcc2811059 0x5944044981900a) (w 0x3bc41783bb08ca 0x260422f8901053e 0x45408b89f50ff6 0x1fac17386f70a5a)) (q (w 0x29402e81af0f0e 0x2dd43b586d30146 0x43c32340ef8016 0x5ec05e41158226) (w 0x188c3238197004a 0x45437b81af0da6 0x138c17a43bb81de 0x17341cb869f12d6)))) (q (q (q (w 0x20bc13f85b3105a 0x201414d829f163a 0x2743c3852d0552 0x48a17ac0d50fd6) (w 0x20bc23288090b06 0x117c0c08071053e 0x3540cb8b0905ea 0x47406e87fb0f42)) (q (w 0xeec08f80e101b2 0x45437b81af0da6 0x27ba038c4a301de 0x2440cb80ef80aa) (w 0x6b437b86d3022a 0x1c603887190356 0xa6c08ec27d1639 0x1bdc17ac7190247))) (q (q (w 0x1c439c81a50342 0xeee0d082f480e3 0x25ae03881950e72 0x26060a08835018d) (w 0xf1424989c30b25 0x222434f8315062e 0x17343f3884b091e 0x20bc482882d10a6)) (q (w 0x1f5c10b829d0502 0x1e1c29684a3100a 0x202408e846700e6 0x1fac0b381690f72) (w 0x1b4c21e809f0c46 0x6640918719035a 0x25ac0a183bb0e72 0x188c0cc412380e2)))))) (q (q (q (q (q (w 0x1c641ddc19502ba 0x6bc0d587390da6 0x1c409186f7034a 0x48e0bf80c680e3) (w 0x17c20bfc39f01cd 0x25ae0c7848f90a2 0x207c0bfc17f16f9 0x260e03888130fb2)) (q (w 0x1e0430889e504d9 0x1cc29688570be2 0x2a4121498b8206 0x1e840f7898b0042) (w 0x20bc32382770b62 0x50c0ae8073163a 0x1fac03a87b9053e 0xf6c1c68901052e))) (q (q (w 0x1d0425a87fb131e 0x20743ec881f111a 0x20b414d88050fae 0x1ce40388813122e) (w 0x1bdc4c186d30346 0x1c440987d90932 0xf6e24384b280eb 0x204c3ec881f00ea)) (q (w 0xa443dc407580e2 0x1a2428b448780e6 0x6a43698499873e 0x1f6437b80750e32) (w 0x8da03ac0711026 0x22d43c085ff13ca 0x1fac139852d0be2 0x8de40287d7103a)))) (q (q (q (w 0x1c440987d90739 0x245e05182408d13 0x1e04308822f04d9 0x1e1c29682370be2) (w 0x201407a8115122e 0x8c0a0422f8fd6 0x534110822f0332 0x20b414a85b10f72)) (q (w 0x1e842438281023a 0x67c39c827904fa 0xf7c38c8809105e 0x12cc525847508fe) (w 0x26f41c686d30866 0x207c1628689073e 0x1d403888130fb2 0x12cc079814080e3))) (q (q (w 0x3ce21c85ac80eb 0x19e2117c1f90f01 0x804432423783b2 0xcae19d832a8867) (w 0x16cc243c9111059 0x1abc1b046898b6a 0x108621083708d5f 0x239a488c8d107e5)) (q (w 0x239e1be84a911ea 0x31a270c1e109c1 0x195c22848f5844e 0x13a41c58a0c88a3) (w 0x3400387008caf 0x1c0410482408e03 0x30402b830a8e03 0x1974320405786da))))) (q (q (q (q (w 0x86e10d828c8183 0xb5c421830d14bd 0xc362d6877a8617 0xa9a3bdc7ad0f89) (w 0xd824c1c15708a2 0x12bc3d7498b86e6 0x19441fa44af8eaa 0x1f544df86608eab)) (q (w 0x63a4cac009001e 0xe442994997811e 0x2676269823e9337 0x3aa4d4c27d1635) (w 0x1ffc13d87fd0b62 0x1fca075c04d0b7a 0x9f437581ab0932 0xa5414b87570e1a))) (q (q (w 0x16ba075c0eb0f8a 0x57447045038a06 0x6a413c86ea8b7b 0x1b2413b86490e1a) (w 0x9f4375427981d6 0xa5438687570352 0x1b2413c804d052e 0x292c3f040eb81d6)) (q (w 0x11941f74279858a 0xc5c294874c8c93 0x2e605c89728d93 0x1bae3fc85610f3d) (w 0x16ba016c02d05e1 0x119c22742f18cfa 0x14d41b484dc8e1b 0x11fc290474d8486)))) (q (q (q (w 0xbfc016447f8906 0x77c4af824309ba 0x18f442944dd89da 0xc5c281452186c2) (w 0x13dc22745038a52 0x1a5447844f78b26 0x1342c087fa8eaf 0x1f1647d873a809b)) (q (w 0x1e323f9c97b0965 0x18b23fec0730522 0x17223ffc4070816 0x1c3247dc5b308e6) (w 0x24ec429470d829a 0xdbc180862e9277 0x10dc25b430186da 0x25ce51d844c886f))) (q (q (w 0x26fe415846d0e2d 0x1e82178c2f10a09 0x21da282c73913be 0x1c427849c58602) (w 0x12524e3c7a10e72 0x12560ab86910c1a 0x3d408585fb0ff5 0x13c416460d903e)) (q (w 0x14c03b49cb8b62 0x12d2062c0c5018e 0x24224c5c63b1316 0xcaa4e6c07301fa) (w 0x226c41f432b80ba 0x2bd4398483f9496 0xc035804293a7 0x123e24782a680d7))))))))) (q (q (q (q (q (q (q (q (w 0x1c42364c4650d91 0x200440887e50982 0x1ec2260c9270f62 0x1a3e261868f0b6a) (w 0x13f24f0c6b10f81 0x11941f344fd899e 0x16a60e885a887cf 0x25ae0c1890f12d5)) (q (w 0x374018805f0489 0x2bc4a788810332 0x40c1f9424592fe 0x243a4f4c40f13cf) (w 0x98c1484245848a 0x2bc4c8888093d7 0x1cc50588a09323 0x2644057824100c6))) (q (q (w 0x916487824513d6 0x1cc3d585810fd5 0x2b5c3b94245848a 0x914154826300e6) (w 0x1dce13d84a0848b 0x2a7c3c649eb8b42 0x9144f587fc93df 0xdc419d836e848b)) (q (w 0x24ee402893a8677 0x1e244f5c5b10edd 0x2784073887693e3 0x1dcc13d8905071a) (w 0x1dce4e5882e81cf 0x17f24e5c9050941 0x17f654d8277053a 0x2a6c25085750d11)))) (q (q (q (w 0x27ce07385751026 0x3fc25a806d0905 0x1b61c68947114a 0x39c4f9838d13c2) (w 0x39c2ba87ea81cf 0x22962d887ec81ff 0x3fc3f7827b0942 0x27ac57840e781ce)) (q (w 0x27ae20683ee81ff 0xfca112c4cd0449 0x215434044cd917a 0x27ce5578b19117b) (w 0xef228ec2d10a39 0x5ac2a543bd883e 0x10de1c484368a97 0x11a478c5b311e1))) (q (q (w 0x166c0154047855a 0x17e007805e8057 0x1922103c207122d 0x1cc4ad42ad8b66) (w 0x16a649185a88c93 0x1d7248bc56113d1 0x11b4187475d8f5a 0x195e4918656861f)) (q (w 0x1aa24fca9d093d 0xa6407f406b839a 0x9e0f9802681ff 0x242210fc183043d) (w 0xaac2f4490980e6 0x14de0fa85368557 0x26522f4c55d12ed 0x16cc481495b8026))))) (q (q (q (q (w 0x46e487811a9207 0x2d5a3abc5b50ead 0x7341114977900a 0xd462ce83508447) (w 0x26561c7809f06d9 0x14c4269c4d30a21 0x8fc28f824100ba 0x83c12049e98412)) (q (w 0x27ee2948ab693f3 0x1a1a8c5ab06a1 0x58c0ca49ff84fa 0xc1d5875c9407) (w 0x253452d85d105d2 0x285629e83fc9423 0x1c4229ec53d1435 0x17f44e54a17829a))) (q (q (w 0x15f43b945fd8942 0x12842bf87729397 0x20a250cc5790bfa 0x20c438d880b0ed2) (w 0x202c2d8880c8ed3 0x1b5c2d886d4943b 0x844a9856a9447 0x168403c80e7011e)) (q (w 0x264c02a8170944b 0x3fc55a829f032e 0xe7c061822713e2 0x28ae50c85fd04ee) (w 0x39c2b5808916d5 0x9dc03c8a251456 0x8841208020945f 0x28bc14e8a230112)))) (q (q (q (w 0x289451585a101ce 0x2e62512c4a100f2 0x1ef2515c2270452 0x113a517c7bb0b62) (w 0x16c438d46af8d5e 0x28d650e814d08a6 0xa3410089cb137d 0xd84357863f0b96)) (q (w 0x14941b98a2501ce 0x842fe8a1d0b3a 0x28bc51a85a1161a 0xa6c14e84a1052a) (w 0x272c414463f9432 0x18fc18b85fd0b62 0x286414e84a1143a 0x272c4154a3981ce))) (q (q (w 0x287431f83171472 0x286414e80e70942 0x27c4250463f8bfa 0x262a4e5c63f04ee) (w 0xa34090861908be 0x2cdc18b8201029a 0x159c2bd8ab10aee 0x28642fe89cb17b6)) (q (w 0x15ac2968277144a 0x27c2073c0e70c7e 0x9dc07384a1053e 0x1bb2073c27b0c7e) (w 0x12a42078bf508ca 0x1bba090c3e306ba 0xab213bcbdf0efe 0x291439d427b8d2a)))))) (q (q (q (q (q (w 0x1b6c39787310e7a 0x1cf41e1835e8943 0x15ae2af86a686bf 0x1cac3f181570f55) (w 0x22b42ab818a8bfb 0x1400580b28aaf 0x18661e089588167 0x1e02290c3170a41)) (q (w 0x23144e6463f96be 0x1f8c3c987ab0dd2 0x130c4fd46958e56 0x1f8c23287ee8eff) (w 0x19ce3108672915b 0xe3c4ca854516f5 0x14ac219438f95c6 0x10dc32284b08867))) (q (q (w 0xe3428e86570716 0x251c13c438b89d2 0x12c6592882e886f 0xf5e1eb88350f15) (w 0x11ba28ec0e70099 0x11be1f7835d06f2 0xb8c4a484cb12dd 0x111c1cd883e85c7)) (q (w 0x115e07984568997 0x151644d839f1629 0x1ea322c04f0f89 0xf5c2b980df0a7a) (w 0x1cd43bb88c711ba 0x13543b243d78e52 0x14ac0108a1f024e 0x13ea29ec90f07d6)))) (q (q (q (w 0x1aac31f869f11f2 0x14d22b9cb5f0b9a 0x15cc1f5838d0a7a 0x19141eb85810e4a) (w 0x25ec397845f121e 0x1ca452584830e7a 0x15f459580e70e6a 0x182c33043d78e72)) (q (w 0x2400780130e52 0x182e48586408a7b 0x1c5a322c31706c1 0x2d7c38246578a52) (w 0x2d043d78735828e 0x1b440cf87168ecb 0xfe01f80c48eef 0x1e02062c6570e15))) (q (q (w 0x2eb43cb46578402 0x1cec20986da8f17 0xb7c31085d2907f 0xf1c12e803901da) (w 0x35c2eb8135026e 0x104c0c689ab0bce 0x6c2eb81368073 0x14540c680390bce)) (q (w 0x6e209856101fa 0x229c1b7805d05c9 0x15fc06f403986aa 0x21c41a2830481af) (w 0xeb421183fe84bb 0xf1e114880e868b 0x189a2ebc2fb0195 0xba421684230642))))) (q (q (q (q (w 0x292c25a432184e2 0x23161d98a3e8c43 0x231e45a89e50f01 0xb94174832914dd) (w 0x237623285e88653 0x212242dc31710b5 0x275a485c37d035e 0x16e24a3c16316e2)) (q (w 0x16cc5db45b98052 0xd0c1a3496f8b6a 0x3ce07987f2868f 0x1c2a3f9c8550cc1) (w 0x284385498b8a52 0x12d45bf84b29357 0x28c45c085be9397 0x2a24132818f029e))) (q (q (w 0x19f42e588510512 0x8e40ec81d70b5e 0x14ac15485f10bfe 0x49408f866a8513) (w 0x16fe2bf88048553 0x1eec41484c310b5 0x27362be880490b7 0x27960af815d0cd5)) (q (w 0x25943f6805f10b5 0x17cc4f280611646 0x6640a181250552 0x27342df8bbf032e) (w 0x20142ba8bcb0abe 0x17ce1318561009a 0x2941548a510cd5 0x15d4402485b8156)))) (q (q (q (w 0x174429f8a3e93cb 0x158402688050be6 0x2e1c4734a1984c6 0x23ba473c5a30b36) (w 0x1f744738a25911a 0xc5c06f80791042 0x20142f9885b0fda 0x27344148561009a)) (q (w 0x27942df8bbf0abe 0x50c43d48e784c6 0xdf40d786af0df2 0x239c44688ef170e) (w 0x1e441087dd0b46 0x216c3f6831701be 0x158402688050be6 0x2efc2af89cd1052))) (q (q (w 0x1abe4f282630b7e 0x23e44db81430329 0x100c16c83650c72 0x23bc154866b076e) (w 0x1abc36a85170122 0x37c03c85a31432 0x17cc42d87ed062e 0x20a42b0804d100a)) (q (w 0x16fc5df855f139a 0xaa613189e51796 0x522f9c55f0e76 0x47c092834b035e) (w 0x2a7412e842a8c73 0x248c1318561009a 0x14e452646af8552 0x14e6491825d05ae))))))) (q (q (q (q (q (q (w 0xb5c17f8a151499 0x133c29c42ff8a6a 0xaa43578555141a 0x20141318561009a) (w 0x155417f8a0c8553 0x248c54e825d0856 0x1584026825d89d2 0x223217fc80504c6)) (q (w 0x1b2451244cf954e 0x166c36a857d1052 0x1f744028561009a 0x157c39d8bbf1042) (w 0xbfc1318bcb0552 0x26dc2a288ee8a73 0x1f742b0804d0ed2 0x20a418b8bcb1042))) (q (q (w 0x166e1318bbf0abe 0x9a412081f9051d 0x172c153894100f2 0x15f42cd865f10a2) (w 0x98c5df8157100a 0xaa42af82ff0e76 0x9f457742698a72 0x6940d086f90e36)) (q (w 0x1584026888d11de 0x20843ee873b04c6 0x15d413445398abe 0xaa417f88050a72) (w 0xc3c577871a8b37 0x15f441484db0986 0x1fb45df8285100a 0xbfc1318bcb0abe)))) (q (q (q (w 0x20143f6859b0aea 0xbaa2cdc55f05fe 0x296c4a6858d005e 0x3d45c188ee8b1b) (w 0xdbc2fd8373071a 0xbfc41082a90e76 0x158402682e90abe 0xab451246af84c6)) (q (w 0xb942f184050cc6 0x1abc03c80a7054e 0x20843ee8561009a 0x157c39d8263177e) (w 0x1abe15482ff0a72 0x2f2a364c33b05ad 0x163417786af0aea 0x20142cd82c309da))) (q (q (w 0x1342af82ff1042 0x20142bf82630ac2 0xa14134877e85df 0x201425e88290972) (w 0xbbc2df8bbf0abe 0x23ba134c26305fe 0xfa4202838d055a 0x198c13487ed1436)) (q (w 0x157c2f285e30cf6 0x2efc25e8561009a 0x15d45e582ef0b7e 0x9a617f8263100a) (w 0x1be426888690859 0x3d407e840307fe 0x62225cc8210fba 0x2efc0ab85a704d2))))) (q (q (q (q (w 0x1cec17784b90b7e 0x158402682ff0552 0xbfc29c855f04c6 0xbbc402853f0552) (w 0xebc534862e84d3 0x37c174836b0072 0x252441a843e8553 0x9a42bf80df0552)) (q (w 0x157c17f87dd1042 0x20141318561009a 0xbbe07e894084d3 0x100a17fc11f139d) (w 0xbfa1d7c4d10a7e 0x2ac05281c1076e 0x1b221d5c4c90756 0x1aa193c2e9064e))) (q (q (w 0xa6c008406b8122 0x12e607389f4887f 0x2a408985710325 0x15f42c287148327) (w 0x132614d8ab0897b 0x39c13f83ed1545 0x1ed45708aa089a3 0x1cc26887491256)) (q (w 0xa4425e84b901ce 0xa5449b429181ce 0x9ee20e827a8973 0x296c174823b0841) (w 0xa540fa8aa08477 0x162c25cc4b9153a 0x1f942e3860a897b 0x7d43c444d19022)))) (q (q (q (w 0x22344c38b148a73 0x4a609486468a7f 0x21643208a490e31 0xc2c22f84850662) (w 0xb7425b84b51426 0x19141b2837305b6 0xc5c429863d0cba 0x20743b387eb12ea)) (q (w 0x202440287d9103e 0x182a185c827097e 0x202440287730962 0x2dd456686468b1b) (w 0xe9442c459b8546 0x191a234c29108d2 0x28c32345a782ce 0x59c0ca45bf8152))) (q (q (w 0x1abe14a811c8c17 0x12c2364c583104d 0x12fc03d47158af6 0x20b458485850ff6) (w 0x20144338977095a 0x20ba03dc8130522 0x1da641387498aee 0x1ee3c386af00f5)) (q (w 0x1194357c57b105d 0x1ee404881300f6 0x1ea3bfc7d907c9 0x2bda03dc77f00e2) (w 0xa5c126882f0e2a 0x14b435586a10532 0x1ec40282910fd6 0x17c203dc5870f0e)))))) (q (q (q (q (q (w 0xa4440288270a56 0x1c562bd87728533 0x1ee03d86891026 0xa7458e81f50b31) (w 0x1dfe34488130ee6 0x154a3c4c577104d 0x19e42e0821b0cde 0x65c0a1886504a2)) (q (w 0x1e4042807d0e72 0x8cc11a81d903ae 0x1e8440e87d70ece 0x172c2ff820101ce) (w 0x16bc33e84f50532 0x1f640282910a56 0x19e40ec80810471 0x91c45c865702b6))) (q (q (w 0x20743eb807d0492 0x39c3d08291100a 0xa642ff82010a56 0x14dc28b407d89ea) (w 0xa7c14d8b1d073e 0x201432b814d0e32 0x1f4369852b09ea 0x55c0cb873880fb)) (q (w 0x1f440440818286 0xf943f5407d8f72 0x67c24782338a5a 0xa4440287d90e32) (w 0x1b4c39c80851012 0x1fec00d85048473 0x2a9c41680710dee 0xe2c25a8437080a)))) (q (q (q (w 0x14b43f5838d10ee 0x1e8414887d9103e 0x10de0b98739010a 0x8e421b8071091d) (w 0x201439c8157010a 0x1b4c40480e70522 0x40c13c86f68473 0x39c3d087d9103e)) (q (w 0x1844463826c886f 0x57c09445058be2 0x6540cc87fb02ba 0x1f5c28280f5086e) (w 0x8e407387a1103a 0x1f441388050522 0xa1c42341298f72 0x10de2f885ff046a))) (q (q (w 0x91c423823704d9 0x1e407a84370492 0x50c0ad8081032a 0x1f5c2f886110252) (w 0x1e841488805103a 0x8e4369880901ce 0x1ee43bf807d104e 0x1f64119878700f6)) (q (w 0x1f6411941298f0e 0x149415042338f0e 0x1f64036838d046f 0xb3a036c12900f6) (w 0x141407a81950ae2 0x1c640a6823300da 0x20743eb82390252 0x39c3d08291100a))))) (q (q (q (q (w 0x1f441388090f72 0x1b63c3807b0efe 0x7a437b81010cf1 0x20743eb8b1d023a) (w 0xea203ec0e70f42 0x173c32185b7021a 0x16441e2831500d2 0x12c43f3884b02ee)) (q (w 0x7ec03e829d105e 0x3243c088b503fe 0x6540cc805902e2 0x1e843eb876701ea) (w 0x214c2ef80b701ce 0xa4429686ab0d42 0x1ee438c814d100a 0x1f5c28280711012))) (q (q (w 0x1e841488805103a 0x1c640a6852d01ce 0x1fda034c8090f72 0x1a439c807d80e2) (w 0x214c2f588090f72 0x1a614888050a5a 0x3d403e83bb0e71 0x20743eb85048253)) (q (w 0x17ac09480e70f42 0xa44402852d10a6 0x7cc09184b48253 0x132c06c82830172) (w 0x188c5be81950b7a 0x50c0ab80810e72 0x1f6440f80690252 0x1a640487b901ce)))) (q (q (q (w 0x1fac5bd849f149d 0x1e1c3ec806d00d2 0x2c72034c77f00f6 0x266c4f6806d8a3e) (w 0x1832040c52b104e 0x204247888b00f2 0x1e84148880500e2 0x1e1c0ab87eb01ce)) (q (w 0x1ec3dc87390efe 0x6c24340b99012 0x2c2434d88830e9e 0x2140ab80e70f42) (w 0x201440981a70522 0x1c7c24a401b8dee 0x1fec17485770247 0x1e8437b80fd0036))) (q (q (w 0x214414c87eb01ce 0x204c0d3829113a2 0x15dc07a81228037 0x1f6440f82e90642) (w 0x86c4e141238522 0xccc20584070b26 0x11944db82ad1706 0x42c3a481570fae)) (q (w 0xa6400d81230ff6 0x225c47c86a10cc6 0x17942f188510a56 0x69c04289d1091e) (w 0x201439c80b90da6 0x39c3d087870522 0x1dfc404807b0f72 0x6e3f580691026)))))))) (q (q (q (q (q (q (q (w 0x2e63c3852b0f11 0x27ac1f884490a09 0x1f5c54d882d081a 0x1c407387a1103a) (w 0x201442988890ca2 0x10344bc41238522 0x7ee14e811c8253 0x1e8409181030dee)) (q (w 0x1ee43c380b901ce 0x204c3bf880900f6 0x4a458440b980d2 0x204c14888050d2e) (w 0x9fc28383d48247 0x19cc273423381ce 0x9ec0ec82f705be 0x40c01b891704da))) (q (q (w 0x19b430885db081a 0x11944f586630c96 0x15bc2718bb28473 0x20ec11c86f7023a) (w 0x20b420689eb0cce 0x20441386d30466 0x20bc23281230a56 0x1e1c14888050172)) (q (w 0x1dfc40480e70f42 0x1fac03880691026 0x6543ba86468103 0x21e41fc8117014a) (w 0x5344b940b98fd6 0x191c566811f0e32 0x17241b9887d06aa 0x10142bb882f08ca)))) (q (q (q (w 0x214c32e87fb00e2 0x1d22119c291100a 0xa4440282330d2e 0x8ce3f5882700e2) (w 0x15a4219825112b1 0x197440e814d1262 0x8e6148880510a6 0x8e4124c7510e31)) (q (w 0x106c20b882d04fe 0x1bdc07387a1083a 0x1c6211cc80900e2 0x12b44178467053e) (w 0x201411982390d2e 0x1fec05c80710522 0x2ac54040b99012 0x191c1e782fe8467))) (q (q (w 0x259431380a5127a 0xba4119894d0a1a 0x1fec05c852b104e 0x207c3f5801b0102) (w 0x1ee407387870fb2 0x1a4409877f00f6 0x12b41bc86188037 0x207423388cb1262)) (q (w 0x214c44489570cba 0x1da2040c291100a 0x9cc2e4864508ca 0x18f41a6859b05ce) (w 0xa44402852d10a6 0x34428240b980e2 0x1c640a689310102 0x20743eb80710172))))) (q (q (q (q (w 0x214c32e80e70f42 0x1fec14888050a5a 0x1ec03e87b88103 0x14b442985eb1012) (w 0x20143bf87870036 0x56c5d8407d8522 0x214c31e850506c2 0xb741ab8ad90a5a)) (q (w 0x245c248884913ee 0x1d9c37b8b090206 0x39c3d0881d0fae 0xa4440288530ca2) (w 0x7ec40980810a5a 0x2040388123105e 0x6c296807d0e72 0x20243bf80691026))) (q (q (w 0x6e03d87b90f0e 0x174029847d02c9 0x251c31180b510f6 0x11cc38c89d702c6) (w 0x6c5578579105e 0x15e4417406988be 0x1d4438c88fb00fb 0x1bdc20e882d04fe)) (q (w 0xd342e4884900d2 0x1e1c296801b00e2 0x1a61488689100a 0x28ac01e8aaf0c8d) (w 0x21544af8b1d11ea 0x6c034837305ce 0x694255403d869a 0x1e84148880501fa)))) (q (q (q (w 0x23c344852d01ce 0x17ac32482f480d3 0x1a437b807110a6 0x1a2401e8739011e) (w 0x1ec3dc8291100a 0x1f8201ec7870a5a 0x1f64034c2c512f6 0x11ec22c4081903e)) (q (w 0x19da047c0e70af2 0xbdc16e84e700a2 0xdc1b0850504a2 0xe5c08188571276) (w 0x10143fd86d304e6 0x12cc446851706e6 0x1d9c416808f096a 0x18f42ec881d0fae))) (q (q (w 0x14b42bc877310a6 0x20437b80710f72 0x6c1a6803d1026 0x1e8440f87d900f6) (w 0x2014148878701ce 0x11dc0a9897a806f 0x1f6440f80370862 0xde00d803d1026)) (q (w 0xa0a01ec5830035 0x39c59e81f5093a 0x6c2bc8131097e 0x11e4527403d807a) (w 0x14634488130ee6 0x1c6407a8a030e71 0x2224478893b0d3a 0x4a4148880510a6)))))) (q (q (q (q (q (w 0x79c4a682d90ff6 0x1f6422b809b1026 0x15e441784bf00e2 0x160c3c388270a56) (w 0xf437b8051103e 0x1fac00d80e70f42 0xdc3f58391006e 0x2060b6866880a3)) (q (w 0x23e1fc8aaf0c8e 0x1f5c3b382010511 0x2143648805103a 0x1e843c3808f0e72) (w 0x6c03d87b901ce 0x144369803d0dee 0x6c03e80370fd6 0x204c45487728037))) (q (q (w 0xf437b801b0d12 0xdc3f587d9103e 0xde07e80468037 0x212423083790c59) (w 0x22244ab8951095a 0x464138403d90a6 0x14608a83ca808f 0x10343fd80470651)) (q (w 0x11e00d87d9080a 0x14403dc15f11bd 0x2442028c01b1556 0x20242d282ad05b2) (w 0x6a03ec01b100a 0x6c054802f0486 0x161c03e882e810b 0x161407a80710af6)))) (q (q (q (w 0x45408f87fb1612 0x1f604286470946 0x25d448586a90da5 0x1fec584807d0fd6) (w 0x2143238167023e 0x201408a85850dee 0x1a24251801b0522 0x5ac46f801a80fb)) (q (w 0x8345b9407d80fa 0x2e3425540858036 0xa44402808512ea 0x1ce434480f500e2) (w 0x161400d820d00fa 0x6c539824c810b 0x13b40ef874c811f 0x1e416c84208173))) (q (q (w 0x2144325818d07e6 0x10344f5866d0cc6 0x20b4274893681a3 0x8ec23287fb01a2) (w 0x15ec41785871012 0x3d4148880512ea 0x23c10284bf0d12 0x6c038807d0e72)) (q (w 0xd040c040d1810a 0x1e41b6832f067a 0x1c6435183730956 0xa444458809028e) (w 0x48e03888050d12 0x255c42c89b90c31 0xbe409187eb011a 0x2024351869708ca))))) (q (q (q (q (w 0x198c413881d0ece 0x222c255804b0b9a 0x1c440286890522 0x36406e80c90b0e) (w 0x3d406880850c8e 0x2824357807d0e72 0x1ce203ec5850036 0x2c3c36987eb0b2a)) (q (w 0x834148891d16e6 0x201442985eb0036 0x25d2042c0f50522 0x6c106858516e6) (w 0x34438a808481a3 0x21603e881300e2 0xe3429985270969 0xb4419e874081a3))) (q (q (w 0x25d206cc36d065e 0x161403e881301a2 0x15ec00d808f040a 0x207c1c680d881a3) (w 0x204c2c380850fb2 0x1f3a06cc58500fa 0x1914369807f0106 0x1f5c3b38373073e)) (q (w 0x27ec28185130a66 0x32441380d90fd6 0x23c0fc80850c8e 0x214c31e85871012) (w 0x1dcc06885af0cfa 0xa4403e88130af6 0x1fea03fc8050b0a 0x1ce408f80af0616)))) (q (q (q (w 0x34403f80790956 0x20142bd85870ee6 0x3d4038801b0522 0x191c2c2807d1026) (w 0x282400d407d810a 0x1dcc409407d80fa 0x63439c407f8d12 0x20e14880f5022a)) (q (w 0x12fc4ba80b91639 0x21600d820f040a 0x80c28c85f70d09 0x864024806709f2) (w 0x1a84024c1770b26 0x19b4308826c80cf 0x1fc14888050952 0x270c0e2862a811f))) (q (q (w 0xde41ba83c9083a 0x12a447885910b26 0x2e623986630d3e 0x17d2068c41313cd) (w 0xa2c10d8203019e 0x259c30d40d9851a 0x126c08e828d119a 0xb9c43a8719159a)) (q (w 0x162c03f881f1026 0x6c04e80af0b7e 0x1e4200818b0e72 0xb4121411d8522) (w 0x7bc4838999111a 0x147c2c98b1d08be 0x1fc3ec881f0a26 0x3002016c01b0b16))))))) (q (w 0x2014016853110e2 0x1e044ba858b00fe 0x20ec402858b00fe 0xa34309869f0c2e) (w 0x5b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,119309226336310),(3,125355869667463),(6,125355869667467),(8,125355869667475),(10,657604719695413264),(13,1982638),(16,11677450286),(17,114910240563337),(19,968357492835819654),(21,136354475204704),(22,599230988692098932646481313818),(27,86441110935733452277014553),(28,7969961828125513400514),(30,4549526264680454891867818250362010960377675801),(31,524949448326766572244862992529),(32,92368641532038),(33,6198790635633893277830),(35,73148682988728952185167961),(36,4237528169759824091595887003120822203732672529),(38,14362787926),(39,2040033),(40,133051578556569),(43,71636529590032336279421064),(45,11745411211),(47,11745321099),(50,85837127731335800146763787),(51,4650091955932640619714297791164816891593310225),(52,1026944424797028505),(53,779210156911239307),(54,133056813686952),(56,1982497),(57,516155),(58,8302007695911230292104),(61,96217939026059),(62,16241877143),(63,16913416321),(64,120410416078987),(65,86447125015711426791342094),(66,133053457719407),(71,5111766412419080757770287854125078),(73,96218677125259),(74,129206508986507),(76,11745239175),(77,114363102011527),(88,932352336927637648),(89,927828394523099279),(92,68457838240869484802949356206759845913),(93,85222285762590),(96,15827788350986566361114),(98,1053955572972249116),(101,16617236399593237087901235419493253126),(104,103367622220589221632466969),(105,129204361502859),(106,113810125045905),(107,133605495595214),(108,427412765734240123494382649347436645007366),(109,7969934784534295027859),(111,1094496220117393614),(115,183),(116,9298212957725321977899),(117,14362001441),(119,5719179796615808532619),(120,544757393989323757898312097932),(121,68917073739274110926790801),(125,711654513233231905),(127,1116995523469181057),(132,8634058129426230091926),(138,1089958531266961546),(141,4746623651377128762809837198917662),(142,40213690558139520353909604941618741274),(144,7140032168157253376597763792961568),(147,1053956674497667238),(167,117570471193471488694116358),(186,10588913033501150142495),(188,927821796849270862),(190,3394610782212584718367),(191,1026944423119003793),(196,10551816850933027127318),(197,10551816850933027127310),(198,10551816850933027094542),(199,10551816850382935736334),(201,65893320146010066409169031),(205,788217356300238983),(216,80273610948643),(220,2900067),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,124804368777350),(227,32947139636544433371283490),(228,873791246241448070),(229,873793445264703622),(233,13087637672),(237,1751925546499235846),(238,96218610016391),(242,7637740263871517638790),(243,1017922379652120710),(251,1049460222970757265),(259,96218878566539),(261,1053944579131539622),(265,1053944578930204810),(266,1053944579064422538),(269,1414190210337841178),(271,708167596529302768272017711126),(273,6457139632106493821062),(274,15906201768),(277,9150593984535756865625),(279,6309362998839538573338),(280,710616272529733289938881036310),(281,118211392823431),(283,138552425267356),(286,1008893188151312417),(290,639039),(292,16241721372),(294,16241877160),(297,1378131176279400466),(298,1378133375302656018),(299,1094498969097773234),(300,102266796662930),(301,2596413377755666622079396575707153),(302,16712098007),(304,9150593984536695742522),(307,9187505493131415617730),(308,7986438199),(311,2393596696664114799487050347364366),(312,118761685901462),(314,1117021362663121002),(315,8264852999535111446559),(316,1026944423119003801),(317,2596457950851595102705594602356761),(326,172627285327898),(327,1414162721943142426),(328,63),(329,8412728724089973784721),(337,118208171483271),(338,8043618171440365453455),(339,10551947470165694996494),(340,73450656252301712765354178),(341,35665340991634048811221014),(342,12987070831177367224352),(352,111611101716619),(353,127558517186767),(354,15101141145),(359,7600842272124739649670),(368,67707778714526292569571424),(369,68916704772862492011937931),(370,7969961827574884679814),(371,1089984369185792081),(373,8412683685340961161351),(375,86441553675610017862246425),(376,316948317427501617192095957034),(382,127243279833567804797796360),(384,8412710712440176369806),(385,125355869667495),(386,2040016),(387,1094495120404390089),(388,118761685377159),(390,9335079445721628819601),(391,37782879876059936313393181),(392,1008893188419747873),(398,12175328513094859710474),(401,68916594069876203125751947),(402,8412692695292820635790),(403,7933054828628986577038),(405,119860794843279),(406,963870386419859479),(407,1053962173263995018),(412,981871590654828571),(413,113813212414094),(418,1094492921246458006),(419,15571067085),(421,968361341193633816),(424,274852008567090856346597449754),(428,12618104419557713788998),(430,12987084341976047943712),(431,7018337715373481954060030612308060),(432,12322920481182758551566),(433,12322920481182758518798),(434,12322920480632667160590),(435,856725236946700783730016108570),(448,32342123337929554871451679),(451,579421832554398342737652990090),(453,9187537019979215528130),(455,623990696873566424110306918545),(458,96217402032263),(459,38690090871219207451377726),(460,16711975087),(462,15101198530),(464,1062972671187845264),(469,73450619340797517367992479),(471,1094502817791139990),(474,986406529786888339),(476,981902380739747986),(478,1013429227600052344),(481,9298140900131283918875),(483,130307161653344),(490,1121520564244431016),(491,1013431425616298014),(492,8265123232005697019962),(493,1026944424595701917),(494,2028404386284037923464322595749894),(496,6346436645264831029279),(498,15101190338),(499,21270183506135238876872490277729992735),(500,1053962174002233551),(501,1094487969752801310),(502,2039981),(503,12987084341976316444704),(504,12618104419557713788950),(505,12618104419557713690646),(506,12618104419007622332438),(508,113810125037703),(512,157783878352922),(528,8634058125027579117706),(533,9187505488733838868674),(534,8412692696941886718105),(536,1121521666642116802),(538,8265105217604838694970),(542,96217938968721),(543,125355601141907),(544,1053962173532463302),(547,9187505493131415535773),(549,7018293141067373108565363972071506),(550,1558296054712647706),(551,1558296054712582170),(552,1292583126337929242),(553,9298140883638609731611),(554,118208171556999),(556,9298276008123998371992),(558,1094493471136538771),(564,316950433342833844125086425167),(565,15101296847),(567,67797767510161627584789409332214644768),(575,1139536065151606978),(577,9335079445721964413122),(580,1135030266232520860),(581,1094495120471548054),(583,2596440616365502790089456438468622),(585,12987052816778924777545),(587,94909310753744476157894682),(588,15101083793),(589,136904499912876),(591,14832836802),(592,343045836467974844396422439535624788901918),(595,12987084341976316444752),(596,12987084341976316379168),(597,316948317427298918922094559246),(598,316948317427456577898226892832),(599,708167595791297905581151739926),(600,1135040161635336285),(604,138554170106031),(605,10268131382),(606,128655411241085),(607,16242262243),(608,5111746643766496111482519551737903),(609,9150639005139001606187),(612,102265856958522),(614,10588962571449663012886),(615,8412728726839155507357),(616,38884462646529993422279659632841965594),(617,8707921676810002448551),(621,16913350825),(622,1017931177355763881),(624,124258102993071),(629,1053962173397459034),(631,136904365695145),(632,10551929453568162258958),(633,138555177124009),(635,7708172342585058657895135346122778),(637,7708172342585058639872490431930394),(638,9187491977384999534737),(639,13960323245),(642,174244180207770985161477638497521031659542),(647,92369581219870),(650,35665341045677244339658766),(651,15101296785),(652,1639370194860736556),(653,16980467881),(654,1753174),(656,2596440616366093216515752364326926),(657,71637488870292356540752070),(658,1704109),(663,2170445636063934506370168323784718),(668,136355079618680),(669,123156577886304),(670,878288799226003489),(671,8412728727938667217090),(672,1135035759562301470),(673,136904231329888),(674,8412728725738234290321),(677,842260551895662620),(679,70728027169676516144496746),(680,307044494512725194975226642484),(682,136905506881749),(683,708167595791297905581151739918),(684,9298280542513038860504),(685,138555110105300),(689,1837534626651488310),(691,94569275555868),(692,2596440616365724281632627764756506),(693,38690090862212007122681911),(696,981886983818403975),(697,215084378436408864712979979732046448148539),(710,41875590767487843592182244413834510362),(715,70728027219216661935603818),(716,2072808),(717,1089989317995241617),(719,5801323809674264364125649811922976),(722,70730204160225930347012234),(723,8929066392227318677638),(724,136905506955437),(726,123709555286161),(727,1909596618669015102),(731,14351864145614343323654),(732,114363102060679),(733,1026916933583356043),(734,87421711753363),(735,1089967327762595983),(737,15089733908562725388294),(738,3449143),(739,1053965471932342368),(740,316948317427456577897690021920),(741,3547451),(742,1860057022767939646),(744,15167774855),(747,136128400686889749762659555718424179056646),(748,3514649),(749,3547417),(750,9150679559528766914738),(752,3547421),(753,3383583),(756,36574064763938495865159742),(757,3514655),(758,10551803340134145040406),(759,14499591248083033849922),(760,1945625415687979070),(761,136347428249630),(764,8301971674260969758860),(765,1026938926433222798),(766,8043708259925788049435),(767,3547439),(769,3186995),(770,74959267587867864047075448),(771,19949416080169151672434694),(772,128656685785135),(773,102815008735379),(774,8929156454867305488407),(776,3547447),(777,3383611),(778,2744635),(782,113810125013127),(783,80273610948675),(784,8412728721890346549405),(786,13087719598),(788,3318091),(790,15052993570294320398402),(791,1026942225639629000),(792,118761685434503),(793,80273610948709),(794,711649014735487006),(795,9298167937122211668057),(796,64985629549024475609833505),(797,3481935),(798,3514703),(799,391236205244043105510858645546),(800,12765628834750780792858),(802,100949364703452945466384398),(803,133050705985670),(805,3383639),(807,3449175),(808,3514711),(810,3383643),(811,38689980154724315887427610),(812,972895731106177177),(813,117570471175457090184601610),(814,3514715),(816,702641815480746012),(820,113810125045899),(821,1116972981198831736),(826,215511326064680),(828,2028404386284037923462673126735878),(829,3416427),(831,92369514070040),(832,1053922586415644778),(835,10551929453568162258970),(836,16241401953),(837,13288915049),(838,96218677239953),(839,74962034901242087692312619),(840,27808651491856696322809878),(842,337596333627093041772017156320542098833440),(843,309520677191744295699076333600),(846,38689684907728950354436127),(848,3416445),(850,963885233048445062),(851,38690090871222506388914238),(852,96217939001489),(853,1873567821650051134),(854,1891582220159533118),(856,13960339651),(857,1396163716931960863),(860,9335065932723790733506),(861,1414180314733232157),(862,109416161992388192296722479),(871,7600761203478323535903),(878,684627416971264024),(885,1053959972763656298),(895,113812742332555),(896,8670996642022903054478),(902,12765583798203610259485),(912,119861331779735),(922,6862900449929091866651),(927,1933481),(928,1026944424864284866),(930,10551974489564368805902),(933,15571099855),(935,316941969865886791146456473629),(936,16241721501),(937,127557778923686),(938,15827837887833084313622),(939,309521584181288440346236420125),(941,981864992377716826),(942,972895730300936330),(943,10201415704),(944,2454419179369444230807677804544018),(946,8043618172539943247899),(949,87421711663243),(951,138550009200764),(955,8633778867209890963487),(956,9150593986187641815192),(957,14497112150),(958,114363102191758),(960,4722897968102774226970),(961,1013424825727049743),(962,11543978103),(965,8043618185727237677083),(970,1026937277300359313),(982,14497276099),(994,1135043456143466526),(1000,38690238400125353480118301),(1008,1026944424864137369),(1011,316948317427434059349931573274),(1016,8634085150470546735193),(1017,66194555391158202903085084),(1018,113810125070475),(1022,12214329398),(1023,123314123386405015691821122),(1026,1982583),(1031,123156846411872),(1037,1117021364273741935),(1042,123156577615968),(1049,12987052816778052313120),(1050,1026942225639678146),(1051,113813010628689),(1052,1058459725644046478),(1053,3449209),(1054,8264979067335235330075),(1055,9150296712869919252510),(1056,2892063),(1057,8412728726839155589314),(1058,16617114724944771795730637837180223498),(1059,38689980154699576607391766),(1060,316948317427456575698666766368),(1061,2596440616365539814190241200594973),(1062,1135035762783256687),(1063,7896044216647773003834),(1064,3547423),(1065,1927611017178497086),(1066,120407194738827),(1067,38689684903211605825044505),(1068,316948317316753594907674402878),(1070,136351656632407),(1071,136353804632183),(1072,15033401440),(1073,11142315338119512449038),(1077,136900741677086),(1078,118211795427475),(1079,15975362285431414972430),(1080,2040044),(1081,123709018415257),(1082,4612172460518826835997),(1083,15101264079),(1084,118208171548814),(1085,118208171557017),(1087,716157013415608374),(1088,113811198828698),(1090,6715330993791345016878),(1091,55011991514685236757053486),(1092,3514721),(1093,316948317427298918922094592022),(1094,1026944424864309442),(1095,6774859662702258768415709498835023),(1096,12765561280206010277917),(1097,1843401),(1098,6774904225824438300009259652792334),(1099,3416379),(1100,968374535870103697),(1101,123708816728209),(1102,1134987379708313724),(1103,1008886590141939808),(1104,837749804301860922),(1105,6862904954082770862138),(1106,1117005965943611470),(1107,118211460325578),(1108,9335079445721024839833),(1109,113811198918815),(1110,9298140911124588765262),(1111,12483674158),(1112,15570960493),(1113,8412728724089973891266),(1114,4722897968102774292506),(1115,12987052816778924785689),(1116,4722897966453506850863),(1117,10588962557153864106006),(1118,70730240837512706336538730),(1119,2393542236974530736983432948301846),(1120,1135043459901522039),(1121,2547999),(1122,1094495120403849351),(1124,819735405792378934),(1126,1117015867252736089),(1127,9150593984536427307062),(1128,2892119),(1129,1540295949585768470),(1130,113812004135051),(1131,14315123807345938333762),(1132,118207567044691),(1133,1013429225385042039),(1134,309521583886109006670890401854),(1135,96217939001483),(1136,87421510426771),(1137,102815008759955),(1138,120410952949907),(1140,788217356300238987),(1141,14430003350),(1142,932341340804694166),(1143,1117015865104982112),(1145,1017931177355690118),(1146,114360820310152),(1147,118210050646163),(1148,3416411),(1149,309520677191744289650017304605),(1150,58491143595840572172175143684769849376),(1151,1135030815182258254),(1152,990879339733221515),(1153,309520677191744294048063815709),(1154,138555109933185),(1155,13288988841),(1156,316948317427429538154762461206),(1158,6899902026121131114550),(1159,1294399),(1161,1053955573106466846),(1162,11544101003),(1163,12618009843414642122777),(1164,86441553801713007995387935),(1165,2040042),(1167,13872496542762679066649),(1168,1777865),(1169,2040003),(1170,1053965469784858720),(1171,1135030266030686301),(1172,16712032429),(1173,136351657074840),(1174,11275575435),(1175,16242245800),(1176,12765583798204147130397),(1177,113812742193233),(1178,1933393),(1179,138554170474668),(1180,788217355763310608),(1182,7969961827574884720778),(1183,6862832853051513225232),(1184,10551947470165694996502),(1185,747749033136291575730863915022),(1186,995412625906122888),(1187,120407194837127),(1188,1026937277300465858),(1189,113813010899079),(1190,8338896709048270700678),(1191,113812541137055),(1193,11745468558),(1194,136904902541418),(1195,106390194929469433955590176),(1196,30226318708694410943070226),(1197,856725236540863406909151633439),(1198,75264044999737504878420162),(1200,8634040080387332194393),(1201,1058460275534569670),(1202,118211393175694),(1204,10589007612393806233632),(1205,38689980154682532230774798),(1206,936862535503962271),(1207,128651518361697),(1208,6715331001493094449206),(1210,133056612122735),(1213,8412728729038447247554),(1214,123708951314630),(1215,932356186829086879),(1216,4624936617768492625358866500124808),(1217,27506087995559712257204238),(1218,936836143399403659),(1220,87421510361227),(1221,927827292595249180),(1222,15101264077),(1223,1117016417008984216),(1224,113811198828691),(1225,10671513742),(1226,1013423729169129617),(1227,86441110967258649601458198),(1229,15839387793),(1230,128108339781802),(1231,136903627759821),(1232,10551974491763392094230),(1233,9150598488137800417432),(1234,7047012391),(1235,123709823754385),(1236,125356876357785),(1237,6457063067064403083292),(1238,2028466290842674116885172300431366),(1239,14027399334),(1240,1121520016703504534),(1241,113810125013137),(1242,2596440612436383308479007469862934),(1243,12765709902292852490266),(1245,8412728726838417309849),(1246,1026944424327389378),(1247,9298212941231439978587),(1248,8412589092158009827474),(1249,32947139672586426409041964),(1250,8412728729037709107342),(1251,10552627581337849225230),(1252,2028466291749516073565333873770506),(1253,8412728728487886078105),(1255,118211594543254),(1257,9298167939323516395550),(1258,114363102093451),(1260,3209981194294905790490),(1261,9298167906338033598497),(1262,2596388616234354967852985130106902),(1263,26599578080272879938953242),(1264,13960241230),(1265,15168037033),(1268,129204361732235),(1269,106390195037559124419862560),(1271,12214288438),(1272,1135043457083310209),(1273,8634062602235907547242),(1276,129205167054990),(1278,118761685926023),(1279,125355869544583),(1280,119858043002970),(1282,100067102228534),(1283,116009685147786),(1284,11745288327),(1285,13892968583),(1286,16712106200),(1287,12214681654),(1288,68917110614745661685809326),(1289,15101239504),(1291,8264843959346414444571),(1293,118761685926095),(1294,1135043460169998426),(1295,1810637),(1296,1089990971088363721),(1297,1135043455203942416),(1299,1053955574717079606),(1300,927841586245976111),(1301,114360820367505),(1302,972895730972024982),(1303,1135043458022514746),(1304,123615100291544634567647238),(1305,873794546387083410),(1306,76171477202652687275352091),(1307,6862873421734660751393),(1312,118761684885527),(1313,74960116147105199498666038),(1315,11744403471),(1317,8412728729037172129949),(1319,123709823770769),(1323,16980525224),(1325,124259244040358),(1329,15771877406),(1330,1900625),(1331,113811198886033),(1333,100066833702966),(1334,12214550582),(1335,932356186829086859),(1337,11745444009),(1338,981904030141407378),(1339,102816552386614),(1341,11543978038),(1343,711654512695975969),(1345,13893132430),(1347,963870386017198219),(1349,68917073748281311054282909),(1351,8043699262075067220106),(1354,114363102126215),(1357,2072825),(1358,229),(1360,125356071026856),(1364,8264979100320718872634),(1365,96217938993287),(1366,716156463526002742),(1367,120407194804371),(1368,102266125484090),(1370,94569275572254),(1372,133606434980006),(1373,133606435258534),(1375,8080547694432385982598),(1376,1135026963334570077),(1377,8264857502583775559738),(1380,136353401979032),(1381,8043492068451037167649),(1382,118208171581587),(1384,11745468582),(1386,9298172442927037055132),(1388,2028466291749516073564784185065478),(1389,11745353863),(1392,128655344132265),(1394,12550791337),(1396,11745435790),(1398,86441553689107622403383310),(1402,9298140884736309698590),(1404,9150422813659485626426),(1405,9150548930945954291766),(1407,129204361732262),(1408,8412728721890614984857),(1410,5829855740962542395422),(1412,1089994265327247447),(1413,114363102257294),(1415,102816082550923),(1416,9187505493132019638466),(1417,68917073743778261719703746),(1418,8412728725739174199490),(1419,68917073748282960992985282),(1420,87421443252359),(1422,16241754280),(1423,15235121320),(1427,1012654900665982928595003260938),(1430,10604068894),(1431,100065759191064),(1433,1026944424931451074),(1434,94569275523096),(1435,128654404550762),(1437,113261241761870),(1438,16913350888),(1444,264946977058585753522872246294),(1445,16711516328),(1446,11745460392),(1447,2039980),(1449,963853886832238615),(1450,8633913996085943459883),(1453,702645114417979425),(1454,8633913992245572386954),(1455,711654509138894875),(1461,94569275457552),(1463,138555110105305),(1465,113811198918795),(1466,87421711687819),(1467,138555177124011),(1468,15839535249),(1469,123709555335313),(1473,309514329630138465305336471574),(1475,9298276025712023183453),(1476,8412728728487684751513),(1478,11745443855),(1479,8412728728487013326993),(1489,860241),(1490,9298140877039728304144),(1491,2535566147130843135409465820684302),(1495,9298212975316300472413),(1497,1900717),(1498,6862891410292029530143),(1499,128651182932074),(1505,777501306706093033125370069039),(1509,1135043457754038391),(1513,1116994974384054330),(1517,119858311528538),(1519,711654513232846881),(1523,6346436651865592307745),(1529,711652313672720417),(1534,7600761203479598972961),(1535,76170370100764090078830625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404612 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4057818b0e71 0x2712091c01b0522 0x207c2358123071a 0x4a6146861b0bd6) (w 0x27a403c80830281 0x1c04011828307be 0x14cc39f89bd163a 0x117c2ac85930a26)) (q (w 0x162c03f87d9103e 0x1014259801b01ce 0x1a7c0948975005a 0x1e0430d86130bd6) (w 0x162c03f8805051a 0x4a62c18808805b 0xb9c254814188ca 0x54e409858b00fe))) (q (q (w 0x1cfc12185130239 0x207c14d843f03de 0x12a208ec01b005a 0xa842398229126a) (w 0x264323811d0e32 0x25d4444815301a6 0x201414687810c36 0x162c03f82850036)) (q (w 0x62204cc02d1026 0x34e09182910c1a 0x47604c84010245 0x47412181df0ea1) (w 0x17ac091411d8036 0xa34150861b12a6 0x2642c58285023a 0x45c2fd40998036)))) (q (q (q (w 0x103420e87fb0dee 0x1ce43be837306ba 0x25d409180d30486 0x22242f5801b103e) (w 0x2c72069c0e70f42 0x15dc069411d8a36 0x2c2a069ca9b105a 0x15dc4ba8123071a)) (q (w 0x17ac06988130036 0x264417828d0c36 0x7340f8820a81a7 0xa142bb859914ae) (w 0x26600d8099105e 0x11e20e80470ded 0x1ee2091c0990f71 0xb43dc415381a6))) (q (q (w 0xb600d81f9041e 0x144584859b0ff5 0xdc4031842082cb 0x1fec08f888e82ef) (w 0x16fc3f58b0902ba 0x123c39c88ab00a2 0xa44402824100f2 0x1a2425180710036)) (q (w 0x1e44e34181880a 0x71600d82411156 0x17242bb8141105d 0x1a240388291100a) (w 0x1ce40ab8098839b 0x1c640c0805103f2 0x20242bd84670f72 0x20b420e86f70af2))))) (q (q (q (q (w 0x172442485af0c76 0x1a240388291100a 0x278c3a841819536 0x20bc47d87190036) (w 0x20140e684bf0302 0xc120c0c0710522 0x8a458e41cd86e6 0x7d40c083730a66)) (q (w 0x6060c083730a6a 0xdac172833f0859 0x161c3dc41f189aa 0xed432341fb9012) (w 0x2202101c01b1416 0x7e403880990286 0x23b2105c01b1156 0x6c03e8b0f0b4e))) (q (q (w 0x83410587b8841b 0x4a2105c01b1416 0x138c274882d04f6 0x20bc3448071100a) (w 0x9b407a8194841b 0x86614888050c22 0xfbc254816505cd 0x50434484a300e2)) (q (w 0x60410589750cda 0x7542bb882f0432 0x5060c0820b12ea 0x14c40b2c50909b9) (w 0x191c566843f03ea 0x207c0a0823f00b6 0x60410589750036 0x2640a681288283)))) (q (q (q (w 0x1c400d823f03f2 0x1e840a0871912ea 0x5060c0820b01ce 0x77c2bb820d125d) (w 0x25d437b801b0282 0x66a0a0c20b0302 0x50600d81411412 0x26dc06c85e100c9)) (q (w 0x184c32a81010cda 0x2e443a808f0952 0x20bc38c88090962 0x1b4c173815d02d2) (w 0x1a3451981d50aee 0x50c06981f9047e 0x1d9c07387a10282 0x6c11687d90fae))) (q (q (w 0x25d437b868900e2 0x60410587eb0a52 0x2e62c287b8811f 0x6041058975011e) (w 0x36603e8194811f 0x90c019842112e9 0x28cc2df8647041e 0x2c3c06c816f02ce)) (q (w 0xce0c0801b0fb2 0x25d445581f901a5 0x60434480710036 0x26206cc0330f72) (w 0x1ee403888ab03f2 0x5060a1801b0066 0x19b433285e100cd 0x5a441784b10952)))))) (q (q (q (q (q (w 0x34c0fc8a330aee 0x1b4c06c814105ce 0x50c02f8115087a 0x1c400d822d0fb2) (w 0x14438c81810d12 0xce01987b9011e 0x6c12088e10b7d 0x84408a819480a3)) (q (w 0xcc047801b00a2 0x144440897480a3 0xce0c0801b0066 0x60404282210425) (w 0x1ee40a2809880a3 0x2c4e0805a80cf 0x6c3ec881f00a2 0x3f445d874480a3))) (q (q (w 0xcc39c8291100a 0x13a41b484d8810b 0x10344b4408f860a 0x252443687fb038a) (w 0x1c43ec881f06e6 0x1acc39c40998d12 0x14ca069c5c50066 0x179c06987fb03e2)) (q (w 0x282c0ea87d9103e 0x34e00d81e10f42 0x20c3fd820307d1 0xcc03880d3138e) (w 0x12fc047882d0132 0x7543d080850dee 0x2dcc323824100f2 0x6c11f81e11416)))) (q (q (q (w 0x1332041c18112ea 0xb640e2840d0216 0x20c16184d90ff6 0x1e840198739100a) (w 0x23c416823f03c2 0x12fc4ba801b0482 0x4a2028c0510302 0x27e43dc808382ae)) (q (w 0xa440c6818900f2 0x6c019873900e2 0x7e40a9408580a2 0x1e40c3824113f2) (w 0x60434480710036 0x2e2047c0330e72 0x214047818b0106 0xcc39c80710522))) (q (q (w 0x734416408380a2 0xab423280470952 0x20bc094868900e2 0x178c33180510aee) (w 0x55c05c40478106 0x160c404846506a2 0x11c3f58577105e 0xcc39c818100e2)) (q (w 0x7e4091403380a2 0x1c400d824113f2 0x1461c18962808f 0x1f6440f847f1119) (w 0x20e3fd80331026 0x204c3ec881f1119 0x1442042c7fb0066 0x29cc19584d700da))))) (q (q (q (q (w 0x12dc0168047047e 0x1f43dc8589029a 0xf4438c83fd07fe 0x202451082d71496) (w 0x2145998a1f093e 0x204c03887d9103e 0x20bc3fd801b0066 0x2b94141402d8106)) (q (w 0x134a023c0e708b2 0x1d2c0b2406d8656 0x2c7453984ed0e7e 0x204c01683e30536) (w 0xa82041c01b0066 0x20e0418585023a 0x14c4299858300d9 0x82428f8953047e))) (q (q (w 0x182a036c01b0106 0x16fc110821300fa 0x1b4121823f00b6 0x2afc2c6407d8036) (w 0x9b407a81950286 0x1fac4ba85f10c22 0xa6c14e88ab00fe 0x77c0f18b1d0442)) (q (w 0x20143ec807d03aa 0x1b4413801b0522 0x39c3d080331026 0x5140a381fa8067) (w 0x7540ef82ab0492 0x42c00d8071100a 0x1e8401680330e72 0x136c126407d81ce)))) (q (q (q (w 0x1b414f829b0426 0x6c03e805b047e 0x2c74102806680b7 0x7e4019873900e2) (w 0x1c6400d807d047e 0xb64483405b80b6 0x20b437b841307e6 0x12fc40284ef04fa)) (q (w 0x1e8439c810b00da 0x1e44e385e70c9e 0x39c00d807d0486 0x6e02d8033005a) (w 0x160400d402d8afa 0x16e2bf801a8067 0x19e37986e71119 0x26f403382a90035))) (q (q (w 0x16c20f86e70de6 0x1b616682e280cf 0xe34038c2e90071 0x15fc06f84b280fb) (w 0x1b9c03e801b00ce 0xc1c4bd407d80ce 0x2ae400d407f81be 0x118423188d68107)) (q (w 0xa8c56686dc810b 0x2a6c37c408f96ea 0x2662d986fb0b6a 0x190447c82690d55) (w 0x15f437486f50a52 0x2cbc370801b12ca 0x1bb4233809901ce 0x1b8c0a182c10dde))))))) (q (q (q (q (q (q (w 0x1b74048819702d6 0xc5c3af40b98546 0x39c37082691096 0x27c36f86e90a5a) (w 0x47c3718199013a 0x2f7c23380b911ee 0x1bb437780990db2 0x9fc33f40b980b6)) (q (w 0x1e040f483dc81a7 0x14140838b35116a 0x2cbc37886e50536 0x1be42af86ef0132) (w 0x55c07386e101a6 0x23c36d805b0dda 0x8bc53940d98172 0x1bcc36f829b1542))) (q (q (w 0x1bb404786db02ae 0x34c37c855f00b6 0x1bbc04c86e10172 0x1e4a04cc0d901ce) (w 0x1dc206cc6bf010e 0x1e4c3cc879704b6 0x6a08ac79f0d7e 0x16d41ae411d8aea)) (q (w 0x4a654d868e8247 0x50624089bd088d 0x51e4b7804f1021 0x130c2d8811d01d1) (w 0x20a20a3c22d028e 0x15ec41585b1009e 0x51e4b78811028e 0x4a43d885b301d1)))) (q (q (q (w 0x3a60a38201045a 0x65c54380290169 0x4b2094c0e7032a 0x16c43ee415381ba) (w 0x73c4f8415d8fbe 0x59e45287ee82cb 0x5a640785b30edd 0x28ba0c0c0fd00f9)) (q (w 0x804074804f023a 0x136c07f40e9828e 0x3a601980e881ff 0x13f4149843b0bf1) (w 0x61e02789f0828f 0x5a20cdc4e91209 0x5a60cd84db1766 0x3fe027829501fd))) (q (q (w 0x11620cdc04f02d1 0x1c6c1878a1d00d2 0x39c0b385390536 0x3fc517815d01d2) (w 0x20a454e8b3d02d2 0x5a41f2819b0b62 0xd820b3c19b02ba 0xc5c14680890c2a)) (q (w 0x287451a837311fe 0x11644f880690a4a 0x28bc0ae80e70b3a 0x71414d89f0838b) (w 0x136c54e81671056 0x3a407f819b1446 0x61c0b440e982d2 0x3fc1148b7881ff))))) (q (q (q (q (w 0x3a626d816901d2 0xae415d897d0f81 0x3a608e80e881ff 0x59e3978b5f06cd) (w 0x5a64c98171032d 0x3a20c3c0e70505 0x7440b240e9805a 0x6060c08b5282cb)) (q (w 0x66e539850b0a61 0x3a401081f515c2 0x161459e41c58b42 0x716276811d038a) (w 0x8a44f84187830e 0x12ca0e7c1c5023a 0x2cc12c801b04ae 0xe4c1c689bd1376))) (q (q (w 0x254c2928b79133a 0x27c40e782211766 0x39c0c181871352 0x4740b2815d120a) (w 0x7142d080e90042 0x8fc08781ba8167 0x1041108207128a 0x27c40348a1f091a)) (q (w 0x1f8424c82791556 0x71405987c5030e 0x84482815d02ca 0xe6408e85a101d2) (w 0x16840748021153a 0xb4c16a848c8083 0x202a059c38f149e 0x3a602088290a42)))) (q (q (q (w 0x2dec07980df171d 0xf8c3bd80f38852 0x23e435084f682bb 0x6bc36e41658082) (w 0x7161f08ab4830f 0x9ba0e7c3eb0035 0x6ce0da81b70366 0x6a0dacb050e75)) (q (w 0x151c00d41b78766 0x786020835c83a3 0x15b20f4c04107dd 0x1042b741f18082) (w 0x80e1d6801a83f7 0x6a102c3b10035 0x1042c94209876e 0x836020858e8417))) (q (q (w 0x129a107c0410951 0x10425542118082 0x86602089b48427 0x211a117c0410959) (w 0x10442b42398082 0x92602089dc8477 0x6a126c0410d39 0x1042e642578aaa)) (q (w 0x9be02086a684b7 0x1ab2139c0410be1 0x10435542898082 0xa4e02088528517) (w 0x222a14cc04110b1 0x1043e842a98082 0xb0602088488557 0x1722161c0411095)))))) (q (q (q (q (q (w 0x10445a42cd8082 0x8c6020823085a7 0x22e216ac04109f5 0x1043a742dd8082) (w 0xb8e020856885bf 0x23f2173c0410f01 0x1041cb42f58082 0xbfe2ee801a85ef)) (q (w 0x6a183c0411211 0x1043f340df81be 0x46e020811a8617 0x255a190c45d0035) (w 0x2aec00d43298082 0xbc602082f08657 0x25aa199c04113d5 0x1041f3433d8082))) (q (q (w 0x48602081208683 0x6a1aac5a90035 0x1042b940d781ae 0xda6020856a86bb) (w 0x11ba1b5c041091d 0x10434a436d8082 0xe3e020863e8707 0x6a1cbc0410cad)) (q (w 0x10426843998756 0xf6020803c8753 0x6a13dc04104f5 0x122c00d43ab875e) (w 0xd161a2801a875b 0x1412024c0410091 0x97400d43af8082 0xec6020846884bb)))) (q (q (q (w 0x6a1d9c8c50035 0x10408a407f80fe 0x3ce079801a8083 0x17ea00dc15d0035) (w 0x3041494115815e 0x306294829108da 0x53423682d50519 0x79403188aa82bb)) (q (w 0x1eda031c0af12ca 0x202a1dbc7ab0a52 0x821ddc801081a 0x1c6a1e2c5ab0a56) (w 0x24ca1e4c8151262 0xf6411743cb80f2 0x68439b43d98f62 0x64418043dd8e2e))) (q (q (w 0x2abc42a88c88323 0x1b8435f8b190603 0x27412143df8e46 0x23221f3c1df07c3) (w 0xfae1518acd16ea 0x1d021f7c5170f31 0x100616887910f3a 0x1b84203c52514f5)) (q (w 0x1c0c20087990356 0x1e640d686bf0f2a 0x1e443ce82d10802 0x198c10844018e06) (w 0xe4451487708817 0xb543cf44178d1a 0xb9c016869f0cba 0x53420b825b0526))))) (q (q (q (q (w 0x1ff453d82210976 0xc043cb879908e6 0x101c08e87a51632 0x2440b842d58e06) (w 0x21e4216832110fe 0x9f442f885d14ee 0x2c6418082d50502 0x10043c8879d171e)) (q (w 0x1b840d583ee85ab 0x1e6216ac70305aa 0x6a40d686e11712 0x1e443ce82d50d7e) (w 0x1afa16ac4010e06 0x67c3708799171e 0xb54391819d0342 0xb5638187910f3a))) (q (q (w 0x6ac0d681a107bd 0xb5408e87990912 0xe7c58043018e06 0x31a1efc79d0f22) (w 0xd244c680c7827e 0xc0416a83df0686 0x263c13f81468687 0x11dc1a480b301be)) (q (w 0x4743c8879d05a2 0x2ce1a1830105aa 0x1e443ce839f04cd 0x284a0a3c0b30602) (w 0xb5408e848d073e 0xfa133c0b30602 0x99c4bd84750736 0x1e740a3892b0506)))) (q (q (q (w 0xd0c18082d50f22 0x304507403f8166 0x20d443b80b38f26 0x21e442f87910f3a) (w 0x1e5c3d281430502 0x1b840cc8aad02da 0x65c01f86bf0352 0x1c0c16a811d0602)) (q (w 0x12dc0c880b2828f 0x50c0b68797028e 0x6640cb885f155a 0x4743d2879d10f2) (w 0x1afc0d486e10502 0x1c0c16a8301007e 0xfc44e483f28167 0x28c167879301ea))) (q (q (w 0x1e6c0018045014a 0x190450740458e86 0xb424b414788be 0x1e4c44283f9121a) (w 0x2ab40ca8143028e 0x194432e85cb008a 0x1e5c026829304e6 0x1014000842911b6)) (q (w 0x2c0425b833108ee 0x1b843fe87910f3a 0xc0401f86bf0352 0x116059870305aa) (w 0xd8c19a82db1385 0x172c105815d0586 0x1e3434f863d0cba 0xa5412d829304e6)))))))) (q (q (q (q (q (q (q (w 0x29444387930a5a 0x2514556810f0226 0x1e3c2228ad5077e 0x117c08e87a50ffa) (w 0x29ec10b837300f2 0x20d4059827d0046 0x1343ce8791008a 0x6a4370828110be)) (q (w 0xb54180803f0d7e 0x1a43cb41478e06 0x1e743c88301028e 0xfc35f81a90dc2) (w 0x1d443f41478e06 0x8c0a383e3022e 0x2cc022883504fa 0xfc35f81a90dc2))) (q (q (w 0x1c0c16a87910f3a 0xe7c35f40238602 0x1c0c18084b7033e 0x260201fc0230e46) (w 0xd2409d813d027e 0x1b8435f803f1376 0x8c391819d033e 0x1e443ce82d50602)) (q (w 0x50425940238e06 0x1e443ce83da807f 0x7bc19584da808b 0x8c53581f5023a) (w 0x1c8c19683068047 0x1e440bf40758046 0x1d44f740b38f3a 0x94c0ad82d280eb)))) (q (q (q (w 0x3b42e986030b6e 0x4dc09a854d006a 0x8c3c7874304de 0xe9c0b9825b0baa) (w 0xa4c32883f1074a 0x65430e8970806b 0x1b843d1803501ea 0xd341228afb009a)) (q (w 0x4ee08e87a4806b 0x1d4019878d006a 0xd653680b30d7e 0x2c5203acb130965) (w 0x1d452584850712 0x1e443ce803500eb 0x2a2c00084b2806b 0x4f63c8879d0002))) (q (q (w 0x4f401a807510bd 0x133a01ac7910f3a 0x4f642f879d0f22 0x22541b988930c41) (w 0xb43fe82930c7a 0xd43c8879d0f2e 0x602d813d0002 0x6640cb839512e1)) (q (w 0x22404387710e46 0x2cc35f800100f2 0x217a000c0350f26 0x9e4000408781be) (w 0x63c8879d008a 0x1e440008b11088d 0x1e44000803f0f3a 0x2a2c25940018f3a))))) (q (q (q (q (w 0x37a01fc44712ba 0x9e401a404588f6 0xb3201ac7910f3a 0x9a45e940b388ca) (w 0x13ac23380c4827b 0x4fe1b98210818b 0x1ec421a82df0e49 0x98c02687050f5e)) (q (w 0x1eec21a83d8828f 0x6461e4880a82ff 0x3210bca171001 0x684330400d84fa) (w 0x69c00a4253913e 0x9f455a4267913e 0xb0e51b87b084df 0x1cc2167c11f05c1))) (q (q (w 0x239444f42d397be 0x159a16ac2a310aa 0x1b0216dcb6b035a 0x1ca2170c705035a) (w 0x24007801304a6 0x1c3c0d0880084a7 0xcc61b9840a8603 0x20521a1c8d10245)) (q (w 0x11b44c54349970e 0x206a1c4c84d137e 0x5ac4c44395860a 0xe9e37f85a48737) (w 0xc8a1dfc3c51659 0x1142036ca9d00da 0xb5a191c94102ae 0x16e419d89af040a)))) (q (q (q (w 0xb5e54e8029057a 0x1a021e4c7550525 0x18dc41843d9878a 0x10341a183f087b7) (w 0xb5a1efc8291022 0x3840978031005e 0xcbc1b843ef81ce 0x20c01480310006)) (q (w 0x39c0978031005e 0x3841f783b905a2 0xbe017808287df 0x1b8a041c2670c69) (w 0xc9a133c725034a 0xe4503893d135e 0xe615e83fb07ee 0xfbc1fd820300d9))) (q (q (w 0x25242dc406d857a 0x1b401c4327953a 0x29d201cc3ef0406 0x21cc25b84b512f6) (w 0x2a7407082bd025a 0xe341fb84b680db 0xfbc54a806c87df 0x1b6073838d0072)) (q (w 0xc7e168831f0771 0x39c0968031005d 0x81419343ef81c2 0x2a1c18f83ef065e) (w 0x39c07082bd025a 0x6460c887ba825b 0xe409282bd05c9 0x4b41fd86ff07ee)))))) (q (q (q (q (q (w 0x18433441258072 0x49408b831f065e 0x116c01680e10072 0xdc401481e6824b) (w 0xfd4026412d81ce 0xe8c07a82d907f6 0xf7c0528836840b 0xb961e282570d02)) (q (w 0x85c226811d124d 0x86210bc8010f62 0xcc0c88217081a 0x7941b98a0d00f6) (w 0x9141e482e512da 0xe41d180f5069a 0xb64390812500da 0x16c1dc83d3009a))) (q (q (w 0x23e401883fb01c2 0xb9607382050c9a 0xb41728a0d10b9 0xfec02683b907a6) (w 0x16c39080e701c2 0xa405281c085cb 0x25fc070812d06e2 0x49601c812505ca)) (q (w 0xb641e4802d07b1 0x3d41a6824503ce 0x7944a6804d0746 0x39c07081c10072) (w 0x3ac1018a10825b 0x7940e0812d0ac2 0x494011803901c2 0x2a3a096ca9d01ce)))) (q (q (q (w 0xcec1b88a0705ae 0xe409680ab0062 0x2a1c1fd86fe825b 0x80e01c812d01ce) (w 0x249c0c8840d0421 0xcc08e876b042e 0x192c47c866304ae 0xee437f82050c9a)) (q (w 0x1b407083a30e42 0x1342b0812d014a 0x8c01c8203022e 0x1b61b980e7024a) (w 0x65a040c0810071 0x294040806d13aa 0xcf201cc039025a 0x2e0c3d2406d82ae))) (q (q (w 0x8c3cc87970f1a 0x2a742a240818e46 0x4ac13e892c81c3 0x1d6a092c0e70006) (w 0x22841d7815700b6 0x243c010852d052e 0x5e4319861f0c6a 0x2324140866b0abe)) (q (w 0xa6c550412d81ce 0x4640964191953a 0x4b60c8812501ea 0x4b4097829b13fd) (w 0x4ba096ca9d01ce 0x1c1818b1f14b6 0x72a101ca9d01ce 0x80a08cc1190f5a))))) (q (q (q (q (w 0x120a096c12d0536 0x2a742164203953a 0x85e54e88b2840b 0xc92122ca9d1085) (w 0x2a740084257953a 0x1e54e80068023 0x223216bca9d0855 0x2a743a042e5953a)) (q (w 0xc9654e8834863f 0x17ea175ca9d05d5 0x2a744544327953a 0xcee54e8948865f) (w 0x16ea1b8ca9d0c5d 0x2a7452543b9953a 0xf4e54e87948793 0xc321ecca9d0935))) (q (q (w 0x2a7413c430d953a 0xf7e54e8b1484f3 0x27fa181ca9d0605 0x2a741c543ef953a) (w 0xfc654e89a88717 0x272a1faca9d087d 0x2a7403443fb953a 0x100654e853e80d3)) (q (w 0x1f82203ca9d0861 0x2a74079440b953a 0x6e54e801a81e7 0x50203fca9d00fd) (w 0x2a7408a4141953a 0x1d654e8074822b 0x3201fca9d007d 0x2a7458b400d953a)))) (q (q (q (w 0xb2c1e4831e882f 0x2002163c2c705a2 0x172c165c15d00b6 0x96c139865d0d3e) (w 0x13fc19d85c70526 0x20443e6827d101e 0x39c3cc826900e6 0x2182168c71105a2)) (q (w 0x40c13642cb8596 0x106e0a18396863f 0xa4c32e82cb1021 0x9cc2e5825b0d3e) (w 0x1e641348073124a 0x136c40742cb81ce 0xb2c388829b053e 0x10865708b4c8597))) (q (q (w 0xb44141442b8536 0x2bc04e83ed0742 0x20944078953078e 0x10ac57082cb01ce) (w 0x2dda165c7b10596 0x15ec25c42d19536 0xfb62bd82ca8743 0xfb440b84bd0595)) (q (w 0x1b342f28aec87db 0xea41ae899b02ca 0x51402d8801124e 0x204447781910e22) (w 0xfb439880e7121e 0xf1c412858b0f62 0x2b84407895300f2 0x2b841e388710742))))))) (q (q (q (q (q (q (w 0x20441e281458742 0x4d42eb81368743 0x4341f94337866e 0xc2c2278ad9069e) (w 0x197432884a506f2 0xbda1a7c5610526 0x1b6c18f80d1134a 0xa4c32882730c22)) (q (w 0x1cb441f890f0abe 0xa6c13743a98aca 0xf1410082f084df 0x1cc15b82b3115e) (w 0xd0c1ac43c78f4e 0x1b0c3e581ad081a 0xdcc1c8838d0fb6 0x22ac3838b0b05a2))) (q (q (w 0xad4158842b015e 0x2684215870685a3 0x42c469865310a2 0x5121a1c7a704d2) (w 0xb44393834307ca 0xb463d38269055e 0x229c299833f0409 0xe4138407180e2)) (q (w 0x16c3e340399436 0xad415980f50646 0xed43e343238e4e 0x1e405389830c3e) (w 0xacc3938323064e 0x47c03140a7856a 0x1f0c0538063822a 0x29e50587a705a2)))) (q (q (q (w 0x51421581a10e0d 0x18c39380a707ca 0xabc50582d10f86 0x7e45c6836480c7) (w 0x14a414982f10c7a 0x9a41e380630f7e 0xac401987a700e6 0x18e27a82b70566)) (q (w 0x1ce4cf82d70071 0xf62053c27d0321 0xb43e941159252 0x144122406380c6) (w 0x18c073878e80a3 0xe419288a680c7 0xe420f82568323 0x5540c5425785d2))) (q (q (w 0x3dc59342af8116 0xa8c30240f780c6 0x2b3444c42b1959a 0x15e04f80568567) (w 0x18c23184610aa1 0xba4126804c856b 0x269c122424d85b2 0x48e2068122856f)) (q (w 0xde4157865b0109 0xa4c160822f0bd6 0x2112168c29100c6 0x230c0c442d780c6) (w 0xcca178c29104d6 0x10e41e443239082 0x17cc2178320864b 0xc941fd433f8306))))) (q (q (q (q (w 0x12cc2408216864b 0xc961928217896e 0xad21a1c1650bc9 0x7c40f482ad04be) (w 0x178c179883b0cc6 0x277c12489d90bce 0xa4408585610d0e 0x8d6148823485e7)) (q (w 0x6320c4c2910311 0xa440c5418d8522 0x63e148818e8317 0x9b2135c29104d5) (w 0xa44109426d8522 0x8be148822e8427 0x8e21acc2910d2d 0xa4411d42398522))) (q (q (w 0x92614882488477 0x9ca12dc29104b5 0xa4414442738522 0xa2e148828a8513) (w 0xa62149c2910525 0x18c2e142998522 0xed603188d686f3 0x17ba1e3c0630c59)) (q (w 0xa4415443ed80c6 0x8614880208553 0xb021fdc0631461 0xa4416642c18522) (w 0x107e03189c2859b 0x19e2216c0630cb5 0x18c0a7443180c6 0xb8e14882e2829f)))) (q (q (q (w 0xbda219c0630c0d 0xa4448142f78522 0x10de14888be886b 0x14ba185c2910615) (w 0xa4425744398522 0x10fe14885e88877 0x1ffa065c0630195 0xa441a0444580c6)) (q (w 0x111e1488ba68683 0xda21aec29106b9 0xa441b543698522 0x112614884a086d7) (w 0x155a1b6c06306d9 0xa4401e44518522 0xa4446e403d80c6 0x18c14883ae88af))) (q (q (w 0x2160318084875f 0x2ca074c29101d1 0xa444cb40b38522 0x1176148894288b7) (w 0xc7a0bfc29102fd 0x18c19b431f8522 0xcde148834e80c7 0x9da148c291055d)) (q (w 0x60c3b242778306 0xd3e0c18734855f 0x4f2005c00b0249 0x9dc169412584c6) (w 0x98e2948644827b 0xc7a068c55d01a1 0x39c53542778aba 0xc7e073825885a7)))))) (q (q (q (q (q (w 0x11620a0c141080d 0x10ac150440781ce 0x11a61b982cc88b3 0x2d543c683c505cd) (w 0xfca235c0210f3e 0x2b4175435786ae 0x86e10d820a815b 0xbec00b84630195)) (q (w 0x4dc09a81e903c2 0x12c30785d91112 0x69428a826b05e2 0x55403140cb81fa) (w 0x1d140f481e1002e 0x17ac44481370312 0x5e07e81a50bb2 0x3b42e9860304a9))) (q (q (w 0x69409a80cd079a 0x7c219406384be 0x6243a28155003f 0x97c03185d50bc6) (w 0x1a64307891f04da 0x69407e80cb002e 0x61c00a4017883a 0x32e016860880c7)) (q (w 0x1bd414181f50335 0x33629685290042 0xa0c10581f51161 0x222434f821106e6) (w 0x157c066829304b6 0x1bb423280230df2 0x2a45f940ed8df6 0x2bc36340a983ba)))) (q (q (q (w 0xa6c5b54135813a 0x6bc0988b5b03be 0x7bc1ec828282ab 0x27407381e30446) (w 0x90a0aac13102aa 0x61e0aa81af026a 0x24e44838acd0d49 0x2b241218b4d0152)) (q (w 0x14a43688aff022a 0x2d6c0738187069a 0x6bc098815507c2 0x90c05081ce8153) (w 0x5540ef850e82ab 0x128c054823d027a 0xcaa054c1a50262 0x4c414181f503de))) (q (q (w 0x2d3c14184db01ce 0x39c098829b053e 0x30c515807682ab 0x27c1c880951072) (w 0x4c40aa8bfd0e2e 0x8429683c50356 0x1de0d280a9077e 0xf1403b802d0da1)) (q (w 0x1a0203bc1af0152 0x1dc01686f50b7a 0x1bd204ac3c50fea 0xfe430e8031005e) (w 0xbe03b83c5012a 0x26440cc8a0903c9 0x1fd40178031815e 0xa6c13e8b3a805f))))) (q (q (q (q (w 0x25605380210a5a 0x8437a81150199 0x254374852d0a52 0xbe0738077005e) (w 0x8f414d827d0389 0xbe01780958946 0xf14294813512a5 0x1c2a054c02d0da2)) (q (w 0x30e1e285291156 0x6b4061802d0e2d 0x9f416d82210152 0xbe0178a7f16b6) (w 0x9640e889230ab5 0xb2415e81c1023a 0xb410a40a9837a 0xae40e080a909c2))) (q (q (w 0x3fa054c033037a 0x10a409540c38a52 0x212098c8eb0f5a 0x22241488833085a) (w 0x11943b688230bd6 0x2340a88378826b 0xf407b82130552 0x17ac14887430f36)) (q (w 0x3dc0c441878526 0x10541da40f78522 0x17ac148842d05a2 0x2ed4392419b8526) (w 0x1be40d2873a837b 0x274c53288b6838b 0xbdc33184e300b6 0x128c03b811d04b6)))) (q (q (q (w 0x6942f981c5036a 0x24da0dac0e70046 0xbda0e2c02d0536 0x77e36a81dd883a) (w 0x138c0ef81dd0561 0x6bc03b8407038a 0x39c01181a50be6 0x1d6a0dac1b50066)) (q (w 0x2dd4151889d08ca 0x1fca0e2cacd174a 0x6d20eec2a311ca 0x18e430e41b5823a) (w 0xa6c4354015802a 0x6940f1cbdf03bf 0x5ec15041e5836a 0x9fc08e8043044e))) (q (q (w 0xa1404f82a3032e 0x2b343fa801482f7 0x228c382401596b6 0xa8c0bd81970a96) (w 0x6bc0f28015013e 0x2f9a00ac1b50356 0x5ee13f8705052a 0x5ec14d82971561)) (q (w 0x5ee0da827f0356 0x7640eb821d0861 0xa1c105826d046a 0x1a7c2ff861102b6) (w 0x96c1398239075e 0x1d6c0e2826902b7 0x8414f889d00b6 0x65c35480f500f2))))))))) (q (q (q (q (q (q (q (q (w 0x2b345ba8633032a 0xb434041e58546 0x2b3415182158c82 0x1dc149865d16ea) (w 0x88c54d81c48447 0x50c0b1875b04d2 0xa6c5ba8b3b03ca 0x1dc0738023159a)) (q (w 0x9fc1518015035e 0x23d200ac1b502f6 0x56c0138133027e 0x2743308021023e) (w 0x1ac38e892700f2 0x159c113829d0086 0x39c011825b0cc6 0x9fc15180770946))) (q (q (w 0x1c3c38981b502f6 0x9a400a81ab03ba 0x56073802302f6 0x9e0cc876b0c71) (w 0x2d6c14d827f16d5 0x78c0d781b5002a 0x2cd200ac1a5036a 0x2f7c14d801504fe)) (q (w 0x4ce073892a80d7 0xc2a09fc3c50ebd 0x299c374415b8746 0x2640f780cd027e) (w 0x39c14b86e3166a 0x2f7c0358133002a 0x2d6a035c4a3047a 0x34c04cc4a30172)))) (q (q (q (w 0x2ac03140b9802a 0x3c41fe40ab8fea 0xb6402980591202 0x18f4184836300c6) (w 0x4740768293080a 0x37c1be80b90be6 0x9c03c80ab0dd2 0x2b34047802f0d6a)) (q (w 0x16c03581830132 0x560738023002a 0xb2a013c07d0ddd 0x14e14b8015005a) (w 0x23dc5618989113d 0x2f2035c2a3050a 0x65c02a804303e6 0x6a436682a30122))) (q (q (w 0x5401380530e22 0xb408e84c08087 0x6644d9809d0042 0xb540358043059e) (w 0x14c38881a90d9a 0xada021c015004e 0x26c4203830d0d72 0x5c405d801301ca)) (q (w 0xef2029c18302d2 0x12cc2a4840506d2 0x5e4296804503a2 0xc7c15e82bb132a) (w 0x2b34070889b0382 0x39c011805b00a6 0xbfa029c2a30086 0x12cc1fb806b884e))))) (q (q (q (q (w 0xa8c0e0809f01be 0x65c02d811f063e 0xcc0218053032a 0x1541cf898480a7) (w 0x14e02180531312 0x184172819101bd 0x156021800f02da 0x10c00780d705c9)) (q (w 0x15602a8197014a 0xb942128371114d 0x10c03ec38d10ee 0x2ae20b80de8133) (w 0x5a405a857108a9 0xb94055898d0802 0x14c11680430132 0x6a4384405580aa))) (q (q (w 0x9c02a80998d8a 0x1eb202ac053002a 0xc7c15f82bd00d6 0x912035c043159a) (w 0x11425940ab858e 0x1ac022c0750156 0xb9202ac04300aa 0x3c46a80ab81be)) (q (w 0x2d40cb40b98b0e 0xe344f040bb88aa 0x2aa066c34d00fa 0x33405d81610132) (w 0x8b400a80270172 0x10c02a858700a6 0x24054868c80a7 0x262007c00f0026)))) (q (q (q (w 0x54013800f00d6 0x3e02980210066 0x10c25984b700fe 0x14e007804300fa) (w 0x14c07384271591 0x14c12283930086 0x1b12007c00f0086 0x3ec02287290346)) (q (w 0x39c2a182828087 0xa7c59e4045802a 0x116016804503ea 0x14e00480130261) (w 0x3c073804501c2 0x9141eb89a6808b 0xf5a02ac729084a 0x15602a84b30b5a))) (q (q (w 0xd1a035c2b70965 0x1ac1cf83df03ee 0x4f402a819d0e12 0x3c00a8027008a) (w 0x114021823c808b 0x3e00a8027001e 0x56073805304f1 0x12dc259803900fd)) (q (w 0x5429e80438852 0x3c214801b001e 0x6e13e800e802b 0x6c14f829b0edd) (w 0x2804232853a808b 0x16c00d8015008a 0x2cdc1008020808b 0x2ac40be802d08b2)))))) (q (q (q (q (q (w 0x10bc5b781d080a7 0x4b402983a307fe 0xfd45008259163e 0x16c14f829b0a1e) (w 0x6c00780e7008a 0x684407401b852e 0x73a022c567156a 0xf74397835d1336)) (q (w 0x11cc0de802d00b6 0xa5411489db0dfa 0xa0402285f3053a 0x3c073802304fa) (w 0x14e00d80150e62 0x204202ac11d0541 0x9f4022407f87ba 0xabc19e4045852a))) (q (q (w 0x24c03c83c500b6 0x3d409c8119017a 0xf4c1a2842310da 0xa0403f8533024a) (w 0x94c0738023005a 0x884007804500a6 0x6c00a8229044e 0x6c007804500aa)) (q (w 0x2224108401b802a 0xc4413e83f4808b 0x14e00780150036 0xfbc029800d0105) (w 0x5400d83110536 0x2541884015801e 0x1ec443782728037 0x9f400840539022)))) (q (q (q (w 0xa4c32e821480ab 0xa8c13488a080ff 0x1fc1ea85f28107 0x227c02d8bdb08ca) (w 0x7040bc889d0392 0x1640c180e700aa 0x3cc151887b0286 0x21e404f80cb11d6)) (q (w 0x1fe08b843d0042 0x101406383310981 0xc84016892704b6 0xa6c0e588e5067e) (w 0x32c03f8295044e 0x23ac43d805901e6 0x8443c809f0546 0x5c203fc117087a))) (q (q (w 0xecc002829b052a 0xfbc43c887b00b2 0x1e140ad81d0800b 0xbc23282810ab6) (w 0x72444f805b17b6 0x1540e0889d037e 0x21ec0a1887900b2 0x23ac03f8043068a)) (q (w 0x5408e8005022e 0x10e0738023001e 0x135c1cc8ad10169 0xc84201842f05fe) (w 0x10c0e5820901c6 0x39c011807f000a 0x47443d887900b2 0x5408b88eb068a))))) (q (q (q (q (w 0x101401c400f801e 0x10e06f84b2802b 0x24e1228055842e 0x2a4296868d0041) (w 0x2f2c1cb409582f2 0xd2a04cc7bd1056 0xb9a054cb7502aa 0x40407c837903fe)) (q (w 0xa7c03f403d807a 0x3c1d7803d011e 0x6c431982b31192 0x841518acd16ea) (w 0x5e404a875b0106 0x26cc0a18163013a 0x232405481950332 0x2b345ba88a10566))) (q (q (w 0x251c45e403d8546 0x26c176838680ff 0x153c09740038006 0x9f459b40298052) (w 0x136c1fa40838536 0xa40cb408f853e 0x2eba014c0e7032a 0xdcc1088095823a)) (q (w 0x940cc409b817e 0x57c34080970136 0x1bac14988890052 0x69439b808f00fe) (w 0x128c00787f101ce 0x9604186f500ee 0xa60ea868b05ed 0x40c4aa826d1052)))) (q (q (q (w 0x1bac13986110f3e 0xb64012806f01ce 0x1dc1498651122e 0x128c04186f50fe2) (w 0x39c375879f01d6 0x20c37a4025801e 0x9601286d1035e 0x662006c29d0019)) (q (w 0xf74048819701de 0x6ac37a81ad0da2 0x112037c0250e2e 0x843048293066e) (w 0x65421e87e90286 0x1bc340810f1366 0x3ac40c87631632 0x3c07386eb0f3e))) (q (q (w 0x1bd44f9880708ce 0xf740d686d10356 0x20a2022c0250e2e 0x114037c40d0502) (w 0x9438b81ab0dea 0x15a012c00f01d6 0xe444cd89b30272 0x5c2022c0210c12)) (q (w 0x10f41f8805f021e 0xb32022c0450d52 0x15e4038467004a 0x2c64471839b0d01) (w 0x86c20f820a80ef 0x534233800d1056 0x27cc40380770f6e 0x196408687f8801b))))))) (q (q (q (q (q (q (w 0x1fa401089ad075e 0x32408789b3087a 0xe8c1e0800d0d02 0x225c386893105c6) (w 0xa4c145869f0cba 0x1d8c02b82f904b6 0x39c3cf80251032 0x53402284051632)) (q (w 0x27cc40380770f6e 0x16f42cb400d8e2e 0x9a4006807f9632 0x1dc3db80e70f3e) (w 0x20e134879e801b 0x340418045045d 0x1edc03f871708ce 0x944f9880700ee))) (q (q (w 0x16c5d7400d81ce 0x941178045823a 0x1a0405183b880ef 0x1fe13e80a70326) (w 0xb6407a83f30ff1 0x29437f819910f2 0x8430483f90d02 0xab4331864b00fe)) (q (w 0x1dc012805b100e 0x18a4341407f850a 0x19419a831d0a32 0x50c105870d0436) (w 0x14b42de81950e2e 0x3436880250042 0x1965578807021e 0x1c5c0a680490519)))) (q (q (q (w 0x1a84032822d014e 0x19942f085cb0caa 0x2ebc156866d0cc6 0x9403f8aaf100e) (w 0x20ac03b800d0da2 0x3943404049823a 0x196443d863100b2 0x1fe202cc879022e)) (q (w 0x196202805900de 0x182401040498092 0x1c5a03fc3f91556 0x6540b0816f00ae) (w 0x44c02487b700fe 0x1b441fc87e906fa 0x96c3314057801a 0xdf401081e10c12))) (q (q (w 0x23540b587e911be 0x19402b88e30d02 0x1b4401280490f6e 0x10bc02c400d801a) (w 0x39c00686eb04ea 0x39c1408274801b 0xaa4520830a8093 0x444005868080af)) (q (w 0x20aa005c3ff13fa 0x66a02cc57b097a 0x96c33183070652 0x1de024807680cb) (w 0x2c07a85ed0e2d 0x19440381b7075a 0x101420c80390fd2 0x1d8c14985eb00ee))))) (q (q (q (q (w 0x39c3cf80251032 0x20a4024800d0e6e 0xfa2005c7b70502 0x1f5401c8205070a) (w 0x8405380c48093 0x1243f4860906a2 0x2c02d880702ae 0x1edc0068737004a)) (q (w 0x2540f4400b8066 0x1edc48c85e30cc6 0x2c3fc80250066 0x3439b80e70f3e) (w 0x2c3fc806f100e 0x361bc84448017 0xfea005c05b0015 0x2e8c17b4049811a))) (q (q (w 0x941ac8bb70582 0x138c13d4065900e 0x4744158b3d00df 0x2c37a805b100e) (w 0x21d438b4077804a 0x12f41b985130856 0x20a45db839510e2 0x941a6806500ee)) (q (w 0x22ac39b406580b6 0x14c442882ef044a 0x12f4274866d0f6e 0x2a6c2798bb7055a) (w 0x1bd402d8807004a 0x20a4073879f0016 0x2a1c03088e880ef 0x1fa2030c5a512fe)))) (q (q (q (w 0x76c042407780ee 0x7ec17d801903da 0x1a4c09b82770666 0x192c2ed86110cc6) (w 0x40c06882190ca6 0x5c0ab82f28033 0xb64030873705be 0x20643b180770032)) (q (w 0x16c403822d004a 0x1e7c00586f50ff2 0x6603287e901ce 0x18612082e902ed) (w 0x2cf441484e30ead 0x1c5c08e825d1056 0x16421580250032 0x107412e88288033))) (q (q (w 0x1bd425180190fe2 0x9a43db40198016 0x39c3cf80190066 0xa6c26d8b368033) (w 0x1de202cc717053e 0x182413889cf0212 0x128c4038467045e 0x9d400c8021004a)) (q (w 0x16448d8829083a 0x1bd408187f901ea 0x196073879f0016 0x273c1e789210885) (w 0x1de010860904e2 0x1dc21a85791055 0x6401284a300ca 0x246c414841d04ea)))))) (q (q (q (q (q (w 0x40c3fc80f500b2 0x2c37a80e70f3e 0x1fe416c80d080b3 0x754271875309be) (w 0x192c41d826d03f6 0x19b433186670c22 0x11411781e90c12 0x16420e80190042)) (q (w 0x1bd448d882904ea 0x94073879f0016 0x660a882a88017 0x5a022c02d1035) (w 0x1ecc0a3872502e6 0xd5a00bc78d0e8e 0xb0414982130ca2 0x19642081e880b3))) (q (q (w 0x63203bc83d1001 0x1c479407f90a2 0x1e340a387ba800f 0x21619189188107) (w 0x23e1668353089d 0x1eec3c688330335 0xa4c44483290f66 0x119409a87a48123)) (q (w 0x62c154808f0692 0x1ec2047c2930bd6 0x1d8414c40918122 0x1eec3db83330926) (w 0xca423282ad0f66 0x1dc0ab81510786 0x1e942328350812b 0x5428e40978f32)))) (q (q (q (w 0x26e0dd8a5a802b 0x28e35883910161 0xad41f681c30ce9 0x48c230846306fe) (w 0x205c0f881fb03d2 0x2304411883107b6 0x2a60ba82a6814b 0xd2448c83430681)) (q (w 0x2c60ab87a3102a 0x119415681650cc9 0x55c46787990682 0xe417480508173) (w 0xdd4238820e80a3 0xf1c20a836c8177 0x63205ec0bb1066 0x12415440bf820e))) (q (q (w 0x4141bc40498426 0x62a062c049020e 0x55c047408b8116 0x1402047c2930cba) (w 0x15a063c1fd043a 0x15e2328359080a 0x32626384c50419 0x198c22688d90559)) (q (w 0x11942f285e311f2 0x23604680be819b 0x4aa05fc665041d 0x4c47587ad085e) (w 0xf4424640098012 0xffc259898d0126 0x24e1f1877b01ea 0x1dec04980550875))))) (q (q (q (q (w 0x10ac010405587c6 0x60401b843b01a7 0x12cc21480670706 0x60c07382930bd6) (w 0xde09280df005a 0x17ac157821f01a5 0x217c08582930552 0xb407380370a3a)) (q (w 0x217c043806a806f 0x1e9422380c101b2 0x43cf8703023a 0x1e443cb87930f16) (w 0x16c073802d006e 0x109c08e8054806f 0x844a9845880ab 0x13c410f8079023a))) (q (q (w 0x17ac02a851d0216 0x15601680370526 0x19e3f4815d0e15 0x158428e84270085) (w 0x111a01bc03700aa 0x4743d2830f148e 0x1e7c38183810042 0x1e5c3c9878d0002)) (q (w 0x16c073802d006e 0x10ec13f8a00806f 0xb448d40439282 0xa4c2f5804280ab) (w 0x64194800c8087 0x1d1c3d78059011a 0x12c33185eb0f66 0xa4c02180770bfa)))) (q (q (q (w 0x158410982a904b6 0x60c12e851d0216 0x66092800d806e 0x198c05e811d1019) (w 0x200c3ac825b0092 0x202c40087e3060e 0x640068037060e 0x198c08e80948087)) (q (w 0x1eac016825b0552 0x3401b80430f5e 0x51401040438032 0x22a035c59f0093) (w 0x203405e80c507f6 0x23c40587591006 0xa4c2f5825b0cc6 0x60c073806b023a))) (q (q (w 0xa4c2f58107005a 0x15c08e87ee80d7 0x1ac3f187e50bfa 0x10c00680370306) (w 0x2443d540578032 0x10c02b87470f5e 0x64006803701ce 0xeec02c87e28087)) (q (w 0x1eaa02bc3071002 0x15c13087b100b2 0x64021851d0216 0x202006c037001a) (w 0x39c0c1811d039a 0x10e08e8bca8033 0x39c5a4805788ca 0x1ae016800a80b3)))))))) (q (q (q (q (q (q (w 0x1e5c3cc801900b2 0x66073878d0f26 0x33407b82810dc1 0xf8c2b1811d0f4a) (w 0x1d0c3c587930f2e 0x4ea02cc56501ce 0x16428e80818682 0x39c3c687970f32)) (q (w 0xdc006801901ea 0xde4067828e80b3 0x198c12080bd03f2 0x195403c801d0b96) (w 0x26dc21c82910cbe 0x4743d28465019a 0x1e7c1c083170042 0x1643d1885f005a))) (q (q (w 0xdc3cc801901ea 0x1e6c3c587930f2e 0x39c00687430f1a 0xa0408e808e8033) (w 0x1e3400c81870dc2 0x343cc87970f26 0x3602d803701ce 0x26a00cc29b08b1)) (q (w 0xdcc160401d8382 0x95c202836f00ee 0xb0201bc03905d2 0x16612682130796) (w 0x39c3c680810f2d 0x1e940ae879e810f 0xd4197802d0e06 0x16c3cb80870f32)))) (q (q (q (w 0x9cc34f865d0b96 0x1e44006825b0526 0x217c19680e70f1a 0x21e0c180e70a3a) (w 0x844a58a6f0039 0x8244c180a90626 0x1e5c3cf80790746 0x16c0168327139e)) (q (w 0x3407a808705d2 0x21e073878d0f22 0x217c154805b0f15 0x39c02b81e88117) (w 0x10a02bc039080a 0x144381879f02ba 0x198c02b802b006a 0x178c44b88f90d42))) (q (q (w 0x1e5c18389410bca 0x34043808b00b6 0xae073878d0f22 0x39c0c182810659) (w 0x1e4400680730056 0x1e3201ac02b01ce 0x39c3cb851d0102 0x1e7c0ae813a8087)) (q (w 0x1e6401f802d0e06 0x225c47c86a10086 0x16c3cb89410bca 0x39c3c68791001a) (w 0xac03980350056 0xae00680e70f22 0xd6336807900fd 0x39c021c40d00b1))))) (q (q (q (q (w 0x146015810b001a 0x104c13b824d0051 0x171415783250dda 0x14440082890552) (w 0x3418387c91016 0x42c073885f00b6 0x32014c02b0a3a 0x42c073885f0086)) (q (w 0xa43dd802b0a3a 0x9dc12f801e8087 0x1b8c57c823b06d2 0x1714025834f064a) (w 0x1ec414482130552 0x1ea43dd87af0086 0x147442f810b0052 0x16c015800d01ce))) (q (q (w 0x174435e8020803f 0x1741b5875b015a 0x229c03c82090626 0xdcc19389cf0016) (w 0xb0433d80f5005a 0xac073828b00b2 0x7c01c840500b6 0xdac4004029801a)) (q (w 0xc9c01380790852 0x9e01c80f501fa 0x84c1548079006d 0x7c0158029004e) (w 0xac092800d00b6 0xd6408e87bc804f 0x3400f8039080a 0x9c5e9805b0f5e)))) (q (q (q (w 0x1e4228402981ce 0xa43d8825700ea 0x1ea45e982930bd6 0x39c02d801f004e) (w 0xa04376401f801a 0x55c140884e804f 0x1dc02c840f004e 0x1e41578a83007e)) (q (w 0x42c2b082130552 0xac00680e70a3a 0x1ca013c05b003e 0x60c00f80e70012) (w 0x192004c00d004e 0x36251843b124e 0xf3c19d80710885 0xe449089cf11d6))) (q (q (w 0x9e1e2806a803f 0x47400580b90f49 0x16c0738797005a 0x1102014c51d0946) (w 0x277c12482d906e6 0x55c500402b8216 0x42c02d800d0056 0x36016811d09b6)) (q (w 0xeec20680b107b5 0x474016800b001a 0x128c02d80e70052 0x5c371400d8a3a) (w 0xb43db83c5014e 0x343dd87af0106 0x242d1818301ce 0x182006c4a300b6)))))) (q (q (q (q (q (w 0xfa41b981e1006a 0x9c016801f01ea 0x240068039080a 0x25a006c4a300b6) (w 0x1e4c3cb878b0aee 0x128c00480e7144e 0x2cf403786e8802f 0xdcc5168242803f)) (q (w 0x83c03c80f5080a 0x19940c5818903d2 0x21428e81650bca 0x2c426815708ca) (w 0xb4275881b076e 0x32c0108017023a 0x3602d8009001a 0x42c48c81570461))) (q (q (w 0x1f440387b70a3a 0x28c01085a3124a 0x241e28a0f0306 0xb4073805b001a) (w 0x1354291897c802f 0xe343a581270a66 0x16c00b802d028a 0x10a40c04017801a)) (q (w 0xb41d040278126 0x23e444b80668053 0x104420f402b8d42 0xd6c21b820b006b) (w 0xe940158529062a 0x1a8422586910436 0x24642f2889711f2 0x55c2d181830216)))) (q (q (q (w 0xac4ad82e4806f 0x9c4a085e511f2 0xe2401b851d01be 0x8408e884d0856) (w 0x13ac1db8a270c12 0x5c014802d008a 0x24073805b001a 0x3649180728013)) (q (w 0x14a004c0550011 0x132200bc863004a 0x1b8c382802784fa 0x2492014c1a3033e) (w 0x1b0201bc3c5004a 0xa6014839d073e 0x276a012c0251021 0x641808ac106ba))) (q (q (w 0x3c07585610306 0x9408e80e70046 0x31a00cc009028a 0x1804338824b0372) (w 0x7ac0ec814f07f6 0x6cc00b845d034e 0x94085818500ee 0xa2c33d82730bfe)) (q (w 0xe5c00780eb0ac2 0x8c2b0802500b6 0x2400780eb01ce 0x6200bc02d0042) (w 0x5e00b802d00b6 0x5c004802d006d 0x14a44d589528033 0x9415083110342))))) (w 0x474016842b028a 0x240c180170032 0x2f 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123707273224246),(1,8634058125024022347911),(2,118208171548807),(3,8338892204898216378534),(4,12482510879),(5,15704342625),(6,16711868623),(7,1761313),(8,11544101011),(10,13892264022),(11,123157785042975),(13,1008893187614056481),(14,7933032303480399806598),(15,343043509953735429867947410085526528180256),(16,1425454),(17,12214255649),(19,102265118728250),(20,8301908633755482071071),(21,1032512722525215793708379258939),(22,235),(23,79172287078433),(24,113811198828682),(25,187),(26,299614436646757136998253297708),(27,1053965469784858657),(28,14497276111),(30,7932937708647509794913),(32,38884462676264130780145822292454588448),(35,1135043457284538520),(36,128657893621806),(38,14362787926),(39,2040033),(42,249),(45,219),(47,11745321099),(49,45944568243219653464956961),(52,123709756555417),(54,35667370372187780519477262),(61,96217939026059),(62,123709488226498),(76,5111781309108729951425593247916058),(82,511843170992687291434771335918257898258449),(83,11745337497),(85,1013429777355882690),(89,37783285790007848596013088),(93,12987070831176561827872),(95,1873550777474744352),(96,37783285776493750373294106),(97,123708145262699),(100,25502392421),(101,13825335343),(104,12618117929805699014681),(105,128655343984686),(106,113810125045905),(109,7969934784534295027859),(115,183),(116,5030617003534884742167785961545742),(117,14362001441),(127,15101091918),(138,16712032431),(141,579421832443497157929632153630),(142,253),(144,871585958027008451779867836448),(148,64685132191654785854931088),(158,1008893188419813409),(160,136904298741917),(169,7896026203902222459014),(174,940939013525403961419945697309),(178,126035128880801907535994906),(179,7018293144695921463864569297854494),(191,41210611668890151556859587410235179040),(199,1288046537603203086),(222,6862900449929494741025),(227,32947139636544433371283490),(229,873793445264703622),(230,2039889),(231,113260301770782),(232,134155586912434),(233,13087637672),(239,136899802144798),(243,1017922379652120710),(253,1693419988264484952),(257,1139534415615557826),(259,96218878566539),(261,208915598770268),(264,1585320401323098192),(269,114859537981668596111482906),(277,9150593984535756865625),(279,4353927050686953619488),(281,118211392823431),(282,11142328842871013457934),(283,138552425267356),(301,27716927598),(305,12322906976431257542670),(307,6862900447730471485473),(308,7986438199),(311,86871955939358),(313,28991996014),(315,11437526309087280939033),(316,123708078530713),(324,28186689646),(325,27918254190),(329,28723560558),(338,8043618171440365453455),(341,4612172457219889520669),(342,12987070831177367224352),(343,981886983817388059),(353,8264979098125117898785),(354,15101141145),(357,1053965470590558304),(358,4353927050686953553952),(361,11275575350),(363,2028456387322359838346022978994186),(366,531483583861637167),(368,6862891436133170233377),(370,123709823836354),(378,7140032177226632345236223594078240),(379,545000433480695896),(382,127243279833567804797796360),(383,1117016966966165682),(385,11544101031),(386,2040016),(391,37782879876059936313393181),(399,12483715218),(400,118761685508243),(409,12987052816778924843040),(412,981871590654828571),(414,4353927014398640177166),(426,16711950509),(428,37783285790007848596078624),(431,7018337715373481954060030612308060),(432,12322920481182758551566),(434,12322920480632667160590),(435,856725236946700783730016108570),(453,1121525514932707522),(455,47758325790414085057634346),(459,4353927056182296829978),(460,8375799208795004592287),(462,15101198530),(467,8634058125027579388063),(468,64683361205123624261312542),(469,128108340109462),(472,37783285776493750910623823),(476,96218542882955),(477,9150593986729276547159),(482,11677851755),(484,1013431425616593053),(491,1013431425616298014),(493,9298276029016866521177),(496,96218408804497),(498,15101190338),(499,96218610131089),(501,7932919694249000312886),(505,12618104419557713690646),(508,113810125037703),(515,1135043458022736024),(517,123709823664281),(525,5719022148086311378991),(527,4021867635813772754988),(528,128655344132268),(533,128655344132253),(536,247605841542286926641138581510),(543,4464607515129210921040),(548,41875712459469585497610161076125827102),(551,1558296054712582170),(553,9298140883638609731611),(555,37783396470472290853380176),(557,10551893420373029634070),(558,91277958146518317667762190),(564,7711270508046272135200),(565,70729023456002024285847578),(588,15101083793),(591,14832836802),(612,102265856958522),(621,16913350825),(629,1053962173397459034),(647,92369581219870),(651,15101296785),(654,1753174),(658,1704109),(672,1135035759562301470),(685,138555110105300),(734,87421711753363),(741,3547451),(757,3514655),(761,136347428249630),(767,3547439),(772,128656685785135),(776,3547447),(786,13087719598),(798,3514703),(807,3449175),(808,3514711),(810,3383643),(812,972895731106177177),(814,3514715),(821,1116972981198831736),(861,1414180314733232157),(871,7600761203478323535903),(895,113812742332555),(902,12765583798203610259485),(941,981864992377716826),(942,972895730300936330),(951,138550009200764),(955,8633778867209890963487),(961,1013424825727049743),(1018,113810125070475),(1037,1117021364273741935),(1062,1135035762783256687),(1071,136353804632183),(1077,136900741677086),(1084,118208171548814),(1085,118208171557017),(1088,113811198828698),(1092,3514721),(1096,12765561280206010277917),(1097,1843401),(1102,1134987379708313724),(1104,837749804301860922),(1105,6862904954082770862138),(1110,9298140911124588765262),(1126,1117015867252736089),(1127,9150593984536427307062),(1135,96217939001483),(1148,3416411),(1161,1053955573106466846),(1162,11544101003),(1171,1135030266030686301),(1183,6862832853051513225232),(1190,8338896709048270700678),(1191,113812541137055),(1193,11745468558),(1196,30226318708694410943070226),(1200,8634040080387332194393),(1233,9150598488137800417432),(1234,7047012391),(1241,113810125013137),(1243,12765709902292852490266),(1257,9298167939323516395550),(1258,114363102093451),(1280,119858043002970),(1282,100067102228534),(1287,12214681654),(1299,1053955574717079606),(1313,74960116147105199498666038),(1329,15771877406),(1354,114363102126215),(1357,2072825),(1364,8264979100320718872634),(1365,96217938993287),(1368,102266125484090),(1370,94569275572254),(1376,1135026963334570077),(1380,136353401979032),(1381,8043492068451037167649),(1389,11745353863),(1392,128655344132265),(1396,11745435790),(1402,9298140884736309698590),(1404,9150422813659485626426),(1423,15235121320),(1435,128654404550762),(1438,16913350888),(1445,16711516328),(1446,11745460392),(1453,702645114417979425),(1454,8633913992245572386954),(1490,9298140877039728304144),(1497,1900717),(1505,777501306706093033125370069039),(1517,119858311528538),(1535,76170370100764090078830625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404612 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x60c13380270379 0x5e00b80090f62 0x66157845b0d9d 0xcf403c89531699) (w 0x42c13e842b055e 0x3c075856100b6 0x9607380090046 0xd7c22d802b0fc5)) (q (w 0x9e422f8203055e 0x42c0c182c50816 0xa4c32e85eb0516 0x3ac2b080210c12) (w 0x18941f2805b0046 0x24007801701ce 0x1e0c0368aca804f 0x60c1e489a30a2e))) (q (q (w 0x3c075810b0ac2 0x9c00c88930282 0x182414985eb00b6 0x1584010862507ca) (w 0x3c07580230216 0x6600b80e70012 0x21342f285290055 0x940c7877709d6)) (q (w 0x11c03c838d073e 0xa8427489530a4a 0x47421582af167a 0x8c085801900b6) (w 0x2400780eb01ce 0xa200cc02d002e 0x2400b80190f52 0x2e00588108013)))) (q (q (q (w 0x5e3f1802b0fdd 0x9bc0ef829f0891 0x1c9449f81968033 0x254c5ae40258012) (w 0x6419c40278142 0xd3405b802500b6 0x66004814301aa 0xee2012c00914c5)) (q (w 0x84050802715c2 0x241cb8724804f 0x11a2014c0270016 0x228445189d51552) (w 0x27c3d887af0006 0xe5c4d980d501ba 0x6402d80270052 0x52001c02d0016))) (q (q (w 0xa4c444822f0666 0x54182873a802b 0x1cf44e980b306e6 0x24398872f023a) (w 0x102401a401980b6 0x275456084688053 0xae44080310fea 0x1bfc201811f0039)) (q (w 0x8cc4a68399079e 0x76073803905d2 0x202c00a8a011581 0x1fd42de866a802b) (w 0x1474466840d1786 0xab40528ba4806b 0x106c0cb4039845e 0x9cc2ff845d00f2))))) (q (q (q (q (w 0x23341fc8034807f 0x136c00a8039006b 0xac010801d0a3a 0x9cc2e582931112) (w 0x64016825b0d26 0xb2c08e800300b6 0xe02a8019005a 0x17cc2b0800d0a39)) (q (w 0xf14005400d8012 0xdcc05f40158062 0x119c39e853302ca 0xce437e811d0452) (w 0xf14570850f156a 0x3400180250016 0x16c39787310e4a 0x2ba45a640198012))) (q (q (w 0x237a015c0af12a6 0x2c00a83c500be 0x640068003005a 0xba41d3801c8007) (w 0xb340e688ce801b 0x281200ac799045e 0x5442f84e91766 0x136c5078465078a)) (q (w 0x474016800d0f4a 0x1e6402d87970056 0x2407380030e46 0x1fb445683328007) (w 0x241658730801b 0x77c199873a802b 0xbe41e0815912b2 0xd640b3811b06ce)))) (q (q (q (w 0x16c3978af50166 0xa4c32e88890176 0x1c94395873d04d2 0x6600481cf0e66) (w 0x1405389150169 0xf417a827d10f2 0x5c3d540058536 0x21ec1528878802f)) (q (w 0x10141908407003b 0x22240028ac1045e 0x1600485f30526 0x39407182ff0641) (w 0x21ec08b801d0756 0x13ac00f842b167a 0x14a41e2881b109a 0x242f98019000a))) (q (q (w 0x1dbc1ac8bda800b 0x6614d827d0456 0x6409083731591 0x5407382931112) (w 0x10841e240198a3a 0x66005829b0032 0x10341dd815d0e35 0x19742e5869f07b6)) (q (w 0x9cc12d817f045e 0x7e560851d0526 0x14a400680170cc9 0x1428e8019003e) (w 0x47400580090be6 0x16c02a8005802a 0x290a006c003005a 0x50c169819504fe)))))) (q (q (q (q (q (w 0xd640ae89b70e06 0x1a7c02d8797062e 0x9cc12d865d0b96 0x1e4c3cc878d0526) (w 0x289c00580090e46 0xc016811d0f4a 0x10200cc0e7001a 0x1c8c14d83eb0842)) (q (w 0x1d7200fc0e70012 0xab429884d5080a 0x198c210823f040e 0x80432a85130042) (w 0xc3c38682ab03f2 0x1e3442f801f0e06 0x1e4c18b80090e46 0x1e643cb84650016))) (q (q (w 0x6402d805501ce 0x34016811d0f4a 0x1892001c0e70006 0x2439480e7129e) (w 0xa6c0e9400d8006 0x140ae827f0e12 0x172c34f805b0f92 0xa4c139825b0cba)) (q (w 0x2c08e85290fbe 0x9a400687c1005a 0x1eea002c0030f52 0x574365400d83f6) (w 0x201a00cc6d70d6e 0x196200fc7170d76 0x7443d842901ca 0xc604e8020803b)))) (q (q (q (w 0x8201cc22d03cd 0x237c010403d9556 0x10e02f80208083 0x82022c2070041) (w 0x1ec010404792a6 0x14611681288097 0x82029c3e70041 0x8b42354057822a)) (q (w 0x176210802080b3 0xda015c02b0041 0xf840104037845a 0x8656d802080bf) (w 0x6a030c00f01d5 0x6e0048731004e 0x16f43ad84571139 0x4f2013c43f124e))) (q (q (w 0x1cec140886b0536 0x17c023830280cb 0x2282018c0530062 0xb8401e85bd0096) (w 0x244a01ec7b10586 0x1bf200dc0090036 0x1cbc1d4815d04de 0x172c12d869f00b6)) (q (w 0x158414588f904e6 0x47439e801b00ca 0x18400780090e4a 0x6e016800b000a) (w 0x9c074404b8056 0x2d6c00c807906fa 0x34c0108047002e 0x172c12d869f00ba))))) (q (q (q (q (w 0xbc14588f904e6 0x47402d80610ac2 0x12400d8031007a 0x12c002802d0016) (w 0x9c0218040804f 0xe3a00dc0550036 0x158401b800b0402 0xb72013c72f00c2)) (q (w 0x1502017c0610ac2 0x1c9402d8027023a 0x1400480250036 0x47426d84c8804b) (w 0x14945584027805a 0x1c140d586e304fa 0x1ef422b8373004e 0x4743d887bb0f5e))) (q (q (w 0x18400d802d006e 0xfca013c05b000a 0xe401782d904ca 0x193c07383f9163e) (w 0x1842b0803f0512 0x26cc54a8152805f 0xc6073839101aa 0xdcc54a801100c5)) (q (w 0xbc0188bff0422 0x198c00780350fea 0x2c13985cb04b6 0x1842b0801b006e) (w 0x136c00a802700b6 0x9414d802d023a 0x2c7c0034011800a 0x3c26d829b0022)))) (q (q (q (w 0xdc013803f03aa 0x2c08e80610ac2 0x1400d8025005a 0x10fc1b98236800f) (w 0x1c5e18927002a 0x47413985cb00b6 0xb401b80610ac2 0x1602a80050036)) (q (w 0x143c880230005 0x269413b400381ce 0x1b8c57c800d01a2 0xa002c7bb0ac2) (w 0xd3400180ff07ca 0x2e2298098800f 0xbda006c31b0861 0x25840688277134a))) (q (q (w 0x18441498651009a 0xb5a007c6f504e6 0x1e4131836506ee 0x50c0a58149032e) (w 0x13418b83b10182 0x9e400e87af0e0a 0xa4c31e80e700d2 0x1c943d587b30e8e)) (q (w 0x132008c0030012 0x4402d80050156 0x1ef43db84990d82 0x194412d8693000e) (w 0x17cc13986110526 0x47400180e70012 0xec17e4005805a 0x107c01484e506f6))))))) (q (q (q (q (w 0xc6418a81c705ae 0x82c10d844f074a 0x944127814d1122 0x20ac00f87170da2) (w 0x20643b18829100e 0x127c06d81ca8023 0x8402e8525008a 0x3200ac0030816)) (q (w 0xdcc1b082dd0192 0x75c123800b073a 0xfc044823503b2 0x4400c80150402) (w 0x117c1eb801d009a 0x9e420580170932 0xa2c144800700d2 0x197431e825b0d3e))) (q (q (w 0x9cc2e585ff0526 0x136c07380090be6 0xb408e80031126 0xb941d4400b800a) (w 0x3a006c73b07ae 0x17cc00388290156 0xb4073800b00b6 0x101a007c0030012)) (q (w 0x142008c05d0536 0x3c05580110836 0x2c02d800d0932 0x17cc0038893000a) (w 0x474001802d0012 0xc7c2ad81d0800b 0xafc15e82c90026 0x2d2a002c11d000a)))) (q (q (q (w 0xa003c4db06aa 0x244a002c005009e 0x14001800907ca 0x2cda005c00914c6) (w 0xe3401585250a56 0x182400a8010801b 0xb408e84db001a 0x2e00280030016)) (q (w 0x1c02b838b0195 0x14001800b1536 0x30c01687d4800f 0x160018005000e) (w 0xac03e885f00b1 0x16c3cb814d0f22 0x1c0c0048723005a 0x143c680030002))) (q (w 0x217c060400781ce 0x53400387930156 0x47402d87a50f2e 0x1e443c6802d0f3e) (w 0x39c00280010e06 0x1980550006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h80 h88 h95 h96 h115 h120 h125
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u90 := (R u94 (R u92 (R u82 Z1325 82) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s2404612 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4124,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1038,(R (R Z2221 u111 111) u123 123),Z3545⟩,⟨Z306,(R u96 (R u92 Z1439 92) 96),Z2368,Z3814⟩,⟨Z520,(R u98 Z1827 98),(R Z2722 u61 61),Z3943⟩,⟨(R Z719 u80 80),(R Z2034 u56 56),(R u127 (R u125 Z3163 125) 127),Z4026⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4150,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u94 (R u82 Z1107 82) 94),Z2252,Z3620⟩,⟨Z336,(R u94 (R Z1551 u90 90) 94),(R u63 Z2402 63),Z3874⟩,⟨Z554,Z1881,(R u120 Z2793 120),Z3963⟩,⟨Z781,Z2059,(R u63 Z3236 63),(R Z4047 u57 57)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1179 u88 88) u95 95) u119 119),Z2274,Z3691⟩,⟨(R Z402 u88 88),(R u34 Z1720 34),(R u34 (R u18 Z2551 18) 34),Z3902⟩,⟨(R Z613 u80 80),(R u98 Z1938 98),(R u125 Z2956 125),Z3982⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2119 34),Z3325,Z4080⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1308 18),Z2330,Z3756⟩,⟨(R u65 Z447 65),(R Z1770 u51 51),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3923⟩,⟨Z647,Z1982,(R u63 Z3037 63),Z4004⟩,⟨(R u115 Z961 115),Z2166,Z3458,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4130 u57 57),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1053,Z2226,Z3561⟩,⟨Z310,(R (R Z1469 u30 30) u61 61),Z2378,Z3830⟩,⟨Z530,(R u98 Z1837 98),Z2733,Z3948⟩,⟨Z747,Z2042,(R u125 Z3175 125),Z4032⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4160,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u94 (R u82 Z1120 82) 94),Z2256,Z3637⟩,⟨Z343,(R u63 Z1571 63),Z2458,Z3881⟩,⟨Z558,Z1894,(R u63 Z2820 63),Z3968⟩,⟨Z788,(R Z2088 u57 57),(R u63 Z3244 63),Z4052⟩⟩,⟨⟨(R u1 Z200 1),Z1188,Z2283,Z3706⟩,⟨Z406,(R u98 Z1732 98),(R u98 (R u82 Z2577 82) 98),Z3907⟩,⟨Z625,(R u98 Z1949 98),Z2965,Z3986⟩,⟨(R u82 Z901 82),(R u34 Z2131 34),Z3337,Z4084⟩⟩,⟨⟨(R Z270 u2 2),Z1357,Z2335,Z3762⟩,⟨Z459,(R u115 Z1789 115),(R u120 (R u115 Z2678 115) 120),Z3928⟩,⟨Z657,Z1991,Z3092,(R Z4012 u57 57)⟩,⟨Z970,Z2174,Z3464,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4136,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1065,Z2231,Z3579⟩,⟨Z328,(R u94 Z1481 94),(R u63 Z2388 63),Z3857⟩,⟨Z542,(R u98 Z1841 98),(R Z2749 u119 119),Z3952⟩,⟨Z761,(R u120 Z2047 120),(R (R Z3200 u30 30) u61 61),Z4037⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4167,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1142,Z2261,Z3644⟩,⟨Z347,(R u34 (R u1 Z1663 1) 34),(R (R Z2482 u111 111) u128 128),Z3885⟩,⟨Z565,Z1905,(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),Z3972⟩,⟨Z830,Z2096,(R u63 Z3265 63),Z4056⟩⟩,⟨⟨(R u1 Z212 1),Z1247,(R Z2302 u61 61),Z3722⟩,⟨(R u1 Z421 1),(R u98 Z1739 98),(R u115 Z2623 115),Z3913⟩,⟨Z631,Z1961,(R Z2990 u57 57),Z3993⟩,⟨(R u82 Z912 82),(R u98 Z2148 98),Z3375,Z4090⟩⟩,⟨⟨Z288,(R u92 Z1369 92),Z2343,Z3774⟩,⟨(R (R Z509 u66 66) u90 90),Z1794,(R u120 Z2690 120),Z3932⟩,⟨Z669,(R (R Z2010 u111 111) u119 119),(R u92 Z3117 92),Z4017⟩,⟨(R u82 Z1000 82),Z2193,Z3491,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4143,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1082 18),Z2240,Z3594⟩,⟨Z332,(R u96 (R u94 Z1530 94) 96),(R u63 Z2396 63),Z3863⟩,⟨Z547,Z1867,(R Z2776 u56 56),(R Z3958 u57 57)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u120 Z2054 120),(R u125 (R u94 Z3212 94) 125),Z4041⟩⟩,⟨⟨Z159,Z1155,Z2267,Z3682⟩,⟨Z383,(R u98 (R u65 Z1689 65) 98),Z2488,Z3897⟩,⟨(R u92 Z599 92),(R u34 Z1924 34),(R u125 Z2943 125),(R Z3978 u57 57)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2112,Z3318,(R Z4062 u57 57)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1282 u90 90),(R u125 Z2312 125),Z3737⟩,⟨(R u65 Z434 65),Z1746,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3918⟩,⟨Z637,Z1968,(R Z3016 u90 90),Z3997⟩,⟨Z934,(R u98 Z2157 98),Z3437,(R Z4098 u57 57)⟩⟩,⟨⟨Z300,(R u96 (R u92 Z1426 92) 96),Z2358,Z3801⟩,⟨Z515,(R u34 Z1810 34),Z2704,Z3938⟩,⟨Z704,Z2016,(R u127 (R u125 Z3153 125) 127),Z4022⟩,⟨Z1023,Z2205,Z3539,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4125,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1046,(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨Z307,(R u92 (R Z1444 u90 90) 92),Z2369,Z3816⟩,⟨Z522,(R u98 Z1828 98),(R Z2724 u61 61),Z3944⟩,⟨Z724,Z2039,(R u127 (R u125 Z3164 125) 127),Z4027⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4151,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1108 82),Z2253,Z3632⟩,⟨Z340,(R u63 Z1566 63),Z2435,Z3875⟩,⟨Z555,Z1882,(R u120 Z2794 120),Z3964⟩,⟨Z782,Z2064,(R u63 Z3241 63),Z4048⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R Z1180 u88 88) u95 95) u119 119),Z2275,Z3697⟩,⟨(R (R Z403 u80 80) u88 88),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34),Z3904⟩,⟨Z618,(R u98 Z1942 98),(R u125 Z2957 125),Z3983⟩,⟨(R u18 Z891 18),(R u34 Z2122 34),Z3327,Z4081⟩⟩,⟨⟨(R u65 Z239 65),Z1341,Z2331,Z3758⟩,⟨(R u65 Z449 65),Z1777,Z2647,Z3924⟩,⟨Z648,Z1983,(R (R Z3042 u51 51) u57 57),Z4007⟩,⟨(R u115 Z962 115),Z2170,Z3460,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4131,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1059,Z2228,Z3572⟩,⟨Z315,(R (R Z1470 u30 30) u61 61),Z2379,Z3848⟩,⟨Z531,(R u98 Z1838 98),(R u125 Z2735 125),Z3949⟩,⟨Z748,(R u120 Z2043 120),Z3177,Z4033⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4161,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),Z2257,Z3639⟩,⟨Z344,(R u63 Z1572 63),Z2459,Z3882⟩,⟨Z559,Z1900,(R u63 Z2821 63),Z3969⟩,⟨Z790,Z2091,(R u63 Z3245 63),Z4053⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1208 u32 32) u56 56),(R Z2297 u61 61),Z3716⟩,⟨(R u1 Z411 1),(R u98 Z1735 98),(R u98 (R u82 Z2583 82) 98),Z3908⟩,⟨Z627,(R u98 Z1950 98),Z2977,Z3990⟩,⟨(R u82 Z902 82),(R u34 Z2135 34),Z3339,Z4085⟩⟩,⟨⟨Z276,(R Z1364 u28 28),Z2337,Z3763⟩,⟨Z460,Z1790,(R u120 (R u115 Z2679 115) 120),Z3929⟩,⟨Z658,(R (R Z2005 u111 111) u119 119),(R Z3093 u28 28),Z4014⟩,⟨(R u18 Z971 18),Z2180,Z3465,(R Z4111 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4138 u57 57),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1074,Z2233,Z3589⟩,⟨Z329,(R u125 (R u94 Z1482 94) 125),(R u63 Z2390 63),Z3858⟩,⟨Z543,Z1852,Z2753,Z3953⟩,⟨(R (R Z771 u80 80) u95 95),(R u120 Z2051 120),(R (R Z3201 u30 30) u61 61),Z4038⟩⟩,⟨⟨(R u65 Z130 65),Z1151,Z2262,Z3654⟩,⟨Z348,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3886⟩,⟨Z572,(R u34 Z1906 34),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z3973⟩,⟨(R u18 (R u1 Z833 1) 18),Z2102,(R u63 Z3267 63),Z4057⟩⟩,⟨⟨(R u65 Z221 65),(R Z1259 u57 57),Z2307,Z3724⟩,⟨(R u1 Z423 1),(R u98 Z1740 98),(R u115 Z2624 115),(R Z3915 u57 57)⟩,⟨Z632,Z1962,Z2992,Z3994⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u98 Z2151 98),Z3412,Z4093⟩⟩,⟨⟨Z289,(R u92 Z1375 92),Z2345,Z3793⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 Z1800 34),(R u120 Z2691 120),Z3933⟩,⟨Z671,Z2011,(R (R Z3118 u123 123) u128 128),Z4018⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2195,Z3498,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4144,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1083 18),Z2241,Z3595⟩,⟨Z333,(R u96 (R u94 Z1540 94) 96),(R u63 Z2398 63),Z3866⟩,⟨Z548,Z1868,(R u120 Z2781 120),Z3959⟩,⟨(R (R Z776 u95 95) u111 111),Z2055,(R u63 Z3233 63),Z4042⟩⟩,⟨⟨Z160,Z1167,Z2268,Z3684⟩,⟨Z386,(R u98 (R u65 Z1692 65) 98),(R (R Z2512 u51 51) u57 57),Z3899⟩,⟨(R u92 Z601 92),(R u98 Z1932 98),(R u125 Z2944 125),Z3979⟩,⟨(R u82 (R u65 Z859 65) 82),Z2114,Z3319,Z4063⟩⟩,⟨⟨(R u65 Z232 65),(R Z1286 u90 90),(R u125 Z2319 125),Z3738⟩,⟨(R u65 Z437 65),Z1751,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3919⟩,⟨Z638,Z1970,(R Z3017 u90 90),Z3998⟩,⟨(R Z940 u51 51),(R u98 Z2158 98),Z3439,Z4099⟩⟩,⟨⟨Z302,(R u96 (R u92 Z1427 92) 96),Z2359,Z3803⟩,⟨Z517,(R u34 Z1812 34),Z2710,Z3939⟩,⟨(R u94 Z705 94),Z2018,(R u127 (R u125 Z3154 125) 127),Z4023⟩,⟨Z1025,Z2211,Z3540,(R Z4121 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,Z2223,Z3559⟩,⟨Z308,Z1447,Z2370,Z3817⟩,⟨Z524,(R u98 Z1829 98),(R Z2726 u61 61),Z3945⟩,⟨Z726,(R u120 Z2040 120),(R u127 (R u125 Z3165 125) 127),Z4029⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4152,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1109 82),Z2254,Z3633⟩,⟨Z341,(R u63 Z1568 63),Z2450,Z3879⟩,⟨Z556,Z1892,(R u120 Z2795 120),Z3965⟩,⟨Z784,Z2065,(R u63 Z3242 63),Z4049⟩⟩,⟨⟨Z194,(R (R Z1181 u95 95) u119 119),Z2276,Z3703⟩,⟨(R (R Z404 u80 80) u88 88),(R u98 Z1730 98),(R u34 (R u18 Z2560 18) 34),Z3905⟩,⟨Z621,(R u98 Z1943 98),Z2958,Z3984⟩,⟨(R u18 Z894 18),(R u34 Z2125 34),Z3333,Z4082⟩⟩,⟨⟨Z249,Z1355,Z2332,Z3759⟩,⟨(R u65 Z450 65),(R u115 Z1778 115),Z2667,Z3926⟩,⟨Z653,Z1984,Z3071,Z4008⟩,⟨(R u115 Z963 115),Z2172,Z3462,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4132,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1063,Z2229,Z3575⟩,⟨Z318,(R (R Z1471 u30 30) u61 61),Z2380,Z3849⟩,⟨Z532,(R u98 Z1839 98),(R u125 Z2743 125),Z3950⟩,⟨Z749,(R u120 Z2045 120),(R Z3198 u61 61),Z4034⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4165 u57 57),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,Z2258,Z3641⟩,⟨Z345,(R u63 Z1573 63),Z2460,Z3883⟩,⟨Z562,Z1901,(R u63 Z2826 63),Z3970⟩,⟨Z792,Z2093,(R u63 Z3246 63),Z4054⟩⟩,⟨⟨(R u1 Z206 1),Z1235,(R Z2299 u61 61),Z3718⟩,⟨(R u1 Z414 1),(R u98 Z1736 98),(R u98 (R u82 Z2586 82) 98),Z3909⟩,⟨Z628,Z1958,Z2978,Z3991⟩,⟨(R u82 Z906 82),(R u34 Z2137 34),Z3341,Z4086⟩⟩,⟨⟨Z281,(R Z1366 u28 28),Z2339,Z3764⟩,⟨(R Z484 u2 2),(R u115 Z1791 115),(R u120 (R u115 Z2680 115) 120),Z3930⟩,⟨Z659,(R (R Z2008 u111 111) u119 119),(R Z3094 u28 28),Z4015⟩,⟨(R u18 Z986 18),Z2186,Z3467,Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4139,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1075,Z2235,Z3591⟩,⟨Z330,(R u96 (R u94 Z1528 94) 96),(R u63 Z2392 63),Z3860⟩,⟨Z544,Z1854,Z2761,Z3954⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2052,(R u125 Z3209 125),Z4039⟩⟩,⟨⟨Z146,Z1153,Z2265,Z3668⟩,⟨Z349,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3895⟩,⟨(R Z588 u28 28),(R u34 Z1911 34),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z3974⟩,⟨(R u18 (R u1 Z836 1) 18),Z2103,(R u63 Z3270 63),Z4058⟩⟩,⟨⟨(R u65 Z225 65),(R Z1260 u57 57),Z2309,Z3733⟩,⟨(R u1 Z424 1),(R u98 Z1742 98),(R u115 Z2630 115),Z3916⟩,⟨Z633,Z1964,Z2994,Z3995⟩,⟨Z917,(R u98 Z2152 98),Z3432,Z4094⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1393 u95 95) u123 123),Z2356,Z3794⟩,⟨Z512,(R u34 Z1801 34),Z2700,Z3935⟩,⟨(R Z694 u30 30),Z2013,(R u127 (R u125 Z3151 125) 127),Z4020⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2196,Z3524,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4147 u57 57),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1089 18),Z2242,Z3596⟩,⟨Z334,(R u96 (R u94 Z1541 94) 96),(R u63 Z2399 63),Z3868⟩,⟨Z550,Z1875,(R u120 Z2782 120),Z3960⟩,⟨Z778,(R u120 Z2056 120),(R u63 Z3234 63),Z4043⟩⟩,⟨⟨Z172,(R (R Z1176 u88 88) u95 95),Z2270,Z3686⟩,⟨(R (R Z400 u80 80) u88 88),(R u98 (R u65 Z1694 65) 98),(R u115 Z2525 115),Z3900⟩,⟨(R u92 Z607 92),(R u98 Z1936 98),Z2946,Z3980⟩,⟨(R u82 (R u65 Z862 65) 82),Z2115,Z3321,Z4064⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1296 18),(R Z2324 u111 111),Z3739⟩,⟨(R u65 Z443 65),Z1764,(R (R u115 Z2643 115) u119 119),Z3921⟩,⟨Z645,Z1974,(R u63 Z3024 63),Z4000⟩,⟨Z949,(R u98 Z2160 98),Z3452,Z4100⟩⟩,⟨⟨Z303,(R u96 (R u92 Z1437 92) 96),Z2362,Z3806⟩,⟨Z518,Z1824,Z2716,Z3940⟩,⟨(R u94 Z707 94),Z2020,(R u127 (R u125 Z3161 125) 127),Z4024⟩,⟨Z1032,(R (R Z2217 u111 111) u123 123),Z3542,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4128,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1052,Z2224,Z3560⟩,⟨Z309,Z1464,Z2376,Z3823⟩,⟨Z529,(R u98 Z1836 98),(R u125 Z2731 125),Z3947⟩,⟨Z735,Z2041,(R u127 (R u125 Z3166 125) 127),(R Z4031 u57 57)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4159 u57 57),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u94 (R u82 Z1119 82) 94),Z2255,Z3635⟩,⟨Z342,(R u63 Z1569 63),Z2456,Z3880⟩,⟨Z557,Z1893,Z2804,Z3967⟩,⟨Z786,Z2077,(R u63 Z3243 63),Z4051⟩⟩,⟨⟨(R u1 Z195 1),Z1185,Z2278,Z3704⟩,⟨(R (R Z405 u80 80) u88 88),(R u98 Z1731 98),(R u34 (R u18 Z2561 18) 34),Z3906⟩,⟨Z622,(R u98 Z1948 98),(R Z2962 u123 123),Z3985⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2126 34),Z3335,Z4083⟩⟩,⟨⟨Z262,Z1356,Z2333,Z3760⟩,⟨(R u65 Z452 65),(R u115 Z1780 115),(R (R Z2670 u51 51) u56 56),Z3927⟩,⟨Z656,Z1988,Z3074,(R Z4011 u57 57)⟩,⟨Z964,Z2173,Z3463,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4134,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1064,Z2230,Z3578⟩,⟨Z320,(R Z1473 u61 61),(R u63 Z2385 63),Z3854⟩,⟨Z539,(R u98 Z1840 98),(R u125 Z2744 125),Z3951⟩,⟨Z750,Z2046,(R (R Z3199 u30 30) u61 61),Z4036⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4166 u57 57),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1130,Z2259,Z3642⟩,⟨Z346,Z1659,Z2472,Z3884⟩,⟨Z564,Z1903,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3971⟩,⟨Z795,Z2094,(R u63 (R Z3247 u61 61) 63),Z4055⟩⟩,⟨⟨(R u1 Z211 1),Z1236,(R Z2300 u61 61),Z3719⟩,⟨(R u1 Z420 1),(R u98 Z1737 98),(R u98 (R u82 Z2587 82) 98),Z3911⟩,⟨Z630,Z1959,(R Z2989 u57 57),Z3992⟩,⟨(R u82 Z909 82),(R u98 Z2145 98),Z3372,Z4089⟩⟩,⟨⟨Z287,Z1367,Z2341,Z3773⟩,⟨Z498,(R u115 Z1792 115),(R u115 Z2682 115),Z3931⟩,⟨Z660,(R (R Z2009 u111 111) u119 119),(R Z3096 u28 28),Z4016⟩,⟨(R u92 (R u82 Z998 82) 92),Z2191,Z3488,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4140,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,Z2236,Z3593⟩,⟨Z331,(R u96 (R u94 Z1529 94) 96),(R u63 Z2394 63),Z3861⟩,⟨Z545,Z1866,Z2762,Z3956⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u120 Z2053 120),(R u125 Z3211 125),Z4040⟩⟩,⟨⟨Z158,Z1154,Z2266,Z3680⟩,⟨Z353,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3896⟩,⟨(R Z590 u28 28),(R u34 Z1916 34),(R (R u120 (R Z2911 u88 88) 120) u128 128),Z3976⟩,⟨(R u18 (R u1 Z838 1) 18),Z2106,Z3317,Z4060⟩⟩,⟨⟨(R u65 Z227 65),Z1277,(R u125 Z2310 125),Z3735⟩,⟨(R u1 Z426 1),(R u98 (R Z1745 u66 66) 98),(R u115 Z2636 115),Z3917⟩,⟨Z634,Z1965,(R Z3013 u90 90),Z3996⟩,⟨Z922,(R u98 Z2154 98),Z3434,(R Z4097 u57 57)⟩⟩,⟨⟨(R Z298 u66 66),(R u96 (R u92 Z1425 92) 96),Z2357,Z3800⟩,⟨Z513,(R u34 Z1802 34),Z2703,(R Z3937 u57 57)⟩,⟨(R Z695 u30 30),Z2015,(R u127 (R u125 Z3152 125) 127),Z4021⟩,⟨(R u82 Z1012 82),Z2200,Z3525,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4148 u57 57),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1095 18),Z2250,Z3613⟩,⟨Z335,(R u96 (R u94 Z1542 94) 96),(R u63 Z2401 63),Z3873⟩,⟨Z551,Z1880,(R u120 Z2783 120),Z3962⟩,⟨Z779,(R u120 Z2057 120),(R u63 Z3235 63),Z4045⟩⟩,⟨⟨Z186,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2273,Z3688⟩,⟨(R Z401 u80 80),(R u98 (R u65 Z1695 65) 98),Z2539,Z3901⟩,⟨(R u92 Z611 92),(R u98 Z1937 98),(R u125 Z2955 125),Z3981⟩,⟨(R u82 (R u65 Z864 65) 82),Z2117,Z3323,Z4079⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),Z2329,Z3741⟩,⟨(R u65 Z446 65),(R Z1769 u51 51),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3922⟩,⟨Z646,Z1979,(R u63 Z3025 63),Z4003⟩,⟨(R u115 Z950 115),(R u98 Z2161 98),Z3456,Z4102⟩⟩,⟨⟨Z304,(R u96 (R u92 Z1438 92) 96),Z2367,Z3813⟩,⟨Z519,(R u98 Z1826 98),(R Z2721 u61 61),Z3942⟩,⟨(R u94 Z717 94),Z2029,(R u127 (R u125 Z3162 125) 127),Z4025⟩,⟨Z1037,(R (R Z2219 u111 111) u123 123),Z3543,Z4123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
