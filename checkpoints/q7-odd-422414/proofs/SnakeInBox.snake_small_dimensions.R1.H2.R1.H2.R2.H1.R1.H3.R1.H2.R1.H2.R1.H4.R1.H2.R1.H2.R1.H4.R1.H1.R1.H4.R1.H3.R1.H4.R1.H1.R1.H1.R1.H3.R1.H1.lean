import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2559904 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1532083) (lf 15101321375) (lf 128655746220096)) (node (lf 117108525703317) (lf 103916399665309) (lf 1080994218401956012) (lf 117108525703317)) (node (lf 8117414157133615890572) (lf 1679437) (lf 3359007) (lf 8117414157133615890572)) (node (lf 102816082665643) (lf 14967005335) (lf 3506545) (lf 102816082665643))) (node (node (lf 1138699) (lf 12416606375) (lf 123709890896033) (lf 138554169589866)) (node (lf 1253401) (lf 1441187618913386528) (lf 1085498367919587536) (lf 1253401)) (node (lf 35736342749213) (lf 1504245711217672206) (lf 3522863) (lf 35736342749213)) (node (lf 4094009387) (lf 1777865) (lf 1425454) (lf 4094009387))) (node (node (lf 95118293049483) (lf 12953526425) (lf 16175145161) (lf 95118293049483)) (node (lf 87421711769747) (lf 13490512007) (lf 2007221) (lf 87421711769747)) (node (lf 123708011454621) (lf 123709085573325) (lf 3375433) (lf 123708011454621)) (node (lf 1360113478899384334) (lf 999919527894007962) (lf 131951596797976) (lf 1360113478899384334))) (node (node (lf 1543675923) (lf 103366643826858) (lf 68727060930667) (lf 1543675923)) (node (lf 8043492070650799079562) (lf 12175256455500821782538) (lf 139104597410012) (lf 8043492070650799079562)) (node (lf 1384489) (lf 5973385299) (lf 3408225) (lf 1384489)) (node (lf 62126769446957) (lf 139103322218709) (lf 128653464518686) (lf 62126769446957)))) (node (node (node (lf 9799024774) (lf 4094107701) (lf 1827023) (lf 123159127523406)) (node (lf 10671562903) (lf 139101174472885) (lf 16175194319) (lf 10671562903)) (node (lf 1288047087694561294) (lf 14832738507) (lf 3522847) (lf 1288047087694561294)) (node (lf 129205167038635) (lf 118761350283414) (lf 3252619) (lf 129205167038635))) (node (node (lf 5033287691) (lf 12349489318) (lf 1013431976714698912) (lf 5033287691)) (node (lf 119309428007049) (lf 106115490054304) (lf 1085497268139327664) (lf 119309428007049)) (node (lf 53330676293663) (lf 8191291231262545068174) (lf 3506491) (lf 53330676293663)) (node (lf 12684992683) (lf 15101272265) (lf 1785946) (lf 12684992683))) (node (node (lf 1171471) (lf 1515673) (lf 1925227) (lf 1171471)) (node (lf 102814874558611) (lf 7047159881) (lf 16443580601) (lf 102814874558611)) (node (lf 1008911880453079192) (lf 132506252353743) (lf 3457359) (lf 1008911880453079192)) (node (lf 131403519221927) (lf 53332555816989) (lf 105563585773596) (lf 131403519221927))) (node (node (lf 3422773267) (lf 1548349) (lf 13429734148749316948012) (lf 3422773267)) (node (lf 8043618172539877081226) (lf 129206509478091) (lf 1958111) (lf 8043618172539877081226)) (node (lf 12416524455) (lf 7852433429) (lf 3539297) (lf 12416524455)) (node (lf 106114751783081) (lf 139103322218653) (lf 113261375242286) (lf 106114751783081)))) (node (node (node (lf 11208351879) (lf 12685058227) (lf 53332555800657) (lf 123159932829786)) (node (lf 1253527) (lf 139100905906333) (lf 16040714415) (lf 1253527)) (node (lf 122606352326807) (lf 15906513101) (lf 3309861) (lf 122606352326807)) (node (lf 129204361715851) (lf 53332287332377) (lf 3416479) (lf 129204361715851))) (node (node (lf 13624254603) (lf 11946737814) (lf 1917155) (lf 13624254603)) (node (lf 7969822190145161576584) (lf 1679561) (lf 16376414418) (lf 7969822190145161576584)) (node (lf 53330676293657) (lf 8781650092016033906830) (lf 3473729) (lf 53330676293657)) (node (lf 11879686285) (lf 1558296054712647754) (lf 2064508) (lf 11879686285))) (node (node (lf 113811198697611) (lf 12953526425) (lf 131407411962059) (lf 113811198697611)) (node (lf 102815008776339) (lf 15638012103) (lf 16376463544) (lf 102815008776339)) (node (lf 1482921) (lf 1080978823360118984) (lf 3277139) (lf 1482921)) (node (lf 1071953480082866342) (lf 68725987057693) (lf 128653330300956) (lf 1071953480082866342))) (node (node (lf 10403111059) (lf 68723570860085) (lf 132507057873069) (lf 10403111059)) (node (lf 121506840682651) (lf 129207314800843) (lf 3350935) (lf 121506840682651)) (node (lf 12416524425) (lf 14295916693) (lf 3506539) (lf 12416524425)) (node (lf 132504104607913) (lf 8265136760400524181660) (lf 119859250413626) (lf 132504104607913)))) (node (node (node (lf 13356032135) (lf 12416622741) (lf 1585320401054597152) (lf 128657893703776)) (node (lf 10671546503) (lf 9298023808193998979228) (lf 1657386792527724592) (lf 10671546503)) (node (lf 999887088878010510) (lf 1695823) (lf 3359023) (lf 999887088878010510)) (node (lf 1053937981860438154) (lf 14564368537) (lf 3383707) (lf 1053937981860438154))) (node (node (lf 11476885643) (lf 12953526453) (lf 811079) (lf 11476885643)) (node (lf 32437539397651) (lf 1630279) (lf 2007157) (lf 32437539397651)) (node (lf 123705863954585) (lf 62127843434569) (lf 3178821) (lf 123705863954585)) (node (lf 1433647) (lf 121510733373595) (lf 105563317338136) (lf 1433647))) (node (node (lf 783713206178758790) (lf 1414163272303001626) (lf 1071986469458493610) (lf 783713206178758790)) (node (lf 120409073901723) (lf 15638143177) (lf 1711436585663037532) (lf 120409073901723)) (node (lf 11745435815) (lf 1745107) (lf 3490139) (lf 11745435815)) (node (lf 1450033) (lf 139103053766869) (lf 105563719991326) (lf 1450033))) (node (node (lf 14161240211) (lf 68723839311901) (lf 139104396091597) (lf 14161240211)) (node (lf 8117288054694580748428) (lf 981897982156300426) (lf 3383707) (lf 8117288054694580748428)) (node (lf 58827831877675) (lf 14967054547) (lf 3375473) (lf 58827831877675)) (node (lf 12550840499) (lf 9298167940976408625308) (lf 138550948364346) (lf 12550840499))))) (node (node (node (node (lf 1138823) (lf 1466515) (lf 1827035) (lf 131954281152576)) (node (lf 954862087250813074) (lf 103916399599773) (lf 1135037413930401964) (lf 954862087250813074)) (node (lf 1302559) (lf 5436448781) (lf 3408159) (lf 1302559)) (node (lf 96218878664843) (lf 14161600663) (lf 3539313) (lf 96218878664843))) (node (node (lf 1006739467) (lf 12416606359) (lf 123709622460577) (lf 138554572243056)) (node (lf 48932092846103) (lf 1441187618644951072) (lf 1085498367919587504) (lf 48932092846103)) (node (lf 53328528793629) (lf 131405532717255) (lf 3162419) (lf 53328528793629)) (node (lf 3288702989) (lf 14564270233) (lf 1523770) (lf 3288702989))) (node (node (lf 112710479093899) (lf 1581241) (lf 16175145129) (lf 112710479093899)) (node (lf 87421711769739) (lf 13893165191) (lf 16980549845) (lf 87421711769739)) (node (lf 864779649745649816) (lf 132505178595533) (lf 3162443) (lf 864779649745649816)) (node (lf 1360112928808026126) (lf 1810525) (lf 138548666662936) (lf 1360112928808026126))) (node (node (lf 1812127763) (lf 103366643826842) (lf 68726792478797) (lf 1812127763)) (node (lf 8043618172539944263826) (lf 12175328513094859710474) (lf 139104597409980) (lf 8043618172539944263826)) (node (lf 3825541159) (lf 7852433491) (lf 3473761) (lf 3825541159)) (node (lf 62126769446953) (lf 123709890928797) (lf 131951999451166) (lf 62126769446953)))) (node (node (node (lf 1543626759) (lf 3825639445) (lf 1826975) (lf 128656685744206)) (node (lf 10671562903) (lf 106115557073053) (lf 16175194287) (lf 10671562903)) (node (lf 1288046537603203086) (lf 15906480331) (lf 3178789) (lf 1288046537603203086)) (node (lf 129204227498123) (lf 122060287819926) (lf 3187075) (lf 129204227498123))) (node (node (lf 2885902347) (lf 12349489302) (lf 1013431976446263456) (lf 2885902347)) (node (lf 7969714099905612644488) (lf 106115489988768) (lf 16443531475) (lf 7969714099905612644488)) (node (lf 35736342732825) (lf 8781587041621250719886) (lf 3522875) (lf 35736342732825)) (node (lf 11611234445) (lf 123709622395033) (lf 1835104) (lf 11611234445))) (node (node (lf 43433863667727) (lf 12953526453) (lf 1630362445917470794) (lf 43433863667727)) (node (lf 102814874558603) (lf 99135754527527676485877768) (lf 16443449529) (lf 102814874558603)) (node (lf 1008911880453062808) (lf 132506252353741) (lf 3490127) (lf 1008911880453062808)) (node (lf 96218744414351) (lf 68725718605853) (lf 113260167282716) (lf 96218744414351))) (node (node (lf 5570453523) (lf 35738222026805) (lf 13429788191944845393964) (lf 5570453523)) (node (lf 85837127663781805736280084) (lf 113813212455051) (lf 1949918) (lf 85837127663781805736280084)) (node (lf 15637749927) (lf 14564368595) (lf 3359083) (lf 15637749927)) (node (lf 132503030849705) (lf 139103053717661) (lf 119858445107246) (lf 132503030849705)))) (node (node (node (lf 13355835527) (lf 12148170901) (lf 1585320401323098192) (lf 128657491050586)) (node (lf 10671546515) (lf 7084401006900703232156) (lf 1080995317913600174) (lf 10671546515)) (node (lf 122606352326799) (lf 15906611405) (lf 3326245) (lf 122606352326799)) (node (lf 129205167022219) (lf 53332287234073) (lf 3473789) (lf 129205167022219))) (node (node (lf 10403045515) (lf 1515577) (lf 860259) (lf 10403045515)) (node (lf 1269787) (lf 1745097) (lf 16376414386) (lf 1269787)) (node (lf 88521357631641) (lf 1712209) (lf 3506497) (lf 88521357631641)) (node (lf 15906250925) (lf 1558296054712647706) (lf 85772107743256) (lf 15906250925))) (node (node (lf 96217938911367) (lf 1531963) (lf 131407411962027) (lf 96217938911367)) (node (lf 120407194820755) (lf 14564335817) (lf 16376332472) (lf 120407194820755)) (node (lf 1482925) (lf 1080987069898653896) (lf 3359067) (lf 1482925)) (node (lf 1071953480082866318) (lf 123709890978005) (lf 131951865233436) (lf 1071953480082866318))) (node (node (lf 12013723795) (lf 68723570860061) (lf 139104127639757) (lf 12013723795)) (node (lf 121508719730843) (lf 120410416439435) (lf 3482023) (lf 121508719730843)) (node (lf 15637881001) (lf 14832836821) (lf 3178861) (lf 15637881001)) (node (lf 1080961229026328744) (lf 9298167940976811344028) (lf 123157785346106) (lf 1080961229026328744)))) (node (node (node (lf 7305658333200028598407) (lf 16443187381) (lf 12986944727638820388896) (lf 131956428636256)) (node (lf 10671546503) (lf 1581121) (lf 1657386792259289136) (lf 10671546503)) (node (lf 999886538786652302) (lf 1504246261309063238) (lf 3408175) (lf 999886538786652302)) (node (lf 1053944578930204810) (lf 15101272265) (lf 1245208) (lf 1053944578930204810))) (node (node (lf 13624369291) (lf 12416622745) (lf 581671) (lf 13624369291)) (node (lf 32437539397643) (lf 5302198343) (lf 204517015191604) (lf 32437539397643)) (node (lf 123708011454623) (lf 62128917192783) (lf 3227973) (lf 123708011454623)) (node (lf 26941189349391) (lf 999920078253867210) (lf 113259898847256) (lf 26941189349391))) (node (node (lf 927837190347636870) (lf 1414163272302936090) (lf 1062978719843958954) (lf 927837190347636870)) (node (lf 120409073868947) (lf 15638012041) (lf 1711436585663037500) (lf 120409073868947)) (node (lf 11342766215) (lf 1794259) (lf 3539291) (lf 11342766215)) (node (lf 35737416622125) (lf 121510733455517) (lf 113260301500446) (lf 35737416622125))) (node (node (lf 14161436819) (lf 106115557187765) (lf 139104396091565) (lf 14161436819)) (node (lf 8117414157133615939732) (lf 1053955576194228362) (lf 3375389) (lf 8117414157133615939732)) (node (lf 58827831894059) (lf 14564352199) (lf 3408241) (lf 58827831894059)) (node (lf 1482931) (lf 15101321435) (lf 113262583201856) (lf 1482931))))) (node (node (node (node (lf 1204359) (lf 12550824083) (lf 14967070927) (lf 138551351017536)) (node (lf 954862087519248530) (lf 139100906021037) (lf 1135039063399170220) (lf 954862087519248530)) (node (lf 1288047087694594070) (lf 7315628109) (lf 3473695) (lf 1288047087694594070)) (node (lf 129204361732267) (lf 122060287918278) (lf 3309941) (lf 129204361732267))) (node (node (lf 1812062219) (lf 12416508055) (lf 1013431976714764496) (lf 1812062219)) (node (lf 31337759285257) (lf 106115557105825) (lf 1085498367919390896) (lf 31337759285257)) (node (lf 35736342749209) (lf 131405532684431) (lf 3359035) (lf 35736342749209)) (node (lf 7315267629) (lf 1777817) (lf 1572928) (lf 7315267629))) (node (node (lf 112711552966797) (lf 12416524441) (lf 132506789159081) (lf 112711552966797)) (node (lf 102815008792731) (lf 113263121064070) (lf 16980549813) (lf 102815008792731)) (node (lf 1008894837821505688) (lf 123709085573321) (lf 3359055) (lf 1008894837821505688)) (node (lf 97318524510375) (lf 53332555817037) (lf 86871887822876) (lf 97318524510375))) (node (node (lf 3422740499) (lf 103366643761306) (lf 68726792478765) (lf 3422740499)) (node (lf 8043618172539944263818) (lf 12175328519691929477130) (lf 139104597278908) (lf 8043618172539944263818)) (node (lf 3825606697) (lf 7852466261) (lf 3490145) (lf 3825606697)) (node (lf 106114751783085) (lf 139103322218701) (lf 138549069316126) (lf 106114751783085)))) (node (node (node (lf 2617434119) (lf 7852204085) (lf 14966972575) (lf 131955220676686)) (node (lf 10268893319) (lf 139101174472877) (lf 16040943823) (lf 10268893319)) (node (lf 88521357615255) (lf 13758980237) (lf 3227941) (lf 88521357615255)) (node (lf 102816082649227) (lf 122059885166742) (lf 3375485) (lf 102816082649227))) (node (node (lf 9597722763) (lf 101167016493206) (lf 1013430876934635680) (lf 9597722763)) (node (lf 7969822190145161576596) (lf 106115221553312) (lf 16443531443) (lf 7969822190145161576596)) (node (lf 53328528777241) (lf 8781650092566125297806) (lf 3375425) (lf 53328528777241)) (node (lf 15906218155) (lf 15101272217) (lf 1917034) (lf 15906218155))) (node (node (lf 96217938911371) (lf 12416622745) (lf 1630362445917274154) (lf 96217938911371)) (node (lf 120407060603019) (lf 14027399367) (lf 15638143161) (lf 120407060603019)) (node (lf 160532187676712) (lf 132506252353737) (lf 3539279) (lf 160532187676712)) (node (lf 131403384971431) (lf 68725987057749) (lf 119857237147676) (lf 131403384971431))) (node (node (lf 10134659219) (lf 35738222026781) (lf 139104396091627) (lf 10134659219)) (node (lf 85837127663781805736280076) (lf 129207314784459) (lf 3162371) (lf 85837127663781805736280076)) (node (lf 12416589993) (lf 14832804051) (lf 3391851) (lf 12416589993)) (node (lf 132504104607919) (lf 139103053652125) (lf 105565599039546) (lf 132504104607919)))) (node (node (node (lf 11208417415) (lf 16443154611) (lf 1585320401323098144) (lf 131956025983066)) (node (lf 10671546515) (lf 9298023808194401697964) (lf 1657386792527921232) (lf 10671546515)) (node (lf 999887088878043286) (lf 15906480269) (lf 3162411) (lf 999887088878043286)) (node (lf 837765199746654346) (lf 15101272277) (lf 3506557) (lf 837765199746654346))) (node (node (lf 11476787339) (lf 35737953542169) (lf 860231) (lf 11476787339)) (node (lf 32437673631771) (lf 1745101) (lf 16376283314) (lf 32437673631771)) (node (lf 106113677910173) (lf 53331750412365) (lf 3522881) (lf 106113677910173)) (node (lf 12684992653) (lf 1558296054712582170) (lf 86871619387416) (lf 12684992653))) (node (node (lf 113810124955783) (lf 33539064422427) (lf 1071986469458690250) (lf 113810124955783)) (node (lf 102815008776331) (lf 15638077641) (lf 15571026104) (lf 102815008776331)) (node (lf 12081004712) (lf 1728595) (lf 3391835) (lf 12081004712)) (node (lf 1071953480082833550) (lf 123709890977997) (lf 138548935098396) (lf 1071953480082833550))) (node (node (lf 14161207443) (lf 68723839311925) (lf 139104127639725) (lf 14161207443)) (node (lf 103914654638221) (lf 129206509461643) (lf 3514795) (lf 103914654638221)) (node (lf 8560118009301034123400) (lf 16443449557) (lf 3244397) (lf 8560118009301034123400)) (node (lf 1466419) (lf 9298167940976811278492) (lf 128655343566906) (lf 1466419)))) (node (node (node (lf 109961364447366) (lf 12685058197) (lf 123710025212121) (lf 138553498501216)) (node (lf 1302679) (lf 1441187618913452080) (lf 132507192074449) (lf 1302679)) (node (lf 1318945) (lf 1504246261309063182) (lf 3457327) (lf 1318945)) (node (lf 1417261) (lf 1843417) (lf 1277980) (lf 1417261))) (node (node (lf 13624500363) (lf 1515701) (lf 1908841) (lf 13624500363)) (node (lf 50031738724379) (lf 5302181895) (lf 2072821) (lf 50031738724379)) (node (lf 106113677893785) (lf 62128917192781) (lf 3293509) (lf 106113677893785)) (node (lf 1360113478899417126) (lf 999920078253867162) (lf 119856968712216) (lf 1360113478899417126))) (node (node (lf 927837191354310794) (lf 1414162721943142426) (lf 1071985919098699946) (lf 927837191354310794)) (node (lf 120409073868939) (lf 1663051) (lf 1711436585662906428) (lf 120409073868939)) (node (lf 11745419399) (lf 1728659) (lf 3318163) (lf 11745419399)) (node (lf 35737416622121) (lf 139103053766861) (lf 119857371365406) (lf 35737416622121))) (node (node (lf 29139004497941) (lf 106115557187757) (lf 132507057627309) (lf 29139004497941)) (node (lf 8117414157133615939724) (lf 1053962173263995018) (lf 3490077) (lf 8117414157133615939724)) (node (lf 10994736874783114616842) (lf 14564352151) (lf 3457393) (lf 10994736874783114616842)) (node (lf 12550840499) (lf 1843423) (lf 119859653066816) (lf 12550840499))))) (node (node (node (node (lf 1204363) (lf 3825639475) (lf 14967070879) (lf 119860592590926)) (node (lf 1237015) (lf 106115557138589) (lf 16175194347) (lf 1237015)) (node (lf 1288047087694594062) (lf 14027432139) (lf 3490079) (lf 1288047087694594062)) (node (lf 102815948431499) (lf 122060287918230) (lf 3342709) (lf 102815948431499))) (node (node (lf 2885804043) (lf 12013854871) (lf 1013431976714764448) (lf 2885804043)) (node (lf 119307817394327) (lf 106115490054320) (lf 1085498367650955440) (lf 119307817394327)) (node (lf 53328528793625) (lf 8781650092566125297862) (lf 3391803) (lf 53328528793625)) (node (lf 11879686315) (lf 123709622493337) (lf 1687630) (lf 11879686315))) (node (node (lf 112161729912970) (lf 1515689) (lf 131957033337000) (lf 112161729912970)) (node (lf 120407194837147) (lf 5973352521) (lf 16443580633) (lf 120407194837147)) (node (lf 1008911880453079196) (lf 132505178595529) (lf 3408207) (lf 1008911880453079196)) (node (lf 97318524477583) (lf 68725987057755) (lf 102265050841116) (lf 97318524477583))) (node (node (lf 5570224147) (lf 102816283967642) (lf 68727060930605) (lf 5570224147)) (node (lf 8043618171440365453450) (lf 120410416455883) (lf 139104060407996) (lf 8043618171440365453450)) (node (lf 11879653543) (lf 5973385237) (lf 3514795) (lf 11879653543)) (node (lf 132503030849709) (lf 123709890863261) (lf 105564793733166) (lf 132503030849709)))) (node (node (node (lf 10134610055) (lf 12416622771) (lf 1843297) (lf 138552290541646)) (node (lf 10268893319) (lf 139101174472861) (lf 16040943791) (lf 10268893319)) (node (lf 88521357582479) (lf 14832771277) (lf 3260709) (lf 88521357582479)) (node (lf 129205167055019) (lf 1777753) (lf 3391869) (lf 129205167055019))) (node (node (lf 10403029131) (lf 12349390998) (lf 1859683) (lf 10403029131)) (node (lf 7969822186296669536392) (lf 178126521466952) (lf 16443400371) (lf 7969822186296669536392)) (node (lf 53330676293661) (lf 8781650092566125265038) (lf 3408193) (lf 53330676293661)) (node (lf 12685025453) (lf 1794139) (lf 1966192) (lf 12685025453))) (node (node (lf 113810124955787) (lf 12953526441) (lf 1630361895557480490) (lf 113810124955787)) (node (lf 120409073885339) (lf 14564270279) (lf 16376463576) (lf 120409073885339)) (node (lf 1417385) (lf 1008921229322191048) (lf 3162451) (lf 1417385)) (node (lf 792729753094504590) (lf 68725987057741) (lf 123155772080156) (lf 792729753094504590))) (node (node (lf 12013707411) (lf 68723839311931) (lf 132507057873101) (lf 12013707411)) (node (lf 103914654638235) (lf 120410282221707) (lf 3187075) (lf 103914654638235)) (node (lf 15637815465) (lf 16443416787) (lf 3457387) (lf 15637815465)) (node (lf 132504104607917) (lf 9298167940976811344076) (lf 113262180548666) (lf 132504104607917)))) (node (node (node (lf 13355901063) (lf 12685090997) (lf 1585320401323032608) (lf 138553095848026)) (node (lf 1237139) (lf 9298010295745849426076) (lf 1657386792527921200) (lf 1237139)) (node (lf 999887088878043278) (lf 8707854109071898132620) (lf 3244331) (lf 999887088878043278)) (node (lf 1053944579064430763) (lf 1777877) (lf 3539325) (lf 1053944579064430763))) (node (node (lf 13624270987) (lf 35737953443865) (lf 860199) (lf 13624270987)) (node (lf 50029859676187) (lf 14228750536) (lf 15168323762) (lf 50029859676187)) (node (lf 123705863954589) (lf 53331750412361) (lf 3547567) (lf 123705863954589)) (node (lf 15906349229) (lf 1558295504352788506) (lf 102264782405656) (lf 15906349229))) (node (node (lf 113811198697607) (lf 1414163272303001642) (lf 1071986469458690218) (lf 113811198697607)) (node (lf 120407194820747) (lf 14027399305) (lf 2072701) (lf 120407194820747)) (node (lf 1368103) (lf 185823102918674) (lf 3473755) (lf 1368103)) (node (lf 1071952929991475342) (lf 123709890977949) (lf 102265185058846) (lf 1071952929991475342))) (node (node (lf 12013756563) (lf 68723839311917) (lf 130307900154029) (lf 12013756563)) (node (lf 121508719763613) (lf 129207314768011) (lf 3547567) (lf 121508719763613)) (node (lf 1400875) (lf 16443482325) (lf 3285391) (lf 1400875)) (node (lf 168228769128466) (lf 9298154428528259072156) (lf 131953878499386) (lf 168228769128466)))) (node (node (node (lf 109962438312073) (lf 16443220149) (lf 123710025113761) (lf 131957099724906)) (node (lf 1237127) (lf 1441187618913452064) (lf 132507057856689) (lf 1237127)) (node (lf 18144022470681) (lf 1504246261309030414) (lf 3506479) (lf 18144022470681)) (node (lf 3288703019) (lf 15101272217) (lf 1294366) (lf 3288703019))) (node (node (lf 7453250302387237781643) (lf 12953526441) (lf 7584161865) (lf 7453250302387237781643)) (node (lf 50031738740763) (lf 13893181639) (lf 2007253) (lf 50031738740763)) (node (lf 123705863938201) (lf 62128917192777) (lf 3342661) (lf 123705863938201)) (node (lf 1360113478899417102) (lf 999920078253801626) (lf 123155503644696) (lf 1360113478899417102))) (node (node (lf 927837191354310790) (lf 103916399648939) (lf 1941613) (lf 927837191354310790)) (node (lf 6862900449933387776138) (lf 58829979639883) (lf 1711436585126035516) (lf 6862900449933387776138)) (node (lf 95668787273862) (lf 14698569875) (lf 3375457) (lf 95668787273862)) (node (lf 62126769446959) (lf 121510733389981) (lf 123155906297886) (lf 62126769446959))) (node (node (lf 46731190542357) (lf 106115557187741) (lf 139104127393965) (lf 46731190542357)) (node (lf 8117414155484147122316) (lf 1053962173398212746) (lf 3522845) (lf 8117414155484147122316)) (node (lf 10994736881380184383498) (lf 14967054487) (lf 3482023) (lf 10994736881380184383498)) (node (lf 12550824083) (lf 15101321423) (lf 123158187999296) (lf 12550824083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18962d081df0b49 0xada313c33b0635 0xb34196462985a6 0x1664280462b8662) (w 0x14b2317c52d0c5b 0x2fc08246318b32 0x18d60c980088c67 0x98a29ac4f70a69)) (q (w 0x2fc2f946378166 0xe8e1d182b68c73 0x157a31dc5990a31 0x18fe084863d8c5a) (w 0x1462292c5990a49 0x8cc11546318c62 0x190e18386288c83 0x13dc2844645865e))) (q (q (w 0x14ec2c485748a13 0xa8a29dc2af08d6 0x15fc282464783be 0x9b42e946498a3a) (w 0x1936043822a8c97 0x41a327c08f0715 0x194e0948651817e 0x16aa322c6450661)) (q (w 0x81400446558252 0x142c2c58522840b 0x46a0fbc14d03ee 0xb4c1c54523813a) (w 0xdc22c4657859a 0x6140f3847103a6 0x196e32481068cb3 0xa7c08382690c6d)))) (q (q (q (w 0x13e4279852d0a0a 0x138a28cc5190a3a 0x14b231bc1a9035a 0x11b4250465d8a4a) (w 0x10a41b586428cbf 0xfec1df83bd084e 0x19861d284d48c87 0x1582331c4bd0969)) (q (w 0x105c332c58f0b22 0x19a604581188ccf 0x1592335c4f90b19 0x19be299866d8ace) (w 0x15fc2a44671882e 0x19ce0f882ac8a93 0x152a33ac34d0855 0x152e18f851f0ace))) (q (q (w 0x140233bc28902a9 0x18f420b45018cd6 0x163c2c8852e8cd7 0x32406580088cf3) (w 0x19f62cc85528cf7 0x13d4294467f8abe 0x149e2c885268d03 0x1a042ac46838a06)) (q (w 0x1a1633e858c8d03 0xaa415681af052d 0xf941f082b68d0f 0xe8e1cc83a287c3) (w 0x14721f2c35b0709 0x14c40e0851d89e6 0x39400380e28d13 0x17ec24885e681c7))))) (q (q (q (q (w 0x179e1a082b681cb 0x34e06980d70011 0x1482345c1f504b1 0x794155452189ee) (w 0x1a3e1ee82b68d1b 0x141a2c7c5910b1d 0xe9426944f589ea 0x1a460b581548a0f)) (q (w 0x552349c04f022d 0x14e4157469583ca 0x53427885128d2f 0xabc105853f09e3) (w 0x144e02681168417 0x1a5234cc4bd09a5 0x69c130469583d2 0x1a4234dc27d054e))) (q (q (w 0x1a4626984d50982 0x1a76131803904c1 0x157a34fc03504cd 0x19bc15046a18c76) (w 0x1a960c680088d47 0x1a9e06a80d10011 0x1162354c04d0235 0x7b415346ab831e)) (q (w 0x1abe25e84b28d5b 0x13aa358c6890541 0x16642a246b387fe 0xc7c35ac55f0a8b) (w 0x16442aa46b7882e 0x1aee25e84ce8d73 0xaaa35ec5490a09 0xbcc1dd46bf83de)))) (q (q (q (w 0x9bc13685d48d83 0x84e10980848d87 0x1b162e780b70c21 0x1b1e0e086490211) (w 0x1b2613d81f904c1 0x1b2e16982d9094d 0xcc4169830706a5 0x13cc2be4353865e)) (q (w 0x18741e586108d9b 0x6dc22c46cf8b9e 0x16642b546d18352 0x9cc0bd825a8ad7) (w 0x128c18884828b33 0x4cc08a4311894e 0x19e414f41338116 0x1b560d381548da7))) (q (q (w 0xa7c36bc65d04b1 0x99c0d481988db3 0x162c27646db84c6 0x534000850b0dbb) (w 0x13bc27680008dbf 0x264049800889db 0x15ee2c7857a89df 0x66a370c1a90335)) (q (w 0x1b8e0eb81d5034e 0x552372c0f70295 0x197412d46e78502 0x1ba614b82a68cbb) (w 0xd1c15b46eb83e2 0x1bb60388008868f 0x163227bc4f70a55 0x15408c452b8a4a)))))) (q (q (q (q (q (w 0xe401d845c8ddf 0x129416a834e8de3 0xdc22e46f38946 0x13cc2984037806a) (w 0x59c0af44f38afa 0x1bd602980088afb 0xf661dd83d90d1d 0x74a347c57f0add)) (q (w 0x113237bc1a9035e 0x16442b646f982f6 0x14e42c5854e8adb 0x150e2c585428a9f) (w 0xb8615782e10a72 0x16ba37dc3490849 0x18942d746fd83be 0x1c0623084de8dff))) (q (q (w 0xe1c381c2cf0589 0xafc1c54705871a 0xd6c1e047078736 0x1c2e23084988e13) (w 0x1722386c3d5056d 0x641c6470f84e6 0xdcc15b4711802a 0x1c5617382b68e27)) (q (w 0xe6e1ca839b056d 0xe3238bc1af0525 0x1e407347198586 0x1c760bd85ec8e37) (w 0x1c3238fc36d056d 0x5cc22343d387a6 0x1352386c4cf09a6 0xd142f3472182de)))) (q (q (q (w 0x8ac0b4815e868b 0xaaa391c2310bcf 0x137a392c2ad042e 0x14e227cc4f90b1a) (w 0x615780010dba 0x12cc29cc48f0861 0x1c9e1a682b68dbb 0x109a394c2010461)) (q (w 0x99a395c42b061e 0x6bc154472d8402 0x1a54156472f855a 0x1bfc24485a68e63) (w 0x1a8e35184148e67 0xfce1f982b507e9 0x5521fac5670b01 0xd6c1c3458182d2))) (q (q (w 0xe8e1d1864e8e6b 0xa82327c3770961 0x5cc26946d78dae 0xb3c1c34173899e) (w 0x27c0044737871a 0xc241de4739812e 0x80425b473b8782 0x16462c885028e7b)) (q (w 0xe1a39fc68304b5 0xec17d4741873a 0x55217dc3bd0776 0x9e414f4743836e) (w 0x120e18984828e8b 0x154a3a3c0d904c5 0x104a27cc3b109f2 0x154e19d831d0d6a))))) (q (q (q (q (w 0xaa23a4c4610895 0x16442aa474b827a 0x2fc1da86330aab 0xeac1d382b68b23) (w 0x1c9e1a587268757 0x1d3616f80b70769 0x129c25081b30905 0x15bc2bf85568907)) (q (w 0x15fe0c181548adf 0x41231ec63d0831 0xf1c1da474f816a 0xec019832c8ea3) (w 0xfd61fa85648ea7 0x5522b2c2010965 0x18f40824755849e 0x1d5e19d84948c7b))) (q (q (w 0x10523acc1930e59 0x6b40ca475b8ac2 0x1d7e16283888ebb 0x14fc15747618e72) (w 0x1d8e33c84de8a7f 0x1d961c28017070d 0x1d9e1968013064d 0x1da63b282c50709)) (q (w 0x1c323b5c33b0931 0xe74212476d873a 0x8ac00a815e8edf 0x91c0aa47718452) (w 0x1dd60b6822e8ee7 0x8aa3bbc23f0451 0x7ec259477980ea 0x12f4270477b8982)))) (q (q (q (w 0x1dfe265822a8efb 0x111a3c0c0bf04b9 0xf541dd478382de 0x5ac223478585da) (w 0x1e2625c84dc8f0f 0x1e2e26081fb0969 0xb923c6c0bf0769 0x14f415740298052)) (q (w 0xbb617683ba85cb 0x1caa29ec711045d 0x161425d47118276 0x1e3e1ce87688b0b) (w 0xaba3c8c44302a9 0x159c2ac42af8a9e 0xd4615a83508a9f 0xbe22acc3950ed1))) (q (q (w 0x1e4e22b8455007a 0x6523cac1ef02a9 0x1bea12fc25f0352 0x1cc00446fb87fe) (w 0x45401981188f2f 0x54114479989d2 0x90c269479b8456 0x1be03782128f3b)) (q (w 0x1bfa109c4030e11 0x100438846ff8536 0x1c461fe876e8e13 0x1c62360c4050d81) (w 0xff438347198812 0x1cce14d87328e0f 0x53232cc48b0cb1 0x14340a6450b8a16))))))) (q (q (q (q (q (q (w 0x143e287814c8a1b 0xb2a0a6c5110299 0x159c27e42cb8a82 0x13fe29b84fe89fb) (w 0x1432288c58b0a29 0x15dc287450d8b12 0xb962ae82e48a1f 0x136a28ac6b90a8d)) (q (w 0x44118452b8a56 0x150618984a48a6f 0x1c8a2a3c0390331 0x11322aec00500ea) (w 0x7c40aa425584aa 0x15de1b6864e8acf 0x1626259836f096d 0x13c22c5c6bd020d))) (q (q (w 0x354004427784ee 0x137c34283b48c9f 0x1dbe13983cb017a 0x12da3cfc3cb0e99) (w 0x87404147a1885e 0x45407c80fd00da 0x3f601a819880db 0x7d410ec3550969)) (q (w 0x1e9600280e68f47 0x1e860fa83550f41 0x1e9e10180930455 0x8a2320c1f50c81) (w 0xc1c1dd47a982ce 0xf541fd871106b6 0x1eae2c784dc87ab 0x1eb62c6845f09b1)))) (q (q (q (w 0xeca3d7c535053d 0x140426c47b18d0a 0x1ece33c84dc8a03 0x13e623082df09f1) (w 0x13723aac24b0ea9 0x18bc14f47b18f62 0x1ede0d684848f6b 0x19a2326c1f50c99)) (q (w 0xa1c0aa41398272 0xaa40d781f28cd3 0x118424a47b9855a 0x1ef624684ea8f77) (w 0x4123dfc21702a9 0xd541c347c18166 0x2dc1e583b28f87 0x1ee03d855c8f8b))) (q (q (w 0xe322aec2410e95 0xabc1ab47c78026 0x1f2619b8335055f 0x104a3e5c2df0761) (w 0x22c1c347cd8cda 0xfb415b47cf8816 0x4c414f43eb87d6 0x11a62ba84688fa3)) (q (w 0x130e26183590961 0x223e9c1fb02a9 0xa418d47d580ea 0x121c32f4029863e) (w 0x1f5e33284148cbf 0x33410947d989ba 0x1f7610a81548fb7 0x412037c06f015d))))) (q (q (q (q (w 0x32c13240af8cd6 0x1f7e39384288cd7 0x109a3f0c26909b9 0x1f8e1fe87df072a) (w 0x8a22c0c2170b01 0x13c42c347e58402 0xf7c1ed82b68b0f 0x117418987b687b7)) (q (w 0x145c0be47b788aa 0xb041c5417d8a1a 0x1f9e12182a68a2f 0x9cc20b866509bd) (w 0x11e427047e987a2 0x1fae1c784d289c3 0xada3f6c441056d 0x13aa3f7c3a1072e))) (q (q (w 0x94415647f1890e 0xdcc187862884a3 0x1fce137829e8c53 0x13423fac26f0541) (w 0x8c23fbc4c5047a 0x8f426947f983fe 0x1ff612384d48ff7 0x1a8a3ffc4c502a9)) (q (w 0x7e40aa480184de 0x201633f83b49007 0x1fea403c77f0965 0x5cc0aa47fb8982) (w 0x1b4e36984dc9013 0x202e189830b0775 0x19a21eec3dd0ef9 0x15c23a5c74b0516)))) (q (q (q (w 0x202c3f745718cda 0x98a406c35b0806 0xcec3dd480f8402 0x1fbc40683dc8f77) (w 0x203613e82a687bb 0xada408c2010ee1 0xdbc15b481388de 0x1a5c2a182e286df)) (q (w 0x1a5e23a84e285c7 0xab2196c0350659 0xa3433b4815828a 0x205e15983f08cef) (w 0x20660f081e309e1 0x7da40dc0b3020d 0x374004481d840e 0x90c15440db81b6))) (q (q (w 0x16161728584903f 0x12ea410c3090e25 0x25c1c344bb8b0e 0x12fc258458786ba) (w 0xba4193482386b2 0xd1e1a1834685d3 0x1c7a412c35d070d 0x7d4259471f8612)) (q (w 0x20a61fa8418904f 0x11a415c3f50935 0x11e07c80fb036a 0x452102c20504c5) (w 0x1a0412d482d8126 0xafe15f8384905f 0xf82418c377056d 0xea621584290752)))))) (q (q (q (q (q (w 0xe6a419c47b0ea9 0x6cc27148358682 0x20e613d8154906f 0x1f5241dc0bd0765) (w 0xb0c1c547d5802a 0x20061e38800907b 0x68c18183670415 0x68e07680eb02ca)) (q (w 0x82e1e386710fe9 0x19121b3c27309bd 0x1c64161838b06d6 0x19c63b187f48c8b) (w 0x13723b1c19304cd 0x83613a829f041a 0x20fe137865d0fe9 0x21061f383e3056d))) (q (q (w 0x9ae1358235053d 0x5360ed81dd0299 0x210e1ba836b0961 0x201605f88050825) (w 0x7da422c1e703a5 0x19fc1d841f780d6 0xc2c17c4847882a 0xaa2424c45d08ae)) (q (w 0x13042594287850e 0x4c1c5484b83fa 0x157c20a484d8232 0x214605b8106909f) (w 0x7e0548171003d 0xe2a054c6ed070d 0xa820b8c3850faa 0xd6c25b465d8cba)))) (q (q (q (w 0x12c410a84b68ddb 0x68436f47d586b6 0x214e3de86188dbf 0xb0c38c836b0715) (w 0x11743ae845486d7 0x1c2c1fa841a8ebb 0x138c18983f08837 0x1444285485589ca)) (q (w 0x18c631881bc90af 0x216616c82d10715 0xe341c380130e05 0x216e0db84848e07) (w 0x46a42ec6c30b45 0x2643cb485f89de 0x12ca430c22f0452 0x122427548638862))) (q (q (w 0x53c0b386e890cb 0x2640af81510dd3 0xd12433c22b0452 0x21a6213842b07c6) (w 0x204a23fc47f09cd 0x12f42b248138d96 0x115c185845c90d7 0x169c025859e90db)) (q (w 0x21c613c85ce90df 0x172a439c6cd092d 0x21d62f785db016a 0x17dc2f180b50ba5) (w 0x10ac07883f690ef 0x77c2fd4879884a 0x21ee24a84970676 0x21b422b885b04c9))))) (q (q (q (q (w 0x17ec02585d890b7 0x21fe06c826690fb 0x1bba37ac04d0de9 0x6040aa46ef881a) (w 0x57404682309103 0x99c0d48262811b 0x221610b82609107 0x221e0eb81850dc5)) (q (w 0x1752442c20f1109 0x1682444c3c70792 0x1c9c25341818302 0x6c1d0801e9117) (w 0x132c258401b8716 0xf242e3401f870e 0xb7c18d488d8be6 0x306060882c8637))) (q (q (w 0x20b2447c35d0e09 0x552416c40b01a2 0x14c08d48918506 0x8c2449c40b0136) (w 0x123c424489582ba 0x26c009811a912f 0xf4430b48998816 0x10c2444c8890b9a)) (q (w 0x1cac1fb489b890e 0x5b436a489d884e 0x227e25e84e282db 0x225a240c3130901) (w 0x12e410e418f831e 0xac415983f6843b 0x1b3e44486ce912f 0x1782444c24f0559)))) (q (q (q (w 0x120427248a188c2 0x540ea448189c6 0x8a43cb84e9001e 0x79c0aa4797845e) (w 0xb643c348a383d6 0x229e26884d3114b 0x105a15ac2b5069d 0xd40cd434f8676)) (q (w 0xec06f419b83aa 0x22a6393842481bf 0x2222455c37f045d 0xb7c2ee48ad828a) (w 0x22c60788144915f 0x1e3a459c2df0769 0x9412d478f87fa 0x5ec31d8525037e))) (q (q (w 0x18ee1e385dc804b 0xcaa45ac2f70011 0x1372194c32909d2 0x2032195c3d10cce) (w 0x122422346678486 0x22e604c8008916f 0x20c245dc24309a9 0x10ac395842705aa)) (q (w 0x20c626984d50802 0x8a21a8c2b306a1 0x12bc11548bd842a 0xe141688768917f) (w 0x79414682a69183 0x231601a81d09187 0x13aa463c15902a9 0x153c41d48c9891e)))))))) (q (q (q (q (q (q (q (w 0xcac2f248cb86aa 0x9a410f81551186 0x23140ea432b8972 0xac41d58674918b) (w 0x13441ba8812919b 0x148a1bac4d50622 0x110c18846a78d4e 0xe1416884d48623)) (q (w 0x195632a859e9027 0x10aa321c3d70c85 0xcec20c48cf8736 0xf9620183e491a3) (w 0x148a355c48f0d55 0x19542d245238816 0x4e620581388cab 0x1ef2174c48d05d1))) (q (q (w 0x10241b548d3880a 0x225604f889486d7 0xc42409c3a11025 0xc02f4311829e) (w 0xfec3c2405d80ba 0xfee20586a680bf 0xbf2322c4090c89 0x1f1a17ec03b0772)) (q (w 0x9e436943b9801e 0x1b8637081ce8d4f 0xa9a3c2c0030f49 0x1dba3d2c2390512) (w 0xc1c17c476f85be 0x2356007822e8f8f 0x223b9c23d0ee5 0x229c11748d78306)))) (q (q (q (w 0x236e1aa84b691b3 0x13aa46ec0c3022d 0xf40ca48df880e 0xa1a470c45708aa) (w 0x5740044287826a 0x1212472c86111c7 0xeda473c45710da 0x1c407048e985be)) (q (w 0x23b634284dc91d7 0x32400447c58f8a 0x23be0f786668193 0x98a478c07104c5) (w 0x9ec0a986c90a8e 0x23ce048822a8a8f 0x113a47ac3fd09d5 0xf9c1cd456f8ade))) (q (q (w 0x23e60b387e491ef 0x79440648fb9022 0x1b240e282a6901b 0x7a415341c584f6) (w 0x124435946c9849e 0x23f61ad84b08d67 0x134a47fc35b0ec9 0x15ec38547898f12)) (q (w 0xa0c401457b8e02 0x982480c26704ca 0x5411549038402 0x8aa482c2010fca) (w 0x5600a815b1006 0x1c4a483c8190a7d 0xb3e1c3838d059e 0x2352389c1450551))))) (q (q (q (q (w 0xb4c26a48d58022 0xcc37b42d385aa 0x22484c26104ce 0x6cc22b490b91aa) (w 0x25c115490d91ce 0xecc10e84dc921f 0x244620184ea843b 0xa72489c40909d5)) (q (w 0x56411746898d12 0x7c41534245848a 0x245e05a85cc922b 0x134248cc1070ca2) (w 0x1ffc15384e3093e 0x19dc15381ef122a 0x5ec05a85d0893f 0x140c293825704b2))) (q (q (w 0x12f426847ff9232 0x246e0bd85ac922b 0x247630482df0c21 0x127e24f84431229) (w 0x127a48bc0bf122d 0xb7c2c848339066 0x127e3aa849e8b23 0x20cc24f828d113d)) (q (w 0x20ce096859a893f 0x247e05e80bf0b89 0x16aa490c0b70b8d 0x19243284923824e) (w 0xb3c1de4925837e 0xb3e201835b0e76 0x249e16882d907c9 0x240a494c04b0641)))) (q (q (q (w 0x77c150492b8312 0x24be1218228925b 0x1faa418c3ad1061 0x1fae26e84150972) (w 0x189637e86250c05 0x8a2498c3e70755 0x7a40aa8803038a 0x1f120e2c2a7101a)) (q (w 0x12d23e2c2790796 0x114c0cc49338402 0x20bc1da41998a72 0x9d613a8276926b) (w 0x5fa13bc1770899 0xf3429f4027804e 0x12e44134937879e 0x6f401381c0904f))) (q (q (w 0x12541648418804f 0xcec17042c9867e 0xb861e383cf079a 0xb821e6c18d1211) (w 0x19b4380870b0592 0x14c4299858f0d9a 0xb2623082a10a5e 0x12da170c3050a75)) (q (w 0x11a2182c2030ef2 0x47436944698a1a 0x14ee3928154892b 0x1b4e1aa84b90f61) (w 0x8762c786b90439 0x42a385c48b09d5 0x92c26947258d06 0xd041d547798982)))))) (q (q (q (q (q (w 0x2c16380008683 0xc0c011836900c2 0x41420a841709ba 0x163407680eb020e) (w 0x149427e84f50cda 0x2d41e882590a52 0xf1c057400184e6 0x15543a6400b817e)) (q (w 0x18631681068047 0x20ea076c3450849 0x110444543038792 0xeae25e84e486d3) (w 0x12943658313056d 0x1b2e1e384dc89cb 0x10aa3a6c1d9037d 0x12923d8c42911ee))) (q (q (w 0xdcc272488b890e 0x192632481be89cb 0x1a2c1e380bf0439 0xb7c3c64909817e) (w 0x69c0d984589273 0x94164844c9277 0x14b42b5817b08c2 0x9613781df0542)) (q (w 0x1294253847d0fd9 0x11360bd82568593 0x96c12b80691039 0x95e2bf81d280d3) (w 0x1494319864d04b1 0x2fc150852d0c5a 0x86c10b84e288fb 0x193646287968aff)))) (q (q (q (w 0x1a6448a82d90f05 0x111c16c84d28f07 0x126a16cc7f7098a 0x85c11444c58676) (w 0x12c32847978422 0x7de10381f68fdb 0x8ba103c2df0df1 0x1be60848157010e)) (q (w 0x1dc21bac3750945 0x10623fbc24303da 0x634335463f8c7e 0x99c0d482988cd7) (w 0x163c3f5493d84c6 0x1fae316855f0a06 0x16a2427c38f109d 0x11dc22c493f878e))) (q (q (w 0xcec2d744778312 0x8ba4a1c5a71283 0x1a94133494582d6 0x252635285a0928f) (w 0x7524a5c04b0211 0x20223bac1590eea 0x1a74004494d897a 0x77c3b5469d8f36)) (q (w 0x1e6e17b84588ed7 0x253e3b583f5069d 0xfd61a783f50ead 0xd3a4a8c1df10f9) (w 0x1d42415c33b1056 0x24fc2d8475185be 0x167a4a9c417127f 0x18ec2f24955820e))))) (q (q (q (q (w 0x174c13c86228c77 0xd3c337864692af 0x8e01188508cdf 0x1052428c3c3082d) (w 0x2f42e54959927e 0x640af495b8c0e 0x8bc257816b0712 0x924479866109a6)) (q (w 0x24224aec3a50122 0x96a4afc52704de 0x14cc29482a10376 0x135421e849a8377) (w 0x10462c1838f0822 0x1dc20c3c18704c9 0x1407048039006 0x191c4ab49618006))) (q (q (w 0xa0c0c34957853e 0xc00280e8830f 0x259605f85a292c7 0xfb614883ed08fd) (w 0xb1223fc4030b51 0xbe41c489678006 0x11d4148889e92d3 0x17424b5c15508eb)) (q (w 0x21bc2d0496d85be 0x2126274884892df 0x6fa4b8c12f0b39 0x102c2cf497390de) (w 0x182c230860c92eb 0x25e609785ca92ef 0x25ee31083c70c25 0x25f614a81b501f1)))) (q (q (q (w 0x13424bfc1b708ad 0x48c2e449818982 0x1e060bd87809307 0x15be0bd856f0f19) (w 0x1b524c2c68509b1 0x2d408346d582de 0x12c0918918930f 0x17c430385dd0b9a)) (q (w 0x262e091859c9313 0x26360a982890901 0x167a4aac50912a9 0x5ec30f498b9316) (w 0x19442f2498f8bee 0x24411749918bf2 0x1bc479499382ce 0x2144273406f8122))) (q (q (w 0x17bc02585d6932b 0x2666091874e932f 0x266e2d180b50b39 0x8ba4cec993054d) (w 0xa2c2b3499f814e 0x4c43014567855a 0x49c2dc45c18b82 0x4c42da49a18252)) (q (w 0x49c2cd49a38252 0x49c09185b2934b 0x16d409685c48247 0x90c38949a78246) (w 0x8bc0b589149353 0x26a433b869906fe 0x103c0dc895d0486 0x11ec0f786f28cef))))))) (q (q (q (q (q (q (w 0x7021f6c4e907da 0x11ee29085090df2 0xfb40d989431329 0x7ca0d9c28f081e) (w 0x15a40d981b9093e 0x13520d9c28f054e 0x5bc4a18419071e 0x11ec2b481b303e2)) (q (w 0x90c15381d910de 0x25744d28677051e 0x10242d2859f0372 0x7ce419859c8367) (w 0x25620d9c40b0365 0x100c36743ed875e 0x26942cf4677881e 0x21bc23d859e8de7))) (q (q (w 0x10242b481d90df3 0x7bc3ee87f69067 0x11ec20847dd8f3a 0x105c1e3863b0c46) (w 0xfb41c787dd1286 0x10241d781d910de 0x100c2ee44119066 0x474208847e88f7)) (q (w 0x104612182a70552 0x24fa3eec38f1175 0x106420a8943080a 0x15a420486f89067) (w 0x7c40b787dd1066 0xaa4153811d03b2 0x1dc2208c411047e 0x257440a46f98422)))) (q (q (q (w 0x6bc145840f0372 0x6e437c81550822 0x251237cc2430822 0x8fc3ce84d106fe) (w 0x163c36589908fbb 0x20ce2b485610a12 0x22ec221894312a5 0x12e441983ed071e)) (q (w 0x21bc23f83af0fba 0x104413f86f904d2 0x8fc47c43af8812 0x6e44ae88ad07db) (w 0x53c0a883af052e 0x1bcc208840f0df2 0x19ca1d7c1b912ba 0x102c1d74411847e))) (q (q (w 0x183c4bb84de875f 0x6cc1d785a48ce7 0x226c3bd81548367 0x21bc4a1863e875f) (w 0x1be612188108c7f 0x1ca23eec27d1255 0x9fc0a24833801e 0xa9c1458144915b)) (q (w 0x5540a2c1ef0e5e 0x90c207877103f6 0xf0445883ba91f3 0x14f24a2c40f1163) (w 0x251417b8009013e 0x80c1ad81550e5e 0x6cc050877103f6 0x1c1229ec1b90536))))) (q (q (q (q (w 0x2516117838d0032 0x13aa4a9c38f0c7d 0x26560dc89918926 0x21d24d2c29b0366) (w 0x21d608481050096 0x28447c853d1349 0xef229ec2430372 0x3bc07b88f986b6)) (q (w 0x7c415682a7052e 0x26a611f814f02a2 0xb14316884f07c9 0x2cc1e18813020a) (w 0x25c45a82130776 0xd6c4a28087013e 0x6cc4ca884f847e 0x6cc29e89a90536))) (q (q (w 0x22c229ec1270536 0x204c411871506b6 0x1f541ad81550e5e 0xf9419183ba8e5f) (w 0x1f561ad88430aee 0x1ef421882430e5d 0xa5c389472f881e 0x207a389c14f02a2)) (q (w 0x84c1dd80f101e6 0x204c389871506b6 0x13ac46984310faa 0x14f4397823f06b6) (w 0x28414d81b3081e 0x13441d084468a7b 0x1cbe121879d0e2b 0x111c04389531175)))) (q (q (q (w 0x1cbc2578813128a 0x121c0dc82430ee2 0x13ac093829b0366 0xbfa3eac29b0366) (w 0x8bc18b815f0006 0xdf43f7849d07e6 0x134414581b5036e 0x7bc25782a70f3a)) (q (w 0x90c27583af0ee2 0xeba0dac4eb0926 0x13ac050840f028a 0x1f5427584930486) (w 0x51614d81b30372 0xdf431f889b096d 0x53c3bb8691071e 0xa6c0d984eb047e))) (q (q (w 0xdf43ce42ff810e 0x110c0ba4317895e 0xe141c7863f03e2 0xc5c40982c5003a) (w 0x21c04f82ff044e 0x7611f829b0366 0x5ac0bac4af09a1 0xbfe115822f128a)) (q (w 0x8fc14d81b3003a 0x7609380a1028a 0x16a42d187810b59 0x5164ac856909ee) (w 0xebe2fc80bf0c2d 0x22dc45d838f0289 0x1dc40fa83171026 0x6cc3de81b909d6)))))) (q (q (q (q (q (w 0x49c29e801d0536 0x12bc432872e8fab 0x8ac117815f0e32 0xa6c0d981b90faa) (w 0xc3c1f7472f803a 0x1cbe121872e8fab 0x1a44218837d096d 0x1ef411f814f0eee)) (q (w 0xc42421c29b0366 0xfa458c1f10912 0xc8c19280f501de 0x13ac3f388890012) (w 0xe3c45d838502de 0x210c0fa8317028a 0xa6c0d987bd032e 0x25c04f81b9029e))) (q (q (w 0x4144b285a8828b 0x14f40938144862f 0x1cbc11f8713003a 0xfa0a2c40f0142) (w 0xbac275838d064a 0x1a4445387ef095e 0x3bc3de814f1162 0x2415682a701ea)) (q (w 0x8bc101815b02ce 0x1c4c0cb81450456 0x6cc20781b90f7a 0x53c00e80a10536) (w 0x1cb200ec72f047e 0x15a422985090f82 0xe3c1be84150e7a 0x1b3c45d84eb010e)))) (q (q (q (w 0x213c153816b04fe 0x103c3de881111f6 0x1f743aa822b0fca 0x90c11540a18402) (w 0xdf439e40f58402 0x8ac21881459176 0x1be411f877702d6 0x6e400e82010142)) (q (w 0x76093829b0366 0x2862fc817b0c41 0x65e12188ef1005 0x18fa0fcc1f90a8d) (w 0x127c00e4323810e 0x265c05f8606864b 0xe3608481050096 0x12c2240c8370901))) (q (q (w 0x14f625e869906fa 0x6cc19187bd0862 0x49c12183238536 0x1a5a093c01d064a) (w 0x12bc4534547851a 0x1a5e25e88a68c7f 0x7419286f9845e 0x1a62093c243024e)) (q (w 0xa9a192c243071e 0x1c4e114877102ce 0x7600e8325024d 0x167a093c88d0be1) (w 0xc962cd801d803a 0x16c42d180010b39 0x2dc2f8400183ea 0x1f9a3aac5c70e5f))))) (q (q (q (q (w 0x1dde0a7816f052e 0x1d2c09e89930559 0x43b8413d864a 0x609e898b0372) (w 0x5440a782971339 0x167c09e83250002 0x4120859a8003 0x15742cd4001803a)) (q (w 0x4f600e8001051e 0x8ba147c49f0001 0x12f41c788a70646 0x16d409180010d32) (w 0x90c147813d003a 0x1a5c4cf8250803b 0x127c12086990f06 0x1732000c001003a))) (q (q (w 0x22ea00ec74f0c66 0x8ac0b582ad014e 0x8043f2881111f6 0x419282410372) (w 0x9f41f681548003 0x196c0df40a784f6 0xa1c2b382a88247 0xd6c0da413d826a)) (q (w 0x103c432809d128a 0x6e414d81b30fe2 0x39c42f41b58002 0xd6c0af800311aa) (w 0x1e9c04e8945045e 0xa1e0a786ea84a3 0x6d2147c00301cd 0x4f443381fb050e)))) (q (q (q (w 0x185209ec0010372 0x27411741b58e02 0x4d43dc82ad02ce 0xa1e0dc813d0002) (w 0x942191c0c30d25 0xa1c3de809d05fe 0x6e414d81b30002 0x1c64374815e85ff)) (q (w 0x27411788a7095e 0x219c0fd813d134a 0xbfc00081b9050e 0x464061890a827b) (w 0xa1e060809d022a 0x172a17fc09d0231 0x81e2e685d1040e 0x4f2192c35b0771))) (q (q (w 0xa2c35f413d8486 0xfb6027811a8773 0x23fa17ec30905f9 0x6e4312455d8806) (w 0x61e06581868acf 0x23c22e8c4e90ee9 0x110c3fb462580e6 0x1936274864c8cb7)) (q (w 0x1a621b4c2b306d1 0x266c2cf4693848e 0xad615982b48d7f 0x1f9a374c4610b59) (w 0x22cc2d646eb9072 0x4f404e80f48e97 0x127c37c40f58002 0x404e80f50486))))))))) (q (q (q (q (q (q (q (q (w 0x1be62308618827b 0x1bba3bac13d0b55 0x2f42ea46ef8132 0x109c1d387de8f4f) (w 0x87c32d84d0874f 0x168232dc2430422 0x7b429d47c18d5a 0x105229dc4110b42)) (q (w 0x79433447dd878e 0x19a615682a903d2 0x74a346c28b0d19 0x1e8c41d47df830a) (w 0x1fde292867d04b2 0xa9a401c3590ed1 0xeea41bc28b03ca 0xf2c10e483986b6))) (q (q (w 0x210e05a82588797 0x1dd42d0484f84e6 0x1ea63d4877090bf 0x7423c0c1f50f01) (w 0x19fc459419b8336 0x19fe05e83c9069e 0x243a433c1ff121d 0x268c2ec488d8406)) (q (w 0x25440e148b19342 0x4c42db48b5837a 0x179c39448b78bda 0x18c415045e78402) (w 0x20a6414849a8c63 0x1762469c4f30c8d 0xd8c17148ef9306 0xcc2171c3b50766)))) (q (q (q (w 0x4a42e248f18922 0x176a097c8ef025e 0x148a477c5fb0252 0xd7c25b404d809a) (w 0x145418d435f8406 0xcb601e832c8a2b 0x3ea198c4890661 0x1ec25b48ff8292)) (q (w 0x7643fa490b8406 0xc9e1a38326921f 0x1de03b8079096d 0x169203cc1310b35) (w 0x190412c434792e2 0x19062998529053e 0x11324a8c1370231 0x641c5495383ea))) (q (q (w 0x259606b83ec92b3 0x1e1a4b8c18d04cd 0x50445d892f112e 0x95e34a82569307) (w 0x12da4c9c4bf0ed9 0xeea4cac20306ba 0xdc405542ef85de 0x1be124806e86e3)) (q (w 0xb12112c22509a9 0xbbc17d499b85a2 0xbee0ef849685df 0xfec10080d50d3d) (w 0x172c42785ee87f7 0x2a41de469f8bb6 0x2e405d84ec8153 0x2ee095859c8173))))) (q (q (q (q (w 0x1c02276c0951049 0x17d42fb85f904f2 0xd643c748258b8e 0x267e4208426933b) (w 0x1da24d2c2cd0709 0x86404249a986da 0x24d2058c0ab0162 0x2ec2cd421984de)) (q (w 0x145628a88b28177 0x188430788b30c2d 0x1e9e3d386169357 0xecc0dac1b50c25) (w 0x26b62c786b91356 0x67c2a881650a1d 0xd8c1ab87f5041a 0xe2a0cfc29f09ba))) (q (q (w 0x1dba007c013001e 0x17ec302835788c2 0x180c2e485fd0c02 0x17141ab85e28a1f) (w 0xd5e2ee85db0bc2 0x26b412c806b033d 0x4842ce406b84b6 0x1dbe05f83b28aa3)) (q (w 0x26c631989af8aaa 0x108424184411081 0x10861f187270856 0x148c1c5800f0589) (w 0xad43ea49b3813a 0x16fc49185de856b 0x23bc30446f38de6 0x186409486008fab)))) (q (q (q (w 0x248e09485fc91df 0x1c0228ac0bf0a29 0x177c137878d0d0a 0x186c3088619123a) (w 0x153c320491d8bfe 0x248c2ee49b5810e 0x23be47785e09247 0x26de16f891f1269)) (q (w 0x17242dc811f0bb1 0x26e609285b2823f 0x26ee05e82731269 0x2004301833b0835) (w 0xd8c23284ba8837 0x1fcc36584df02ca 0x9521b1c26f041a 0xd8c301870108c2))) (q (q (w 0x22cc16f83b10836 0x15ac33e85690a6a 0x10542b0858f0abe 0x17f413781b484ab) (w 0xd8e3e68594836b 0x6d630a81b50676 0x17f430089390bb1 0x157c29a867d0fea)) (q (w 0x67a20dc4150ad2 0x1dbc137825b00ce 0x178430080bf0c66 0x13dc33e858f04aa) (w 0x157c2b085350a12 0x1c02033c4150ad2 0x4a42f1833b06c6 0xcec402419f84de)))))) (q (q (q (q (q (w 0xb7c0cf86030bb2 0x103c0da806711de 0x185449c85e280cf 0x2094342879e833f) (w 0xd8e2fc85f50b8e 0x103e42081370ce9 0xff438489a907ed 0x26ec2ce4709912e)) (q (w 0x16a42d682df02f6 0x1c2c2d085a70786 0x1b0c49a479f87fa 0x18143d380a105be) (w 0xf0c3cf86210c2e 0xff438585a10b4e 0x1e7e1fe840f04a6 0xff43cf840f0e11))) (q (q (w 0x1c261fe87f0881f 0xd543b4440f881e 0x1664294854f1076 0x256c305870b0b42) (w 0xff430786070b96 0x1e9e0bd89b68f3f 0x17123e6c70b0b41 0x13dc2d687ed0b32)) (q (w 0xd541d9855b0a12 0x267444e811d0ed2 0xf0c44b879f123e 0x103c1fe870b0b42) (w 0xff43f885b10b52 0x5ec399883e8b33 0x176c30585fb017e 0x1cce2d0860f0c0e)))) (q (q (q (w 0x24d43cfc0bf0b3d 0x20060bd82df04de 0x176432885550f19 0x21bc2d682df1002) (w 0x1ccc2d888018b52 0x10ac2d0811d0282 0xf0c21087270916 0x872210c3e307fa)) (q (w 0x1c24210421d8d16 0x22207c599081e 0xacc1f74421801e 0x30c21045998562) (w 0x1c2620584ea8843 0x16641f980f11365 0xec2402c40b081e 0x5ec226844f0f42))) (q (q (w 0x15ac33e852505be 0x1e64007805a889f 0x1c2c205809d0232 0x16e40287090816) (w 0x168203cc0790b55 0x1c2624587331002 0x1cce32a88010b4d 0x5bc0f387fb02a9)) (q (w 0x15dc1f78313094a 0x195438484830862 0xf0c39985a1056a 0x1cce2aa88b28e13) (w 0x1c26207805b0e11 0xddc27b868b0969 0x137c1f7859706da 0x1a2e1e1845f0626))))) (q (q (q (q (w 0x14b429785250439 0x12940ec87f5043b 0xad42cf80bf0d16 0x121c02d826f0786) (w 0x16c32a840f0e12 0x16e2d485a5081e 0x150215ac2330f11 0x20bc3b74541861e)) (q (w 0x3d429d468b817e 0x1c264d787ec8a77 0x1e26184893b0a81 0x1f023d0c40f0b55) (w 0x1f0607b80f50486 0x1e843e083b90a75 0x16e207805b07e6 0x16c21dcc4430ff9))) (q (q (w 0xddc3ce405b80b6 0x17ec1378672881f 0x26cc14782c48ce7 0xa3e04e838b112e) (w 0x4dc08c84210229 0x10861fe809d051e 0x1e8612c882709b9 0xe142a282b90635)) (q (w 0x13e438083550b1a 0x3c442647c18676 0x15841a74801858a 0x209608e87b0900b) (w 0x209e11982d50fe6 0x15a42b084f700d5 0x1ae1a78665069e 0xec420b8337055d)))) (q (q (q (w 0x14b4299867d0cda 0x8340b284ba855f 0xd9415787f30fea 0x118c23282df04aa) (w 0x1f22157c4df09ba 0x19b41d8841706c2 0xabc2c685950cfa 0x962157c2df04aa)) (q (w 0x18cc15784f700ca 0x257c094855b0a06 0xabe2f1819f017e 0x2fc094821d00d5) (w 0x1ae30f86010bc2 0xff412984ed0841 0x12e4476876e86c3 0xd5c3c7870d06aa))) (q (q (w 0x236a1abc3c3112e 0x19f412c876f03ea 0x165c2c680bf09ee 0x1e82210c6730bb6) (w 0x156c33e84f70b1a 0x178c0cf80bf08c7 0x204c11184b688cb 0x119225dc3fd070e)) (q (w 0x118c3b7446589f2 0xd5423285e1017e 0xd5c42084210976 0xd8402d83c30862) (w 0x134c41384ce86af 0xb3441286328843 0xd541c38385010e 0x1634284867d0ede))))))) (q (q (q (q (q (q (w 0x118e25c84dd0b2e 0x247c3c786d30e19 0x872232c3c3112e 0x1ec2210c4210f3e) (w 0x204c1668233092a 0x10aa24ac3fd070a 0xa7408e823305a6 0x123c2d081df0fea)) (q (w 0xec42f182dd0f6e 0x12541aa84ab0ede 0x165c2c685350cfa 0xf0c21084b909ba) (w 0x26c2210c84107fa 0xd5424ac7b1023a 0x216446082d5010e 0x118c267466587fa))) (q (q (w 0x210421085d90cca 0x16c1e1835708ca 0x22ca1abc36107fa 0x1252210c461130a) (w 0xe1c1c28087059a 0x195c215446387fa 0x1fb4085811d010e 0x1e4c24785a110fa)) (q (w 0x156c28484630956 0x2fc2fd83fd0766 0x17401f410b8bb2 0x21e40c5804108a2) (w 0xb3400484eb1192 0x161c1c287650976 0x19f43d6405d87fa 0x1741aa83b30216)))) (q (q (q (w 0x12e40aa84210c02 0x19943fd84cf0ffa 0x2fc1f183e71082 0x17ec30185d90b92) (w 0xd841ab826f04e6 0xe2a02ec05b0786 0x102c04e89b31002 0xb361f985990217)) (q (w 0x10e4225435780ba 0x16342a2856b0636 0xabc38084610676 0x1ae48e806b05be) (w 0x22d40ef84370935 0x123c0bb833b0b42 0x1edc22d85e30bbe 0xf0c1aa84ab0ede))) (q (q (w 0xe1612488f2855f 0x11640bb879f04b5 0x1b34157876909d2 0xc2429084f70cfa) (w 0x165c2c685930626 0x12e41bb84dd07de 0xd5c2d3806b0b32 0x1c341e1805b00ba)) (q (w 0x1ae02d805d0b32 0xd3c0fa83851161 0x165427b866d04b2 0xf0c25c84dd0b2e) (w 0x17642ff80bf0e1a 0x169c2cc806b0c06 0x1ae02d805d06ae 0xfbc15d83010b09))))) (q (q (q (q (w 0x15dc28a842106ca 0xf0c218860100ce 0x2fc2ff86030676 0x26841a742af8bb2) (w 0x1dbc33e855f070a 0xd961e18355095e 0x12b444a81910ec1 0x6cc22c84550b42)) (q (w 0xc241b2876909d2 0x16641bb83ef0626 0x1c342ff805b0c06 0x9bc13885d9055e) (w 0x16641ab85a700d6 0x227202ec05b00ba 0xd84166406b881e 0xabe293890884e3))) (q (q (w 0x1e0425942cd8a06 0x15bc2ad842f09ee 0xd5e05f82df1166 0x1d2a1b0c8a10bc5) (w 0x163c26c8361017e 0x105c2af85610cfa 0xd9608e85ab1286 0x2104215824305a5)) (q (w 0x5043d843e38282 0x1db4267889705aa 0x12bc4c1442f87fa 0x225c03587690897) (w 0x16c02e842f07fa 0x1ae02e83fd07c6 0x163426c86e90b5d 0xf8e2cf876f0cfa)))) (q (q (q (w 0x167a217c13d0c11 0x1146217811d0e12 0x9a4290874d0555 0x1dbc345804b0ab6) (w 0x168421784510b3e 0x116c22a8177091e 0x1da41aa84ab07c6 0x22221f1c70d0972)) (q (w 0x22ea217c24f0e42 0x169c1b2842f088e 0xaaa228c70d0972 0x10bc0aa828b1276) (w 0x1c4c41b86908517 0xa2c07b8243125e 0x13a42288455095a 0x1304189830907c6))) (q (q (w 0x1664386840f056e 0xf0c138806b07e6 0x16e2d4805d00b6 0x16c202ec48f0b41) (w 0x22542d0405b80b6 0x9c609089b880d7 0x16a145c8c90b41 0x19c48e43e3873a)) (q (w 0x19cc09887d680cf 0x103e30485fb0b76 0x1842228c6f90c35 0x257c3ad41b5836a) (w 0x254a231c5db0faa 0x15a42d084b309ee 0x1f6420a870b0972 0x1256137813108cb)))))) (q (q (q (q (q (w 0x17ec2dd860b081e 0x1a04226440f8c12 0x12cc1aa81f50762 0x163426e84b90962) (w 0x186413782df089e 0x1e420a45158bfe 0x9bc2d6844f0abe 0x16842d284310a2a)) (q (w 0x113e218840f0e16 0xf0c03c82550b59 0xbfa2b7c3a5071e 0x9542a9811d0092) (w 0x15bc300860305be 0x10c4207844f0b56 0x16c1c783e3074a 0x12540da42558786))) (q (q (w 0x16f42fe86110c26 0xe3c1e1840f04aa 0x10c402d83a507c6 0x181c23185fa836b) (w 0x14543e642558c12 0xd543e585e085ff 0x131c2d084b10fda 0x19f427284a90916)) (q (w 0x15a42af81d90a12 0xbfc45884150836 0xbfe1e1838f04aa 0x184c491826f08c9) (w 0x19c17f85fd0c22 0xf0c21881b504aa 0xfbc189830f071e 0x16c1d283e306e6)))) (q (q (q (w 0xbfe24384e4836b 0x11a422c81df00b9 0x5940d2806902ee 0x163c3f9820d09be) (w 0x15a42b0853509ee 0x9bc22484150d46 0xe3c1e1807900bb 0x3c408c4069874a)) (q (w 0x1692106c09d0a46 0x6d418085ab00d2 0xf8c1f783130612 0x172034c05b06e6) (w 0xe3c18483130602 0x90c143405d8786 0x3dc36441b5826a 0xa1e41b866902aa))) (q (q (w 0x90c27585390ef6 0xfcc0da80010b42 0x1a603483e30b56 0x12c2000c0010515) (w 0x6d62508431098e 0x187a033c06704a9 0xb7c3a4419f833e 0x16841b2873087c7)) (q (w 0x1dec12181b30972 0x16a42d584310962 0x6d403385a70536 0x18a41b983ef0626) (w 0xf0c1c784e906f2 0x16c034841d0816 0x110c3e984b480cf 0xbfc250893b098e))))) (q (q (q (q (w 0x23620dac4e90c52 0xd96115829b895a 0x2fc10e87f30466 0x16fc2ef826f024a) (w 0x8aa10ec6110bfe 0x16840fa81850ee6 0x13dc05f87ed04ba 0x15a42fe85d90a12)) (q (w 0x874458841500ba 0xe3c1e18255036a 0x11541d2837f0816 0x2084033845902ee) (w 0xc4c274859906f2 0xdcc034841d07de 0x1fb42ef405d80b6 0x19b42d384150c22))) (q (q (w 0x21bc0df851f09ea 0x1bcc0ec81ed0b42 0x6d61c783c305fe 0x6d410ec24306c9) (w 0x115422c817700ba 0x208418983a500ce 0xdfc2cc83ef0c52 0x1a4274841d0816)) (q (w 0x16e2d8805b06e6 0x176254871709c5 0xe2a033c2c10745 0x26cc04e80e712ce) (w 0x6d6136893480d3 0x182430383030b95 0x173c09085de84ab 0x205a097c12f0bfe)))) (q (q (q (w 0xcec2f142c18562 0x27c28b42ff8bb6 0xd9603c85a48607 0x216421882230965) (w 0x133c34c83e10747 0x13b4034440f897a 0x176c3d385e080d3 0x168443787ff0bba)) (q (w 0x21540fa82690e16 0x10c438684c30966 0xb0403484bd0786 0x4bc129805b081e) (w 0x103c12982c100d2 0xe8c1f5406980b6 0x12f4267869900d2 0x9b43d7406980b6))) (q (q (w 0xecc2e285d90ab6 0x1d3a1d1c91f1362 0x17342ee826d0f6a 0x47404e83a30bfa) (w 0xb5442c83a9010e 0x12f426783c307c2 0xa4a1d1c6990466 0x1c7c10b84870da2)) (q (w 0xe8c16088550e1a 0xd5434c84bd04a6 0x26c42ef421786da 0x26c42cf43a38c22) (w 0x19bc14543a9810e 0xea430385fd0c2a 0xa2e04382330746 0x177c09282490b7d)))))))) (q (q (q (q (q (q (q (w 0x9344b543a38bfe 0x27414583a31162 0xfa41f5844110b2 0x1a44608355042e) (w 0x133c0b986990786 0x198a034c05b097a 0x150210bc3810446 0x21541078155035e)) (q (w 0x1c3426184b307e2 0x5cc34c82c10862 0x9361fe84e9097a 0x184430483570bbd) (w 0xd5c2f1428b8c32 0x21ea1abc60d0c3e 0x18521d1c64709e6 0x22c41d1435786ae))) (q (q (w 0x168414581b306ae 0x138c24081d108be 0x55412482910c6e 0x10c42598221041e) (w 0xf0c12683eb0882 0x10f434c823302e6 0x13a402d84bd099e 0x83e034840b07fa)) (q (w 0x1b44184871f12d1 0x11b444f857f02aa 0x5cc34c82c10e1a 0x9361fe84e9097a) (w 0x93423a87fb1299 0x1a640348217041e 0x5ec12e406980b6 0xecc2ad84f70b5a)))) (q (q (q (w 0x1a0c12e420f923e 0x93648f8258842f 0x16c03484bd0f39 0xa2e4bc85fa80d3) (w 0x180a148c66d0c81 0x10c435742c18c96 0x156c27b825903ea 0x18642e780bd1166)) (q (w 0x83a1abc39d0c12 0x110c38585a104a2 0x8441aa805d099a 0x10c435784b103ea) (w 0x12f442a82530786 0xfc4189830f00b6 0x176034839d06e6 0x104c145833b0b81))) (q (q (w 0x1e8c1d9420f882a 0x15a427b891f049a 0x952126c55f0cfa 0xd5441d83b112da) (w 0x157c33e84310962 0xe941c7805d041e 0xdcc42a826906ae 0x16c034839d097a)) (q (w 0x10c4258405d8786 0x1a425e805d06f2 0x2f43fb405d80b6 0x10c429e88d884ab) (w 0x12f424f82430517 0x262202ec05b00ba 0x13a424585a104a2 0xc3c12984e50886))))) (q (q (q (q (w 0x142435181d907e2 0x14d43e88233122a 0x173409684150ad2 0x9a430883c3071e) (w 0x16c25e837310aa 0x1a41d285bd073a 0x8cc14582518bfa 0x10542b485350fa2)) (q (w 0x9a41c783c30bfa 0x16c25e837310aa 0xe942de85cd025a 0x1a41ce805d0c22) (w 0x10c429e822e80bb 0x93c48a816b0517 0x127c4c6828d02aa 0xe741b9885500ba))) (q (q (w 0xfac02d84bd00d2 0x17603483a100b6 0x96c25a88cb0a51 0x1b440aa81770422) (w 0x197c243844308b2 0xa3605e8269097a 0xce415d843f0595 0xa7c40c80a50a7e)) (q (w 0x1fc146861b0542 0x14b427d80eb00fa 0x17fc05e812b0fee 0xe3c30485bf0b9e) (w 0x9a41d284bd073a 0x12d41bc87f080ff 0x110c36881550422 0x29625e865f090e)))) (q (q (q (w 0x174c0ef81310d45 0x168412a85b30b92 0x157c126840b1192 0xe3c03f80a5041e) (w 0x1fe13483a5097a 0x102c4d3824d0829 0x16ac09e85a11192 0x12f41ce838f00fe)) (q (w 0xa4a03fc269074a 0x8cc36886970f2e 0x14d42d087d1091e 0x1a8c30a856903be) (w 0x94c2fe8251041e 0x17340968269071e 0x1fc30883a50b7a 0xc0418783130612))) (q (q (w 0x12f41b9885507e2 0xe741e1805b00ba 0x2e407540a580d2 0x1434014807d057a) (w 0x11ac2b985750a86 0x10f43ab882b034a 0x245427f85450d9a 0x93c2b4855f0ac6)) (q (w 0x55419d834f02c2 0x127c2a382890c2a 0x16f42e6812d014a 0x9a403f86070c22) (w 0xc0418783130612 0x135c1e183f110aa 0x16c25e839d06e6 0x1742248069074a)))))) (q (q (q (q (q (w 0x16c03483a107d6 0x16d409585c48053 0x169202dc11f04e2 0xa42d1405d8176) (w 0xff41b6855880d3 0x1ca44ac85e680fb 0x1d12052c09d00ff 0x137425c84d30466)) (q (w 0x156c33e85350b1a 0x17b416f82790762 0x17bc2fa85f90b8e 0x4340a140b98be2) (w 0x8041c2893d00fe 0xd5405c870b1096 0x227408e84310f1e 0xf0c014839d133a))) (q (q (w 0x2e644b83f307fa 0x168c45d8443032d 0xff401480b90e16 0x175a05cc3f3073a) (w 0x2f62f785ed06c6 0xb12075c6791259 0x24f4086838b112a 0x892086c3fd0b46)) (q (w 0x6bc0a781cf088e 0xe41c582610532 0x258407082c50066 0xff408680bd127a) (w 0x13041fe8991073a 0xd741ce870d095e 0xa41e185a90f1e 0x2f605c83f3112e)))) (q (q (q (w 0x1e3a086c97709b1 0x227405e870d0896 0xff444b80b91326 0x1fc405cc3f3073a) (w 0xa3a05ec3f307fa 0x2961f983fd014a 0x9e42f187b31259 0x38449e411f8f8a)) (q (w 0x47c2fc412b8326 0x4ac2f885c70bda 0x47401483c3014a 0x116c24789830b42) (w 0x130425784ab08aa 0xc4c05e870d0972 0xd7438f83f7113a 0x2e43c7807d06aa))) (q (q (w 0x225c1f983fd073a 0x2960fe888080fb 0x98a05cc66b0409 0x41a052c265014a) (w 0xe406440bd8e66 0x4ca08fc903101e 0x228c2a0412b8816 0x1c2c42583fd07de)) (q (w 0x10c42bb848b00d2 0x21e407b880e825b 0xe7442087270cea 0x201a098c3fd07ce) (w 0x4ce0858201013a 0x2cc2c687e1101d 0x12c1d880bd0cfa 0x182430c85df05be))))) (q (q (q (q (w 0xdf440340bd8c3a 0x27c448811e82c3 0x132424184e900fe 0x15940b083b91022) (w 0xfbc18782010e7a 0x4b4034884b0262 0x4b6218857700fa 0x2e633580c90171)) (q (w 0x187a064c3810e51 0xc8418f82df0676 0x65e1b0894e8263 0x156c32a886f12a9) (w 0x6961e180b30766 0x15ea0fec4510c39 0x18342f481df1286 0x182430785fb0c16))) (q (q (w 0x18144968622840b 0x253c4ae88b6841f 0x17dc2f985a108c2 0x17bc2fa85f90bda) (w 0x3ae0758700844b 0x16bc2d687c10b61 0x61e0c38154849f 0x1cf20d2c1a50db5)) (q (w 0x21620b0c20102c2 0x12cc26984cf0446 0x19f42c684d90972 0x210425d83550762) (w 0x9461e183fd073a 0x83620586f50419 0x15ac313843907c5 0x4a41a7855f0a8a)))) (q (q (q (w 0x8944ca820d0bae 0x17d416f83c30bda 0x17cc2fc85f70bde 0x3d414385a0841b) (w 0x17cc10682430ef6 0x17dc16f846104a2 0x10c42f785f50bf2 0x3cc352872c841b)) (q (w 0x2654275811f0926 0xe7442084310606 0x4b4014820d07fa 0x3cc4a3422580fa) (w 0x9461008895023e 0x81432a824f0179 0x1fc04f811f04d2 0xd542b284b90786))) (q (q (w 0x265412885a10e7a 0xc0d240bd8862 0x168405e83810bce 0x1cf40b0835504a2) (w 0x8341008133132a 0x1664014807d025a 0xaaa05ec431044a 0x1b2434a80a501e2)) (q (w 0x90c38940f184fe 0x9fc07881a58402 0xa4106884b017a 0x2f6218812d00fa) (w 0x17c403e899504a1 0x3c62188029017a 0x18444a781331245 0xf0c2fe88f50b32))))))) (q (q (q (q (q (q (w 0x118401485f10c0e 0x3d430841338c2e 0x17ac09984eb07fa 0x184c30a80f10926) (w 0x1f40968431017a 0xc4c18486aa817b 0x4b63f880bc81e3 0x4ce1b683771265)) (q (w 0x47c07987590011 0x21042c3830300d2 0x2f403e83fd073a 0x1da4255870c823f) (w 0x1fbc1bb870c840b 0x1e22106c59907de 0xccc35b4225890e 0x168449d8997094a))) (q (q (w 0x4c001888705f2 0x88c1c482b9058a 0xddc26984b50442 0x11c411283ef06da) (w 0xf0c3fd83b902aa 0xa42f985ef0b32 0x1e2c3c84013890e 0xde418982250942)) (q (w 0x4a400987ef0c52 0x121c096840b0bae 0x47c01485f3017a 0x6fc350834e8027) (w 0x175c4cb81770252 0xf0c102810b08b6 0x23242d081df0bde 0x215c013410b8bee)))) (q (q (q (w 0x119c11b8235086e 0x253c337882b0a42 0x104c2db88b70ad2 0x77c085838f074a) (w 0x11241e188c90b42 0x17bc2fb833b0bda 0x77c4cb81be804f 0x2234471822e8217)) (q (w 0x6140c887730e72 0x15a4290810b0b42 0x175c0bb8129069e 0x9c274840b08b2) (w 0x17dc10683130612 0x17e42f685f30026 0x1f401483c30bde 0x4e08f80bd0b32))) (q (q (w 0x1504112877311f5 0x116a013c0f1090e 0x8142c3809f0c6a 0x3cc396407f80fe) (w 0x1fc0b084531206 0xc4c2cc807d09d6 0xfbc01380f10612 0x9e05e811f0266)) (q (w 0x1dcc48288670c69 0x9c274845908ee 0x4cc1f783130612 0x4e05e811f0026) (w 0x9e35680f70a75 0x116410e81910e71 0x834189830908aa 0x16842478837004e))))) (q (q (q (q (w 0x9e12185f301ea 0x9c100827f0d39 0x47c0098243111a 0x4e05e807d0052) (w 0x240a013c8af0bc1 0x24b2014c80f0072 0x176c30681050c5e 0xa1449540398bf6)) (q (w 0x1a641be822a80fb 0x24cc218807d0ee6 0x1a425e886b0402 0x15442cf40138026) (w 0x1fe1e9801280d3 0x17742f087a70bad 0x8c2e340bd8bb6 0x8e2f885ef0bea))) (q (q (w 0x3c608286331241 0x3ce12188bf0f39 0x3d61c883930a7d 0x42e328862f0fe5) (w 0x47e11e88bd09a5 0x4a6204809f1079 0x1354269844106dd 0xcd41e28416825b)) (q (w 0x58642c84468267 0x2402102c48b1089 0x1924084420d819e 0xdd423c87ee843b) (w 0x110c12383b90946 0x58c36f4225829e 0x6fc031802b001a 0x148408481070382)))) (q (q (q (w 0x105a006c2090a12 0x1ec382402b8d6a 0x341504063800a 0x1d8a006c5350546) (w 0x3641df407b81aa 0x8de29b8722837f 0x1c60ff807104cd 0x1602127c2470455)) (q (w 0x1cb4407822b0352 0x17fa128c2010e52 0x123417e41b38366 0xf8a129c32f0652) (w 0x8ec11542558ae2 0x98e2aa83b68477 0xeca132c8e50b41 0x51c05642798166))) (q (q (w 0xcb4028803e815b 0x133a01fc2f30ea6 0x162c18e41479182 0xa1e48b85a284ff) (w 0x3c600e80f10be1 0xa260f980790bfd 0xa3622a83070f25 0x172a147c3ff0b4d)) (q (w 0x9a4141829f0242 0x13a40c2897e8527 0x71613d81c48557 0xe9a13dc35100d9) (w 0x8a15dc8cd1082 0x19fc2f04127824e 0x175c2ef85e30bba 0x260215ec5c50bb6)))))) (q (q (q (q (q (w 0x4fc15d424b8496 0xeec06f83bc8577 0x1fe03f871081bf 0x171a165c21f114d) (w 0xbf62e285cd0f1a 0xc0630a80bf0bed 0xab2181c9a10bfd 0x29e121881f014e)) (q (w 0x712183c683109d 0x2d439241c58472 0x13cc3b54309909e 0x12343154313925a) (w 0x250c2d542f185e2 0xcbe2b389728643 0x16fc2ef81250605 0x1b2a19cc8b10607))) (q (q (w 0x17921a8c2a10cf2 0x17842ed85e30f76 0x186c0fe82fa86af 0x1b3443d42fb8bfe) (w 0x4144bb813d0a0a 0x176c306860f0c12 0xdb61ce84d286c7 0x24a21b7c63b0bbd)) (q (w 0xd421b9c94b0d7a 0x17642f285dd03be 0x17fa1bac5e30bbe 0xdbc0cb437790e2) (w 0x176c2ef85d90bca 0x32c36741978bc6 0x1bc442d43a381ba 0x6ca0c9c4e90326)))) (q (q (q (w 0x71446343a787fa 0xea63128008838b 0x29c08888ad0e25 0x1a6c0e2895d0456) (w 0x29e1218201125e 0x13a448889130025 0x56411f864c8223 0x262a11fc15503d2)) (q (w 0x1a1c108823b0112 0x7cc08e82410552 0xa9c08986f68113 0x44e0f284e9055a) (w 0x22608e868d0111 0x101436787eb0b61 0x230c0448269106e 0x7943f380a70486))) (q (q (w 0x183c19d862283e7 0x19dc26e823b882e 0x105a120c8a70972 0x13a425283330cee) (w 0x140c2c78241036e 0x9a441b862d0abe 0x29c12188c30112 0x13a43f381a903a2)) (q (w 0x17920f9c1f303ca 0x9062fc85d5130e 0x13a419984a505fd 0xcac126847a85ff) (w 0x53c4c382ff082e 0x9a4089883703ca 0x13a437b8049036e 0x12412085a307a2))))) (q (q (q (q (w 0x20dc08984e90dee 0x102441b859d1186 0x90c3f388c30112 0x16ac0f981e5014e) (w 0x8e40fd822a8113 0x44c1c0878a8227 0x7ce16587968227 0x2260898089047d)) (q (w 0xeb426a411390be 0x224275423f8492 0x1c14120c4910d66 0x8ac46c815d095e) (w 0x176a126c243045e 0x73c024810f0612 0x43e04381f5044e 0x274376801d0bb5))) (q (q (w 0x12e426d85970a12 0x10c4087892f114e 0x9a40d488c912ee 0xa9c30785cb023a) (w 0x7944618837055a 0x17bc12680870486 0x229c2608154803b 0x43e00e824302b2)) (q (w 0x1a5408f82150e29 0x47e497824303d2 0x250c00588f90c0d 0x50407b85db0c12) (w 0x183c14b813501de 0x10c429e811d0bde 0xab415387971192 0x90c00e810f023e)))) (q (q (q (w 0x66a00ec24d010e 0x72077c15502b2 0xe742d5401d8482 0x90c3b8816b1176) (w 0x3de11385a1027a 0x17cc134844d10a5 0x47e183874e821f 0x1afc48d82170209)) (q (w 0x7d4043859f0b46 0x1ef409d8141023a 0x3dc497813d0b56 0x7f429541358b42) (w 0x7d409e810f0c3a 0xe743de8269125e 0x5bc26889150972 0x207c15687b9085e))) (q (w 0x168412180f7026a 0xe74079838681ef 0x168409e85ab01ee 0x47a00ec01d0b4e) (w 0x24bc11781f5010e 0xf38486 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1058467971176054881),(5,309514329630138465305336471574),(6,130868618266211813188427790),(7,122060287369351),(9,14832845006),(10,842274296932130951),(13,67102688732522308774772871),(14,1080985969313136718),(15,1017935575670792342),(17,38884340952089902338576044580126580750),(18,309519165923789298674753200160),(19,8634058098081557733406),(20,12617998475),(21,1508759207657734176),(27,1071985919098216587),(28,39881018525342558964644665672843083798),(31,589326562163440389589654667403),(35,66498447071048940483936394),(38,96217939001483),(45,864778000343957537),(46,105563586494497),(47,1058469622188753101),(48,1860004240370647054),(49,999912378652082323),(51,999911280952418439),(52,86871888109601),(53,11946483758),(54,4503239689706928515274841466798220),(55,972894078214807688),(56,102815746941075),(59,15167873171),(60,123155503390753),(61,1058448728715944075),(62,139103993028781),(63,123709018456264),(68,123160269168815),(70,97868280176775),(80,9298212957725321977899),(82,846779546028277914),(83,123160269168827),(84,67103500542411431142834310),(86,4543794599350173914218779511013524),(87,29319845686869884500394006),(88,534854175943384603354314457224),(92,846779546028187782),(93,85772108046369),(94,38884340952089902412651269944693350430),(96,999887088878067859),(100,122609707999398),(105,120407194820742),(109,120409073868934),(111,549711876443407409131537268882),(113,981886983952629915),(114,1076465869292830766),(117,309519165923766780676683456544),(118,8302034753247350784207),(119,71939720181065430515179692),(120,86446239720617418101612566),(121,58336795678420720412778525),(122,1837521980254421017),(126,1053937981860438159),(133,309512515282083774287235506190),(134,940906974040069923420387377230),(136,1827037),(137,15034212545),(145,14508844018487257410519054),(147,38884462676264130927638662805811617806),(148,14497210503),(149,87421711761561),(150,1085486271613731000),(151,1008911880251736097),(152,827016490425324027076103684110),(153,12986944727088460570656),(156,123705729687694),(158,12952805423),(162,1044959371317436567),(163,1099000369366319310),(166,1819489987075645487),(176,1080992018573099158),(182,101716906614955),(184,999917877820973194),(185,16376332457),(186,127557510299827),(190,32038452888361113923944458),(192,102815948431406),(195,842272097640358027),(199,71032730812578761746538634),(201,76171182131347190804078731),(203,343044507442818028933417540403493760925726),(204,1076485117055426698),(207,7018308004812538888719964559761467),(209,386576056749472643801173466243810168381466),(210,106115490078894),(217,1008928924962914351),(218,227808473021317092718367973402),(221,1059696320886729280101571313679),(223,8191345281055143190687),(226,869297544165163175),(249,131954080415925),(251,373830108576055336),(252,1053948428227616942),(254,9298240005718076661856),(258,1085463729074946190),(259,7342811698354348181614135569932316),(261,309514329630138468605683433504),(262,986391134141218973),(263,792357796324581012256233742368),(265,14698496154),(268,309512818472836928721450778650),(270,14508844018487257410486286),(274,132507124498601),(283,97868213043343),(285,871585958838908400247044276256),(287,15571099801),(290,96218610081942),(293,15570837685),(295,11946762390),(296,12550619286),(297,67103537386355034053369998),(298,106692315775975040398090319),(299,71938207521027039251513483),(303,851278747542053002),(305,1292583126337929242),(306,828749752409604142),(309,11806208973589042167833),(312,702645109115854879),(314,1842040971433844776),(315,1630397080600928330),(316,1558330689396105298),(317,326707962783631590345684870419375683993740),(319,24181431311140196295327758),(323,981886983817388059),(324,1008911880117485601),(325,139103925895334),(326,71939794188743398680830158),(327,15101321294),(328,106693237896980102620905498),(329,6490881161593364950576795578990623),(333,1080988717488169110),(341,8670987650767506497709),(343,126035128817742714512039967),(346,14020498342264422498361),(349,1085491220153868441),(350,39881586512057762335909090680954421278),(351,999917878626607305),(352,8855301932278463569979),(356,8892402616801510686893),(358,86745039680267266334089247),(359,14698102934),(361,14027399352),(364,1139542659469582504),(368,37480722275694266527842348),(369,57491484122092335728539755907505143818),(370,222656742391880),(372,8670969628123868012742),(374,8670969634721743126733),(375,70730351792736862400528523),(376,8670969634171181932686),(381,7464550728467797809687260811755567),(382,856720400505552597449374777372),(384,8855419042361449373723),(385,8265006123021954187297),(386,15168110739),(392,9298244511517398925481),(393,279807093454649707523289243680),(395,10552519497137359413270),(397,12322906976431257542726),(400,131956429406289),(401,8191286701821508427915),(402,122060488695943),(403,72846562281876172924600518),(404,936862535504150670),(406,8781650092566125043851),(407,91282754745906970233266218),(408,8892330556458291216526),(412,1008911880251703329),(416,1013429227197423769),(418,123709286916303),(419,105563586043937),(423,12987016787981905813536),(424,309520072249192106574746091552),(425,594283158208390865837534789774),(427,7464550728467797728603775821422622),(431,15168397459),(432,8855491084563197567006),(433,2810220604971565263297485191313673798757335062),(434,123158188458017),(435,14020088505352482938909),(436,1085498367181136048),(437,117111881121927),(438,16376406200),(439,9298167939323516395550),(440,65289853522512868277403784),(441,23879015370789649801011222),(442,343044507239979069756640354347108956110878),(443,8265006121920630620221),(450,1458329),(454,5801308950768048777592174132060182),(461,15101272268),(465,9298167922280885215325),(467,122608431923247),(468,846779544417419398),(469,16980345020),(471,9298140900131283918875),(476,16175005865),(485,126037084298715317290639386),(486,8781492450084345192587),(489,123709890977992),(490,15101288653),(492,9335052420824927125704),(493,121510733349021),(494,16980336857),(498,14698610886),(502,8191286701271417012363),(506,34156139369260889183739936),(509,102815008645254),(520,132504104542368),(528,309520072839559989372977274906),(535,118760209195168),(550,11585037196439035723823),(552,8855491120847081283680),(574,455589439917763151975300726815),(575,1826906),(591,16980517057),(610,13577312602189237706800),(624,1139544862318362829),(631,10671546506),(632,224853617901608),(634,3514655),(635,3547451),(636,309519165923766794971811274812),(638,3514653),(640,1292601820317581404),(643,16376070297),(644,3547423),(645,213308745809960),(647,5111761502069282085085689812615227),(648,3186987),(649,8191142586633432547467),(652,750248187656341085507639566350),(654,3481903),(656,3547439),(657,10671571086),(658,3383611),(659,3416379),(666,3547457),(668,16040878255),(674,3383631),(676,3481935),(677,1364634672860545038),(679,3514715),(686,14698610823),(690,16376414395),(691,131954280636463),(694,3416427),(699,15168413909),(702,97318457368710),(708,15168348338),(711,3416445),(712,264946977058585753522872246294),(744,1004398935513677966),(755,102816015368326),(786,103366643605651),(790,3383583),(791,2629919),(792,19647258394225192691089440),(793,10551947470165694996502),(796,8264979067335235330075),(797,9298140884736309698590),(798,29319698112917294823981078),(799,1080979921395146919),(800,129360597014754399646646298),(801,1013430323420307610),(802,1071970520835145863),(803,11806425149669892284448),(807,842260551895761030),(808,10551947470165694996494),(809,86441775180659589822799886),(810,123158188507169),(811,122059818082454),(812,1085496714558021771),(813,1085473625753428145),(814,19647258443765338347929626),(816,15570763929),(819,106115422879917),(822,3514721),(823,279803768724178326555694850080),(824,309517654212968340240143351840),(829,102814874558598),(830,3383643),(833,2580767),(834,3121499),(836,19647258430254539801411598),(837,27808651527886044909617183),(839,3481963),(840,118759605239975),(841,16980312233),(842,106114953126063),(844,16980312248),(845,869297544769192109),(847,777488611213829415970521333810),(849,29319845722916825407553568),(851,37783211921949165929889821),(852,8191142586083341156491),(855,16980394162),(856,19647258394225192422604814),(860,3416411),(861,16980443352),(864,990912328639307915),(865,1134992872366907451),(866,8265123215508995563547),(867,14508844000472858901004302),(870,3481969),(871,1135030266030686301),(872,1071985917487980717),(874,128105185681579),(875,19647258443766438262210586),(876,19647258443769736931311642),(877,8633918497494601515146),(878,134156459065519),(880,579413066993516285054074077322),(881,71939720181062681064751242),(882,8265136746105329164440),(883,851283145454321821),(885,869297544232272040),(886,15168397490),(887,113810192195719),(888,1071985919098314891),(889,123155906756641),(890,96217938935951),(891,1071960626908471438),(893,1085491220020134095),(894,131945757810735),(895,131953072807985),(896,14020088508102268911676),(897,999914579822821519),(898,999914579822821510),(899,123708951306390),(901,16175055023),(902,134156526485704),(903,7084252354570109820987),(904,15101296848),(908,115462613680263),(909,8043730777923791315082),(910,7084387452663326171179),(911,121510196502728),(913,97868213043334),(915,132506252378321),(916,12550717590),(917,1013431976446238880),(918,12550750362),(919,8043618117555973234715),(922,122060489293974),(923,122059885191318),(924,1237130),(925,999919527894032538),(926,15168323771),(927,1292566082363932698),(928,123709958013078),(929,130304812941480),(931,986391685037965471),(936,104576695564622343550132250),(937,8781650092566124912779),(938,8043618171433854951451),(940,129205166882955),(942,71939757254709658328088714),(943,7969939309027394764934),(946,122060287918215),(947,8781650092566125297799),(948,999917878626599112),(949,111225344855148633803726895),(950,134156526559432),(951,12765561280206010277919),(952,101167016558760),(953,1515692),(954,15033966639),(955,76170923687756981402411164),(956,14497095861),(957,1851573),(958,16980476124),(959,134704738484374),(961,139104328548529),(962,981886983818403975),(963,131957033336999),(965,1720501),(967,123709152673992),(969,71939794188743398680805580),(970,1085473625149415592),(971,12685058214),(972,1076448282543308939),(973,8781713157805120503947),(976,940929338872220079165249380378),(978,139101174407344),(980,101167016583342),(981,1878069771875614780),(984,1013431975908999325),(986,1292568831210225696),(990,15772401871),(991,103916265373864),(993,122060287426643),(994,37783211917454912755327005),(995,981899631557959818),(997,12765628834750780817487),(998,16175054894),(999,118761349963929),(1001,12013895848),(1002,8265069192108837552161),(1005,120410080518283),(1006,12987070831177367224352),(1007,8781708621766947348622),(1009,132506252443808),(1010,12550865062),(1011,12953551024),(1012,37782916796570231252451357),(1014,86441553765684210439553055),(1015,1777868),(1016,16175161566),(1017,11806479192865622130720),(1018,11806479192865622065184),(1020,102815478497427),(1021,1769653),(1022,15571026089),(1025,999917878827925704),(1026,15348200029416728420384),(1028,134154915578028),(1029,1067475172176052429),(1030,869297544769167533),(1032,102816686653608),(1033,122059885191352),(1034,67706967170390784734363800),(1037,1288114707726852110),(1038,256733219259744274),(1039,12953551008),(1041,1851605),(1044,34155991763778153507848224),(1046,102815075917971),(1048,1013411081966837913),(1049,102815478440071),(1050,123709622460623),(1052,122060556427466),(1055,37781330205425513064038426),(1056,123709890822301),(1057,11584825526706189361181),(1059,29319845736440270149992480),(1060,71032730835103358228185226),(1064,1585388571379499040),(1070,1135009371148263485),(1071,15033966766),(1072,101166211129482),(1073,16376479922),(1074,16175055055),(1076,8302034751047723122845),(1077,16980394171),(1078,1071985919098724522),(1079,113260301246479),(1081,1914091971288039472),(1082,5801279234161443803717103689916438),(1083,8855274911783164182555),(1086,7600923336362504347663),(1087,986391134678106271),(1089,102816283992218),(1090,102816753819818),(1092,106114684625056),(1093,1085497268340654256),(1095,999912377041444998),(1097,96217939001479),(1098,11946811527),(1099,1135028616763613340),(1100,109412078534791),(1101,16175194339),(1102,623989790068521253647527706780),(1106,131957033476263),(1107,134156526223527),(1108,8892344075504718643412),(1109,122610110628006),(1112,864778000075071521),(1116,87421309042826),(1117,15571026113),(1120,1049460773465243854),(1121,1139516820946280621),(1122,1071953480082833547),(1124,15772401839),(1127,1013431975909359776),(1128,12987016787981637378080),(1129,13614206068893428342816),(1130,12349202567),(1131,788225054022451334),(1134,8191075032089131860107),(1135,15973703839),(1136,71939794188743396533059756),(1139,76171182144862937689718954),(1140,12765628834200420999194),(1141,8043492070650799120522),(1144,8191286724913870004366),(1147,123709890961565),(1150,16376414427),(1151,4543804502870635771214118203359380),(1153,12617998506),(1154,12550865031),(1155,34155253799430815851380785),(1157,15168028819),(1158,76171182144862937689759914),(1159,11806713413031996907552),(1162,16980443320),(1163,981870484633411611),(1164,86446239585456102966550542),(1165,128646820257835),(1167,711654509138894875),(1170,225322920576877649162462814222),(1171,15638159561),(1174,11806425149670160719904),(1175,12953469094),(1176,1013431426757140633),(1179,1837537373954220104),(1182,76169411027718040785748122),(1183,138553095626845),(1184,131947905556559),(1185,131955220553809),(1186,999914579823100054),(1188,842267148361449518),(1189,10551893420373096783894),(1191,279807093454708262015361998880),(1192,8302034719708286206094),(1195,792357796324418850233786949664),(1198,1425561),(1199,126035128817742714847584287),(1200,981871590655615111),(1201,981886983952621703),(1202,8191340770855560069259),(1207,113261375897615),(1208,842270998598467723),(1210,1826846),(1211,8855491110951476633678),(1213,9298212975316300472413),(1214,41875144472763757057525538908229812372),(1219,10551803340134145040398),(1223,8855491099955487432747),(1225,131956496572616),(1226,1851539),(1227,7600896314764337471503),(1228,10551974491763392094230),(1229,128106930692230),(1231,8302034751047253360797),(1233,711652310518341665),(1234,999917878626623689),(1237,856730678146176996341057290266),(1238,69291121041790809157195973726378098714),(1242,104876713198547078530416663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2559904,get4 s2559904 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2559904 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de412588a5125d 0x1e5c15440f783f6 0x219400e410f8472 0xbf41398616803b) (w 0x149c35c8259076a 0x47e48b89190a06 0x1e5200ec01d0b4d 0x104440f82ad0cb6)) (q (w 0x21942d341358486 0x7414781128337 0x8a40b58144803b 0x9f40aa8201049e) (w 0x90c0fc8431034a 0x4f430480a70f7a 0x8a2053c01d0b42 0x5164068201038a))) (q (q (w 0x29e00e8243014e 0x24ba0a2c2430289 0xe7434841e58402 0x90c0f282010d36) (w 0x1ca200ec01d014e 0x20ca00bc019002e 0x6a431240198022 0x268c2ef40a780e2)) (q (w 0x1cf20f4c5d906ea 0x1c403a80a70332 0x14e42f34071800e 0x14038825100ee) (w 0x181c06c886e80e3 0x14bc30785cb0796 0x1a2414e807d0506 0x22140ef826902aa)))) (q (q (q (w 0x114c30685fb1206 0x14e42d084310f7a 0x55c275819b003a 0x8c411581690466) (w 0x29e12880b30402 0x12cc00b84cb0715 0x176a0ccc2010456 0x6642f341f98f8a)) (q (w 0x7e43074199814e 0x172c14280d50c0e 0x240aa867b01b6 0x57424880e51206) (w 0x86c0cc81b9039a 0x1cf425983550972 0x8ac1288169014e 0x1c4100801d0462))) (q (q (w 0x8cc48240a789d6 0x14b4303829301b6 0x414281862d0796 0x172c30785db0242) (w 0x24f405982690bf6 0x54c14282010506 0x2bc2d540db803a 0xccc1a283a303d2)) (q (w 0xec01983830652 0x16c04f800901ba 0x12cc2c484b90492 0x168421887710e7a) (w 0x1c406d8491091a 0x2cc0a78269010e 0xa141008283127a 0x22e206dc01d02a6))))) (q (q (q (q (w 0xa0c49e80db01aa 0x80400e8153050a 0x1b740af40db80e2 0x3960a8821f0f2e) (w 0xe2090c09d014d 0x14e421885a10f7a 0x32c14c805b10d6 0x36c1348087003a)) (q (w 0x13ac07281210336 0x29c04880b30402 0xe627580710012 0x55c065c2470fc9) (w 0x159c37985a50c62 0x2441c18329068a 0x124c39e858902aa 0x1d640c684310b42))) (q (q (w 0x5dc0048035007a 0x1c400e80390e5a 0x66c05380db04d2 0x80427580e50242) (w 0xea201ac0a7013e 0x29c01a8029013e 0x110c24584a6806b 0x29e0ad80ca8073)) (q (w 0xc9a065c15d0b41 0x14640e140db8912 0x77c4c740e58096 0x1a603485a48243) (w 0x12c20b4c4031071 0x101c0df418d897a 0x66e20289648333 0xea20dfc40d07d9)))) (q (q (q (w 0x1b0417741cd8052 0x7e600183fa83d3 0xfa033c2b100cd 0x40c43a403f8922) (w 0x85e081838c842b 0x1ba10dc2b31325 0xff4467406f874a 0xfe202803e8463)) (q (w 0x18a11cc23d05b1 0x3744b84063812e 0x9060f4800881bb 0x12402587df0b41) (w 0x93648b872e8497 0xdb2139c1590b41 0xa2a13ec243097a 0x230c464815502b2))) (q (q (w 0x7cc0aa42858486 0x207c12182ad035e 0x7cc1ce842e83e7 0x111c07b877683e7) (w 0xa2e12184d505aa 0x1c443c38927112d 0x13542ce85b101e6 0x5041ce828b0486)) (q (w 0x4ec2cf81f3023a 0x1baa079c5a303e6 0x5140d2413b8cce 0x1c4275414581e6) (w 0x5ac1ce87fc834b 0x1f940a282a50276 0x9f412181f301e6 0x4ee121878281e7)))))) (q (q (q (q (q (w 0xa140a2c0f310bd 0x4ec07987a50226 0x3cc04488c88277 0x1b843f3416b828a) (w 0x90c46a816b0d2a 0x240a280f703ca 0x90c497822f00e6 0x24121830480e7)) (q (w 0x514218807302ba 0x51407980891192 0x8bc31f870480e7 0xc6404e80898456) (w 0x1cc0018243003a 0x16aa0b5c0f30226 0xf7c40a41e581e6 0x7a434a8091056e))) (q (q (w 0xd6c41187051026 0x90c00e831901ee 0x10c4039800301e6 0x7418c808881ef) (w 0x22603980030486 0x4f42d0816b01ed 0x4f42d088c903ca 0x21c04441e983ca)) (q (w 0x16c40f485a90016 0x79400e83191286 0x10d418d40898276 0x1b3400083570bc2) (w 0x105c2af85630a8a 0x7418c863b0bba 0x407b413b8276 0x22409d813d0b42)))) (q (q (q (w 0xc640f2894302d6 0x3cc08985a3003a 0x51440681c48003 0x612180010fca) (w 0x71c0b3821f04ad 0xc453857d0392 0x43c34a885e8113 0x47440f82ad0112)) (q (w 0x1cc07982430002 0x7bc0f887d28003 0x1dd43e640738002 0x4b2044c0010226) (w 0xe7403f878f0696 0xc6424581ed06d2 0x90c0448001003a 0x3de09a800081e7))) (q (q (w 0x40f682430f51 0x107c252407380e6 0x110403f410f89d2 0x6dc00e83190952) (w 0x8440a08201052e 0x3dc03987e7093e 0x13aa00ec0010112 0x7421184d5093a)) (q (w 0xa5c0db810f0486 0x127c10881410402 0x22407b80730fce 0xe7445d401d8002) (w 0x87c1b6407f8112 0x403f844302aa 0x90c03987e70112 0x53c07987708003))))) (q (q (q (q (w 0x6121801d0002 0x14a427a82170b3d 0x8bc04385a304b2 0x3e4059896302be) (w 0x7d420584030292 0x6cc4ae80790ee2 0x186200ec5a10002 0x2840bd87a112f6)) (q (w 0x140c293858f04b6 0x167c05f8073820e 0x1e632a886f0b52 0x175a03fc2230969) (w 0x1ce432040238046 0x2f448b891909ea 0x102436780230d86 0x41d3840b07fa))) (q (q (w 0x10c403940898806 0x8c36180bd122e 0x100c1fe812f0d9e 0x102c00085a1074e) (w 0x8cc34c40738812 0xe9c320829f06fe 0x117c10340bd8002 0x2f4134826d09ce)) (q (w 0x18b427a856d0a5a 0x49c48b89190a06 0x4bc08884030812 0x41d383fd0816) (w 0xb7c1e481b4817b 0x17142eb891f02f6 0x176c2ee85df0bc2 0x3cc05e807281e7)))) (q (q (q (w 0xff400085a1074e 0x1ce20484030816 0x12da05ec2690755 0x7d41c080f38862) (w 0x44405e82590c82 0xff4000840b025e 0x26ac21887a0817b 0x2f436786c301ef)) (q (w 0x149c35c858f0b4a 0x245c48c850309ea 0x4bc20482bd024e 0x100c1fe80010816) (w 0x1ae42c780f6817b 0x245c48c85030a4e 0x8e13880230d86 0x8c07bc0010b49))) (q (q (w 0x1162011c59f0d9e 0x19640f384a50f8e 0x14ba087c471030a 0x44e13787f5055e) (w 0x49e13782cd0ca5 0x1e4a096c193031d 0x24340e94135890a 0x128201bc0370277)) (q (w 0x11bc14684a50daa 0x3ec02d413d90da 0xebc4d5405b823a 0xbc08041418bca) (w 0x1ca071c0e901c6 0x5164ba85a10096 0x5140d986a70b95 0x183c1fe84090b42))))))) (q (q (q (q (q (q (w 0x25f407d416b828a 0xecc342810c81f7 0x436303860f078e 0xa0c347827704c1) (w 0x10841db86cf0aae 0x186c228861905be 0x63e30886090c3a 0x16942d8820b0b51)) (q (w 0x17ba0dac9430b46 0x7162ed8607017e 0x47a0e3c0bf11d1 0x4020e4c5a310de) (w 0x2dc21041e58292 0x17e42fa85f70b8e 0x22c205bc5ef0be2 0xc0a0f4c11d1112))) (q (q (w 0x7a608e81e91112 0x18542fb81270c05 0xc3422a41ed8c46 0x5520f7c4e9062a) (w 0x240c480a7814e 0xeba0f8c1931092 0x146c091858f09b2 0x25d4437832f0ace)) (q (w 0x1bc402d80ff0d9e 0x65414a81ef08be 0x444274813511c2 0x20c20580010b42) (w 0x26540f883fd12ba 0x5dc20184091046 0x1ae412682fc826b 0xcbc2b3851b0246)))) (q (q (q (w 0x16c367897510de 0x1d7407480ff05ba 0x4d40d4818b0356 0x168408884e902ee) (w 0x2574041840b0002 0x208c4ca81f107fa 0x712091c4090806 0x4d63628301129e)) (q (w 0x4d408385010b61 0x3fc367897510de 0xc422f81b700b6 0x212422e84570de2) (w 0x6cc0f8812311ce 0x13a44ae85a10106 0x208c08884030812 0x102c000899507fa))) (q (q (w 0x136411d861c8063 0x140c316858f0abe 0x24643aa81068247 0x656123822e826b) (w 0x5540048159013e 0x117c22b81850322 0x10241fe84e90246 0x5540c2813a8247)) (q (w 0x4d404380490ba2 0x13a44ba812301e2 0x100c018812d132a 0x1bc407441238812) (w 0x100c36781228277 0xaac14a412387fa 0x7c60a480fa83df 0x20c0f8805b0245))))) (q (q (q (q (w 0x4ec411811107fa 0x7bc274840b132a 0xc42048403025a 0xdc42441238002) (w 0x9140aa8185006f 0xc40918091025b 0xc6201840909d2 0x48e274812d12b9)) (q (w 0x202201bc4e9006d 0x100c1bc8037030a 0xc425c84b10812 0x12c41bc8808806f) (w 0x4d2096c0310972 0x25d4296862d10de 0x8cc0f8805b12ae 0x8bc00081b3036e))) (q (q (w 0x1bc40c5815f08ae 0x20c27480030326 0x100c1fe83810246 0x12c41ae88230812) (w 0xc425c80370b42 0x4b40a7840b0222 0x1b3c0e489748277 0x407f82dd00b6)) (q (w 0x6240d589630eba 0x4ec424825f0012 0x20c01b85a1025a 0x7d41c0835d0246) (w 0xc425c84b30962 0x102c201840909d2 0xc6411811107fa 0xadc22287ef0ff9)))) (q (q (q (w 0x1e4c23881551046 0xc42018409027a 0x59c455403189d2 0xc4401bc2470772) (w 0x7141b1412389d2 0x7b40ef84c4825b 0x1b3417d812d0096 0x10f40cb82170a0a)) (q (w 0x16840d984d503d2 0x3bc043809106fe 0x102427487e5045e 0x102c00083fd0806) (w 0x3be0188123029e 0x183c3ea80250c19 0x12c4cb86090c16 0x41c05988fe825b))) (q (q (w 0x4ee0e0851f09ea 0x16a09ec1ed0c35 0x4ea02dc11d01c6 0x4b4039813d03be) (w 0x102414a805b032e 0x6cc4ae81110806 0x41fe840b0b42 0x1cf41c085e68277)) (q (w 0x5644ae80830276 0x53c4ca815702b6 0x48e41180310246 0x3ba064c0c90e79) (w 0x12dc11184d502de 0x654091837f0702 0x3fc01140ef8246 0x3a402481a90356)))))) (q (q (q (q (q (w 0x48e46281d503a2 0x52443780fb0111 0xff420584090caa 0x175a044c0010222) (w 0xa7c03c852d00c2 0x3ec05980e304d2 0x19540a4886f00e6 0x20c09185a10366)) (q (w 0x102427481550492 0xc441181110806 0x102c000899507fa 0x8bc11980c901de) (w 0x21bc080807280c3 0x6c40d785a10292 0x4441fe840903ce 0x2574041840b0002))) (q (q (w 0x206c07f407983ce 0x4b429680730c5a 0x16840d981970546 0xff408884030812) (w 0x2f2039c40b0002 0x75c02481490202 0x13a4041805b00e6 0x4441fe840b0806)) (q (w 0x6bc0d881d90002 0x3a202dc079034e 0x92402d40738066 0x8bc119806102aa) (w 0x3bc4ca80311046 0x40f2405b8192 0x524074804680c3 0x72020c041008a)))) (q (q (q (w 0x9a40d781a903a2 0x1024274804100c2 0x4201811107fa 0x265404180c90816) (w 0x12dc11180ef02aa 0x16c04888230702 0x100c2048022803b 0x75a011c3fd0816)) (q (w 0x8c02486e30306 0x1ae40a0869f028a 0x4bc07885030a4e 0x7d400e86cf12ea) (w 0x2441c084b702aa 0x13a4064805b010e 0x100c01883fd0812 0x76077840b0002))) (q (q (w 0x1161138381096d 0xa8c36189ad0a5d 0x2dc0ec850f122e 0x240c1820503a6) (w 0x8cc0b5800102ba 0x8ac0aa83550972 0x102427484b70966 0x7402280ef132a)) (q (w 0x102c09784030d9e 0x1244ba83fd0002 0x134a02dc0310046 0x1861108379095e) (w 0x143c48b86c30dad 0x8140e980b703b2 0x25bc000815d11ae 0x18425881550972))))) (q (q (q (q (w 0x8c024805b03ea 0xc420484e912ea 0x1b3c00e80ef132a 0x4205812f0806) (w 0x12bc3af402387fa 0xe141d2866105b6 0x208c204824900de 0x744ae815d008a)) (q (w 0x8841bc80ac80b7 0x8c02d84b30962 0x208c1fe840b010a 0x7402289950002) (w 0x12cc11085068047 0x266c1c4405b803a 0xe141d28661095e 0x25740ae805b0492))) (q (q (w 0x16e00e80450812 0x40407d80730ded 0x10600080410292 0x57c00189630111) (w 0x13a40aa80410b42 0xff401881110806 0x8c00e80ef0816 0x2654411805b0106)) (q (w 0x63c072810c8047 0x195425181b3032e 0x5dc0d681a70b42 0xa0c004890302ba) (w 0x55c00084e9030e 0x57a020c1550402 0x1040708961079a 0x2cc0aa82330992)))) (q (q (q (w 0x94425c822b06aa 0x8c2b282010e7a 0x2654077801d008a 0x102c201840909d2) (w 0x16aa00ec03107fa 0xde43494023836a 0x1df2018c01d031a 0xc4020c3ab0e86)) (q (w 0x241a00ec01d0222 0x157c24c826b0266 0x141431686cd0a5a 0x1dfc1c440318676) (w 0xd7415884b5058a 0xec00482f911d6 0x98414186d112c2 0x100c20484e90312))) (q (q (w 0x55410088830816 0x1df201dc01d0862 0x17ea022c3ab036e 0x11202dc5ef12be) (w 0x76412540618222 0x16dc2e181270226 0x16fc2dd85b90b7a 0x76408985b080df)) (q (w 0x43c01140738b56 0x76403983a70b42 0xd3c0f6407389d2 0x18142d083c7021e) (w 0x1e627483a70bfe 0xe4c1c882e10061 0x18b42af88d1069e 0xb940a681c08063)))))))) (q (q (q (q (q (q (q (w 0xc7c1c983910876 0x222c2d083330832 0xc409e810f08e2 0x11240ce8133024e) (w 0x157c28285490a3a 0x1944316852d04d6 0x6e40be40318496 0x1ce40fa80210ee2)) (q (w 0x96c12c823302ca 0x9bc3fa810b0c82 0x1e413580310c3a 0x13d4293852d0abe) (w 0x92c32885030c5a 0x1bc224819d00e6 0x102c19c80610862 0x13a4204840307fa))) (q (q (w 0x28c0824031817e 0x140c2b08415053e 0x16c1e3826f0a5e 0xc4304860f0bf6) (w 0x184218806f017e 0x100c1fe840b0672 0x11fc2d184e90812 0xa6a018c40b0b3e)) (q (w 0x43c04883850492 0x1024201895d0862 0xec000803109d2 0x892018c01d02aa) (w 0xde01884e9006e 0xee0b988a71155 0x93c114837f0d21 0x743b9803b095a)))) (q (q (q (w 0x7601b8031029e 0x1832018c3c70c1d 0x181a01bc5e30096 0xde43fd40318062) (w 0x7600e878b003a 0x19c201dc4910b41 0xd1c2d5405b84de 0x1be17b87da80c3)) (q (w 0x17da039c39b09a9 0x7ac01c40798676 0x1d9417b80a88073 0x21600e816906b6) (w 0x105420c8337126d 0x28e16381a28113 0x190a054c9050bcd 0xd7407940ad819e))) (q (q (w 0xe3c3ee40b78406 0x326092859a817b 0x28e20b80a30829 0x33e002801d111d) (w 0xeac34c86930f7d 0xd641cc838681c3 0x100c19240e3803a 0x11602280e081cb)) (q (w 0x169409282bb0b35 0x474377833881c3 0x942d840e98002 0x1fcc3178632804b) (w 0x3c61ce812881df 0x1b3c2d1811f0b3d 0x20c11680f903ea 0xd43bd84cd12c6))))) (q (q (q (q (w 0x3a421884a10efa 0xb9c174830b061a 0x154008814905ba 0xe941d0871f0092) (w 0xdac32287670fde 0x4a404f82c30e32 0x400283190812 0x4a2008c48901e2)) (q (w 0x4600883430fde 0x3ce18c84090069 0x3fe115878702e9 0x406008800310c2) (w 0x132c110848d10c5 0x154080801b06a6 0xb0c204801101e2 0x4a41d0809f0e32))) (q (q (w 0x8843de886280ab 0x11c18a877c8203 0x12409a80fb01f2 0x10541e181010036) (w 0x14b4299862d0cda 0x8f426582a30106 0x1bfc00280030466 0xdac16184090022)) (q (w 0x4a41d28149071e 0x1544b180f10002 0x3cc04f871906b6 0x6c07f822e8037) (w 0x1c641d080550b3e 0x6e40088129013e 0x4a416183528037 0x3c424880570812)))) (q (q (q (w 0x6c2d540118022 0x3dc00885a101e2 0x3a41d281288023 0x1162008c0f10022) (w 0x6e24682f5065a 0x109a023c05f0735 0xc8202ac4290682 0x10aa02bc3330e22)) (q (w 0x1fc269405f873a 0x741ac84bf070e 0x1c9c1a6880280ff 0x200a041c01d073a) (w 0x3a600e82b3072e 0x302078c9a50ed1 0x302079c1370802 0xac18e40c18816))) (q (q (w 0xf041de82dd0786 0x157c42883ba8057 0x41c13f862d05ba 0x144a015c02b0166) (w 0xd6407840f98186 0xff437d84251152 0x9bc15a87f281f7 0x4061e3821881ff)) (q (w 0x1fe3f7807f056d 0x42e009892707a5 0x167a086c0130ef9 0x9bc12c40c98192) (w 0xff4213410f817e 0x47e16085f68223 0x48e0ae809b0e51 0x99a092c0d10c9e)))))) (q (q (q (q (q (w 0x46c0ff87f90396 0x48c2058009012a 0x256092804d024a 0x1dea08dc0c30d51) (w 0x54411c41238862 0x14e02985a0824b 0x14c2096c3d70025 0x4ce49681df10e6)) (q (w 0x181209ac2330545 0x1f3a09dc85d0e1e 0x11840bf413d873e 0x142c21b8511092e) (w 0x1a642d841418fea 0x840b181a10282 0x1b1c10e82330412 0x1bf4323892d00b2))) (q (q (w 0x14b428286cd0372 0x16602481090c5a 0x162028c0510e71 0x404385a50192) (w 0x36c2d080910252 0x102406d85af0812 0xd642cf805106fa 0x1e1c257822880a3)) (q (w 0x8cc26982d309aa 0xd6c316831680b3 0x164151852d006a 0x167c04383190192) (w 0x159c048837d0812 0x23c42d085a50002 0x402883310652 0x2fc13140518812)))) (q (q (q (w 0x16a42d1831700b3 0xc6400482f3006a 0x36e204835505ba 0x36c084c0c90b49) (w 0x4a404880510002 0x21c03a859f06fa 0x16602c863280a3 0x17b2028c38300a1)) (q (w 0x14203ac13b10ba 0x36e15f8051813a 0x1f92094c1cf0b41 0x560a9823d002a) (w 0x1fba09dc2eb0fdd 0x50625e804509c2 0xc8a07fc0bd01fd 0x9b44214145881a))) (q (q (w 0x5600a80a68293 0x5020a6c6e70149 0x29c33d41418026 0x29e48182810506) (w 0xdda082c73f0209 0x2e6134861d0172 0x2120a9c0bf0209 0x1682023c35b008e)) (q (w 0x79c1644085812a 0x56e1af8008812b 0x19520afc9950011 0x1a0c0a44163873e) (w 0x2f41c341499332 0x1ef405b40bd8cda 0x24c402a4165881a 0x1cb202ac13f10d2))))) (q (q (q (q (w 0xff43a040a7814e 0x59e20282f0827f 0x3b20b4c4030e69 0x7400f40ed87fe) (w 0x20e1a48082803f 0x35c0cd80510781 0x84a06bc2f3080a 0x8fc0a1416b85e6)) (q (w 0xd1412982d1119e 0x1c06680df0002 0xac406b8319006a 0xd6c01984050566) (w 0x6341fc416f82d6 0xacc0b3843102de 0x33406f80330562 0xd40b5835b000e))) (q (q (w 0x59e20280d70632 0x17dc2fc80eb0be9 0x137410740eb8bda 0x964292852d0b1a) (w 0x12dc25c81f501d6 0x10c424485a10962 0xc3c00d8753007e 0x1a401780b31016)) (q (w 0x35c00380df0786 0xbcc0b383d900ea 0xc6401a800106b6 0x6e0b580cd080a) (w 0xadc2bb87bd0861 0x33406f81670036 0xd40b5835b000e 0x1e20280d70632)))) (q (q (q (w 0x6e32a80e100d1 0xbe2d187e90b39 0x18742e783670be5 0x10ec18f403f83fa) (w 0x14842a281c101af 0x70206fc5830af2 0x126c21b84350a96 0x73411540df81be)) (q (w 0x1d2070c201120a 0x33a0b3c0d50186 0x5820b2c09302ca 0x18020b0c6bb0d26) (w 0x8cc15181bd0e3a 0x15a426885350a42 0x20a420c843d086e 0x5be23083f482d7))) (q (q (w 0x1e6a0b9c40112a1 0x23dc03641758322 0xe1a036c01d072a 0x2c600e80b106e2) (w 0x3a0bec6f50b41 0x26c08c801d074a 0x3a0bfc11d003a 0x7408e8119073a)) (q (w 0x40bf83650136 0x26e0008654801f 0x195421680671081 0x3c000811d003a) (w 0x19e00780010212 0x46600780010211 0x3c000806700d1 0x3c000816280cf))))))) (q (q (q (q (q (q (w 0x3c000810900ce 0x1a41cf899e80cf 0x47400e81090caa 0x19c16b800f0002) (w 0x7540b681d682c7 0xd14096842682db 0x2ac033801d0102 0x47408c839f011e)) (q (w 0x23c1cf80b102c6 0x58c002811d0232 0x16000800f0caa 0xf5c08e839f084d) (w 0x4084809b003a 0x19e0008068801f 0x3e000800f00d1 0x172040c01d0229))) (q (q (w 0x274040405d8002 0x3c00280d3023a 0x2060008060801f 0x23e00e8737056d) (w 0x14004811d0181 0x2ac06181148157 0xd94045811d003a 0x20604080010163)) (q (w 0xe6c4348013084d 0x47411840d3803a 0x30c021806c8233 0x3042168009073e) (w 0x10e002811d07ce 0x4e408a80330e35 0xce02e808b027a 0x46202ec11d003a)))) (q (q (q (w 0x9ea021c05d0086 0x4c095801d0fc6 0x30c0a288dd005a 0x10c08e801d0156) (w 0x3c08e801d0066 0xb141c5400f8102 0x4241cf80910cae 0x3c0028001003a)) (q (w 0xb6000800f0caa 0x38a019c00f0135 0x408483450122 0xb6019802d001e) (w 0xce00e80db0e0d 0x47432a801d00bd 0x3e016800f0002 0x34a016c06f0011))) (q (q (w 0xe7c3958067015a 0x3c08e801d0192 0x452021c0f70136 0x7400780d5013a) (w 0x140048043023a 0x3c021811d105a 0x3e239877c800b 0x292021c0870c81)) (q (w 0x184202ec14d0506 0x20fc30e405f8c72 0x4840e0405f80be 0x7438540678386) (w 0x1be00e88c880db 0x22e2f987510be9 0x105a048c01d0fe1 0x222052c335079e))))) (q (q (q (q (w 0x8d4278808981ea 0x250401540ab814a 0x422056c01d0096 0xca02ac01d00aa) (w 0x5b2064c84111ee 0x57444a822f03f6 0x902069c09f091e 0x39406940d5803a)) (q (w 0x196032881c81b7 0x12e402383c309b9 0x7d437684b50862 0xd6c293858f04b2) (w 0xef41eb85c8808f 0x2d600e80b3016a 0x17ba071c01d09d5 0x5042d8407980f2))) (q (q (w 0xe3c3e1876e81cb 0x18cc3ee854f010e 0x168428185610376 0x2fc4648127055e) (w 0x3d600e83c704de 0xe4245809502a9 0x49a04ac1230073 0x3d404a85a10096)) (q (w 0xd5404380bc812b 0x96c34581530a52 0x182c01c85a102f6 0xf1c13780bf012a) (w 0xe600e80f50246 0x105c04ac0870521 0x3a401c83330016 0x2fc072826f078e)))) (q (q (q (w 0x1fa01cc5a90b46 0x222c253846f0882 0x153406b407f890e 0x36025800d0d62) (w 0x2a04bc097019d 0x2e19d834f012a 0x37a04ac06f0b41 0x40c4cb80bd83be)) (q (w 0x112067c5f70bde 0x188c007c00f0fde 0x35c19d80bc81af 0x183a05ec04b024e) (w 0x18340ef800f0226 0x4c03785a1017a 0x8ba05ec0390b46 0x634123815906fa))) (q (q (w 0x95206bc0450082 0xf1c0b784170866 0x168400980d70bf2 0x17dc03c85f5019e) (w 0x1e6218877b0bde 0x187c0cf89b50b21 0xf1c00580bf0206 0x1dec06b85b104de)) (q (w 0x4c03c80bf0862 0x19c21d81308017 0x12c282851d0a92 0x1e400585a10fda) (w 0x18cc032810e8017 0x14d428484f70fe6 0x16c2cb81e303c2 0xc413789770e02)))))) (q (q (q (q (q (w 0xc6305860d0c1e 0x1684099843d1229 0x35c22f8269048e 0xc408683ab0082) (w 0x1dec009800b0c1a 0xe405e80790862 0x7da005c5ab0b52 0x149c23e810f03c6)) (q (w 0x164281823302f2 0x9bc31980ef020a 0x63403784308063 0xe3c2ae80d48073) (w 0xd6c057863d0786 0x1bb411188128083 0xf6c04f802d0862 0xef4167873b07f2))) (q (q (w 0xd6c01c80e9012e 0x117c0174059803a 0xb419085b102ea 0xb624780db0012) (w 0x524020833b0ba5 0x1c140af8087019a 0x1bb40fa80b306b6 0x2512017c01d0862)) (q (w 0xbc2ae809f0996 0x164016843111fa 0x1b41ad80970072 0xb600e800b0b46) (w 0xd6c25e83dd028d 0xae41f2402f803a 0xb7404387ef06e6 0xd6c1e082cf0e76)))) (q (q (q (w 0x243c2d84039803a 0x282020c33300fe 0x7d412c825d04de 0xbc0208431096e) (w 0x149c29680ad06b6 0x2cc08385030c5a 0x12c1ad802b0072 0xb42d0801d0b46)) (q (w 0x2e2d585a70016 0x22015c01d05d9 0x740a3402d828a 0x16600e838a8083) (w 0x45a02dc01d0cad 0x743814065803a 0x1be00e87bc80cf 0x5c203cc01d10c9))) (q (q (w 0x74382407f803a 0x2b600e88c0813f 0x1ec2057c01d1139 0x744a240bd803a) (w 0x18e00e8062819f 0x3c201ac01d0069 0x7407c40d5803a 0x39600e811a81b7)) (q (w 0x692077c01d10d1 0x7400d40f1803a 0x7600e81608037 0x168207ac1b90925) (w 0x6e440840f98a72 0x4160dc87228207 0x3f2046c08d0b41 0x6e448540fd8372))))) (q (q (q (q (w 0x13602685a0821b 0x1b6a036c06d0b41 0x6e411b410f8372 0x18e0dc80628227) (w 0x2a206ec0dd0b41 0x36c2d040a98372 0x45644985a081b7 0x1682072c0e50b41)) (q (w 0x2e42d0405d80ba 0x35e06b85a08173 0x4a069c0d30b41 0x1a2007c00f005e) (w 0x2f202ac00100aa 0x1a609b80ef106a 0x19b4296858d01fd 0x50205ec5290a4a))) (q (q (w 0x6c2cf40ef805e 0x1c0ad401b8002 0xee01d80e281ff 0x24e04982030209) (w 0x1bbc03080c10059 0x4407f402d823a 0x2492030c06f0862 0xccc19485a90092)) (q (w 0x5ec01d800102d6 0x4ec2d5803b0b5a 0x2400e838f06f6 0x63435780510406) (w 0x168c2188011097a 0x3dc0ef806f00c2 0x19f417140498076 0x14b41a8833f067a)))) (q (q (q (w 0x9bc1058021017e 0x244bd86130fea 0xea010c6190c42 0x840bd805f004a) (w 0xc640ef8049016e 0x3dc2d180110076 0x167c2d7806f00c2 0x144383876c8043)) (q (w 0x9625e8431031a 0x197429787ab0141 0x1d414380eb125a 0x1c341e180c90972) (w 0xe7410d803301da 0x9401d81df0002 0x3dc030806f0042 0x10dc31840498b5e))) (q (q (w 0x17941b0826f0266 0x17840ef817b004a 0x1242eb85d90bc6 0xec03780010042) (w 0x8402a809b0043 0x30c0a5402180f2 0x740df8799074a 0x38c086809d0012)) (q (w 0x44010803b0002 0x59c1e380ea803b 0x13c00385230be2 0x42f985f90012) (w 0x7400880210076 0x174a012c06f0862 0x24b4150803f0146 0x1494296858d12ae))))))))) (q (q (q (q (q (q (w 0x1b3c12c84fd0cda 0x30c0b381f50c82 0x27429181050166 0x1c010804f01ee) (w 0x10c400e80250012 0x401d801100de 0x8401d80110126 0x12bc3b6400780f2)) (q (w 0x274019813f020a 0x8401d8011073a 0x20c2003c079000e 0x47403480bb0492) (w 0x84003802d01ee 0x2c2cf40078002 0x3da008c0f7000e 0x35a005c0070016))) (q (q (w 0x7604a81250862 0x19c00f80d30861 0x861ad80cf013e 0x132012c05301a5) (w 0x27c004835504f2 0x2cc045402d813a 0x19f40168115004a 0x17c41e3834f0abe)) (q (w 0x59400385ef0bf2 0xb41a78606804b 0x1b3c320854f0cda 0x13407281670166) (w 0x27400380010012 0x9bc11986d8805b 0x16c413280b303ea 0xb4001811500d6)))) (q (q (q (w 0x84009801d004a 0x27407b800702ca 0xf0c351401d8022 0x31c218802b00ea) (w 0x33c00f808f071e 0xbc1ad8169059e 0x1c074809d0002 0x3c07a80e2804b)) (q (w 0x3dc0ef80250046 0x1c00e80110002 0x169a008c5ab0b5e 0x88c039401d800e) (w 0xd6c1ea86ed015a 0x38c07c839d0042 0xc2010c011000e 0x71c16f854f0086))) (q (q (w 0x167c2d485ad017e 0x3dc2d185a704de 0x1c442d880d506aa 0x1c1ce801301ae) (w 0x4404a84310ef6 0x5ca011c5af0042 0x36c0be80090132 0x22012c13701e6)) (q (w 0x8401280e7022a 0xb12012c0110046 0x274388805900b6 0xc015c39d0026) (w 0x440108023000e 0xc04b80248007 0x1d43d54003800e 0x41c06683c30a06))))) (q (q (q (q (w 0x181439c84b90e22 0xe402080d5016a 0xe741ad802f02d2 0x17b42ec85fb10fa) (w 0x1c42010c0070002 0xf5c1ce835b01aa 0x852011c011000e 0x1d4043892d0c5e)) (q (w 0x41ce802f02d2 0x11c3114025800e 0x21dc4c3802f0a06 0x401b811f0ba6) (w 0x8c0018011000e 0xc01080250b46 0x8e2cf80230022 0x4c02b80df0039))) (q (q (w 0x21bc00085670046 0x32012c0070006 0x114306862304de 0xe740098057004a) (w 0x3dc2d180070022 0x400185670046 0x15c43780de801b 0x176c2f181df0026)) (q (w 0x1c01180f7001a 0x4dc3c240038006 0x4c01588990222 0xe7404e816900b2) (w 0x44001800d800e 0x4b43884003800a 0x1b40014011800e 0x8cc3da82148047)))) (q (q (q (w 0x5a426a80870042 0x44009810b00ea 0xe74077808301f6 0x1c01180030002) (w 0x222005c59f0016 0x6c0014011814a 0x7c067400b8016 0x237c44d809d06b6)) (q (w 0x6e0058003000e 0x1e001800701dd 0x2cc0fa81130a45 0xb7c05e8101089a) (w 0x9bc04e85ad0b52 0x16c400e893f1236 0x168c07b80810122 0x8c005801b000e))) (q (q (w 0x2c00685ab0006 0xa003c0d90007 0x344001400b818a 0x6e1008002801b) (w 0xa00ec1810005 0x1d64001401f8e7a 0x8e39480028043 0xa012c1030005)) (q (w 0x1594001402b90d6 0xbe4818002805b 0xa018c7e50005 0xa400140338cf6) (w 0xde08780028053 0xa01cc72d0005 0x834001403b80f6 0x1060cc8002807f)))))) (q (q (q (q (q (w 0xa01ac0350005 0x944001404381ba 0x11e1d18002808b 0xa024c7470005) (w 0x64001404d80e2 0x5e00b80028033 0xa027c0a90005 0x1f4001405183f2)) (q (w 0x15643f800280a7 0xa02bc9490005 0x54001405b810a 0x17602e8002802b) (w 0xa02fc0a70005 0x3c400140618172 0xe070800280cf 0x1a612382730061))) (q (q (w 0x7400a835f00ad 0x4a2037c0950862 0x240d780cb0032 0x1dec02182990033) (w 0x6c015835f005e 0x10c4034806f007e 0x15a01fc001012a 0x201200ac01d002a)) (q (w 0x2cc13486cf135a 0x5401c802f00be 0x1abc00f809706aa 0x6c01f80950862) (w 0x1b42d780350632 0xe402384f880af 0xd5400e800900c2 0x5542d8809700d6)))) (q (q (q (w 0x18643bd86af003e 0x15c30880950862 0x6c0348001007e 0x1b42d780350632) (w 0x234019805c803b 0x6c00e8339025e 0x7602d800100d2 0xe400ac0670029)) (q (w 0x6600c802e8067 0xe741c28143015d 0x1dc14c80190086 0x1dec357858900be) (w 0x2542188001005e 0x6c00a801d0066 0x191c2d7401580b6 0x2ac13a829e8033))) (q (q (w 0x157c00881db03ba 0x2cc02240118a5a 0x544a58107010e 0xd400a804b006a) (w 0x70c0bb805e803b 0x5440a781570532 0x5401280310006 0xbc1198018805f)) (q (w 0x1414316851d0a5a 0xd400a804b003a 0x24400785a50b3e 0x234c3b5400f8212) (w 0x6600a83610b5e 0xc2015c4310055 0x191c0e0823302ae 0xaa018c01503be))))) (q (q (q (q (w 0xf1c3e54033801e 0x7c37683550bfa 0x180421880350036 0xcc2d8800f0bfe) (w 0xce400e85030d72 0x1ce400b80588073 0xa7c13480290012 0xbc01682330996)) (q (w 0x12c071804d1136 0x141428e8035002a 0x16bc00e862d0a5a 0x12c01980390062) (w 0x141428e8035002a 0xce400e862d0a5a 0x8cc13480028053 0xd842d780190626))) (q (q (w 0x92001c035002a 0xee429a8011026a 0xec41c7855b0cfa 0x17741b78027108e) (w 0x226c00f86ed06aa 0xd400d801501c6 0x16d42d885df0006 0xce401980290bb2)) (q (w 0x1c9c3884003801e 0x226c37685890026 0xc2007c01b01c6 0x1414316851d0a5a) (w 0xd400a801d0096 0x1400785af0b3e 0x13a001c00301ee 0x54029877309de)))) (q (q (q (w 0x112002c01b0076 0x192007c00709de 0xf407e80410dca 0x15402480210352) (w 0xc00a8007001e 0x1400140078036 0xddc1e540058056 0x14bc33785cf0c22)) (q (w 0x2c11982a30d9e 0x11411581df0166 0x6c00a809d0b5e 0xc00285b1006a) (w 0xa22002c0070b4a 0x1600180050162 0x5c01684cb00fd 0x8ac00680090862))) (q (q (w 0x14404e80370046 0x244003c01b002a 0x1fa002c0050006 0x8c0048017073a) (w 0xec00a809d00c6 0x1400180070036 0xc18c80348007 0xd83850002)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h8 h59 h72 h95 h115 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u51 := (R (R (R Z3912 u8 8) u72 72) u115 115)
  have u60 := (R u63 (R u59 (R u51 Z3023 51) 59) 63)
  have u57 := (R u63 (R u59 (R u51 Z3029 51) 59) 63)
  have u43 := (R u63 (R u59 (R u51 Z3035 51) 59) 63)
  have u27 := (R u63 (R u59 (R u51 Z3036 51) 59) 63)
  have u91 := (R (R (R Z3901 u8 8) u27 27) u72 72)
  have u107 := (R (R (R Z3907 u8 8) u43 43) u72 72)
  have u121 := (R (R (R Z3915 u8 8) u57 57) u72 72)
  have u124 := (R (R (R Z3916 u8 8) u60 60) u72 72)
  have good : Claims4 f s2559904 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u121 (R u91 Z1274 91) 121),(R u127 Z2418 127),Z4074⟩,⟨Z498,Z1532,(R Z2802 u114 114),Z498⟩,⟨Z723,Z1905,Z3460,Z723⟩,⟨Z1051,(R u107 Z2209 107),Z3831,Z1051⟩⟩,⟨⟨Z194,(R u91 Z1369 91),Z2476,Z4161⟩,⟨Z565,(R (R Z1630 u31 31) u64 64),(R Z2906 u128 128),Z565⟩,⟨Z780,(R (R Z1984 u47 47) u55 55),Z3543,Z780⟩,⟨(R u18 Z1081 18),(R u124 (R u107 Z2257 107) 124),(R (R Z3900 u8 8) u72 72),(R u18 Z1081 18)⟩⟩,⟨⟨Z281,(R u91 Z1426 91),(R u124 Z2690 124),Z281⟩,⟨Z645,(R u107 Z1781 107),(R u124 (R u121 Z2995 121) 124),Z645⟩,⟨Z819,Z2039,Z3652,Z819⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2328 u125 125),Z3936,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1495 u95 95) u125 125),Z2755,(R u1 Z408 1)⟩,⟨Z666,(R Z1874 u33 33),(R (R Z3224 u125 125) u128 128),Z666⟩,⟨Z970,(R u34 Z2119 34),Z3759,Z970⟩,⟨Z1197,Z2367,Z3976,Z1197⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1299 18),(R u127 (R u107 Z2425 107) 127),Z4105⟩,⟨(R u91 Z544 91),Z1539,(R u127 Z2840 127),(R u91 Z544 91)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1936 98),Z3467,(R (R Z749 u31 31) u47 47)⟩,⟨Z1058,(R (R u107 Z2220 107) u123 123),Z3854,Z1058⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R u91 Z1389 91) u95 95) u123 123),(R Z2485 u128 128),(R u1 Z207 1)⟩,⟨Z611,(R (R Z1655 u95 95) u128 128),(R Z2911 u128 128),Z611⟩,⟨Z787,Z2006,Z3595,Z787⟩,⟨(R u82 Z1107 82),(R u124 Z2266 124),(R (R Z3908 u8 8) u72 72),(R u82 Z1107 82)⟩⟩,⟨⟨Z300,(R u124 (R u91 Z1430 91) 124),Z2700,Z300⟩,⟨Z650,(R u34 Z1813 34),(R u124 Z3112 124),Z650⟩,⟨(R Z828 u72 72),Z2045,Z3684,(R Z828 u72 72)⟩,⟨Z1162,Z2333,Z3946,Z1162⟩⟩,⟨⟨(R u1 Z423 1),Z1500,(R Z2776 u50 50),(R u1 Z423 1)⟩,⟨Z670,Z1881,(R u127 Z3260 127),Z670⟩,⟨(R u82 Z998 82),(R u34 Z2137 34),Z3764,(R u82 Z998 82)⟩,⟨Z1213,Z2371,Z4022,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1319 82),Z2446,Z4124⟩,⟨(R u107 (R u91 Z548 91) 107),Z1546,(R u127 Z2852 127),(R u107 (R u91 Z548 91) 107)⟩,⟨Z757,(R u98 Z1943 98),Z3495,Z757⟩,⟨Z1065,Z2236,Z3875,Z1065⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115),(R u65 Z227 65)⟩,⟨Z616,(R u98 Z1735 98),(R (R (R u121 Z2959 121) u123 123) u125 125),Z616⟩,⟨Z796,Z2010,Z3617,Z796⟩,⟨(R u82 Z1114 82),(R (R Z2297 u47 47) u61 61),(R (R Z3917 u8 8) u72 72),(R u82 Z1114 82)⟩⟩,⟨⟨Z342,(R u124 Z1439 124),Z2738,Z342⟩,⟨Z656,(R u98 Z1828 98),(R (R u124 (R Z3119 u123 123) 124) u128 128),Z656⟩,⟨(R u82 Z907 82),(R Z2060 u72 72),Z3703,(R u82 Z907 82)⟩,⟨(R Z1177 u95 95),Z2345,Z3956,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z443 65),Z1507,Z2783,(R u65 Z443 65)⟩,⟨Z701,Z1892,Z3328,Z701⟩,⟨(R u82 Z1010 82),(R u98 Z2152 98),Z3808,(R u82 Z1010 82)⟩,⟨Z1226,Z2377,Z4055,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u82 Z1328 82),(R (R Z2460 u47 47) u64 64),Z4136⟩,⟨(R u91 Z555 91),Z1552,(R (R Z2883 u55 55) u64 64),(R u91 Z555 91)⟩,⟨(R Z775 u95 95),Z1958,Z3536,(R Z775 u95 95)⟩,⟨(R Z1072 u81 81),(R u107 Z2253 107),Z3881,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R u91 Z1421 91),(R u59 (R u51 Z2608 51) 59),(R u65 Z237 65)⟩,⟨Z624,Z1746,Z2965,Z624⟩,⟨Z810,Z2017,Z3632,Z810⟩,⟨Z1129,Z2311,Z3925,Z1129⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z1470 u31 31) u61 61),(R Z2750 u125 125),(R Z347 u72 72)⟩,⟨Z660,(R u98 Z1839 98),(R (R Z3198 u61 61) u64 64),Z660⟩,⟨(R u91 Z948 91),(R u121 (R u107 Z2093 107) 121),Z3739,(R u91 Z948 91)⟩,⟨Z1182,Z2361,Z3966,Z1182⟩⟩,⟨⟨(R u65 Z450 65),Z1516,Z2793,(R u65 Z450 65)⟩,⟨Z719,(R Z1900 u97 97),Z3341,Z719⟩,⟨Z1032,(R u107 Z2197 107),Z3826,Z1032⟩,⟨(R u91 Z1262 91),Z2381,Z4064,(R u91 Z1262 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 (R u91 Z1277 91) 121),(R u127 (R u107 Z2420 107) 127),Z4075⟩,⟨(R Z509 u66 66),Z1534,(R Z2804 u114 114),(R Z509 u66 66)⟩,⟨Z724,(R u34 Z1918 34),Z3462,Z724⟩,⟨Z1052,(R u107 Z2211 107),Z3832,Z1052⟩⟩,⟨⟨(R u1 Z195 1),(R u91 Z1370 91),Z2479,Z4164⟩,⟨Z575,(R (R Z1631 u31 31) u64 64),(R Z2907 u128 128),Z575⟩,⟨Z781,Z1996,Z3553,Z781⟩,⟨(R u18 Z1088 18),(R u107 Z2258 107),(R (R Z3902 u8 8) u72 72),(R u18 Z1088 18)⟩⟩,⟨⟨Z282,(R u124 (R u91 Z1427 91) 124),(R u124 Z2691 124),Z282⟩,⟨Z646,(R u107 Z1790 107),(R u121 Z2997 121),Z646⟩,⟨(R Z824 u72 72),Z2040,Z3661,(R Z824 u72 72)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2329,Z3939,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1496 u95 95) u125 125),Z2761,(R u1 Z417 1)⟩,⟨Z667,(R Z1875 u33 33),(R (R Z3225 u125 125) u128 128),Z667⟩,⟨(R u18 Z972 18),(R u34 Z2125 34),Z3761,(R u18 Z972 18)⟩,⟨Z1200,Z2368,Z3977,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1302 18),(R u127 (R u107 Z2427 107) 127),Z4109⟩,⟨(R u107 Z545 107),Z1540,(R u127 Z2841 127),(R u107 Z545 107)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1937 98),Z3488,(R (R Z750 u31 31) u47 47)⟩,⟨Z1059,(R (R u107 Z2221 107) u123 123),Z3866,Z1059⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R u91 Z1390 91) u95 95) u123 123),(R Z2486 u128 128),(R u1 Z211 1)⟩,⟨Z613,(R (R Z1656 u95 95) u128 128),(R u121 Z2946 121),Z613⟩,⟨Z789,Z2007,Z3596,Z789⟩,⟨(R u82 Z1108 82),Z2267,(R (R Z3909 u8 8) u72 72),(R u82 Z1108 82)⟩⟩,⟨⟨Z320,(R u124 Z1433 124),(R (R Z2721 u55 55) u61 61),Z320⟩,⟨Z652,Z1824,(R u124 Z3113 124),Z652⟩,⟨(R Z829 u72 72),Z2051,Z3686,(R Z829 u72 72)⟩,⟨Z1167,Z2339,Z3949,Z1167⟩⟩,⟨⟨(R u1 Z426 1),Z1501,(R Z2778 u50 50),(R u1 Z426 1)⟩,⟨Z694,Z1882,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z694⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3801,(R u82 Z1000 82)⟩,⟨Z1215,Z2374,Z4024,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1322 82),(R (R Z2456 u47 47) u64 64),Z4128⟩,⟨(R u91 Z550 91),Z1547,(R Z2855 u115 115),(R u91 Z550 91)⟩,⟨Z759,(R u98 Z1948 98),Z3496,Z759⟩,⟨Z1069,Z2241,Z3877,Z1069⟩⟩,⟨⟨(R u65 Z231 65),Z1394,(R u59 (R u51 Z2596 51) 59),(R u65 Z231 65)⟩,⟨Z618,(R u98 Z1736 98),(R (R (R u121 Z2960 121) u123 123) u125 125),Z618⟩,⟨Z804,Z2011,Z3618,Z804⟩,⟨(R u82 Z1115 82),(R (R Z2299 u47 47) u61 61),Z3918,(R u82 Z1115 82)⟩⟩,⟨⟨Z343,Z1447,Z2739,Z343⟩,⟨Z657,(R u98 Z1836 98),(R (R u124 (R Z3120 u123 123) 124) u128 128),Z657⟩,⟨(R u82 Z910 82),(R Z2063 u72 72),Z3733,(R u82 Z910 82)⟩,⟨(R Z1179 u95 95),Z2356,Z3957,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z446 65),Z1510,Z2787,(R u65 Z446 65)⟩,⟨Z707,Z1893,Z3335,Z707⟩,⟨(R u82 Z1011 82),(R u98 Z2154 98),Z3810,(R u82 Z1011 82)⟩,⟨(R Z1231 u72 72),Z2378,Z4056,(R Z1231 u72 72)⟩⟩⟩,⟨⟨⟨Z139,(R u82 Z1329 82),(R Z2461 u64 64),Z4137⟩,⟨(R u107 Z556 107),Z1606,(R (R Z2884 u55 55) u64 64),(R u107 Z556 107)⟩,⟨(R Z776 u95 95),(R (R Z1979 u47 47) u55 55),Z3538,(R Z776 u95 95)⟩,⟨(R Z1074 u81 81),(R u107 Z2254 107),(R (R Z3895 u8 8) u72 72),(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R u91 Z1423 91),(R u59 (R u51 Z2614 51) 59),(R u65 Z238 65)⟩,⟨Z626,(R u51 Z1752 51),(R (R (R Z2989 u50 50) u57 57) u60 60),Z626⟩,⟨Z813,Z2019,Z3635,Z813⟩,⟨Z1132,(R Z2323 u125 125),Z3928,Z1132⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z1471 u31 31) u61 61),(R Z2751 u125 125),(R Z349 u72 72)⟩,⟨Z663,(R u98 Z1841 98),(R (R Z3199 u61 61) u64 64),Z663⟩,⟨(R u91 Z951 91),(R u121 (R u107 Z2102 107) 121),Z3741,(R u91 Z951 91)⟩,⟨Z1184,Z2362,Z3969,Z1184⟩⟩,⟨⟨(R u65 Z452 65),Z1527,Z2794,(R u65 Z452 65)⟩,⟨Z720,(R Z1901 u97 97),Z3451,Z720⟩,⟨Z1038,(R u107 Z2198 107),Z3827,Z1038⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u127 Z2411 127),Z4067,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z1280 121),(R u127 Z2422 127),Z4078⟩,⟨(R Z510 u66 66),Z1535,(R Z2805 u114 114),(R Z510 u66 66)⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1922 34),Z3464,(R (R Z747 u31 31) u47 47)⟩,⟨Z1053,(R (R u107 Z2217 107) u123 123),Z3848,Z1053⟩⟩,⟨⟨(R u1 Z205 1),(R u91 Z1375 91),(R Z2482 u128 128),(R u1 Z205 1)⟩,⟨Z579,Z1646,(R Z2909 u128 128),Z579⟩,⟨Z783,Z2003,Z3589,Z783⟩,⟨(R u18 Z1089 18),(R u124 (R u107 Z2259 107) 124),(R (R Z3903 u8 8) u72 72),(R u18 Z1089 18)⟩⟩,⟨⟨Z293,(R u91 Z1428 91),Z2692,Z293⟩,⟨Z647,(R (R Z1795 u97 97) u115 115),(R u124 Z3004 124),Z647⟩,⟨(R Z825 u72 72),Z2042,Z3680,(R Z825 u72 72)⟩,⟨Z1156,Z2331,Z3940,Z1156⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1497 u95 95) u125 125),Z2762,(R u1 Z420 1)⟩,⟨Z668,(R Z1877 u33 33),(R (R Z3226 u125 125) u128 128),Z668⟩,⟨(R u18 Z981 18),(R u34 Z2131 34),Z3762,(R u18 Z981 18)⟩,⟨Z1210,Z2369,Z3980,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1303 18),(R u127 Z2428 127),Z4110⟩,⟨(R u91 Z546 91),Z1541,(R u127 Z2846 127),(R u91 Z546 91)⟩,⟨Z751,(R u98 Z1938 98),Z3491,Z751⟩,⟨Z1063,(R (R u107 Z2222 107) u123 123),Z3873,Z1063⟩⟩,⟨⟨(R u65 Z221 65),(R (R u91 Z1391 91) u123 123),(R Z2487 u128 128),(R u65 Z221 65)⟩,⟨Z614,(R (R Z1657 u95 95) u128 128),(R u121 Z2947 121),Z614⟩,⟨Z790,Z2008,Z3614,Z790⟩,⟨(R u82 Z1109 82),(R u124 Z2268 124),(R (R Z3913 u8 8) u72 72),(R u82 Z1109 82)⟩⟩,⟨⟨Z340,(R u124 Z1436 124),(R (R Z2724 u55 55) u61 61),Z340⟩,⟨Z653,(R u98 Z1826 98),(R u124 Z3117 124),Z653⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2054,Z3688,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1168,Z2341,Z3951,Z1168⟩⟩,⟨⟨(R u65 Z434 65),Z1503,Z2781,(R u65 Z434 65)⟩,⟨Z695,Z1886,Z3317,Z695⟩,⟨(R u82 Z1007 82),(R u98 Z2148 98),Z3803,(R u82 Z1007 82)⟩,⟨Z1217,Z2375,Z4050,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1323 82),(R (R Z2458 u47 47) u64 64),Z4129⟩,⟨(R u107 Z551 107),Z1548,(R (R Z2880 u55 55) u64 64),(R u107 Z551 107)⟩,⟨(R Z773 u95 95),(R u98 Z1950 98),Z3517,(R Z773 u95 95)⟩,⟨(R Z1070 u81 81),(R u107 Z2250 107),Z3878,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),Z1406,(R u59 (R u51 Z2602 51) 59),(R u65 Z232 65)⟩,⟨Z621,(R u98 Z1739 98),(R (R (R u121 Z2961 121) u123 123) u125 125),Z621⟩,⟨Z806,Z2013,Z3619,Z806⟩,⟨(R u82 Z1119 82),(R (R Z2300 u47 47) u61 61),Z3919,(R u82 Z1119 82)⟩⟩,⟨⟨Z344,Z1455,(R Z2747 u125 125),Z344⟩,⟨Z658,(R u98 Z1837 98),(R (R u124 (R Z3122 u123 123) 124) u128 128),Z658⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2064,Z3735,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1180 u95 95),Z2357,Z3960,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z447 65),Z1513,Z2788,(R u65 Z447 65)⟩,⟨Z711,Z1894,Z3337,Z711⟩,⟨Z1021,(R u98 Z2157 98),Z3813,Z1021⟩,⟨Z1235,Z2379,Z4060,Z1235⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R u82 Z1331 82),Z2462,Z4140⟩,⟨(R u107 (R u91 Z557 91) 107),(R (R Z1628 u31 31) u64 64),Z2891,(R u107 (R u91 Z557 91) 107)⟩,⟨Z777,(R (R Z1982 u47 47) u55 55),Z3540,Z777⟩,⟨Z1076,(R u124 (R u107 Z2255 107) 124),(R (R Z3896 u8 8) u72 72),Z1076⟩⟩,⟨⟨(R u65 Z239 65),(R u124 (R u91 Z1424 91) 124),Z2647,(R u65 Z239 65)⟩,⟨Z628,(R u51 Z1765 51),(R u124 (R u121 Z2992 121) 124),Z628⟩,⟨Z815,Z2025,Z3639,Z815⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2325 u125 125),Z3930,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z1473 u31 31) u61 61),(R Z2752 u125 125),(R Z350 u72 72)⟩,⟨Z664,Z1852,(R (R Z3200 u61 61) u64 64),Z664⟩,⟨(R u91 Z960 91),(R u121 (R u107 Z2106 107) 121),Z3756,(R u91 Z960 91)⟩,⟨Z1187,Z2363,Z3971,Z1187⟩⟩,⟨⟨Z471,Z1528,Z2795,Z471⟩,⟨Z721,(R Z1903 u97 97),Z3456,Z721⟩,⟨(R Z1046 u17 17),(R u107 Z2200 107),Z3829,(R Z1046 u17 17)⟩,⟨(R u121 Z1268 121),(R u127 (R u107 Z2414 107) 127),Z4069,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1290 18),(R u127 Z2424 127),Z4104⟩,⟨Z512,Z1538,(R u127 Z2834 127),Z512⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1932 98),Z3465,(R (R Z748 u31 31) u47 47)⟩,⟨Z1057,(R (R u107 Z2219 107) u123 123),Z3849,Z1057⟩⟩,⟨⟨(R u1 Z206 1),(R u91 Z1381 91),(R Z2484 u128 128),(R u1 Z206 1)⟩,⟨Z598,(R (R Z1654 u95 95) u128 128),(R Z2910 u128 128),Z598⟩,⟨Z784,Z2005,Z3591,Z784⟩,⟨(R u82 Z1103 82),Z2262,(R (R Z3906 u8 8) u72 72),(R u82 Z1103 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u124 (R u91 Z1429 91) 124),(R (R Z2696 u114 114) u115 115),(R (R Z296 u66 66) u72 72)⟩,⟨Z648,(R u34 Z1810 34),(R u124 Z3111 124),Z648⟩,⟨(R Z827 u72 72),Z2043,Z3682,(R Z827 u72 72)⟩,⟨Z1161,Z2332,Z3945,Z1161⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1499 u95 95) u125 125),Z2768,(R u1 Z421 1)⟩,⟨Z669,Z1880,(R (R Z3227 u125 125) u128 128),Z669⟩,⟨(R u82 Z997 82),(R u34 Z2132 34),Z3763,(R u82 Z997 82)⟩,⟨Z1212,Z2370,Z4019,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1316 82),Z2435,Z4113⟩,⟨(R u107 Z547 107),Z1542,(R u127 Z2847 127),(R u107 Z547 107)⟩,⟨Z755,(R u98 Z1942 98),Z3493,Z755⟩,⟨Z1064,Z2223,Z3874,Z1064⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R u91 Z1392 91) u95 95) u123 123),Z2488,(R u65 Z225 65)⟩,⟨Z615,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u121 Z2948 121),Z615⟩,⟨Z793,Z2009,Z3615,Z793⟩,⟨(R u82 Z1113 82),Z2276,(R (R Z3914 u8 8) u72 72),(R u82 Z1113 82)⟩⟩,⟨⟨Z341,(R u124 Z1438 124),(R (R Z2726 u55 55) u61 61),Z341⟩,⟨Z654,(R u98 Z1827 98),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z654⟩,⟨(R u82 Z906 82),(R Z2059 u72 72),Z3697,(R u82 Z906 82)⟩,⟨(R Z1176 u95 95),Z2343,Z3952,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z440 65),Z1504,Z2782,(R u65 Z440 65)⟩,⟨Z700,Z1887,Z3318,Z700⟩,⟨(R u82 Z1009 82),(R u98 Z2151 98),Z3806,(R u82 Z1009 82)⟩,⟨Z1223,Z2376,Z4053,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1325 82),(R (R Z2459 u47 47) u64 64),Z4132⟩,⟨(R u107 (R u91 Z554 91) 107),Z1551,(R (R Z2881 u55 55) u64 64),(R u107 (R u91 Z554 91) 107)⟩,⟨(R Z774 u95 95),Z1955,Z3521,(R Z774 u95 95)⟩,⟨(R Z1071 u81 81),(R u124 (R u107 Z2252 107) 124),Z3879,(R Z1071 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),Z1411,(R u59 (R u51 Z2603 51) 59),(R u65 Z233 65)⟩,⟨Z622,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R u121 Z2964 121) u123 123) u125 125),Z622⟩,⟨Z807,Z2016,Z3620,Z807⟩,⟨(R u82 Z1120 82),(R (R Z2302 u47 47) u61 61),Z3924,(R u82 Z1120 82)⟩⟩,⟨⟨Z345,(R (R Z1469 u31 31) u61 61),(R Z2748 u125 125),Z345⟩,⟨Z659,(R u98 Z1838 98),Z3177,Z659⟩,⟨Z917,(R (R (R Z2088 u33 33) u43 43) u57 57),Z3738,Z917⟩,⟨(R Z1181 u95 95),Z2359,Z3965,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z449 65),Z1515,Z2789,(R u65 Z449 65)⟩,⟨Z713,Z1898,Z3339,Z713⟩,⟨Z1023,(R u98 Z2160 98),Z3823,Z1023⟩,⟨(R (R (R Z1259 u17 17) u27 27) u57 57),Z2380,Z4061,(R (R (R Z1259 u17 17) u27 27) u57 57)⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R u82 Z1332 82),Z2470,Z4158⟩,⟨(R u107 (R u91 Z558 91) 107),(R (R Z1629 u31 31) u64 64),Z2898,(R u107 (R u91 Z558 91) 107)⟩,⟨Z778,(R (R Z1983 u47 47) u55 55),Z3542,Z778⟩,⟨(R u18 Z1077 18),(R u107 Z2256 107),(R (R Z3897 u8 8) u72 72),(R u18 Z1077 18)⟩⟩,⟨⟨Z244,(R u91 Z1425 91),(R u51 Z2653 51),Z244⟩,⟨Z634,(R u107 Z1777 107),(R u124 (R u121 Z2994 121) 124),Z634⟩,⟨Z816,Z2028,Z3641,Z816⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2326 u125 125),Z3931,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z351 u72 72),Z1478,Z2753,(R Z351 u72 72)⟩,⟨Z665,Z1866,(R (R Z3201 u61 61) u64 64),Z665⟩,⟨(R (R Z966 u81 81) u115 115),(R u121 Z2109 121),Z3758,(R (R Z966 u81 81) u115 115)⟩,⟨Z1191,Z2364,Z3972,Z1191⟩⟩,⟨⟨Z472,Z1529,Z2799,Z472⟩,⟨Z722,(R Z1904 u97 97),Z3458,Z722⟩,⟨(R Z1048 u17 17),(R u107 Z2203 107),Z3830,(R Z1048 u17 17)⟩,⟨(R u91 Z1273 91),(R u127 Z2416 127),Z4070,(R u91 Z1273 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
