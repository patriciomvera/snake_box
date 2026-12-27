import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s1305685 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 128653330300956) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384611) (lf 44535523139599) (lf 64329148555315)) (node (node (lf 43433863553039) (lf 11677925422) (lf 43433863553039) (lf 43433863553039)) (lf 34637770743847) (lf 14564368595) (lf 3522833)) (node (node (lf 17044108140551) (lf 15033213024) (lf 17044108140551) (lf 17044108140551)) (lf 1405154423310975000) (lf 53332555767837) (lf 3277139)) (node (lf 14832345243) (lf 47834058006599) (lf 1612345848116068390) (lf 3391869))) (node (node (node (lf 4765048839) (lf 15369224222) (lf 4765048839) (lf 4765048839)) (lf 11745419399) (lf 44535523155985) (lf 138554908639412)) (node (node (lf 96217938911367) (lf 13826023502) (lf 96217938911367) (lf 96217938911367)) (lf 62125695688749) (lf 12617996333166656897094) (lf 3326245)) (node (node (lf 31337759301641) (lf 16912449637) (lf 31337759301641) (lf 31337759301641)) (lf 12550758555) (lf 139103322218701) (lf 3318163)) (node (lf 88521357582479) (lf 7047159881) (lf 59930565173323) (lf 86871082516496))) (node (node (node (lf 92919001391241) (lf 704547) (lf 92919001391241) (lf 92919001391241)) (lf 15637749897) (lf 123709085573321) (lf 16980549869)) (node (node (lf 114909770817679) (lf 983107) (lf 114909770817679) (lf 114909770817679)) (lf 11879653521) (lf 66526963769417) (lf 3178809)) (node (node (lf 50029725442067) (lf 16912449656) (lf 50029725442067) (lf 50029725442067)) (lf 1135009372759752860) (lf 6376054815) (lf 3309929)) (node (lf 53328528777233) (lf 43435877294091) (lf 68726792478797) (lf 85772107743256))) (node (node (node (lf 13624270987) (lf 1335416) (lf 13624270987) (lf 13624270987)) (lf 8633859947400709554314) (lf 50033618231379) (lf 3195139)) (node (node (lf 12013723795) (lf 827478) (lf 12013723795) (lf 12013723795)) (lf 7852171315) (lf 990912328639266970) (lf 3293509)) (node (lf 102815008776331) (lf 1663171) (lf 63229100089443) (lf 3539313)) (node (lf 15100813469) (lf 8634058123378647646346) (lf 9298240007367613317292) (lf 131951596797976)))) (node (node (node (node (lf 1597575) (lf 138548935098396) (lf 1597575) (lf 1597575)) (lf 1876137) (lf 12322848423588720590862) (lf 1666395641519816754)) (node (node (lf 43432789794823) (lf 113262180548666) (lf 43432789794823) (lf 43432789794823)) (lf 11142112670088899674126) (lf 14832836821) (lf 3391773)) (node (node (lf 47830836371463) (lf 131956428636256) (lf 47830836371463) (lf 47830836371463)) (lf 12416622745) (lf 68725718556701) (lf 3408215)) (node (lf 8117288054694580748428) (lf 47834057990151) (lf 62129454243913) (lf 3506557))) (node (node (node (lf 10134610055) (lf 10604134430) (lf 10134610055) (lf 10134610055)) (lf 2751782921) (lf 62128917192783) (lf 66528306077753)) (node (node (lf 6420178585566483398790) (lf 14631329882) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62125695639569) (lf 1777753) (lf 3244331)) (node (node (lf 84628054252200188107210760) (lf 933990) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1532061) (lf 9298167940976811344028) (lf 3473761)) (node (lf 87971601793166) (lf 15638012103) (lf 1630362445917274154) (lf 13087408144))) (node (node (node (lf 900812294652502150) (lf 15033172003) (lf 900812294652502150) (lf 900812294652502150)) (lf 32438747488267) (lf 132505178595473) (lf 1056831)) (node (node (lf 7674638256168252850316) (lf 13825130574) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855234388183685070992) (lf 123709622395033) (lf 3391803)) (node (lf 32437673615379) (lf 1432179320012783646) (lf 106390194929471084095537232) (lf 3441003)) (node (lf 123705863954589) (lf 99739700883462732043010058) (lf 110016382146554406048989228) (lf 95667712540696))) (node (node (node (lf 15944059559947) (lf 11677491246) (lf 15944059559947) (lf 15944059559947)) (lf 7315267629) (lf 63227757748243) (lf 3326211)) (node (node (lf 14161436819) (lf 16107044950) (lf 14161436819) (lf 14161436819)) (lf 1515701) (lf 120410617757850) (lf 3424585)) (node (lf 120409073868939) (lf 11953940565911115726914) (lf 827491) (lf 3473779)) (node (lf 15100813457) (lf 5167996941) (lf 13577380161132188991568) (lf 86871887822876)))) (node (node (node (node (lf 1335443) (lf 102265185058846) (lf 1335443) (lf 1335443)) (lf 1026919682631073954) (lf 114912858267791) (lf 68727597867123)) (node (node (lf 87420906365063) (lf 12483076154) (lf 87420906365063) (lf 87420906365063)) (lf 97318524477583) (lf 9003002018649834406036) (lf 3440927)) (node (node (lf 10671562903) (lf 1876070) (lf 10671562903) (lf 10671562903)) (lf 32439015923739) (lf 123709890977997) (lf 3539287)) (node (lf 34636696870927) (lf 98531217785703672605851654) (lf 66528037642313) (lf 3408255))) (node (node (node (lf 13355901063) (lf 11678277678) (lf 13355901063) (lf 13355901063)) (lf 7046766601) (lf 53331750395921) (lf 13872528070710125068344)) (node (node (lf 26939175854093) (lf 1876163) (lf 26939175854093) (lf 26939175854093)) (lf 11879702697) (lf 53332287348809) (lf 3440943)) (node (node (lf 7969822190145161576584) (lf 15704408170) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16980074653) (lf 6510338139) (lf 3162467)) (node (lf 18144022470681) (lf 14027399305) (lf 129758144512170) (lf 123154966773776))) (node (node (node (lf 2885804043) (lf 835619) (lf 2885804043) (lf 2885804043)) (lf 102816082665643) (lf 123709085524113) (lf 8658067569)) (node (node (lf 3422740499) (lf 13825261646) (lf 3422740499) (lf 3422740499)) (lf 11289668610479358230546) (lf 1794139) (lf 3522875)) (node (lf 87421711769739) (lf 12416589985) (lf 106390194929469984315408416) (lf 3342701)) (node (lf 10805829777) (lf 129206509478091) (lf 132507057873069) (lf 113259898847256))) (node (node (node (lf 918828892453707914) (lf 119858445107246) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906218155) (lf 120410819158163) (lf 3482023)) (node (node (lf 46731190542357) (lf 123159932829786) (lf 46731190542357) (lf 46731190542357)) (lf 1515687) (lf 68725987057755) (lf 3260747)) (node (lf 8043618171440365453450) (lf 1679561) (lf 1876195) (lf 3408249)) (node (lf 417827) (lf 14027432139) (lf 132507057856721) (lf 102265050841116)))) (node (node (node (node (lf 1006706695) (lf 10603905054) (lf 1006706695) (lf 1006706695)) (lf 10846892702916925472774) (lf 114363102445710) (lf 68727597867093)) (node (node (lf 113811198713999) (lf 131953878499386) (lf 113811198713999) (lf 113811198713999)) (lf 96768768655502) (lf 52232775721031) (lf 3178789)) (node (node (lf 711652314142883974) (lf 933989) (lf 711652314142883974) (lf 711652314142883974)) (lf 1414162721943142426) (lf 139103053766861) (lf 3473755)) (node (lf 86441664369572614550765582) (lf 1646665) (lf 131957033566408) (lf 3539327))) (node (node (node (lf 22541666230281) (lf 1335363) (lf 22541666230281) (lf 22541666230281)) (lf 12416589993) (lf 62127843385361) (lf 14020102025498824900700)) (node (node (lf 82209907429036952849072136) (lf 16107044931) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16174686383) (lf 48934106505241) (lf 3211569)) (node (node (lf 17044376608779) (lf 16107110512) (lf 17044376608779) (lf 17044376608779)) (lf 2072749) (lf 6376087639) (lf 3424615)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 1941613) (lf 131951059927056))) (node (node (node (lf 9597722763) (lf 16107462768) (lf 9597722763) (lf 9597722763)) (lf 129205167055019) (lf 8855446076609906966672) (lf 8657969249)) (node (node (lf 10134659219) (lf 13825409102) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 12765570287405265141786) (lf 3178821)) (node (lf 120407060603027) (lf 614467) (lf 123709823844560) (lf 3441009)) (node (lf 10805813401) (lf 129206509461643) (lf 139104396091597) (lf 10201374744))) (node (node (node (lf 43431850270731) (lf 11677777966) (lf 43431850270731) (lf 43431850270731)) (lf 1941677) (lf 1744981) (lf 3244301)) (node (node (lf 954862087519248530) (lf 131956025983066) (lf 954862087519248530) (lf 954862087519248530)) (lf 101167016493206) (lf 68725718605901) (lf 3440975)) (node (lf 10478164982626875817996) (lf 1876173) (lf 57731273482311) (lf 3506553)) (node (lf 1466531) (lf 15906513101) (lf 132506990543024) (lf 119857237147676))))) (node (node (node (node (node (lf 1138823) (lf 131951865233436) (lf 1138823) (lf 1138823)) (lf 1482915) (lf 44535523106831) (lf 64329148424243)) (node (node (lf 25840603750411) (lf 138550143057966) (lf 25840603750411) (lf 25840603750411)) (lf 34637770711055) (lf 14832804051) (lf 3375385)) (node (node (lf 47830836387863) (lf 15369764960) (lf 47830836387863) (lf 47830836387863)) (lf 1515701) (lf 68725987057741) (lf 3293523)) (node (lf 14832378013) (lf 56630151028807) (lf 1612345298024710182) (lf 3416479))) (node (node (node (lf 9597689991) (lf 10604036126) (lf 9597689991) (lf 9597689991)) (lf 783718705347707014) (lf 53331750412361) (lf 134705476960436)) (node (node (lf 113810124955783) (lf 704579) (lf 113810124955783) (lf 113810124955783)) (lf 26941189333009) (lf 12617996333166656897046) (lf 3211559)) (node (node (lf 48929945346057) (lf 16913309820) (lf 48929945346057) (lf 48929945346057)) (lf 102816283967642) (lf 123709890863261) (lf 3375457)) (node (lf 87421577519247) (lf 99135754527527676485877768) (lf 59930565173291) (lf 10939924496))) (node (node (node (lf 756688309946753158) (lf 1335382) (lf 756688309946753158) (lf 756688309946753158)) (lf 8560118009301034123400) (lf 132505178595529) (lf 16980484317)) (node (node (lf 114910844559503) (lf 1597560) (lf 114910844559503) (lf 114910844559503)) (lf 16174686377) (lf 66526963769369) (lf 3211577)) (node (lf 32437539397643) (lf 4228341807) (lf 6375989279) (lf 3342697)) (node (lf 53328528744465) (lf 58829979639883) (lf 68726792478765) (lf 86871619387416))) (node (node (node (lf 11476885643) (lf 16912449571) (lf 11476885643) (lf 11476885643)) (lf 8633913990596238000266) (lf 63227757764691) (lf 3227907)) (node (node (lf 14161207443) (lf 1876054) (lf 14161207443) (lf 14161207443)) (lf 7852204085) (lf 120960977617050) (lf 3342661)) (node (lf 120407194820747) (lf 1728707) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 10805780625) (lf 5436448843) (lf 1974385) (lf 10201481240)))) (node (node (node (node (lf 1204363) (lf 10603487262) (lf 1204363) (lf 1204363)) (lf 1482925) (lf 12322848423038629232654) (lf 1666395641519685682)) (node (node (lf 43433863667727) (lf 12482953274) (lf 43433863667727) (lf 43433863667727)) (lf 11142112670088899641358) (lf 16443449557) (lf 3522845)) (node (node (lf 87421443301523) (lf 15033319520) (lf 87421443301523) (lf 87421443301523)) (lf 12416524441) (lf 68725718491165) (lf 3424599)) (node (lf 1302559) (lf 56630151012359) (lf 62129454243881) (lf 3539325))) (node (node (node (lf 11208351879) (lf 10604183582) (lf 11208351879) (lf 11208351879)) (lf 7046766631) (lf 53331750412305) (lf 70926621024345)) (node (node (lf 7600770206283894702214) (lf 15033172035) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11215841098488869093392) (lf 53332287348821) (lf 3309867)) (node (node (lf 6789122479188201341064) (lf 983142) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 2072763) (lf 9298167940976811278492) (lf 3490145)) (node (lf 87971601760398) (lf 13490512009) (lf 1630361895557480490) (lf 113259361976336))) (node (node (node (lf 1138699) (lf 15033720928) (lf 1138699) (lf 1138699)) (lf 58827831894059) (lf 132506252353741) (lf 778303)) (node (node (lf 7674638256168252833928) (lf 119860592590926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 123159866671256) (lf 3440955)) (node (lf 32437673615371) (lf 1515697) (lf 106390194929471084095537184) (lf 3457387)) (node (lf 88521357598865) (lf 99740291179273090748661770) (lf 110016824868412175078228012) (lf 102264782405656))) (node (node (node (lf 24740957921293) (lf 13087653934) (lf 24740957921293) (lf 24740957921293)) (lf 7315234829) (lf 63228026183699) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 933974) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482901) (lf 1810525) (lf 3490121)) (node (lf 6862900449933387776138) (lf 1646787) (lf 860261) (lf 3506547)) (node (lf 8264866511433774596240) (lf 6241787981) (lf 13577380161132188991536) (lf 10469269532)))) (node (node (node (node (lf 1597587) (lf 10603749406) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 113813078204559) (lf 66528306159701)) (node (node (lf 113809185431687) (lf 15369453626) (lf 113809185431687) (lf 113809185431687)) (lf 96218744414351) (lf 52232775721043) (lf 3473695)) (node (node (lf 10268893319) (lf 15705350250) (lf 10268893319) (lf 10268893319)) (lf 1414164371814629418) (lf 139103322218715) (lf 3359067)) (node (lf 86441664234464075638292494) (lf 113812943986823) (lf 66528037642281) (lf 3441023))) (node (node (node (lf 13356032135) (lf 12482723875) (lf 13356032135) (lf 13356032135)) (lf 11879653543) (lf 62127843418129) (lf 13872528070709319761976)) (node (node (lf 82208726765350394861289480) (lf 835651) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 97318524493969) (lf 66526963769431) (lf 3457327)) (node (node (lf 7969822190145161560200) (lf 15704457322) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1482909) (lf 6510338135) (lf 3342691)) (node (lf 18144022470673) (lf 15638143177) (lf 1062978719843958954) (lf 15369109520))) (node (node (node (lf 5033287691) (lf 1335398) (lf 5033287691) (lf 5033287691)) (lf 129204361732267) (lf 132506252353681) (lf 8658067553)) (node (node (lf 5570224147) (lf 128656685744206) (lf 5570224147) (lf 5570224147)) (lf 11289920812058490978322) (lf 12765570287955625001034) (lf 3162431)) (node (lf 102815008792731) (lf 12349472928) (lf 123709890961569) (lf 3285391)) (node (lf 123705863954577) (lf 129207314784459) (lf 139104127639757) (lf 10201251864))) (node (node (node (lf 1171471) (lf 123156980039726) (lf 1171471) (lf 1171471)) (lf 1450157) (lf 119860996235458) (lf 3514795)) (node (node (lf 99516339658901) (lf 15369715802) (lf 99516339658901) (lf 99516339658901)) (lf 1515671) (lf 53332555816989) (lf 3342667)) (node (lf 1286173) (lf 1745097) (lf 1908965) (lf 3424633)) (node (lf 811043) (lf 14832738507) (lf 132507057660081) (lf 13087506460)))) (node (node (node (node (lf 1543626759) (lf 119857371365406) (lf 1543626759) (lf 1543626759)) (lf 11745435815) (lf 113813011087502) (lf 68727597867061)) (node (node (lf 96217938911371) (lf 12483182650) (lf 96217938911371) (lf 96217938911371)) (lf 96218677297294) (lf 48934106488855) (lf 3195173)) (node (node (lf 1253401) (lf 1876082) (lf 1253401) (lf 1253401)) (lf 11584834533905444192282) (lf 139103053766813) (lf 3490139)) (node (lf 86441664369572064459407374) (lf 7047028807) (lf 131957033566376) (lf 3309953))) (node (node (node (lf 40133852274697) (lf 1597603) (lf 40133852274697) (lf 40133852274697)) (lf 11879653513) (lf 62128917192721) (lf 1711438235534524524)) (node (node (lf 82209907429036952849055752) (lf 16107724912) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879686289) (lf 66526426882073) (lf 3277107)) (node (node (lf 32437673631771) (lf 138554572243056) (lf 32437673631771) (lf 32437673631771)) (lf 2072733) (lf 6376087631) (lf 3457383)) (node (lf 53328528793617) (lf 1663051) (lf 68727060930667) (lf 9664610320))) (node (node (node (lf 10403029131) (lf 933923) (lf 10403029131) (lf 10403029131)) (lf 129204361715851) (lf 8855446076609906933904) (lf 14167680481138641338464)) (node (node (lf 10403094675) (lf 138552290541646) (lf 10403094675) (lf 10403094675)) (lf 837768498751226002) (lf 121510733373595) (lf 3195205)) (node (lf 120409073885339) (lf 680003) (lf 123709823844512) (lf 3457393)) (node (lf 123705863938201) (lf 129207314768011) (lf 139104396091565) (lf 15369175064))) (node (node (node (lf 43431850270727) (lf 128654538260526) (lf 43431850270727) (lf 43431850270727)) (lf 1433647) (lf 5973385299) (lf 3375377)) (node (node (lf 1237015) (lf 14630666330) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 51133398229021) (lf 3457359)) (node (lf 10478164982626875768844) (lf 1876181) (lf 57731273482279) (lf 3187075)) (node (lf 1859747) (lf 15906611405) (lf 132506722107568) (lf 123155772080156))))) (node (node (node (node (node (lf 1204359) (lf 10469916700) (lf 1204359) (lf 1204359)) (lf 1417385) (lf 12322848423588720623686) (lf 63228563054643)) (node (node (lf 43432789794827) (lf 12482797626) (lf 43432789794827) (lf 43432789794827)) (lf 11142112670088899674150) (lf 16443416787) (lf 3522841)) (node (node (lf 47830433718279) (lf 15033221216) (lf 47830433718279) (lf 47830433718279)) (lf 1515689) (lf 53332555702301) (lf 3342675)) (node (lf 14832345237) (lf 56630687899719) (lf 1908841) (lf 3441021))) (node (node (node (lf 10134560903) (lf 128653464518686) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 62127843434569) (lf 70926621122665)) (node (node (lf 113811198697607) (lf 1597526) (lf 113811198697607) (lf 113811198697607)) (lf 62125695688721) (lf 12617996333166656798742) (lf 3260711)) (node (node (lf 31337759285257) (lf 15704342630) (lf 31337759285257) (lf 31337759285257)) (lf 1532085) (lf 139103322218653) (lf 3408225)) (node (lf 720663361889681550) (lf 14027399367) (lf 1630362445917470794) (lf 95667175669776))) (node (node (node (lf 900803498022609030) (lf 14630469667) (lf 900803498022609030) (lf 900803498022609030)) (lf 1400875) (lf 132506252353743) (lf 139104597410012)) (node (node (lf 114910844690577) (lf 16912449603) (lf 114910844690577) (lf 114910844690577)) (lf 132503030800529) (lf 66526426767385) (lf 3326265)) (node (lf 50029725442059) (lf 4228341791) (lf 1843297) (lf 3359083)) (node (lf 88521357631633) (lf 50033081278475) (lf 68727060930637) (lf 10200834072))) (node (node (node (lf 13624369291) (lf 16912769148) (lf 13624369291) (lf 13624369291)) (lf 1417261) (lf 63228026216531) (lf 3260675)) (node (node (lf 12013756563) (lf 835670) (lf 12013756563) (lf 12013756563)) (lf 1482931) (lf 120960977551514) (lf 3211591)) (node (lf 120409073901723) (lf 1859779) (lf 106994141370980030466244642) (lf 3391859)) (node (lf 123705863905425) (lf 6241755211) (lf 62129722695761) (lf 10201530392)))) (node (node (node (node (lf 1335435) (lf 10940039198) (lf 1335435) (lf 1335435)) (lf 1876141) (lf 114912858300615) (lf 1666395090623021106)) (node (node (lf 87420906365067) (lf 119859250413626) (lf 87420906365067) (lf 87420906365067)) (lf 11142112669538808283150) (lf 14564368533) (lf 3359007)) (node (node (lf 10268893331) (lf 15033368672) (lf 10268893331) (lf 10268893331)) (lf 1531963) (lf 105180088500219139439820828) (lf 3473751)) (node (lf 18144022454295) (lf 56630687883271) (lf 66527500755017) (lf 3359103))) (node (node (node (lf 13355835527) (lf 138549069316126) (lf 13355835527) (lf 13355835527)) (lf 3825606697) (lf 62127843434513) (lf 13872528070710125199448)) (node (node (lf 7600842263877932630150) (lf 15033983072) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11879702701) (lf 66526426882133) (lf 3359023)) (node (node (lf 7969822190145161576596) (lf 16912449638) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16980074677) (lf 9298154428528259072156) (lf 3514795)) (node (lf 87421510402190) (lf 14564335817) (lf 130307900137643) (lf 9664380944))) (node (node (node (lf 2885787659) (lf 1876003) (lf 2885787659) (lf 2885787659)) (lf 58827831861259) (lf 123709085556881) (lf 210015311609918)) (node (node (lf 1204243) (lf 123159127523406) (lf 1204243) (lf 1204243)) (lf 63225878454323) (lf 119311240331416) (lf 3473723)) (node (lf 50031738740763) (lf 1515681) (lf 106390194929471084095471648) (lf 3539307)) (node (lf 10805829785) (lf 99740291233316286277107722) (lf 139104396091627) (lf 10201096216))) (node (node (node (lf 42333143965709) (lf 113261375242286) (lf 42333143965709) (lf 42333143965709)) (lf 11879686315) (lf 102157552558725185994768402) (lf 3416479)) (node (node (lf 15944596496403) (lf 983126) (lf 15944596496403) (lf 15944596496403)) (lf 2007221) (lf 53332555817045) (lf 3162443)) (node (lf 8043618172539944263826) (lf 1679555) (lf 893029) (lf 3252619)) (node (lf 319523) (lf 7315628109) (lf 13577380161132188794928) (lf 10940022812)))) (node (node (node (node (lf 873787397950750854) (lf 13087522846) (lf 873787397950750854) (lf 873787397950750854)) (lf 56628003282983) (lf 114363102478534) (lf 66528306159669)) (node (node (lf 96217938927759) (lf 12483084346) (lf 96217938927759) (lf 96217938927759)) (lf 96768768688294) (lf 48934106587207) (lf 3490079)) (node (node (lf 10671546515) (lf 16107044965) (lf 10671546515) (lf 10671546515)) (lf 1414164371814629402) (lf 123709890977949) (lf 3391835)) (node (lf 86441664369572614550798358) (lf 109964519030918) (lf 108807751488355205353373736) (lf 3473791))) (node (node (node (lf 7305658333200028598407) (lf 12483584058) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524455) (lf 62128917192777) (lf 2072701)) (node (node (lf 82209907356971112272592904) (lf 1597542) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 132503030849705) (lf 53332287348761) (lf 3506479)) (node (node (lf 1269787) (lf 138554169589866) (lf 1269787) (lf 1269787)) (lf 2072757) (lf 6510338127) (lf 3359079)) (node (lf 53328528793629) (lf 14564270217) (lf 129758144315562) (lf 9664512016))) (node (node (node (lf 5033385995) (lf 15704809578) (lf 5033385995) (lf 5033385995)) (lf 129205167038635) (lf 8265082710607389065360) (lf 8658034801)) (node (node (lf 3422773267) (lf 131955220676686) (lf 3422773267) (lf 3422773267)) (lf 12550840499) (lf 12765570287955625000986) (lf 3350935)) (node (lf 120407194837147) (lf 1597507) (lf 123709890896033) (lf 3375473)) (node (lf 15100813471) (lf 129207314800843) (lf 139104127639725) (lf 119856968712216))) (node (node (node (lf 17043571204107) (lf 11677769774) (lf 17043571204107) (lf 17043571204107)) (lf 15906250925) (lf 116562394103954) (lf 3547567)) (node (node (lf 810733705035423890) (lf 14630568026) (lf 810733705035423890) (lf 810733705035423890)) (lf 1466519) (lf 68725718605909) (lf 3359055)) (node (lf 10477894764999764770828) (lf 1876169) (lf 1941733) (lf 3449251)) (node (lf 1368227) (lf 15906480331) (lf 132506990739664) (lf 113260167282716)))) (node (node (node (node (lf 4764852231) (lf 123155906297886) (lf 4764852231) (lf 4764852231)) (lf 96218610196615) (lf 1712209) (lf 139104664330421)) (node (node (lf 113810124955787) (lf 12483231802) (lf 113810124955787) (lf 113810124955787)) (lf 1450033) (lf 52232641470535) (lf 3227941)) (node (node (lf 13745439023113) (lf 983141) (lf 13745439023113) (lf 13745439023113)) (lf 12550824107) (lf 139103322218709) (lf 3539291)) (node (lf 88521357615255) (lf 5973352521) (lf 128108407095464) (lf 83572547584016))) (node (node (node (lf 92918464454791) (lf 13825064995) (lf 92918464454791) (lf 92918464454791)) (lf 15637815465) (lf 123709085573325) (lf 1711438235534524508)) (node (node (lf 97316511015049) (lf 933955) (lf 97316511015049) (lf 97316511015049)) (lf 16174686381) (lf 66526963769429) (lf 3309875)) (node (node (lf 50029859676187) (lf 983154) (lf 50029859676187) (lf 50029859676187)) (lf 16980025501) (lf 6376087583) (lf 3506535)) (node (lf 18143888220177) (lf 50033081294923) (lf 62129722712141) (lf 9664659472))) (node (node (node (lf 10403045515) (lf 1335410) (lf 10403045515) (lf 10403045515)) (lf 129205167022219) (lf 8855446076609772716176) (lf 3162371)) (node (node (lf 12013707411) (lf 14630469718) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 120410684874907) (lf 3227973)) (node (lf 102815008776339) (lf 811075) (lf 123709823778976) (lf 3482023)) (node (lf 10805813393) (lf 8043708269824413548682) (lf 8855504637150434525356) (lf 10201382936))) (node (node (node (lf 25840603766799) (lf 131953073193006) (lf 25840603766799) (lf 25840603766799)) (lf 26941189349415) (lf 6241820755) (lf 3408145)) (node (node (lf 17044108140563) (lf 14630715482) (lf 17044108140563) (lf 17044108140563)) (lf 66524279119897) (lf 68725718605853) (lf 3490127)) (node (lf 10805813403) (lf 1026937276964864194) (lf 1612345848116297798) (lf 3219847)) (node (lf 434221) (lf 14832738445) (lf 1085497268139327664) (lf 15369207836))))) (node (node (node (node (node (lf 1335431) (lf 10469965852) (lf 1335431) (lf 1335431)) (lf 1482921) (lf 12322848423588720623630) (lf 1666395641519816786)) (node (node (lf 25840603750407) (lf 13087752250) (lf 25840603750407) (lf 25840603750407)) (lf 11142049619144025096206) (lf 14295916693) (lf 3375389)) (node (node (lf 47830836371475) (lf 128657893703776) (lf 47830836371475) (lf 47830836371475)) (lf 1515673) (lf 68725987057693) (lf 3359063)) (node (lf 14832345229) (lf 56630687948871) (lf 66528037642343) (lf 3473789))) (node (node (node (lf 11208302727) (lf 131951999451166) (lf 11208302727) (lf 11208302727)) (lf 3825541159) (lf 44535523123217) (lf 70926621122649)) (node (node (lf 113811198828687) (lf 14630469699) (lf 113811198828687) (lf 113811198828687)) (lf 62125695672337) (lf 12617996332616565440534) (lf 3309863)) (node (node (lf 84628054252200188107210772) (lf 16107044966) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1532077) (lf 8265136760400524181660) (lf 3440993)) (node (lf 87971601793174) (lf 14564270279) (lf 1630362445917470762) (lf 102264245534736))) (node (node (node (lf 900812294115631238) (lf 14631067738) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747504683) (lf 123709085573265) (lf 1056863)) (node (node (lf 6493974569610265067656) (lf 16913031292) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16174686353) (lf 123709622493337) (lf 3359035)) (node (lf 50031738724379) (lf 4228243487) (lf 70925010313297) (lf 3391851)) (node (lf 10805829789) (lf 58829979607051) (lf 68727060930605) (lf 10939990040))) (node (node (node (lf 13624500363) (lf 102266258800686) (lf 13624500363) (lf 13624500363)) (lf 3288703019) (lf 50033618214931) (lf 3293443)) (node (node (lf 14161240211) (lf 15704342614) (lf 14161240211) (lf 14161240211)) (lf 12148170901) (lf 990912328639266970) (lf 3342663)) (node (lf 120409073868947) (lf 630857) (lf 125359560868002) (lf 3424627)) (node (lf 15100813465) (lf 7315497035) (lf 70926083956785) (lf 138548666662936)))) (node (node (node (node (lf 1597579) (lf 95668115193886) (lf 1597579) (lf 1597579)) (lf 1876149) (lf 114912858300559) (lf 2007157)) (node (node (lf 113809185431691) (lf 123157785346106) (lf 113809185431691) (lf 113809185431691)) (lf 97318524510351) (lf 14832803989) (lf 3408159)) (node (node (lf 87421443301511) (lf 138553498501216) (lf 87421443301511) (lf 87421443301511)) (lf 34638576115755) (lf 123709890978005) (lf 3490135)) (node (lf 17044242358287) (lf 98530627489893313900199942) (lf 66527500754985) (lf 3383707))) (node (node (node (lf 11208417415) (lf 11677319203) (lf 11208417415) (lf 11208417415)) (lf 7046897705) (lf 62128917192781) (lf 13872528070710125199416)) (node (node (lf 1187857) (lf 1876035) (lf 1187857) (lf 1187857)) (lf 132503030849709) (lf 48934106603545) (lf 3408175)) (node (node (lf 7969822186296669536392) (lf 131957099724906) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16980074669) (lf 9298167940976408625308) (lf 3539297)) (node (lf 1318945) (lf 15638077641) (lf 129758144512202) (lf 119856431841296))) (node (node (node (lf 1812062219) (lf 1876131) (lf 1812062219) (lf 1812062219)) (lf 90068884532266470469812234) (lf 132506252353737) (lf 8658067577)) (node (node (lf 1812127763) (lf 15369617486) (lf 1812127763) (lf 1812127763)) (lf 63225878437907) (lf 123159866572952) (lf 3506491)) (node (lf 87421711769747) (lf 1450145) (lf 106390194929471083827036192) (lf 3244397)) (node (lf 123705863954585) (lf 120410416455883) (lf 132507057873101) (lf 13087473688))) (node (node (node (lf 9887797121270329483274) (lf 11677646894) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1417387) (lf 102158438020455122562727954) (lf 3449251)) (node (node (lf 29139004497941) (lf 16912449622) (lf 29139004497941) (lf 29139004497941)) (lf 12416508055) (lf 53332555817037) (lf 3244363)) (node (lf 8043618172539944263818) (lf 1745091) (lf 958565) (lf 3375481)) (node (lf 352291) (lf 7315496973) (lf 13577380161131920359472) (lf 95667980976156)))) (node (node (node (node (lf 1105927) (lf 113260301500446) (lf 1105927) (lf 1105927)) (lf 56628003266567) (lf 114363102478478) (lf 68727329415253)) (node (node (lf 113810124972175) (lf 128655343566906) (lf 113810124972175) (lf 113810124972175)) (lf 96768768688270) (lf 48934106587159) (lf 3522847)) (node (node (lf 10671546503) (lf 16108003440) (lf 10671546503) (lf 10671546503)) (lf 1414164371814563866) (lf 139103053766869) (lf 3440987)) (node (lf 86441664369572614550798350) (lf 113263053914246) (lf 132506789159081) (lf 3506559))) (node (node (node (lf 13745036271623) (lf 1597475) (lf 13745036271623) (lf 13745036271623)) (lf 15637749927) (lf 53331750363153) (lf 68727329366109)) (node (node (lf 82209907429036952849072140) (lf 15705071722) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879702673) (lf 66526426882121) (lf 3522863)) (node (node (lf 17044376608787) (lf 16107061360) (lf 17044376608787) (lf 17044376608787)) (lf 1417373) (lf 6510338079) (lf 3408231)) (node (lf 18144022437905) (lf 15638012041) (lf 129207784521898) (lf 128652524994576))) (node (node (node (lf 5033517067) (lf 16107044899) (lf 5033517067) (lf 5033517067)) (lf 102816082649227) (lf 8855378520966094717072) (lf 8658034785)) (node (node (lf 5570453523) (lf 13825359950) (lf 5570453523) (lf 5570453523)) (lf 12148170899) (lf 12765570287955624935450) (lf 3547567)) (node (lf 102814874558611) (lf 581699) (lf 123709622460577) (lf 3408241)) (node (lf 88521223381137) (lf 120410416439435) (lf 130307900154029) (lf 123155503644696))) (node (node (node (lf 25839664226315) (lf 15369355310) (lf 25839664226315) (lf 25839664226315)) (lf 1417357) (lf 119860928987282) (lf 3383707)) (node (node (lf 954862087250813074) (lf 128657491050586) (lf 954862087250813074) (lf 954862087250813074)) (lf 1368215) (lf 51133398294557) (lf 3408207)) (node (lf 10478164982626875818004) (lf 1745101) (lf 2007269) (lf 3473785)) (node (lf 1400995) (lf 14832771277) (lf 132506990739632) (lf 10469687324)))) (node (node (node (node (lf 4764917767) (lf 10604027934) (lf 4764917767) (lf 4764917767)) (lf 11342766215) (lf 62127843434573) (lf 138554908639444)) (node (node (lf 113811198697611) (lf 138550948364346) (lf 113811198697611) (lf 113811198697611)) (lf 26941189365777) (lf 47834326425623) (lf 3309861)) (node (node (lf 31337759301653) (lf 1876088) (lf 31337759301653) (lf 31337759301653)) (lf 12550824091) (lf 123709890928797) (lf 3244381)) (node (lf 88521357615247) (lf 7047094345) (lf 1925227) (lf 85771570872336))) (node (node (node (lf 92919001325703) (lf 13825761358) (lf 92919001325703) (lf 92919001325703)) (lf 15637881001) (lf 132505178595533) (lf 1711438235534458972)) (node (node (lf 97317584773263) (lf 1597554) (lf 97317584773263) (lf 97317584773263)) (lf 132503030833297) (lf 66526426865689) (lf 3326259)) (node (node (lf 32437539397651) (lf 16912449650) (lf 32437539397651) (lf 32437539397651)) (lf 16979959965) (lf 6376054863) (lf 3211625)) (node (lf 53328528777241) (lf 58829174317131) (lf 62129722712109) (lf 138548129792016))) (node (node (node (lf 11476787339) (lf 983075) (lf 11476787339) (lf 11476787339)) (lf 6862972516324592599178) (lf 1728595) (lf 3187075)) (node (node (lf 10403111059) (lf 15033172054) (lf 10403111059) (lf 10403111059)) (lf 3825639475) (lf 120960977617098) (lf 3260741)) (node (lf 120407194820755) (lf 1630403) (lf 123709555343520) (lf 3506545)) (node (lf 123705863938193) (lf 8634004080183119200394) (lf 9298226494919463764140) (lf 128653061865496))) (node (node (node (lf 43432789811215) (lf 11677876270) (lf 43432789811215) (lf 43432789811215)) (lf 26941189316623) (lf 7852499029) (lf 3490065)) (node (node (lf 47830433718291) (lf 138553095848026) (lf 47830433718291) (lf 47830433718291)) (lf 66524279021593) (lf 68725987057749) (lf 3539279)) (node (lf 10537361557) (lf 1630279) (lf 1612345848116297766) (lf 3375485)) (node (lf 10773348927599370633250) (lf 1695823) (lf 64329148555347) (lf 10469818396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250e3d882a510e5 0x15f24a2c56d0b95 0x15fa4a3c35706ba 0xdf24a4c1ed03e6) (w 0xe9420b494b875a 0x1f4144494d8836 0x25463c78734929f 0x24324a9c78f0d19)) (q (w 0x1f724aac9050b0e 0x130c3f049578986 0x2a24acc9391212 0x255c482495b80be) (w 0x1dd43b949579256 0x1dcc3ba875892bb 0x1ab24b0c5ef12bf 0xa243b789638f1e))) (q (q (w 0x259e3ba872692cb 0x25ae2a789698ee6 0x161c316496d8c62 0x25c64a9872292df) (w 0x25ce33b878d0c99 0x1c8a4bac78f0edd 0x1e3c3c649778f1e 0x25ee326872312f3)) (q (w 0x25443b7497d8a9e 0x161c4b7857d12ff 0x260e3c786c69303 0x2616493843b0f69) (w 0x1cea4c3c43b0f41 0x25e43b749898ce2 0x137a4c5c64d12f3 0xfc44a5498d87aa)))) (q (q (q (w 0x26463c78754931f 0x19342f789938f1a 0x265e33a8696932b 0x172c36e876d0e9d) (w 0x1cb433f45cb86d2 0x26664b0896e8cff 0x200a4b1c9630ea9 0x19324cdc8f909e6)) (q (w 0x19d43cc499d8f2e 0x1a4a34bc6970c9a 0x106a4cfc6b30eba 0xdfc20c49a186fe) (w 0x10ec0e1854e9347 0x14c429988dc934b 0x237c29c88f0934f 0x5340cb49a7934e))) (q (q (w 0x26ae12582889353 0x16724d6c80f1022 0x264439a49af8752 0x18cc4af85ea9363) (w 0x26ce32785bb0b0e 0x17d24dac1d50355 0x79c2ad49b78b9a 0x1574240898e9373)) (q (w 0x26ee27284e30ab6 0xda438f876d0db9 0xca444f450d8a1a 0x26f618482108e3f) (w 0x1c9238fc33b0e3d 0x157a4dfc7810f06 0x210c00a49c1888a 0x19dc3bf49c3914a))))) (q (q (q (q (w 0x271e19d882c938b 0x1bea4e4c72d0e55 0x10243ca86fb8eba 0xb0c1a949cb8c9a) (w 0x273e227855e939b 0x1a3237ec72d0df9 0x25c42a6468d938a 0x206a4e8c5370326)) (q (w 0x1e3c38949d38a72 0x64a4eac7230e27 0x19cc367468d8d1a 0x27663c186c893af) (w 0x275c38d49db8d1e 0x22a4423801493af 0x2776389877e908f 0x277e47f853911dd))) (q (q (w 0x278643288c70029 0x278e42588ad0029 0x20d644388350029 0x1b8a4f2c2730681) (w 0x279e35083690cd6 0x14744f4c44106f9 0x27ae2ad855f0a42 0x19324f4c51113d1)) (q (w 0x10f42ae47938f26 0x1324263837d0a42 0x14741be49ed93d6 0xc2c4de49ef8a42) (w 0x14641e784e4937b 0x21c405388ca93e3 0x14ec29f88dc93e7 0x22944f688c893eb)))) (q (q (q (w 0x27de29c853b11c6 0x27e6423809d1195 0x2332359c6710d65 0x524fdc9e3013a) (w 0x229442188c9013a 0x237a4fec9fb0a66 0x27f44ffc5350a7e 0x6a40d3810b13fb)) (q (w 0x29c4394a01839a 0x29c4374a03919a 0x281650185331192 0x5b60b7800b02d9) (w 0x23ba0b7c43d06f9 0x2322503c82d0a82 0x5aa504c8170a82 0x2062505c00f0026))) (q (q (w 0x282650485430a7e 0x2836471853911e5 0x52427c84f0029 0xd8c26f4a0f82c6) (w 0x15dc3224a1186c2 0x1dd43854a138aea 0x129450bc691142b 0x1c1e3c787069433)) (q (w 0xfe43224a1b8ede 0x1e5250ec37d0c46 0x4440954a1f8eba 0x19d435b4a21860e) (w 0x288e50a86f88d6f 0x1c8a512c51906f9 0x1e0c3c04a278e0e 0x1a5633986949453)))))) (q (q (q (q (q (w 0x1532515c0a70359 0x842339c6730e56 0x210c43783250562 0x28b6139888b11c6) (w 0x220c517c2ad0421 0x26ea518c92310ca 0x28640c94a339426 0x28c41588882946b)) (q (w 0x238c42182109463 0x28e636c8368946f 0x219649188650421 0x1a8251dc2f70535) (w 0x1392335c1ff0cd6 0x38c27146a187ae 0x57408581a6947b 0x1504299881c947f))) (q (q (w 0x28be1588a2e9483 0x6b2521c1cd1441 0x14cc4454a4582ca 0x95c4f14a47911e) (w 0x574423425790e6 0xa52524c16502c2 0x57400a4a4b84b2 0x28542524a4d82c2)) (q (w 0x29464df8550949f 0x1532529c15f0029 0x1e3c37a4a558a66 0x102452cc72314af) (w 0x29763c1871494b7 0x298626a8a5f8e12 0x1352531c64f1059 0x111449d4a6588ca)))) (q (q (q (w 0xae44404a6791b6 0x29a6328864f1272 0x1024535c6fb0d25 0x194c327890c94db) (w 0x207432b882a94df 0x195432c890c94e3 0x29d64c4870c94e7 0x29e62528a778b02)) (q (w 0xbac247818501f1 0x203c2a0886e830b 0x105403080a8891f 0xd7c1ca4a7b8832) (w 0x20842a088e294fb 0x2a0650c819894ff 0x156c0c2c0d90309 0x219a541c1330262))) (q (q (w 0x2042542c80f068a 0x2a1654283470686 0xbac06d817f01f1 0x288454181a7091a) (w 0x288618381e70222 0x23724e9c9d31031 0x274e4e985410a7a 0x2292541c3d709bd)) (q (w 0x23d2543c8150a82 0xa52544c92908ca 0x111415785f904e2 0x2a362c385809517) (w 0x23b2547c823104e 0x17ba548c82b0a82 0x209c2c38a8f1362 0x102446449b19046))))) (q (q (q (q (w 0x21ac00a4a8f894a 0x20fc00a4a939062 0x14dc40c483f9142 0x209254aca4111be) (w 0x241a54bc8290ac2 0xb9c07c4a998ac2 0x26c64d8882a85cf 0x2a6e48286571255)) (q (w 0xd1c145899f0331 0x88e0fa8222953b 0x17e42fb83af0b39 0x86c1588298953f) (w 0x208c09d87fe9543 0x1cb43cb4aa3912a 0x2a9634b81988f2f 0x29cc48486571271))) (q (q (w 0xeb41d985fa94e7 0x1d6e338875a954f 0x2aa643784b31101 0x1fec48784fd11e1) (w 0x9bc13c85b49557 0x15d41fc85e0955b 0xdcc1bb845c955f 0x2ace17882989563)) (q (w 0x1e3c3a24ab5853a 0x18ca55cc76f156f 0x42c5074abb92be 0x7340d581a9021e) (w 0x269c25d87d7141f 0x29c425890d115a 0x290429f8533119a 0x241455a89b2957b)))) (q (q (q (w 0x29c4868abd05f6 0x290429f8533119a 0x2af617981aa956b 0x2ad448482b91565) (w 0x2334053890f120e 0x2ace52085330a7e 0x223c55ac24b062d 0x2afe325813502ca)) (q (w 0x1b1c55f82f30359 0x18c4308890a9583 0x12ec56086770ede 0xbec32381cd0fae) (w 0x243c48689a71482 0x14cc5598873120e 0x69a559ca41157a 0x2b060af82f3069a))) (q (q (w 0x233455980a313fa 0x14fc5208533134e 0x2ace3ba87669483 0x26443a24ac38d96) (w 0x2b162d389918bd6 0x16e42dd85f71211 0x1e3e3c78762958f 0x1dfa564ca4111bd)) (q (w 0x5542974acb956e 0xdb41b78a1109d2 0xd02566c36106c6 0x1dbc3194acf85d2) (w 0x18f4337878495a3 0x18443b9c6310ee6 0x269c56089c295a7 0x2a54520809d0146))))))) (q (q (q (q (q (q (w 0x2b2429a8a411192 0x2b562ba85de9583 0x2b5e2fd85f7087e 0x1fdc475850715a5) (w 0x2b2417d8647038e 0x2b0455e8a951482 0x2af656484c3152a 0x1f4a564ca290ee1)) (q (w 0x283a55eca41157a 0x29045668abd1086 0x23bc4d38ac1152a 0x290652088ed1482) (w 0x98255ec3bb1341 0x29341918ac184de 0x197256cc09d0146 0x434c8adb8ef6))) (q (q (w 0x18444154add83fe 0x2b863c1876495bf 0x232444580a715b1 0x14d454a8843114a) (w 0x28043e94ae38a66 0xbe4109858295cb 0x182430382cb093a 0x2b6239ac7350ec6)) (q (w 0x103c2fa476385b2 0x18ec27585b909ca 0x18b448485850c7a 0x28043eb84bb12de) (w 0x1cd433b876f0efe 0x241c3238561022a 0x28c4f1815f11be 0x2a544ff88cd013a)))) (q (q (q (w 0x2806486890b134e 0x2b663b287830e6d 0x242c50086111219 0x2806520890f120a) (w 0xc94573c48d01f1 0x11a574c12b0262 0x2b7c4164aeb876a 0x84c16582f895bf)) (q (w 0x1b1c146831315db 0x18f43bf86770d5a 0x92c0e387f70a0e 0x1d8c30881a7148e) (w 0x270c476815f022a 0x281405380a3013a 0x210c45288ef1192 0x23ac4d38a9511ce))) (q (q (w 0x1cc50085350a66 0x2806520864b0c8e 0x197632f865d0001 0x7fc4728699042e) (w 0x228c47088eb059a 0xa7c151865f9082 0xa34189813f0286 0x192c12583170512)) (q (w 0x105c1d28a7c95df 0xf5c579c41b15e3 0x45400a4af58006 0x71c0d44af7822e) (w 0x1d142d44af982aa 0x1dfc27486770776 0x2bda3a2c63f01c6 0x2bf60d68afb95ea))))) (q (q (q (q (w 0x2b3442189ff1192 0x2bfe50089a7152a 0x98a580ca290ead 0x17ea581c29704de) (w 0x23a42c2886f0572 0x25bc316824b083a 0x1c943b883170aa2 0x1e0433b866d0d8e)) (q (w 0x1844261863d0efe 0x291c47588ed11ca 0x6fc57f813502ca 0x283c3e987f70a0e) (w 0x237c473884311de 0x2be4566864b0c8e 0x2bfe50089a7152a 0x8dc4f18ac70e89))) (q (q (w 0xc940d68211005e 0x9bc57a826302ca 0x191c14c8297048a 0x240c4258a95134e) (w 0x1d164ff88cd120e 0x19b43ab89550bd5 0x24242dd863f0f02 0x191c3a2829d0572)) (q (w 0xc941314745920e 0x6b23abc84b15ea 0x1d5a51ec15f147a 0xa6414d8a2f055a) (w 0x278c48181ad005e 0x2b1e51e884b15ea 0xa6a582c27304c5 0x28bc15687570442)))) (q (q (q (w 0x13ac51e89e31206 0x27fc4668af50e8a 0x2a54299884b134e 0x13ac56381651606) (w 0x212c57a890f0e8a 0x27fc57f8533119a 0x1d1650089a7152a 0x5d434c80ed0cb9)) (q (w 0xa8c058807703fe 0x192c142828d053e 0xa8e10982f88163 0x19b434386af0162) (w 0x92c16e82e50cee 0x223c1a086c70d92 0x4d40b28abf033a 0x22ac4248a95134e))) (q (q (w 0x6bc29987fb1202 0x2c457b81ac8163 0x21cc3eb8af9120e 0x28f44f180170e8a) (w 0x2b344258a0f15ea 0x28044d389ff119a 0x29041a981d10f62 0x5e57f8533152a)) (q (w 0x15844b789750e69 0x241430884bb1212 0x45c4868a9f1216 0x191c00b820504f2) (w 0x241c48789031482 0x2bd451e89e30fae 0x2334566884b141e 0x28044d38a9513fe)))))) (q (q (q (q (q (w 0x182200bcaff0a66 0x1abc3b3828515da 0x1b2c125866d0cde 0x59455f888f0d92) (w 0x24140d686110ac2 0x192c08b890d1216 0x5c14e8a95134e 0x241c4878a3d13c6)) (q (w 0x233457a874510e6 0x28044d38a9513fe 0x5e5208aff0a66 0x1cd2058c15f13c5) (w 0x18442b0863d138a 0x2bdc486890b120a 0x13ac299884b0c8e 0x241c4668af5002e))) (q (q (w 0x290457f8533121e 0x269c56689ff1402 0x1e0c3574017952a 0xbe23a2c6c90e6b) (w 0x2c1414c475785b6 0x120c29749c58536 0x7d40fb829a9403 0x81c1a049c5938a)) (q (w 0x92c4404a0f840a 0x2b2c2d54a2f913a 0x2afe221837c9483 0x16ba33ac6750da1) (w 0x159c2d746d187aa 0x69c0c1852f07f6 0x1394241847501c6 0x222c1ea816509d2)))) (q (q (q (w 0x269c47188a51192 0x2a542998535002e 0x2bb607d81ac958f 0x2bfe14c82b9155d) (w 0x270c0538221082e 0xc34031815f04be 0x159c2d78271158e 0x23241ea88e303ee)) (q (w 0x14cc29a8a95159a 0x97a581c017134e 0x11d400581151456 0x2c0c27484e50906) (w 0xc342b385af04e2 0x238c4648ac707aa 0x14d400b89a7159a 0x2b1e0fb8a950a66))) (q (q (w 0x23241ea85670b6d 0x14d400b88e31086 0x2a545668ac70a66 0x2c0e2b88566958f) (w 0x260c3bf4b0583f6 0x2c1e05181aa9307 0x269a584c5070c71 0x1942db4ac7958e)) (q (w 0x16e431d4b0b80c6 0x9c457f825e961b 0x105c2db85af0066 0x23341ea80a30836) (w 0x22b400b8b0513fe 0x278c4d38ac71096 0x2b1c0b2815f02c6 0x115257fca95134e))))) (q (q (q (q (w 0x2c3e2fb85f9075e 0x2c4602f80610b6d 0x16bc1fd81830a5d 0x38c23881a7160a) (w 0xf544fe84e909ca 0x27fc54a88cd0146 0x269c56388ad002e 0x38c23a4b1395fe)) (q (w 0x22b427484e50906 0x2a540d689a7158e 0x233257fcaff1626 0x269c57f83d513fe) (w 0x232200bc017158e 0xf54563c8cd0a66 0x17ba57fc9ff134e 0x191c589c43b054a))) (q (q (w 0x2c5e2c38632962b 0x191258cc5cd0b61 0xcc14c4b1b8c1e 0x2aee55d85ee963b) (w 0x23b258fc5cd0c89 0x6a2590c90d0a66 0x97a591c06300be 0x18c05180a7149a)) (q (w 0x29360fb81a70356 0x2bfc27483631605 0x190c2d74b03934e 0x13944fe80111606) (w 0x2bfc00b819f0146 0x2c7412f4b03934e 0x28f457a8165002a 0x117428b80c509ca)))) (q (q (q (w 0x17542e685d306fa 0x16dc2d781f70aea 0x106c20b83a506be 0x175628b8a24818b) (w 0x2c140624a2589be 0x5c581841b06be 0x2b1a062c9a715fe 0x2a540628ac793fe)) (q (w 0x270c29989e2818b 0x106c5634b038062 0x6ac0b1815f1606 0x269c57f8a950352) (w 0x38c0d34b1d818a 0x27f40af84e9164b 0x269c57f8ac70146 0x31654a8b1d018a))) (q (q (w 0xee24fec48b0c45 0xae44134aff8b0a 0x181c2dc8b1a963b 0x2ca60b384e2964f) (w 0x1b34595c75d0e95 0x2cbe1768644965b 0x2cc61378273052d 0x2714599c0630535)) (q (w 0x2cde12585a8966b 0x2ce62d48b2d062d 0x1d1a59dc5b90c89 0x2cb42d34b3d8f06) (w 0x2cfe1258b2d862e 0x16e459a856110de 0x291c322803311ca 0x58c0b284851386)))))))) (q (q (q (q (q (q (q (w 0x28f42728475026a 0x238c47585d509be 0x31400b864b11ce 0xe941af89a7152a) (w 0x2d06563841b082e 0x24144398561167d 0x191401985b9166a 0x5942428015148e)) (q (w 0x139423a813502c6 0x175448584df147a 0x14cc4258903120e 0x105c1af83a51682) (w 0x31400b864b0836 0x2cfe56389a7152a 0x242417c83510bf5 0xc6c2c289550596))) (q (q (w 0x19c439b86cd0afa 0x16ac3a3874b0cda 0x2cfc1dd864b0ac2 0x92c09a89050356) (w 0x3144838b3510e6 0x2a540d68165148e 0x2c0c019890b134e 0x28f400a837f081a)) (q (w 0x2b1c1eb884b152a 0x2c0e59f8361134e 0x1b3418b813515f9 0x92c2d4874b0ce2) (w 0x17742f9829710e6 0x19142dc827904c6 0xd8454a80170c96 0x2cfc1eb83cf0776)))) (q (q (q (w 0x241c481884b134e 0x2b1c5818419018a 0x121423a4b41948e 0x190632080169687) (w 0x8dc1208afb0069 0xce410882c30bee 0x2d0430e89030c82 0x28f400a8b030656)) (q (w 0x2cfc1b083d71096 0x5c54a89a7158e 0xce400b40358a66 0x74416080c68c83) (w 0x19040388211007a 0x28f400a8903079e 0x2b1c1eb884b152a 0x117459f8361134e))) (q (q (w 0x5541b9861d006a 0xcac5a08b4309c6 0x2b1c1e78b030832 0xd8451e8533002e) (w 0xd654a89a7167e 0x2d0401a82ed0c45 0x14cc48180170656 0xf62218418806b)) (q (w 0x212c01a84db15f9 0x2b1c4d38a950a66 0x177201acb3f06c2 0x59457e46418be6) (w 0x2b1c59f8361152a 0x2bf601a8843134e 0x2a52581c5610b55 0x2b1c59f836115f6))))) (q (q (q (q (w 0x2bee01a8843134e 0x10641088641165d 0x2cc414b8033043a 0x914125886f166a) (w 0x87642188e311ce 0x28dc1a6821f0ead 0x6b40d5815f1086 0x16e432282ed0672)) (q (w 0x1b34338874b0b52 0x5410e864b062e 0xd841eb884302be 0x269c26d8ac7079e) (w 0x2a5457d81ad026a 0xd44738afd148e 0x5c59f83bb018a 0x1d9c3ba8748806b))) (q (q (w 0xc4a10ec6070b4a 0x258c14447578cea 0x1ac034865e92c7 0x2c5430685830462) (w 0x1d9439c80b9016e 0x19b4337867b0eaa 0x1ab435786b10cee 0x192c21d82a50512)) (q (w 0x23a432185f4816f 0xdfc20883a9016e 0x1eb40e180cd00e6 0x1fdc47185d508be) (w 0x146c47288eb0ac2 0x92c04b801709ca 0x57c27480e915c6 0x210c0518015134e)))) (q (q (q (w 0x237c4528ac7013a 0xd450280c511ce 0x2c8205bca9513fe 0x19dc39185510986) (w 0x23a415282890d5a 0x2dc20a841d0886 0x13ac2ea8ae30496 0x191c27484e501d2)) (q (w 0x281403980170c96 0x238c06288e713fe 0x210c051801502be 0x70c4d388a5013a) (w 0x2b1c04b87ad11be 0x1d1a05bca95006a 0x16ac14482318e6a 0xcac44544118c96))) (q (q (w 0x27fc50280170496 0x2a5401a80c511ce 0x239c2b088ea8cbf 0x1fda356c8e5018a) (w 0x69c52381c715de 0x1abc3668af70ec6 0x1d1c3a5866d0ce2 0xeec32f86ad0b56)) (q (w 0x3144738073016e 0x1eb44ff8a0504f6 0x28c00a815f012e 0xd4563809d1086) (w 0x2b9454a89a7114a 0x274051801502be 0x269c5638843114a 0x17d205bc035152a)))))) (q (q (q (q (q (w 0xd8c274465f8b72 0x16142be46ad86c2 0x242433685fb0e6e 0x16ac14e82a50e8e) (w 0x13a41dd840f0822 0x1ec4039845f093a 0x15844d3815f012e 0x1d8c523824b1216)) (q (w 0x274051801504f6 0x241c456884b158e 0xd450280c50a66 0x1ac654a80b70a7e) (w 0x1d9c33786cb0625 0x242c2b0864b0c1a 0x9ec3b18a470496 0x2b1c04e80a3002a))) (q (q (w 0x14cc48388ad1096 0x14fc01a8a05018a 0x19be3588a95016e 0xc0c54f85db0421) (w 0xa9417c8909060a 0xa341448213053a 0x240c03980170c96 0x92c57b80970f62)) (q (w 0x5413d8763148e 0x212c563809d0146 0x3142998907115a 0x2dc29f8035140a) (w 0x19be33782cb152a 0x1b64365c77b0dd9 0x50c376c3690792 0x17543fd8399062e)))) (q (q (q (w 0xf9c30984e50a36 0x16ac2d386070776 0x19b436487470eca 0x92c358866f0d5e) (w 0x1d8c4858a470ac2 0x14e400b864b1642 0x241c48189011156 0x14fc502827b018a)) (q (w 0x28c425801502be 0x2b1c04e8533115a 0x2a5405b89a7006a 0x5e05b8533120a) (w 0x236a01ac1d5034d 0x57c4f040b78c22 0x230c52940c593be 0x143c4f4414391fa))) (q (q (w 0x1ac62ad855f0cdf 0x2a4a39ac4450ab1 0x20fa3a3c0a3014e 0x57c3a3886d0142) (w 0x6ac0d3805d13e6 0xed61da80ca8ecb 0xeae1d583a90485 0x18ca3b3c51315bd)) (q (w 0x191c58b48438976 0x269e2dd863e9097 0x1ce24efc5bb0bd9 0x14441be47398eea) (w 0x27fe244837c93d3 0x1bd2502c0a7082d 0x8f42ce46f592ea 0x17e24bac5f50bf2))))) (q (q (q (q (w 0xe9c1be4a47888a 0x2a564bf857e94a7 0x17ac142857b0b4d 0x19c43aa86af0e96) (w 0x1b2436686770cda 0x191c2dd83170d8e 0x27a2336c24b0c96 0x12ec31846718a1e)) (q (w 0x1abe3258b2c8cef 0xa6a363cb270b49 0x2cac2d446c984b6 0x11040b74ac78f0e) (w 0x2abe13c8aae82df 0x1052571c0a70835 0x14e44e14ae5888a 0x1f1c00a4aef908e))) (q (q (w 0xba41a947c78f9e 0x456d86d88f9f 0xec01b86d986d2 0x49c09480f101da) (w 0x80400a4037837a 0x3c6227837c8077 0x156a093c08d0351 0x1334100c55f07ee)) (q (w 0x232256dc37106ee 0x2bde4fa88cb0a72 0x2bee0d480df1369 0x2bf6471853f119d) (w 0x57c58ac115034d 0x20fc29f89c29643 0x279e4f381fe964f 0x156a596c27306a5)))) (q (q (q (w 0x191259fc55d075a 0x14fc4734b418916 0x14fc3d54b4391a6 0x45c41f4b458f5a) (w 0x21b429f886e968f 0x23a429f88d49693 0x222c29c888c9697 0x239429c88f4969b)) (q (w 0x21bc29c8870969f 0x1f4c29c87d496a3 0xeae1d5839496a7 0x2d56474853911f1) (w 0x2d5e04681d30351 0x14a629483770a55 0x1d7a295c43b0a9d 0xf5420a4b598e5a))) (q (q (w 0x6544b8854a96b7 0x13a41f984e296bb 0x1504081819496bf 0x2d8e3c1868e96c3) (w 0x2d960f4844d0ab9 0x25e632689790c61 0x25ec2a54b678c22 0x2dae52e879096d3)) (q (w 0x4a25b6c64d09a6 0x1b6201cc03905fe 0xc5a094c3bd078a 0x2dbe09d8b6113b6) (w 0x138c26f806507bd 0x177e1fd85de96e3 0xc462d583110c19 0x16925b9c2c30bed))))))) (q (q (q (q (q (q (w 0x289c2a74b758b76 0xd140ca4b77894a 0x2d8c38a4b79829a 0x119c23086d896c7) (w 0x1324263837c96f7 0x3c622580f096fb 0x2dfe1e1813d09ad 0x17ec2fa82750bbd)) (q (w 0x1d2c3ae87189703 0x153a3a5c5ab09a6 0x4ec0ca475d92e2 0x18ca5c1c34512e3) (w 0x25ae2c384c312d6 0x2d8408184b51431 0x1e740d987c0970b 0x3240118048970f))) (q (q (w 0xac53d4b898196 0x17420b4b8b8832 0x27542a54b8d80ca 0x1cb43b54b8f89aa) (w 0x1bca3b5c71b0c0e 0x41e586690daa 0x1cae5ac872a9723 0x2d662c484350bd1)) (q (w 0x6925c9c1550351 0x220a0d2c08d0396 0x1954327887d0b9a 0x1c2c4b3854a972b) (w 0x128c50b81988e17 0x1d763ae819492cf 0x152a50cca190329 0xb041a94b978986)))) (q (q (q (w 0x2e6e11982229733 0x1e5e32687970e1d 0x2da25cec7910c99 0xcc43f74b9f8a0e) (w 0x13c427988830663 0x2e8e2788b689743 0x19343c087830f21 0xda23c8c6390f03)) (q (w 0x287c39d4ba58dc6 0x21f42c3857d0c9a 0x27b60f389ec8e77 0x1e363c689770a91) (w 0x90a387c72d0e1d 0x19d43cc4977808a 0x2e9e326831b143f 0x17a24dec9bd06a5))) (q (q (w 0x21f42c3896f12be 0x69c4074ba990f2 0x2eb603081a89757 0x203a5d7c41d0bd1) (w 0xb420a4bb1827a 0x10742ac4bb3882e 0x17ec11f8352976b 0x11145d94bb78586)) (q (w 0x10545d983949773 0x2eee0ea8a84872b 0x203a5dec98b12dd 0x27542a64bbf839e) (w 0xfec1fc85589783 0x2f160ea880e9787 0x19325e3c1e70999 0xcac54249939326))))) (q (q (q (q (w 0x2f2e2c3857c9793 0x1e943e482c71379 0x20c40d781bb0372 0x2854251483190ee) (w 0xd4a5e6c727137b 0x1b741b44bcf8be6 0x17a458086388dbb 0x2f4e015841897a3)) (q (w 0xe525eac1e70f91 0xf441ca4bd78776 0x2f6e1be816f17b3 0x156a5eec1d50abd) (w 0x2f741fb8bdf83aa 0xf4c28884de97c3 0x2f960a684d697c7 0x289e2528a270a91))) (q (q (w 0x172a370c6e106d1 0x25a431645cb84d2 0x160c115859497cf 0x1e34326422b8afa) (w 0x101c52c854c8f1b 0x2fae16387a497d3 0x53409e833110cd 0x296e52d854e8663)) (q (w 0x1c6a5f6c1bb17d5 0x5a4274471b8e5a 0x287e50f864c97df 0x21e25f8cbbd10f9) (w 0x2fc443c473b8e76 0x2f5625d8bd497e3 0x19c1ee4bf397e2 0xc525fac5b10b5e)))) (q (q (q (w 0x2f2c43e4bf7943e 0x143c4394bf990f2 0x21bc5a88533131a 0x2ff6322888297f7) (w 0x1b8e37185c506d1 0x13525ffc41d0bdd 0x157a5b5c64d16d6 0x2632600c55d0912)) (q (w 0x2fec5ed4c038a1e 0x21ac43b80171692 0x30161c3840497f7 0x301e18e826f04bd) (w 0x1282604c5850c59 0x7a43d24a1b9436 0x1e0c347819700fe 0x14ec09e84d50e2a))) (q (q (w 0x65a38ac1af0fde 0x303609e8c0b80fe 0x29b603f8a6d032d 0x1024607c07f0f49) (w 0x2c12608c41d08a6 0x3741734b0586ca 0xb6e0fc82da81bb 0x188a173c5770c3d)) (q (w 0xd7c1cb461f8aee 0x97e0fb825e872f 0x982131c1f704c5 0xd841ee426183ee) (w 0x11ce1b1847287bb 0x11da23ac36308e9 0x15cc4d7447786c6 0x18862bb86208c47)))))) (q (q (q (q (q (w 0x17721f0c36107c1 0xd841ef45dd8aea 0x263e1b0898e87bf 0x16622cdc5730b35) (w 0x15d42f045998ae6 0x16762b9859c8bc3 0x27f23a3c09d0e8d 0x7ec2b345778aee)) (q (w 0x26be0fc8c068acf 0xf324b7c65512dd 0xd641e543cd86b2 0xf261ac83c88797) (w 0x1652127c1ef049d 0x7c416945958ad6 0xb460f882d085a7 0x172210cc1ed0431))) (q (q (w 0xd6c23745c98ada 0x11b61ad846c88df 0xe3a1c8c3570721 0x7cc2b1438f86ae) (w 0x15960f985648ac7 0x2de2320c5750c81 0x26c36449fd8a7a 0x269632c89a48d93)) (q (w 0x2b024c0c6551301 0x21840a14ac183ee 0x3160628a068287 0x14aa57ac09d15e9) (w 0xd7c1d5452b8cb2 0x2de61ac8b908757 0x2dda4d6ca851359 0xd640944b778a66)))) (q (q (q (w 0x2dbe1a28b6e8253 0x2e125c8c5311745 0xd6c5bd4b858a6e 0x289e2998a2696f7) (w 0x2e3a3aec5370eb9 0x150c5364b8f8a62 0x1d8e008876294db 0x28724b5c65712d5)) (q (w 0x6dc4fe4a1d9426 0x199e33380009747 0x2334c6690001 0x198c00046618cc2) (w 0x633280008cc7 0x7fa332c69903fd 0x1a740ff46998d36 0x7fe34f81fe8d37))) (q (q (w 0xda21a4c6d30691 0x1b7c1b4469d8db6 0x1a7e37583a286d3 0x19321d1c6e90745) (w 0x1e5432646d38f32 0x196e3cd865a8c9b 0xe8a344c7830d11 0x1cb434f43a38eea)) (q (w 0x1a0636b86808d3f 0x1a2a342c6d70d09 0x1dec398468b8dae 0xd263bd83488daf) (w 0x1a62330c77d0cc1 0x1df434e46998efa 0x198e3b686628d3b 0x1b7234dc76d0d35))))) (q (q (q (q (w 0x1d4c35246db8eda 0x1b763a986f08d4b 0xda2000c7530001 0x1c8438143698ea6) (w 0x199e39086668dbf 0x1afa370c7210dc1 0x1b5436246bf8daa 0x19a636a86688d8b)) (q (w 0x520fac1f50029 0x7ec00a42038406 0x7de0fb801483f7 0x520fcc1f90029) (w 0x203400a46d59072 0x1bae42980148dd3 0x52378c85d0029 0x1fb400a470390b2))) (q (q (w 0x1cb643080148e43 0x52398c8550029 0x1c10840158f46 0x360068210800f) (w 0x842008c0110421 0xd742b142119076 0x15961ae85648ac7 0x15922b1c5690ac5)) (q (w 0x22c442745658ad2 0x1db611b86228ea7 0x7ea2b3c3650acd 0xd5436a41fb86ca) (w 0x84645882108dab 0x1ba2320c3f90c81 0x22d437546e9902a 0x1bc645f86f08dd7)))) (q (q (q (w 0x1c82381c8bb0e05 0x230c39647218fe6 0x1cc645b87308e5b 0x2ad200ac7a90029) (w 0x6c45b747758686 0x1df63298b908ef7 0x1d8a3c1c1b91709 0x29d42be4763814e)) (q (w 0x1e661bf84148f2b 0x30123cdca1b12dd 0x297437b47a38786 0x11143d1886c8f53) (w 0x16742fd47ed883a 0x203656a8275040a 0x51c18a483992ea 0x3400381f89077))) (q (q (w 0x203c0a68b60909f 0x6bc0ed81c90f92 0x2156275855c90a7 0x279a42ccac912dd) (w 0x1af242ec58d0b1e 0x1dfc31e46df8dbe 0x17b2458c97310c3 0x1dfc31d48b59326)) (q (w 0x199c35e499392e6 0x1a545b08bc49437 0x2f1c2ac4a75933a 0xe525b7c55d156b) (w 0xcac4414b85879e 0x2f1e511840a9723 0x65a602c5d912e9 0x297c26c4c0794d6))))))))) (q (q (q (q (q (q (q (q (w 0x305609a81a89827 0xf8260bc197101d 0x306620c841500c2 0x17d42fd827515a9) (w 0x2dd4595864c9837 0x21c260ec87b10fa 0x9e42ee4c1f89be 0x42408386689843)) (q (w 0x277426b4c238332 0x6a402c8188984b 0x13e45bd4c2782a2 0x6a409a84d709b2) (w 0x1cc03f8079101e 0x101c3d283890702 0x157420e8453080a 0x2e7227cc82f10ea))) (q (q (w 0x303c2034c2994ba 0x3da607c41d08a6 0x69c0c480d905d6 0x11340ef855c8313) (w 0x17c1304c2b8a46 0x30b6580863a84c3 0x3400880071525 0x301e6038406985f)) (q (w 0x301a618c33100fe 0x2d82603c07f085a 0x1f243f78c33827a 0x30d60d781e703c2) (w 0x21f261bc1171525 0x12ec4de4c398b76 0x2cf42d249bd8d22 0x22d62dd88b49877)))) (q (q (q (w 0x1f2261ec45f0945 0x7540f3880f16c2 0x4d422f84e2987f 0x1a540ca4c418946) (w 0x1c4c4304c43933a 0x103c60a84d690c3 0x30562d78bf50776 0x21ac60a8bb109ad)) (q (w 0x2fec2d783bb10e2 0x1fbc2418aaf10c2 0x21ec2aa8b050a3e 0x143c20e8bd10b76) (w 0x1474441887d09d6 0x161c435887706fa 0x220c43f861110fa 0x21ac43b837d0a3a))) (q (q (w 0x6cc536486190f2 0x2f4618387c89763 0x2fee440886f0976 0xe2e03d838b0811) (w 0xbec4ae8bfb0c61 0x17cc31c83530f0a 0x18444358bf50b72 0x1114582887f1102)) (q (w 0x1fb43d484d297f7 0x21b41e1853b08ca 0x2fec43d886f088a 0x1474441887f09d6) (w 0x220443088790aaa 0x21dc1be850f10e2 0x28a439b486190d6 0x2fee2dc86388e6f))))) (q (q (q (q (w 0x128a60ac9dd09a9 0x12ec08184d514be 0x4f44378c4588ca 0x7540f3880f0f92) (w 0x1fbc24484eb0abe 0x21fc28788710a3e 0x2184435887706fa 0x2f142af4c479102)) (q (w 0x12244308c470a7a 0x21dc1be850f10e2 0x30ec37b486190d6 0x15842dd87a30786) (w 0x21ac4368bf510f6 0x2d8c26a4c3b90e2 0x203c3e4813d16c2 0x311e0d781d503ce))) (q (q (w 0x31260a38c150c79 0x134c30385a10c71 0x1c4c3c785a19452 0x312e308876f0ee2) (w 0xc626ca7d0831 0x1352627c3e100c2 0x180e31e883b0c06 0x310a628c13d1889)) (q (w 0x285c0c94c538206 0x2a4a62bc4a318ab 0x178262cc117022a 0x16bc2db8c5b84e2) (w 0x317e5e4888298bb 0x203c09e8c4509fa 0x79c3e48c6183aa 0x1362631c1e10fde)))) (q (q (q (w 0x318c4374c6594ba 0x30d408189bc98c7 0x1f240ea880f08ca 0x30d643789bd83ce) (w 0x2204430855b18c6 0x16e42f44c6390fe 0x1c34441875b0c8a 0xe1c3cd84a10c22)) (q (w 0x16ec5d44c678b0e 0xac0fa4c698c22 0x40c4da880e98d7 0x16bc251840f01f6) (w 0x16ec3b7887b0e0e 0x21e45d48c3b12de 0x18d43088aaf0ace 0x30ee20e887d10ee))) (q (q (w 0x3ec1dd8a4d0b6d 0x1c1c38984a309b2 0x319c2f4886d0eaa 0x219c43c81470b0e) (w 0xcac2dc85670fde 0xce432285dd0676 0x21ac61d88831792 0x119443e84d110ee)) (q (w 0x41456e4c3b883a 0x164c02b826701a2 0xc5c18a84d90946 0x297438785ed0bd2) (w 0x2e744ce875513b2 0x1fbc433814712e6 0x21a443a833b0656 0x220c30a887d105e)))))) (q (q (q (q (q (w 0x16e42328bf10c22 0x2fc430888830c8a 0x2184600841d1876 0x1f2424584a91102) (w 0xdf4631886f098e 0x30ee43f886b10ee 0x26f40f08c610fdd 0x131c43787c91876)) (q (w 0x21ac43b837d18c6 0x259a61dc87f1102 0x318625d8103036e 0x181a631c8610ab5) (w 0x2f3c5fa4c6d95c2 0x1fb4318887b05f6 0x1c3438386fb0ede 0x159c43c83870942))) (q (q (w 0x21b4268887710d6 0x2b44da47ed888a 0xc14179800d000e 0x19142f9833506a6) (w 0x18444418bc90672 0x300422284530fda 0x119424584a910c2 0x21ac43b837d10de)) (q (w 0x2c7c4414bcf90fe 0x31945ce4c6f8c22 0x1fbc43383c3028e 0x173419d832b10f6) (w 0x21b430888830c8a 0x218460084450fda 0x21bc232848b0952 0x21fc435887706fa)))) (q (q (q (w 0x30ec4408c63179e 0x203c27e8c508fdb 0x1f240f081d50fde 0x4f462b4bcf83ce) (w 0x203c3d2810300fe 0x7840ea81e90fde 0x79c3e484bb035e 0x119439a886d18a3)) (q (w 0x315e43f886110de 0x12842d28b2b0e19 0x11941e183870ac2 0xc04e8c4c98c7) (w 0x318c436839507c2 0x16e42e6887b10f2 0x2f3c44186451792 0x12a4268887f10c2))) (q (q (w 0x315c43785570916 0x26f4435887706fa 0x220461d87ed10de 0x31a443e47ed90fe) (w 0x21ec0b28c5f179f 0x30ee20e898d09c6 0x2ea443d85b90da1 0x21dc3088567179e)) (q (w 0x79c3e484bb083a 0x17741ea84e48da3 0x19145e4827902ca 0x30ec24286d11106) (w 0x156422b886f0976 0x2eec0f387c903d2 0x21dc1be887f0ab6 0x1012368c86110d6))))) (q (q (q (q (w 0x21e41c3896f0dea 0x1bd626f83bb10da 0x1bd44c68bcf10f5 0x2ea620e887d0c22) (w 0x115c5e7c0910355 0x17745498c03022e 0x2f24322833902be 0x21fc2ae8ba91106)) (q (w 0x194437848b0952 0x1b4424084e309be 0x2184435887706fa 0x21b421686f49753) (w 0x25bc55c8b748deb 0x21e455cc6110ac2 0x184437a898d10f6 0xeec43e888110fe))) (q (q (w 0x7a43d28b9109be 0x12044378ba91776 0x21dc1be86d10952 0x21c4440886110d6) (w 0x40c52746d18fda 0x594202880f0df2 0x1bd626f84e30776 0xeec407816509c9)) (q (w 0x1c3437d84051822 0xe1c37a845f0942 0x10743e4886f0976 0x15644368bbb03ce) (w 0x293e43c87350ab6 0x4841a9829d0171 0x31bc3184b9185f6 0x6f40d580731722)))) (q (q (q (w 0x2a4c3f784a5022e 0x5543408a1512ba 0x2a1437f86f902be 0x1e941c386f5080a) (w 0x1114229886d16e2 0x21e4435855d083a 0x138c26f80650776 0xe1c03f8a348deb)) (q (w 0x129403989a2946b 0x265c50a81931347 0x15842d2874d0e92 0x26344ba887b0b72) (w 0x203c0818a3510da 0x7a42ab81d50f4a 0xeec09a86f5035e 0x21bc26f84e30f92))) (q (q (w 0x12a424084c70916 0xdf43688879149e 0x2204430886b10ee 0x1b463f6887110fe) (w 0x4d43698997187d 0x128a37ac1af09c6 0x1f245e281030f2e 0x2f5437a845f03ce)) (q (w 0x1bd6430855b10de 0x13745c68bb31525 0x21c437a888089bb 0x21e237ac6d10fda) (w 0x203c25d8103146a 0x6bc0f381d50f92 0x2e4603f8c60949f 0x79c0ea87c9101e))))))) (q (q (q (q (q (q (w 0x302a5e2c45f1753 0x114c3d28c0f14d6 0x300e3088bf097ab 0x99c028801d15b9) (w 0x10142c982cf059a 0x17b418a8317080e 0x1d5433a86fd0bd2 0x219c4b986d3133a)) (q (w 0x220c322832b0b72 0x20bc43488751806 0x10742ae401d90fa 0xeec436801d181f) (w 0x76271813509be 0x26d2608c1b716c1 0x3044407815f186e 0x1574223840f0f4a))) (q (q (w 0x4d400e86d3132e 0x7626f84e300ca 0x7453ac1af14e9 0x7627181350952) (w 0x101461bc38710f1 0x30ee20e899d0dfa 0x15740f48a4f0f49 0x138c43681351876)) (q (w 0x1572527c4df0776 0x74527844514ea 0x21bc27187c9026a 0x1bd424084c70916) (w 0xdf43f688710da2 0x2204430886b10ee 0x754247401d90fe 0x45c4da46d18ab6)))) (q (q (q (w 0x57c5498747091e 0x123c5a484e31506 0x74368848116a2 0x2184435887706fa) (w 0x1b462328c50803b 0x1fbc407813b1815 0x7a40f081d50f4a 0x1bd63698997035e)) (q (w 0x6aa3f6c4fd1891 0x128c039886181f6 0x1c5c37d8a15080e 0x17144f347198e32) (w 0xa742f74a758b8e 0x30ee17d862906a6 0x30fe1a982730591 0x1d543b78c3b0c65))) (q (q (w 0x31261c28ba49877 0x30ee3b78c3b0c59 0x31360b1815f1525 0xe424e5c3871395) (w 0x1912628c6690dce 0xf5462e4c219842 0x13f40a3860298af 0x4f427e84d48c07)) (q (w 0x183c3088bfc98bb 0x203c60687a497fb 0x1b46368886e981b 0x1f2262fcb2f1439) (w 0x77c0ed87a51722 0x1fbc27e871483b7 0x2e46176861e8e2b 0x7444086d10401))))) (q (q (q (q (w 0x806438886d10fe 0xb22368c76b09a5 0xc1c1a982730476 0x159c2d7476b9442) (w 0x30e431c4c6590ee 0x1c6c2c287891702 0xf0c62584d30c5a 0x21bc2328c6510f6)) (q (w 0x21fc308863510ee 0xfcc1fd84eb1102 0x21e261cc01d07ee 0x12a4437846518ce) (w 0x112c43e841d1102 0x18d41738c390aba 0x12a400e837710fe 0x15741fc8c5e85cf))) (q (q (w 0x21ac17388830a42 0x21c4436801d06ee 0x173c4ba42e78402 0x2e465c886449873) (w 0x30ba625c3890db1 0x317e19a8c2f90ee 0x1e32632c3c316d9 0x30dc250478d8852)) (q (w 0x2854437846518cf 0x21c443f886d0f26 0xd4c1858c2e98d3 0x2aa46344c6f866a) (w 0x12245a04c6990e6 0xb1415f8c2e9683 0xb165a08b90857f 0x18e2188c31109b1)))) (q (q (q (w 0x8b43174c719452 0x18e2639c5930bde 0xffc6344c758b76 0x1722634c4d10a8a) (w 0x20c440745c98e9e 0x20c619d87ee8e9f 0x158c3044c77837e 0xc2c1848c2e8ac7)) (q (w 0xea41d285f498f3 0x17e41d785f698f7 0x31f616385fa875f 0x21ac2e685d916e1) (w 0x6410c4c7f87fe 0xe8c20485810452 0x1a941b484230b1a 0x6639c886910ea))) (q (q (w 0x11bc114c6110c75 0x220c28180190e02 0x13ac43885b918fe 0x267437e8b9d1452) (w 0x1294069847d08be 0xe1c3c98a150942 0xfac1f284048747 0x17dc15f845487cb)) (q (w 0x2e441b983770bea 0x183c176862d0b0a 0x17f215fc8810c8a 0x108e20e842b17d6) (w 0x1014029801b0cd1 0x34c21186a58812 0xe1c55484a50942 0x2e94434882f10de)))))) (q (q (q (q (q (w 0x184431685850b1a 0x1c0423782bf1106 0x34c1d183e50032 0x1bf425084a508fa) (w 0x1e4c4ce8a1512ba 0xffc4348875070e 0x13ac63485451102 0x31ba00ccaa910de)) (q (w 0x6bc0e087a5058e 0x1c121d1cc770f92 0x1294069846f0d4a 0x12145c840d38942) (w 0x6443c44238c8a 0x17a431b862c8033 0x16362c3887888df 0x1d6c3c9895d08de))) (q (q (w 0x11be43e84290c9a 0x1c0619a82c1185d 0x1e94382c33906a6 0x34a5f5c1af0382) (w 0x25bc39d84a10bfe 0x20bc4348879070e 0x2aa44378c691102 0x1e4c4ae8a150852)) (q (w 0x6443e899d0dfa 0x34c280883081a7 0x2aa400c846f1106 0x35c23640199102) (w 0x16ba069c6090c0e 0xd4a236c5cf07a6 0x31be0ee846f858e 0x102420280530799)))) (q (q (q (w 0x2fac63c87c898ef 0xfb42e54beb837e 0x172e2c385e90bde 0x319a63cc6110c79) (w 0x17342ec8b7108be 0x28a463c8883057e 0x1e4c5ce8a1512ba 0x151444083ff10d6)) (q (w 0x21f44378c6910e2 0xe8a15fc0190f1a 0x220c28d87ef0672 0x2e745b48a2918f2) (w 0x31a44388881057e 0x6600c878d10fa 0x21fa15fc66b0e85 0x26fc2a540198032))) (q (q (w 0x184463a451b8c7a 0x6655480188e87 0x319e0b483db09c9 0x152a634c3bb080d) (w 0xecc4db4bcd979a 0x39c23a4c75875a 0xf4c5f18c7f89ca 0x21ba5f1c3770a22)) (q (w 0x220400c8873149e 0x13ac4584a4f87fe 0x320e44086111903 0x26ec0f48ba90f49) (w 0x21bc440887710d6 0x11d4073801910e6 0x293e5278c8588be 0x2f8c00e83731906))))) (q (q (q (q (w 0x220c43f801910e6 0x21dc2258c389907 0x30e600c8873003a 0x21cc1ff81e105cd) (w 0x76c4074c878032 0x3c42ae41c98392 0x72459f8c8683b7 0x21cc437887108ca)) (q (w 0x1fb43f788810032 0x21c423288830c22 0x320c640888110de 0x2204441887f0c22) (w 0xddc37a81da9907 0x64439887710d6 0x2dc41b98c848deb 0xffc43586f5003a))) (q (q (w 0x18ea37ac01910e6 0x1bd443e8c858b76 0x28a4440887f0c22 0x18f237ac87b173a) (w 0x184437a8c8789d6 0x2e74514888110fe 0x214c27c887c8deb 0x264c27587ef0b76)) (q (w 0x11941e18c650fda 0x297437e86f510e2 0x1b4c5ce899d132e 0x644398c8310f6) (w 0x220c43f861110de 0xecc60d44f99102 0x13e627c88668deb 0x21dc4358ab503b5)))) (q (q (q (w 0x214e00e844b06ee 0x1444438846518c9 0x30e443d885309d6 0x21bc00c8873003a) (w 0xdcc527485390fe 0x220443f86111902 0x76a527c88310a6 0x220443b886b137a)) (q (w 0x320400c887306e6 0x18444378a4f10e2 0x220c429888110fe 0x22040e4871490a7) (w 0x21bc232801910e6 0x1c561c384a08393 0x1fc527c1031549 0x30e63e4880f156b))) (q (q (w 0x137c272816708e9 0xddc2888b6f07e2 0x2efc2664b6f803a 0x21c417382010392) (w 0xffc00e837716de 0x13e4441801910e6 0x12a460141c990fe 0x300a100c8830abe)) (q (w 0x8040f387c90976 0x2fcc59f42019106 0x321c43f861110de 0x21fc3088b9d1452) (w 0x26f444042e79106 0x13e6437801910e6 0x6443982e70391 0x1e920e4c88110a6)))))))) (q (q (q (q (q (q (q (w 0x7540f4880f156a 0x7540f38c3885cf 0x16bc12a85e090a7 0x6140994ab58b6e) (w 0xeec27241858262 0xfe41bb8b9096df 0x2efe59f855d003a 0x12b45f9c3890251)) (q (w 0x69c07d84a3094e 0x4d409e8141101e 0x285452e84d509a6 0x21d42328793173a) (w 0x21bc1cc8881105e 0x149428987ef10e2 0x21ac5df84eb13de 0x6443981c910ee))) (q (q (w 0x302c3d24bbf90fe 0x1a540ea81e9101e 0xfd4272899d026a 0x6443981c91722) (w 0x30e61bb8bbf035e 0x3032632c5d91721 0x7843f781d503d2 0x30e4438899d0d2a)) (q (w 0x6bc00c8873003a 0x6bc4294c0d977e 0x2efc2ac84510f4a 0x214e606801910e6) (w 0x39c61cc3df09c9 0x32065b884750016 0x6bc00c82e710e5 0x21cc42984c90f92)))) (q (q (q (w 0x21bc6068bbf0032 0x214e5828bf485cf 0x13e44384c0d8b9a 0x7245df82e70a26) (w 0x6643f801910e6 0x16bc2db83fb18b5 0xb9e339899c8393 0xeec30386370b49)) (q (w 0x55427184e508be 0x18fa27cc5070fde 0x141c2a68673937e 0x316e03981a8977f) (w 0x139422f83bb0d8d 0xce45f546c789c6 0x11a408384a697d7 0x321e2e785ae9907))) (q (q (w 0x252e24483f71295 0x66263fcc7f09bd 0x1a9a091c0b90246 0x1bca353c2190cce) (w 0x31dc04280890cd2 0x2161c38c830812 0x2263c98ab30c0d 0x7263bc1d50ab9)) (q (w 0x30ba641c37306ee 0x19a219ec33d067e 0x219c188824d08d6 0x13bc2768ba1174a) (w 0x16ac417886910ea 0x13cc19f87ee849b 0x152c4ea84d68623 0x322620e85fa867f))))) (q (q (q (q (w 0x1e5c38ac4650e29 0x323655987929917 0x197a647c3f706f9 0x1dfc2a48639083a) (w 0x199232fc4f10e46 0x1e62648c5650dae 0x1c4c25084d30776 0xddc63f47998e0e)) (q (w 0x31fa62bcc570392 0x2eaa649c98d0902 0x135407d818d026a 0x6bc387871b0946) (w 0x55404b81a89757 0x70c40787ef0f4a 0x32560d781b9037e 0xe52376c0570dd9))) (q (q (w 0x263264bc415074e 0x2eac5b44c998902 0x1d1c60b4bab933a 0xf3c63f4c9b80e6) (w 0x2eae2328baa993b 0x2de437383670721 0x7c02a80cf0cd2 0x128c25084d309aa)) (q (w 0x4d46268c1686cf 0x1cc250845f09d2 0x105420b8bb306fe 0x1b9e138825e8723) (w 0x23e049808f1525 0xf2a5bcc5b918e1 0x16ba365ca390d96 0xddc64e4c17960a)))) (q (q (q (w 0x10ec0e0854c98e3 0x65c09c8c22993f 0x315e1ea8c569943 0x1d1a651c72b0bd9) (w 0x174c5c8410b8216 0x11941b345d386fa 0x197e604865e86cf 0xf642db805f082d)) (q (w 0x197e3b7865e9813 0x3262652c3bb182d 0xf446434c998912 0x137607384dc87a3) (w 0x321e1ea898d09ca 0x39c2508c9b1341 0x2634272845f026a 0x25a42a549a187aa))) (q (q (w 0x17ac13385a692d3 0x1b8411381ff0b7e 0x184c30a86330afe 0x2fc42c38435085e) (w 0x20bc434887510fa 0x25cc3b787550ac2 0x2e7459e87930e72 0x1a74372426790f2)) (q (w 0x1c0615d87008dcb 0x220a5f8c33918bd 0x78c3824bfb97f6 0x1c141858bf08e0b) (w 0x13a40ac87ee8e0b 0x1284407845f036a 0x1e94047837f012e 0x107421d8417082a)))))) (q (q (q (q (q (w 0x1c3c438854907aa 0x26745d58b690e46 0x2eae00c886d12e6 0x1e6262fcac90c59) (w 0x2eac43e4ca788ca 0x21cc554886f10fe 0x26dc5fd85f49757 0x1524316841d0b0a)) (q (w 0x2fee391876f0efe 0x3ec55687650e9d 0xf5420a837f094a 0x1d3e0d7886d10e2) (w 0x134a3b2c97317f5 0x2ab63898465194a 0x1754221874f0721 0x1c1c556887107aa))) (q (q (w 0x21ac3978723132e 0x173443f886d10ee 0xcf41d187ee8e9f 0x26dc2fc823d04e6) (w 0x1d3c2a58549083a 0x184444185cd163e 0x645d587650c1e 0x2aa4437887f1102)) (q (w 0x99c2a4433d90e6 0x99e43d89730e46 0x161460d8b8118e1 0x18f43c2895d0c5a) (w 0x21fc441861110ee 0x11943cc865e8747 0x152420e83a310e2 0x21b4441861112f6)))) (q (q (q (w 0x21fc43782670032 0x10745db8bf08747 0x25ec2a58549035e 0x21fc19e82670746) (w 0x99e4398aa91102 0x27fa19ec96f10f1 0x3ec61e43a387e6 0x267438d84d68cbf)) (q (w 0x1d961fa85f48e9f 0x2f623ccc43f157d 0x35432e49ff86e2 0x31d45a0837c81ab) (w 0x1940d44aad8b9a 0x20325a0c41b157f 0x1d9460d480d87ea 0x203640689748ecb))) (q (q (w 0x1c8c383871306cd 0x16e42d743678a96 0x17a4395854e9757 0x169c5ac86ec976f) (w 0x193460e8b3d0eb6 0x21a443a8561173a 0x21ec43e85bb0032 0x2d66259854e8ddb)) (q (w 0xf3c2be85851835 0x2f6620c841706fe 0x21e25fdcb0518ad 0x21b45fdcbfb0dda) (w 0x21c428184ff0032 0x21fc439826709e2 0x1c1c4d04c1d9106 0x153c3978723132e))))) (q (q (q (q (w 0x13ac643841d10e6 0x268600c886d04ce 0x13c4438886f1552 0x138a61ec87304ce) (w 0xe7c51c4c7188e2 0x127c028857d0cba 0x4d462181970212 0x181c06b845f09c6)) (q (w 0x16ac2d286370c12 0x153c20e83910776 0x1c3c59e8ae10e72 0x2e743c987230d2a) (w 0x21e42b08973133a 0x13ac417886910ea 0x13c4438850309fe 0x64436887304ce))) (q (q (w 0x220c61e886f10f6 0x13c06a405190fe 0xe343068aa51886 0x1ce411584950936) (w 0x15845ce879315c2 0x28e4370874110f2 0x21bc02884b30962 0x30742f18c3d10f6)) (q (w 0x13fc417886910ea 0x21fc43982670a06 0x2b8427c404f9106 0x21ec2b08b9d167a) (w 0x1fbc0aa84e507aa 0x13c443884eb0a0e 0x64436887304ce 0x13c407887900a3)))) (q (q (q (w 0x65a027c88310fe 0x1cc04b880f0662 0x16c41ec825e81ab 0x17341888ba10b5e) (w 0xcc65f3854e8623 0x20c21c8c4350b22 0x35420c439f89e6 0x128420e87a506fe)) (q (w 0x1a54387854f0a56 0x21f44b9899d0e46 0x644368b050622 0x11944398267009e) (w 0x356438887f10de 0x19a2188c37718c9 0x3445d2824d078e 0x1284306801f070a))) (q (q (w 0x1c6c59e8ae10946 0x15844ce8b9d0e1e 0x21d406a887b10f2 0x13b4277882f10d2) (w 0x21bc232887304ce 0x21cc554887110fe 0x65c0af880e81ab 0x93603981351936)) (q (w 0x16142f285f510f9 0x10642dc837f0afa 0x153c12685a5083a 0x1c8c34a8b3d0e72) (w 0x25cc4ce8b9d0f26 0x26341dd887b0ac2 0x13ac43984df09c6 0x35400c886d04ce))))))) (q (q (q (q (q (w 0x1372126c87f10f2 0x2b842a786c7083a 0x25cc5ce8723167a 0x21ba24fc87b0ac2) (w 0x93424f80d51342 0x13c13384eb10e6 0x21e400c886d01aa 0x2aa4439404f90fe)) (q (w 0x137a027c04f01ab 0x9361e789f109ba 0x10ec295872b0bdd 0x2be408581a6893f) (w 0x6bc0dd880f02aa 0x2dba085cc950f92 0x16e404785a502b2 0x1ce459e85f917b2))) (q (q (w 0x203c3c98b9d17da 0x21e437680510ac2 0x13fc2758c8710f6 0x42c3d2887f0a06) (w 0x13c443885070fde 0x21cc02782671106 0x2fea028c01910da 0x42c3d280510892)) (q (w 0x13fc027801910da 0x1fbc27888710a06 0x21cc13388830a0e 0x42c3d2405190fe) (w 0x42e23284a2811f 0x17ba0acc4650941 0x14226ec8810b0e 0x21c427987ef0676)))) (q (q (q (w 0x1f22133c87304ce 0x644368c950e0a 0x21cc027805104ce 0x99c5f587ef011e) (w 0x13c439801910da 0x119443f404f80a2 0x6643478a5d09a6 0x146437880f0206)) (q (w 0x220463e8c0310fd 0x30ac254801d0766 0x21b4641816f0abe 0x220c43588770032) (w 0x259a047c04f03be 0x15720efc10308ca 0x320c0b7826783c2 0x21dc00c886d009e))) (q (q (w 0x53c58a44ed90d6 0x14427cc74709df 0x2df43e4887109d6 0xeec20c80730a2a) (w 0x742af83a7082a 0x320c0b784ed0a46 0x21dc00c886d009e 0x13e4407405190d6)) (q (w 0x1f2420c8051036e 0x5bc2af8b7d074e 0x21dc00c886d1906 0x7404787a510d6) (w 0x14602784ed0a46 0x23e2698a5f094d 0x14602781e100a1 0x14b41b883f30729))))) (q (q (q (w 0x13c641816f0aba 0x21ac43b801910da 0x119462344ed80a2 0x275c18b44f990de) (w 0x13f427c84ec8c6f 0x1443f7804f10e2 0x80444040519106 0x21b40278c8302de)) (q (w 0x21bc43588770032 0x12a460188808403 0x2d6c60d44ed9106 0x5bc00e83b3074e) (w 0x13e643588771906 0x2c5c6847509c1 0x13340e781e50152 0xf3c2ae8bb3082e))) (q (q (w 0x13b427c83710a22 0x21b40278c8302de 0x14443588770032 0x2fc0ea895a89db) (w 0xea458285fb0b6e 0xf545d98415082e 0x21ac43b8c8302de 0x181c24a862c89f3)) (q (w 0x1ce4559895d0afa 0x21e42c285610f26 0x184427c887b1702 0x74100886f1102) (w 0x13b42af85590a22 0x13c641816f00a2 0x21ac43b801910da 0x519106))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1835103),(12,6420043450085575999534),(14,8301953677456122576942),(26,123705729695894),(27,3122240455364105195389349438561857214248787978),(28,693282995252667918627511648273),(29,873791246241448070),(30,1085481323140268174),(39,8264925041732094509102),(40,76168746679183269461213230),(66,255945292832306852942358054504686526229012144997023775),(68,38689906390261073732845630),(71,232760536037201907819716591638),(88,67707926288481080732336224),(91,9298086821201158496334),(98,9297857146967152361567),(105,916177787583101432530488442964),(106,123156979982382),(110,116560246309013),(120,8892357587952331268290),(133,103367400751576146292432918),(145,3189376806225323373304488776745499767196491790),(147,720663361889640587),(148,2028466290842674116885172300431366),(161,5866762749257175728218),(172,103367400751576146292432966),(182,981886983952629915),(183,8412728724089973891266),(194,8154433759264942268552),(196,544757696257681158551681302668),(210,5866758253904959512715),(228,9298240006267967611082),(237,72846193360509895997669536),(239,19109559211242595657995519003260559374),(250,873790146729820294),(251,873792345753075846),(252,873796743799586950),(253,124804368777350),(255,14905419600110310195234),(257,873797843311214726),(264,107214464712872),(268,1324083581899038726),(270,35063092006408789468790858),(273,95668787273862),(276,14020102025499160502380),(277,7302553858654636807934968194465862),(280,2973999),(294,626464158879091990524054585390),(295,10994736881380184383498),(299,67706745750898610778406958),(303,837765199746654346),(304,1053937981860438159),(305,1053944578930204810),(307,123709823778973),(337,101167016362023),(351,13318999609771288756258),(354,139104060408025),(360,1378133375302656018),(361,1378164161628233746),(365,102266662445202),(371,38689205319407381120532512),(392,139104395952333),(408,2596448045819607004784198213566496),(414,113645447055712127516606510),(415,2596388618048186549767876326457370),(420,1751934893556088862),(435,95791477029214716358744270779437351454098361927614496),(436,14794739153262386675778),(453,100949106390483070995275783),(455,12027664488512367419398),(456,2596448045819939046177524985438240),(458,936862535504167106),(459,13826056326),(463,9334836180964751401006),(465,8412710712439840768194),(469,7342632900436203716742),(471,132506990485680),(474,65591900464948588764602508),(484,12175256455500821782538),(485,12175328513094859710474),(486,12175328519691929477130),(488,1085496717980852429),(494,981897982156300426),(495,1053955576194228362),(496,1053962173263995018),(498,12322848430735546228806),(520,264948790594866604011866636302),(529,139104060408019),(566,1085496717980950733),(567,132503500488849),(569,14631469267),(570,14228807826),(571,14631461010),(583,95668115595310),(591,2596428235151942711924780267995153),(622,911176461910068564952611160110),(631,87971601817747),(646,2028478672963555933725056765018140),(653,316950433269001833483577524256),(660,1135030266232520860),(661,106389641527148872540094481),(689,111838699131638170830815282),(690,194621209395299),(691,1868003),(699,16443449524),(710,783692863200108590),(714,13282196226605859799080),(716,16108036296),(717,16108036264),(718,15638003880),(720,4650209049288385189583074884517069763633700946),(740,14610325769466728251436),(741,33615965075103633936962293803352315611877976113218),(745,76473229087281614337671362),(746,9335079443522806939842),(750,1080994218401956012),(751,9298226494919463903404),(752,1135039063399170220),(769,517286693199637728055689100903967705489437),(783,16443408564),(784,16913440948),(785,15637995688),(795,1562783159517790234),(800,1067481768574460076),(806,233105055793214),(813,14905550244087023403104),(814,14351864145614343323654),(815,12618523288958145331287),(816,14499438098204019736582),(817,14647012050793696149510),(818,14315123789751604543522),(819,14942159955973048975366),(820,15089733908562725388294),(821,15089887040847405711394),(822,2535581007247903430780451618676762),(823,68917073748282960456048834),(824,8412728729038447247554),(825,1589841045595455580),(826,3547451),(827,113643749955257344492765209),(831,3514641),(832,3547409),(834,3547417),(836,3416349),(837,3547421),(838,115153652450311518537564174),(842,3514655),(843,157788509290558),(844,14499591230488700059682),(845,14647165183078376472610),(846,14499591248083033849922),(847,129661131472797063147208712),(848,990912328437547147),(850,67963555842068352477073370509482319890),(851,163421989308510949497330810886),(854,14698438810),(855,32644945174231755805507610),(856,68917073739274111799541920),(857,3481903),(859,3547439),(863,3350835),(866,3350841),(867,7505387898412236316570225952514146),(868,1058442130840871051),(869,2150183031385254387290908018622474),(872,287236849347507371761057022026),(873,237503102304318),(874,80273610948675),(875,3187043),(876,2028448957264014187361744988487686),(877,14647165200672710262850),(878,3285323),(879,2777395),(880,14942313105852063088706),(881,1010196855158188369478356107330),(882,12064621030353373036610),(883,1067455377946534026),(884,711649014735487006),(885,80273610948710),(888,80273610948722),(890,76171219020326789786992841),(893,3481935),(894,3514703),(896,1139508024181923886),(897,1080944184179867760),(899,3383639),(901,103670111835338168452448288),(903,3514711),(905,3383643),(906,846785747288966696202599587919),(908,57658509896400655751001149229201219658),(909,3514715),(911,10537107514),(912,702641815480746012),(917,3023201),(918,80273610948728),(920,1053922586415644778),(922,1085491220020134095),(923,3121511),(924,3449191),(925,4868209146700162995221421732905006),(929,940873120095347694268727517276),(930,2580783),(931,932332543839166510),(933,264948790558054204299589271594),(935,38689094629935189450014746),(937,125903880405126),(939,1950092727471718442),(941,3481969),(942,2596388616234354967852985130106902),(945,70729798273303465193267343),(946,9298244509318241714379),(947,68010231800578658364448798),(949,72543850995425226544849040),(950,15637995687),(953,38690238458685893739479096),(954,1414189110826229786),(957,3209999204295301636121),(958,4612122917624927993888),(960,209465555796030),(961,29319661174409643805589529),(966,316946805790553202896428195902),(967,3383667),(968,38690238436163497690366014),(969,230906032537662),(970,1544791853705740358),(971,188574834868286),(972,8892357580805304344770),(973,2454458798286921186300601679102022),(977,826976288808761382545797021775),(980,2842959),(995,684627416971264024),(999,12148146336),(1014,316950433268988321034756644893),(1030,76171219020332837100937416),(1050,837749804301860922),(1052,76171219020332837100945608),(1053,11584965139944509423645),(1055,927821796849270862),(1057,113643749955250747422998553),(1059,981864992377716826),(1061,113643491664804369251631160),(1063,68915929865480813025755282),(1065,8707921668563933954242),(1066,123709018079325),(1068,14056963983500848717912),(1070,20106703344301110340738612848971055138),(1072,87971601694743),(1074,1135006073687965820),(1112,4722929496601049923646),(1114,316950433158366405036788400176),(1185,8264925050529462878257),(1186,13429788191944845393964),(1187,196819561537603),(1188,196819561537571),(1189,1026942225639678146),(1190,113813011112078),(1191,91276186993368266130579473),(1192,3383655),(1193,3383583),(1194,123152886472800),(1195,123155503693913),(1196,1080987066072694873),(1198,3449209),(1199,3088753),(1200,13909421554458692288560),(1201,13613976375965979590670),(1202,13909124281145332416526),(1204,113945981302062516437450784),(1205,2454451367624149564049094705676313),(1206,2596448045819348736853068325781536),(1207,13872496542763753201752),(1208,708130114515660456140170567702),(1209,227057741840446),(1210,1085497267870892232),(1211,4706014259679983407852216439144582),(1212,38690090862203211029659704),(1213,194072393007166),(1214,38689205319405182097276960),(1215,3088743),(1216,36574286196931022469922886),(1217,3121467),(1218,1080943082252017745),(1219,5829819707767476854814),(1220,3481959),(1221,207266532540478),(1222,1058466873409683663),(1223,1026940026280878283),(1224,13392912720395093475376),(1225,4722929496601989464126),(1226,38689795660254835611516976),(1227,3547423),(1228,2596448045819939077707670179414064),(1229,8855419025868775497821),(1230,235304079048766),(1231,2482463),(1233,846813858651195502013163159567),(1234,106389641527148872540037137),(1235,14020102025498623565916),(1236,708130115585585138057680773134),(1237,91277847263391892245962766),(1238,747772005199160331514836926478),(1239,98417969029258),(1240,594258976149584119129943883806),(1241,309521583996834513706558095408),(1242,123705729663118),(1243,1139543212648366288),(1244,123709823844505),(1245,68917073743779359821660314),(1246,37388066919375061215183656793949061166),(1247,3121505),(1248,1085491219751624864),(1249,80273610948694),(1250,8633913992245169733770),(1251,86871955701790),(1252,3514721),(1253,316943783365292170086168641550),(1254,132503500562592),(1255,1085491219751575712),(1256,2596388617443280652359075392307214),(1257,14631026783),(1258,2892123),(1260,3416379),(1261,2580767),(1262,3121499),(1263,111225898334040836727767088),(1264,1134987379708313724),(1265,1008886590141939808),(1266,1135009372759793820),(1267,2028448957264014187371642338213922),(1268,68917073748282960657318082),(1269,76472970819351584162988192),(1270,9335079445721024839833),(1271,9335079445721964413122),(1272,1139531116141191322),(1273,8043496567099238236206),(1274,14630510671),(1275,9335065899184390135899),(1276,65892323891216899329704014),(1277,67705712620638843091812430),(1278,10551947470165694996502),(1279,1058460275534569666),(1280,9298167940976341516444),(1281,8264857495984155508782),(1282,936862535503962271),(1283,138549069316191),(1284,13825720415),(1285,878304192523108507),(1286,15369715807),(1287,138550948733084),(1288,14765744323),(1289,16980418780),(1290,3449175),(1291,2810143),(1292,1906764406486890646808698917437462),(1293,11326598117525976858630),(1294,76472675612895760893886644),(1295,173181672079422),(1296,123705729687688),(1297,2810191),(1298,76472970792326687528386754),(1299,316941969902780279295553617942),(1300,3416445),(1301,932341340804694166),(1302,97312550895662),(1303,837765196256469035),(1304,1135006074023149614),(1305,76472860116370792163573914),(1306,17115717210137279086189609387886297105),(1307,98967590600790),(1308,14315123807345938333762),(1309,96218677174414),(1310,990912325216264334),(1311,842261101920067731),(1312,1715930288477519914),(1313,87421443276936),(1314,986391133402873998),(1315,1085497267669557424),(1316,842260551895662682),(1317,1058448728581857446),(1318,62569069276470813987692694),(1319,316941063023831003756406972430),(1320,115154907121676045832028192),(1321,8412692695292619317442),(1322,106390194929469984248299552),(1323,3383631),(1324,2892111),(1325,2596388618048038926270742678208526),(1326,3416411),(1327,2842967),(1328,12654889823513367691290),(1329,1134993976173994014),(1330,104576326571191325424279578),(1331,9298172437973059895374),(1332,97315437125678),(1333,2744607),(1334,198094285153421644000561152017),(1335,15033442429),(1336,123155906568222),(1337,16107962497),(1338,20771479616325677961960456857401491490),(1339,1544791853705510950),(1340,257522661479598424338324570134),(1341,62871780463815627174445190),(1342,13423403142),(1343,15369224287),(1344,1906764406486890646808698917404686),(1345,990912328639307915),(1346,102266259619903),(1347,13087522911),(1348,119853613244499),(1349,8892344067255361183910),(1350,13208413754460270542886),(1351,6937411090658262013413604819386382),(1352,10604183647),(1353,783706608773414958),(1354,1697914241036337190),(1355,1053929181136314398),(1356,8634085096041432768608),(1357,15033442406),(1358,232747236229651964539936358414),(1359,1085497267870630056),(1360,11745435790),(1361,837756402579324955),(1362,38689094494794762149871630),(1363,132505715417264),(1364,95664021905454),(1365,9298167939323382202461),(1366,76473450479740094625972418),(1367,138554573168849),(1368,1080987070167130256),(1369,3449203),(1370,76171182131347189529133243),(1371,3383659),(1372,309521584070648513799190675530),(1373,316949224232533276310196650032),(1374,113808983547975),(1375,914318695957905547),(1376,128654538793098),(1377,3039547),(1378,316946806196440125910934749226),(1379,1715930838837313578),(1380,3121529),(1381,3121515),(1382,1135030266098114719),(1383,1135009373095297180),(1384,15200693644016407478328),(1385,38690238458685343983665208),(1386,1135037413930401964),(1387,76171219020335036056862892),(1388,3039591),(1389,123708816752792),(1390,2028404384168011861222355525255174),(1391,1134993975368638494),(1392,3416435),(1393,932356186829086879),(1394,1085491219147604166),(1395,977380085656101010),(1396,463045191184095245005942309000),(1397,977373487780929670),(1398,87421510336535),(1399,981864992377716831),(1400,932356186895925382),(1401,113813010628742),(1402,120410416078987),(1403,14631419999),(1404,120407194837134),(1405,1013397887760097422),(1406,15369617503),(1407,7969930299079226622057),(1408,3121521),(1409,13355960682153647882282),(1410,227),(1411,932333094467453063),(1412,114852675792886373586575389),(1413,129207784136843),(1414,1711498159119638644),(1415,72846488503903778604712080),(1416,129207784038539),(1417,111225898279992692725637137),(1418,87971601793171),(1419,113643749955255696299327544),(1420,1139543212648317098),(1421,139104060407925),(1422,797233351916126238),(1423,1139544862318485724),(1424,120407261962387),(1425,94018982895755),(1426,950347492976967827),(1427,927821796849270879),(1428,990912328639144083),(1429,3481963),(1430,12349448352),(1431,139104060407989),(1432,11745468558),(1433,788221204657979531),(1434,8633913992245169840270),(1435,13355929156954310008879),(1436,32644945066127222806757402),(1437,139104597278829),(1438,3416427),(1439,123709823721632),(1440,7637843847213575422091),(1441,128656685744223),(1442,113259362115600),(1443,7600774713732014096462),(1444,113261375381550),(1445,131955220676703),(1446,119859250454586),(1447,14630568031),(1448,119858445148206),(1449,119856968753176),(1450,131956025983071),(1451,1013397337668722827),(1452,871548477747684348347026112544),(1453,1058466322915647686),(1454,21269615559050744104900861743958540310),(1455,120410617782426),(1456,86441406115155582617075737),(1457,2842911),(1458,123709823754385),(1459,316950433453550339013697060920),(1460,38689205319407381657403424),(1461,38689094629935189986885658),(1462,38689094629935189986983998),(1464,70730278001252019864174786),(1465,132506990739625),(1466,13356005721448725102666),(1467,316941969755201819257287737366),(1468,15385651980962586591324),(1469,2028466291749516060052333485178886),(1470,8412728726838417309849),(1471,856686849419560108616812060701),(1472,76171219020335037466517712),(1473,86441664356061815668711446),(1474,8080610766820489101506),(1475,5756068777307792465944),(1476,515043509127709532471063355532),(1477,62871780463815627778539664),(1478,114363102093451),(1479,316941969902793790644325449754),(1480,139104060408020),(1481,986376289995956366),(1482,8744815132516929183790),(1483,871548477747684348347361263641),(1484,101166412464273),(1485,97318457368710),(1486,228707009282110),(1487,316950432568012044583183843357),(1489,86441553675596823252877329),(1490,15052993570294320398402),(1491,38689094494809606832078874),(1492,306283044203520495127665668525400915296273),(1493,129207784521837),(1494,914318695958003851),(1495,13577744960948678787176),(1496,198094285153421643450671120401),(1497,114363102478471),(1498,123709823844433),(1499,2596428236361126799470541478166560),(1500,1085491219147604103),(1501,1013412182418006079),(1502,316949224343254281396377288766),(1503,316950432973853928303418933277),(1504,104879037654952797627088928),(1505,130307229155533),(1506,306289192146771368574699953900137908387857),(1507,12654889816365401161742),(1508,139099899150399),(1509,13208413754460270772294),(1510,2596388618048186536256528225402902),(1511,720663361621205127),(1512,101716502888472),(1513,936862535235461255),(1514,2687546085282779695080740060252794408470306842),(1515,936862535369900107),(1517,71032804631083553853604034),(1518,123709555343519),(1519,123709823844511),(1520,123709555318943),(1521,129207717552333),(1522,104575551798932479471476767),(1524,2596388618048186500223332623056910),(1527,986403780672577675),(1528,139099899232302),(1529,16617195862012337906097615703833329682),(1530,71335294344911141176180930),(1531,4722789855323438333978),(1532,108207716076357553914167342),(1534,71334740708348416979001390),(1535,13577744960948678754352),(1536,123709354016928),(1538,9335137994165515296968),(1539,2292145041819039744150326808363025),(1540,1058470171206344843),(1541,708130115142863265445177409553),(1542,76473450479734596329636034),(1543,123709823385681),(1544,86441406115155032525709329),(1545,12654889822963007832090),(1546,14056842373115293614106),(1547,15839617226),(1548,8634058125577939419334),(1549,9298244509318241714380),(1551,8117513259416302600238),(1552,9335151511563212128460),(1553,556749474090266561228193417926154848944138),(1554,14056842373115293548570),(1555,8117288055794293702795),(1556,190773858123838),(1557,123708816728209),(1558,1661898639633449068),(1559,810743601982406702),(1560,2821281119761775648415817979840706686228881425),(1561,708129208743646459652649230361),(1562,4563973012619026027244098729525294),(1563,783674169220456494),(1564,70730278001249820706291850),(1565,1020110954126849412237810663504),(1567,8855265913380808163472),(1568,846817485871376203669716557846),(1569,38689094494794762149904406),(1570,2454456316664039130489589294383129),(1572,1010190205586466055113014829122),(1573,136127403826747570550662301185919206703114),(1574,8080457618041523453998),(1575,70730204164734479723225288),(1576,2068998919981883390543564107759622),(1577,316941063023831003756406980633),(1578,103668857163972541377855502),(1579,9298240006267967594703),(1580,783713756471443502),(1581,87971601793039),(1582,104576695506072249255059485),(1583,14056995511447220715608),(1584,2454404321066399894675792362348558),(1585,2332744531810993868252225357930575),(1587,1058466873409495179),(1588,12323339323644752551950),(1589,873790146729861258),(1590,1878064824006230098),(1591,132503500464273),(1592,990912328840200339),(1593,931042135440921994812029796393),(1594,1139543212648243401),(1595,123709823778975),(1596,14020102025499160502364),(1597,132506990485703),(1599,120960977633482),(1600,70730278001253119375802562),(1601,1013427025824710702),(1602,14020102025498824941675),(1604,132506721845329),(1605,2596433186609757704566984049025086),(1606,203967997657150),(1607,8412710709691464351938),(1608,282282369181081190045405478946),(1609,8670960626972598329546),(1611,977395482241876162),(1612,1058466323519676623),(1614,990912328773525709),(1615,871548477452536443168008413201),(1616,556749474090266561228193417926154849067022),(1617,13023977838920902246448),(1619,8377150211930636942867534420050007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1305685,get4 s1305685 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1305685 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75440781030331 0x14443f4201835e 0x12564f785d280a3 0x21bc44089bd0ab9) (w 0x21b40278c8302de 0x13b643588770032 0xeec27684eb16d9 0xe9c437841508ca)) (q (w 0x21b4641816f092a 0x14443588770032 0x1cea24ac87f009e 0x10641bf88790ac2) (w 0x21b40278c8302de 0x13b643588770032 0x5bc02889ef18ed 0x21b443588771906))) (q (q (w 0x13b227cc04f0032 0x203c09e819700e6 0x6bc0f087ef09f2 0x320c0b789ef0aba) (w 0x21ac43b801910da 0x1b4c4cb804f00a2 0xe9c60c44ed9102 0x21ec276837109f3)) (q (w 0x13c641816f092a 0x21ac43b801910da 0xc4224ac87f10e2 0x21ac43b801d13de) (w 0x3062276c04f00a2 0x174e1b883a718ea 0x320c0b7849509da 0x21dc00c886d009e)))) (q (q (q (w 0x220224ac05110d6 0x21fc2af8871186a 0x21dc641816f092a 0x13c00c886d10d6) (w 0x6bc527880e892b 0x1cc5be87c910de 0x93400e83a70832 0x1254289855d0ab2)) (q (w 0x21dc641816f00a2 0x13c00c886d10d6 0x1254289855d03aa 0x21dc641816f00a2) (w 0x64436804f10d6 0x13e32b88808033 0x193c440405190e6 0x64276c883092b))) (q (q (w 0x21f432a88808ddb 0x30d42ae47058032 0x21ac1d989ef10fe 0x2fc239dc88110ee) (w 0x1cee39d85fb0586 0x29745bf8c0d10f5 0x1e9409e8c0b0d1e 0x13ac290880f0fde)) (q (w 0x6bc0ea81e103d2 0x21ac39d855f0ab2 0x64028886d10e2 0x203a39dc7050dda) (w 0x51c61884d90e32 0x1fbc43383c3037a 0x2ab419d832b10f6 0x131c43787c908ca))))) (q (q (q (q (w 0x107443684a90aae 0x21dc43580f10896 0x1c6643f84530f4a 0xf0c43d8b9510a5) (w 0x203c3f7813d17aa 0x6bc44081d503c2 0x112c28e87190ab6 0x1bb4382873b01e2)) (q (w 0x21b4438887710d6 0x1c22028c01900a2 0x19d418b451d98da 0x1c6602780188e0b) (w 0x1cee4388c3510fd 0x195443e84450aba 0x21cc00c888100a2 0x11142e989ef0e32))) (q (q (w 0x21ac440865510fa 0x21cc028801910ee 0x27aa3a0c6ed0e32 0x1bb443b87410e76) (w 0x220438c887310d6 0x12045b8405180a2 0x17642e6837d0ddb 0x144c43b886b058a)) (q (w 0x2dc45e2886e8e77 0x1e9439d837118ea 0x220432a887d03d2 0x220c289886b0aba) (w 0x21b438c8873092a 0x21f23a0c0510032 0xeb4440873b0caa 0x21cc24a88830e82)))) (q (q (q (w 0x125602880190e32 0x5ac0028a7d14f5 0x120454184e30656 0x7a40f081d506fa) (w 0x144c222824d0aba 0x2a9a126c87710d6 0x15741268719869e 0x220c43e8513088a)) (q (w 0x195c327865510e6 0x14400c84951102 0x156428984ec849b 0x14400c804f10e6) (w 0x1bec634404f849a 0x80422f869309be 0x79c3e4841d1752 0x156c0ea880f00fe))) (q (q (w 0x14432788830a26 0x114c3d2886d049a 0x21cc027865510fa 0x21bc00c88810cae) (w 0x8062898734809f 0x1954439888310fa 0x13c44086570c9e 0x6600c8051049a)) (q (w 0x71c027c3291509 0x936339854a80a3 0xc9461744958a0e 0x328c29544ed864e) (w 0x141c28d46738876 0x141c0e0851a8e77 0xcf64ae833c8a37 0x10ec43c85871331)))))) (q (q (q (q (q (w 0xccc61782c10f4a 0x1d06139829d0c92 0x141c31e833d0f09 0x192430887410fde) (w 0x18f219ec87f0032 0x31cc17e8a7509fe 0x1d6c514895d0c62 0x14ac39487250e4e)) (q (w 0x7643d287c90876 0x20bc434887503ba 0x19240d786110722 0x1cec3f743918032) (w 0x6432486110722 0xc146174391835e 0x2b4a3a0c2e9066e 0x25c0d548318c92))) (q (q (w 0x256e418887e90a7 0x1c9c4ae858d0c65 0x18fa4b3c54b0b1b 0x19ac53a8ba50a06) (w 0x164430d861904ca 0x18cc3188c2f0b26 0x28a44ae8303060a 0x1e9429587250e4e)) (q (w 0x20bc434887503ba 0x6bc17d80190c92 0x186c30c8a749333 0x28a43248c788c33) (w 0xb7c2b149a18e4a 0x16ec51c8a750dae 0x18ec27f85030b22 0x18f4318862d12de)))) (q (q (q (w 0x1c8c3c786490c22 0x1c9c4ae87251452 0x18441c886388ac7 0x18ca1c8c0190c92) (w 0x19242c986d785fe 0x275e0dc8bd0937b 0xcf61a9833d1101 0x18407b848709c1)) (q (w 0x4440148a93184e 0x2e4c0aa81a7162a 0x1fbc1948333150a 0x13ac278850710e2) (w 0x8ec05e8c3e81ef 0xcf2243c1310356 0x21fa19ec87d1552 0x1c9451488810722))) (q (q (w 0x640d786490a96 0x220c439833d10fa 0x2aa60a384d48723 0x28a431e86190c7d) (w 0x13b42a682250e4a 0x7343d28a850876 0x130426187c903c6 0x21a443a83911102)) (q (w 0x21f400c8649105e 0x220c439833d035e 0x141c02887ee8723 0x220c00c833d0722) (w 0x19242c6433d90e6 0xc0c61743918032 0x30bc13b80c88b1b 0x1f24436830b012e))))) (q (q (q (q (w 0x1074214880f0f4a 0x15244eb81c1037e 0x1fbc44083910a96 0x19241a582e90e82) (w 0x6407b82fb0032 0x130c5e840f790fa 0x259a07bc0f71102 0xbec43e80190c92)) (q (w 0xcf407b8881035e 0x22021c8c88310e6 0xe4428387ef1332 0x21cc19e80f710fa) (w 0x130c44040f79106 0xcf418387c901ee 0x295c20440f790e6 0xe462dd8ac4867b))) (q (q (w 0x259e2c8859314e9 0xdf24ccc25d0645 0x2e3a291c5230a3e 0x184431649d789e6) (w 0x2b4e1578296958b 0x29860ac846514c1 0x27a25b6c3d51925 0x39c26f49e98912)) (q (w 0x98c14a40e789ca 0x2a060818a8096df 0x138a5bfc95d0c59 0x10625cac4890902) (w 0xeec2054ba1814e 0x2f161f883e09753 0x2f1e1c38bc70e29 0x2f462328c130e29)))) (q (q (q (w 0x297e26c8a5f0941 0x16dc2d883f507b9 0x296652c840697ab 0x132e2658373099d) (w 0xd4a267c4470ab9 0x2f9e1608bd98616 0x105c20c83f314a5 0x294e04c829887e7)) (q (w 0x16025f5c3a90729 0x2e224bfc63312fe 0x32e0658241076e 0xd4a120c95d12dd) (w 0x14f40cb4bed83a2 0x121430f4bfb827a 0x10141f385e89807 0x1d5439e86fd083e))) (q (q (w 0x7043f4441f92a2 0x1dd44c189a6981b 0x304e2ea84e29307 0x269a60ec6f51019) (w 0x181a528c43b14a2 0xabc54f4ad995b2 0x9f42d34c31840a 0x262459585eb0afe)) (q (w 0x258a13ec6470eb6 0x1e1a4b1c9df0496 0xfc422a4c3584fa 0x311e07081f8987b) (w 0x13a42728483191d 0x2b8c5e2841898cb 0x31b611089c4978b 0x31ce0fb81f50535))))))) (q (q (q (q (q (q (w 0x31d61af836115c5 0x2b3a5a0c09d1681 0x2c263ecaaf0ba2 0x1b9c2d740b182c6) (w 0x8c42d446e78b6e 0x105c1d28c648463 0x58c0d443a58836 0x85c10a8adc8b53)) (q (w 0x277c3958550842b 0x321e2b086068aa3 0x17ba647c2a50f4d 0x1b941c74c939602) (w 0xfdc22e438f86ae 0x1b9635b828488bb 0x15a61ae856915b9 0x1be331867900dd))) (q (q (w 0x279a33cc2790bc1 0x270a4f3c6130c2a 0x139264ac117022a 0x2fbe5f784750906) (w 0xf2564cac90c75 0xea420c403d8726 0x29f264dc4431836 0x75400b4ca38886)) (q (w 0x30041f94ca593a6 0x32a622384cf0abe 0x2bba655c017012e 0x32b650680070022) (w 0xbe4111823306a5 0x27e458a811501ca 0x2bdc4fa89d30146 0x45457749f984f6)))) (q (q (q (w 0x6aa657c9d3022e 0x274c6528caf13f2 0x9e465649f98a72 0x2d541828303153e) (w 0x1ebc506829d054a 0x2bdc65781ab012e 0x26cc47b4cb193a6 0x2a7c2d888ff16aa)) (q (w 0x283413782790672 0x25924d9c8fd169e 0x2d5447b884b0496 0x9b413a82bd0b62) (w 0x2d4c65684bb1366 0x192c18383050606 0x29245a6807305f6 0x32bc0d580a3034e))) (q (q (w 0x159c5a789d315ee 0x27e465888fd141a 0x13e44f7426d8a72 0x75413644f99296) (w 0x29f2136c9d3002e 0x5c20b841b0882 0x210e32388429097 0xb6a4b2c3a914f9)) (q (w 0x19442549b385ca 0x27465280030352 0x9b64e98af704da 0x2d02425c3a714f9) (w 0x6ac657800314fa 0x27d44e9826d13e6 0x2bdc00b84410a72 0x2e34018884693f3))))) (q (q (q (q (w 0x6a406f89f90832 0x27d429c89f30356 0x75457b826d13a6 0x2b72136c9d3002e) (w 0x1822035c06900d6 0xfd42db49f38ac2 0x22c3d049f58b62 0x1f43d549f98102)) (q (w 0x10225a6c9f9102e 0x10a43d54b53870e 0x32b621685ee994b 0x2ede32c8429176d) (w 0x153a658c08b1549 0x19642148a5994b2 0x205c09d87f49967 0x4ec4014cb59112))) (q (q (w 0x152a65bc899104e 0x17442d84cb98a0e 0x32f621484069977 0x19e64fa86790b61) (w 0x25ca3abc7570da5 0x254420485810506 0x135a141c38714ae 0x192c32484f31782)) (q (w 0x3400386f09783 0xab40034cbf9236 0xab44274cc18562 0x9bc1314cc38562) (w 0x1c41a4cc5852a 0x6aa663c893001a 0x101a664c10f0142 0x332e32584d70f52)))) (q (q (q (w 0x1c0fb81f50529 0x2e3a666c211001a 0x1746354ccf8966 0x2e3a635c297052a) (w 0x446634cd188ca 0x33360088ccc998f 0x2084003800d0dd1 0x269a669c8210022)) (q (w 0x192c32483c3184a 0x1924564862e984b 0x2b5266ac5bb0b0e 0x335e2fb85fb07f2) (w 0x33661e1842b1781 0x336e04d80a10405 0x337623286110fd9 0x18c266fc14719b1))) (q (q (w 0xf0c5f4496992d2 0x2fa632586490856 0x2f52670c2790b61 0x11943f645678ace) (w 0x72e0e58bce99c7 0x333a672c9510afd 0x2fa2667c64908ca 0x176c6184be989e6)) (q (w 0x10ac21d88d499cf 0x13c4279880899d3 0x5840ae89e299d7 0x73c0d54ced911e) (w 0x8342e88a9e99df 0x14ac652854e99e3 0x19ca652c64b0c92 0x33ce3258649054a)))))) (q (q (q (q (q (w 0x33d63f781bf0f91 0x33de3e581bf0fe1 0x1f024ebc64913ad 0x21ea67cc8070986) (w 0x3c42fd4cd999b2 0x19242158a5a99f7 0x10ec4b54cfd8c96 0x21cc43e8cff8386)) (q (w 0x22043e487a510f2 0x26c59981ac9a03 0x223c27987f09a07 0x341e59a81a89a0b) (w 0x2d7e2748b5f07bd 0x21b43f78cd910e5 0x6b266cc7a510e2 0x23fa623cc47015a))) (q (q (w 0x33ae67587f90a0e 0x24c205bc0b711ad 0x18443dd4d098c22 0x19244b44d0b8f7e) (w 0x1c2c08549698c96 0x192c3248bcc8e17 0x4c4573812a979b 0x2dea01fc10f007e)) (q (w 0x2fa21e2c3c5077a 0xe1c67e4ae78382 0x2c5928b5e96f7 0xdc41b9852c964b) (w 0x2aae6758aaa97d3 0x2092675cbe9167d 0x12a42ad4d0d8b76 0x96466b4d0f89d6)))) (q (q (q (w 0x70c3394d11852a 0x11441be4d138986 0xbc14c444d889a 0xabc669402f8052) (w 0x94c65d42af856a 0x3456328863a9977 0x116a68bc41d0abd 0x115222cc45906e2)) (q (w 0x10a42a6445b86ee 0xa6402f82629a33 0x17ae2c385ea9a37 0x288e2508a230809) (w 0x347616f80d105a1 0x5aa68fc2ed163d 0x3c42ac4d2180ca 0x2a5c64686089a47))) (q (q (w 0xf0c26b4c8d9052 0x349e51487089a4b 0x15f20adc15b09c5 0x92c2d34ad995b2) (w 0x34ae1ea84169a53 0x29428780e70dd1 0x2d6c20d816f013e 0x34b61ea8821102a)) (q (w 0x29bc48786571281 0x23e232808e94df 0x1d3e1a181470e9d 0x1f2a697c3070259) (w 0x21ba698c89d0976 0x34ce3e488810976 0xe1c20487a909a9 0x24ac49e88d908ca))))) (q (q (q (q (w 0x107409a814309d6 0x1cc050809b014e 0x26d45ee80350ab6 0x12d425d890d1056) (w 0x1ea45544d358952 0x1f543e0840908ca 0x53c1c3841d09d6 0x1f445ee855b02be)) (q (w 0x1f743f187d70f8e 0x17403980a1014e 0x1f940d381ab0966 0xd142548d350f86) (w 0x31f23d4c3431a66 0x16dc14982f90c86 0x332c1e188e717ea 0x57c0a783dd11ba))) (q (q (w 0x4d44e188c901ca 0x1cc050809b014e 0x75445281ab006a 0x341a5fac4eb083a) (w 0x3254364c6c90136 0x2f742ad8bf505ee 0x130c46f8be103aa 0x12a440c88ed160a)) (q (w 0x1b243964be18fa6 0x1ea408a811705ee 0x12ec486882b03aa 0x34cc5f0864b096a) (w 0x2fd618683450686 0x45c17b86c90f8d 0x1f5c0ea87a9022a 0x2fd43e187e50966)))) (q (q (q (w 0xd14325830d17c2 0x2aa2364c3431a66 0x25422b47a988ca 0x12ec3964be1814e) (w 0x9e454f4bf58f8e 0x1f5a665c20d18fb 0x243269ac4b30976 0x34de69a87e5096a)) (q (w 0x34e646f84c30fa5 0xac469dc30506a5 0xdcc1bb84569a7b 0x57c0b181f49a7f) (w 0x34dc69c88ec9a83 0x1f4425a88c89a87 0x1cde39b857e9a8b 0x334a6a3c05f0529))) (q (q (w 0x8ec6174d498436 0x4c41a9827305d6 0x12a40e681111a5e 0xdcc07c4d4b860e) (w 0xbac02380db02fe 0x4446978131034e 0xd4c15882b71992 0xd0c2548d4b039a)) (q (w 0x11a07cc6c9060e 0xec42af4cc98762 0x34bc0998113008e 0xab415b8cd305d6) (w 0xc1c0f383530562 0x2064259882a9a5f 0x12a4697881d1a97 0x3e454283450d92)))))))) (q (q (q (q (q (q (q (w 0xccc66940f9861a 0x351c14c46c9866e 0xdc45be89ce9a5f 0xb0c15e8cd29a8f) (w 0x11142298b4c9a9b 0x326e1b88c9a9a9f 0x35461b883e11299 0x107426b89d514a9)) (q (w 0x29c57184190776 0xe1c5bb49d58a72 0x13ac2718aaa94ab 0x3c422682c89aa7) (w 0x2e9404186689aab 0x190613a86409aaf 0x2f9a2efc5750bbd 0x34d469c4be783c6))) (q (q (w 0xe8e1b083a29a6b 0x2f924fbc9f7002d 0x19444ef4be58a7a 0x213e008884e93bf) (w 0x269a63cc64f18f1 0x14e40854d398ca2 0x43e08781ca9ab3 0x1e8a0e5c20d19cd)) (q (w 0x14f462e47a38a76 0x302e2a18c0a98bb 0x1c524d4c53d1351 0x6c461947158a76) (w 0xeb61d685d29867 0x2eda07bc01701ed 0x7cc2b445d38a6a 0x2ede1af8bea8ad3)))) (q (q (q (w 0x1d8a5f5c6591a31 0x28445b847638026 0x311629c8c4499cf 0x322a365c3590d95) (w 0x19444c14c8b8a76 0xfce24483f29307 0x1dca632c6ad18c9 0x70466f47738c92)) (q (w 0x33c61028cf099bf 0x2c9201fc207007d 0x19545de4b2582be 0x2d9e3278b66977b) (w 0x1e325c2c3711709 0x150c603478d8cb2 0x31862a08c60980f 0x2f4253ac56d14e9))) (q (q (w 0x14e452f4bd18a76 0x19ce32c867294bf 0x146a4b3c56b12cd 0x15b430c451b8ca6) (w 0x77e29e81de8c33 0x29420f6c1ed0429 0x15ac42e42158cb2 0x29462a08a8090bb)) (q (w 0x34022a8c6510aa1 0x14fc5114a81802e 0xcc632b83309447 0x308a680c6571a25) (w 0x14fc51a4c238a82 0x32065088c80946b 0x21261dc6551875 0x14c41b340858a86))))) (q (q (q (q (w 0x16c403383dc86cf 0x84442743dd8b5e 0x26a61a289a8909f 0x32f20acc53902b1) (w 0x14d45f54cbd8a6a 0x1d0e32a874297d7 0xfca659c5351965 0x83461843f39296)) (q (w 0xfe002803e9863 0x2efa29ac5350f19 0x14e4530478d8ca6 0x2efe29f8bc694c3) (w 0x23a5e2c0a71789 0x14fc631408f8a72 0x258e3288962978f 0x329a141c53f0505))) (q (q (w 0x19542e54c638a72 0x344e13885dc8b97 0xe1c21580810811 0x15450d4d198a66) (w 0x33c08282e105a2 0x183430384d509a6 0x192c2b084651ab2 0xb864498cc6819f)) (q (w 0x5ae001800502d5 0x31e250dc50914e9 0xe242044cc789fa 0x2bb203dc64b00f6) (w 0x192467e8b7700e6 0x2dde27584e295db 0x4fe09f80ed02e9 0xdb41fb8a1d0681)))) (q (q (q (w 0xebc2fc820706ee 0xfde54f8c31161e 0x13cc668c14719a1 0x3e43248cd099fb) (w 0x356e2b0857e99a3 0x30ba6aec3d50749 0x17e42b98279199a 0x1f3c1828d5f8bf6)) (q (w 0x10741a18d6186a6 0x141c4e4854a9ac7 0x192c32484949acb 0x28445eb85a4892b) (w 0x33443918871156e 0x3e432586490a96 0xd0c43c856110de 0x15f4010821897af))) (q (q (w 0x16943a487390afe 0x284435183950776 0x13cc28088710d3a 0x21e443f856117ae) (w 0x2fc443d82250b2e 0x125444186430b9a 0x10ac218843710da 0x21a43d288730fde)) (q (w 0x71c0d780f910ea 0x17e42dc85fb0b0a 0xd0c6b181d103aa 0x26c5b74021883a) (w 0x333210ccaa10436 0x173410c86a3866a 0x10ac3df42198bb6 0x10ac3fa4b6f91b6)))))) (q (q (q (q (q (w 0x2dbc24a8bd78f3e 0x9c41314d6781f2 0xa5c2d680671ad3 0x16726b5c0a7140a) (w 0x18b26b6cad506e2 0x24343088d6f9592 0x161407c86491216 0x16026b8c90f0b72)) (q (w 0x35c26b9c77f12a2 0x8410c8d6b1ace 0x17ec2fc85730b72 0xc340e881d5038e) (w 0x866b181af083a 0x35a26b3c0f90929 0x1b226b4c2951a5e 0xc345428d690436))) (q (q (w 0x16e44168d670fd2 0x4c1ca4d71868a 0x27c14a86e90b5a 0x2a8410d8597014a) (w 0x35c421588170d92 0x359c3f481dd0f42 0x16e42fd8d63035e 0x10741868a850bf2)) (q (w 0x35c61a28021105a 0xa405589650829 0x35d61a082e505f2 0x35de18283031999) (w 0xa5469785ad1ae9 0x2fa46914d758532 0xdcc6bdcb5b1af3 0x18fc1c38d729afb)))) (q (q (q (w 0x192469184eb1032 0x17ec2c283451042 0x35f440b85f90b72 0x1db42ce83730766) (w 0x81c41686e90026 0x208c11082130682 0x17444108d771aea 0xc3454285fb0bf2)) (q (w 0x2c1458845d1868a 0x2a142e8825b052e 0xdc456a45d1861a 0x86c691c59d04f2) (w 0x17441868a851ad2 0x35c440e81e903c2 0x17e42fd8d63068a 0x33326b1c41d0042))) (q (q (w 0x173419a8d690436 0x20842fc8d630bb6 0xd141868021150a 0x1ccc2b24021883a) (w 0x254435287150b06 0x289c3918a570e0e 0x159632586490a92 0x6b2399c3c3177d)) (q (w 0x328c5714a279a82 0xbdc14c4ae3940a 0x9c454f4ca3835a 0x9c65508297041a) (w 0x1e944398c3715d9 0x6a40d781d103aa 0x3e41a18ca310de 0x16e454f4c378042))))) (q (q (q (q (w 0x236c46687f51ace 0xcd40d781d5038e 0x9c46bb8ccd06a6 0x21b4651c8cf1542) (w 0x242a61bc343186e 0x11941c3885b0aca 0x23ba6b1c35b1512 0x35c63fb88df0f1a)) (q (w 0x24144858a150e29 0x358c26a8b8f0e2e 0x23fa5c7c64b0c92 0x2e3c3fc88f10f1a) (w 0x192c0b88aab019a 0x2e3e09a80f9061a 0x35c45c78acd1a81 0x333454f83350b72))) (q (q (w 0x88410980210c96 0xde422a8d5e971f 0xd0c5c7820f06ea 0x98c2cf81d1035e) (w 0x6aa5c7c30d00c6 0x2e3a6b1c35305de 0x328c6b181c703aa 0xa6414b8aa104e2)) (q (w 0x18cc4404b8f986e 0x1e344414ca385f6 0x22026b9c5b90bb6 0x3b4077806b0dae) (w 0x220c283817702f2 0x35cc2fb85850672 0x1f244348875105e 0x1c9c4ae872f0d16)))) (q (q (q (w 0x153c3918a5700f6 0x21cc325864901f2 0xd0c3d2886f10da 0x8dc54f407b8042) (w 0x2fc236bc8770bee 0x173466c8c4d043e 0x1b5c2dc878d1106 0x21cc09a80210c96)) (q (w 0x7440d783430fde 0x1636182858c8daf 0xbe417280e505b5 0xc3436b807b0b1a) (w 0x7440e687ef026a 0x1ee1a181af033a 0x18cc36bc5850bed 0x153c66cc72712ba))) (q (q (w 0x163413c8cf51102 0x19241a982fb060e 0xd0c01080f90c96 0x1ee1a1887300f6) (w 0x1d060e3874106a5 0x2fc456d852d03b5 0x31641828c4d001e 0x26d41a98111022e)) (q (w 0x1d0403d81d51906 0x192461b8b8f10ee 0x11146b0407b8686 0x35cc66c4b8f83aa) (w 0x163467a88810a9e 0x192c32482fb060e 0xd0c3f7802101f2 0x21dc1028c7c986f))))))) (q (q (q (q (q (q (w 0x21dc54f4c598686 0x31343564c7d8686 0x334443885d50012 0x21fc5fe84eb10de) (w 0xebc63e82070682 0x31644408877061a 0x21cc61b8353035e 0xd0c3a087ef171e)) (q (w 0x15f455e85a497fb 0x21fc43d88790ac2 0x16e43c688830b9a 0x25443f7862d17fa) (w 0x1c9c4ae8723156e 0x30dc1a981af0a9e 0x8432480f90e82 0x1ec5c788730c96))) (q (q (w 0x307a55ec3431102 0xeec306845f08ca 0x21bc2d385a5061e 0x21fc43d88790ac2) (w 0x1e3444185cd0c86 0x1e3c55b83430b72 0x192407c854f0e46 0x161455e430f8c96)) (q (w 0xd4c0d7830f0bee 0x1d043f78873186e 0xd0c03d8b8f0042 0x1db42f88ba0957b) (w 0x2e3c2d68cd6971f 0xd041078a9f15c6 0x8841388aa1052e 0x2e3e14c8d63038e)))) (q (q (q (w 0x307e2b985750bed 0x307c6668335171d 0x1ec55e8aa104e2 0x1e3446d407b861a) (w 0x1c8c52b84070fea 0x3e432586490a9e 0x24141c38a22957b 0x3ac22f8abd1406)) (q (w 0x16dc56683bb0406 0x1cc07c83430ace 0x2c1404d80a1014e 0x288e6918cd68acf) (w 0x2a7c2dc8d710ace 0xb9417582f90526 0x71c0cf81a1066a 0xc0c3e781af03aa))) (q (q (w 0x1ec010864b0416 0xebc2ce4567983e 0x332c6664abd8bee 0x24b22b3cc1f0ace) (w 0xfda5c7c8db070e 0x7540e383410432 0x81c102830506a6 0xc3405380950ace)) (q (w 0xcc210ccc1f00f6 0xc3c2fb8bfd0b0a 0x14009800b188e 0xbe417282db1102) (w 0x6bc0e8819f0342 0xc343258c3706a6 0x1fbc03d802101f2 0xfde1a182190e82))))) (q (q (q (q (w 0x357c56d844f0039 0xd4c3e78307060a 0x8641a1864903aa 0x8dc18785f68acf) (w 0xd0c3f78021185e 0xc3e61b8353035e 0xc3a5fec2070445 0xfdc0158bfd18b2)) (q (w 0x8643a0856710e6 0x2a7a03dc07b0686 0x2c141788cbb1ad2 0x208410cc3051aee) (w 0xc3403d8a85068a 0xfde13c8c30861f 0x305a2b3c21b153d 0x34bc14c80ab081e))) (q (q (w 0xa44d982f88e83 0x98c3a089b3800a 0xa6414a8d2f0182 0xfdc41085f90ace) (w 0x17ec22280aa8e83 0x18b440e858503d2 0x1e144e4895d0a9e 0x20a456f863b0f12)) (q (w 0x35a42e6882d1366 0x192c32482991a5e 0x6bc415802101f2 0xc3c1a987410b72) (w 0xc341a2807b150a 0x30de58880aa953f 0x16142fd8cd7088a 0x18ec3c2895d0c5a)))) (q (q (q (w 0x19244148b0515be 0x7a4110882b01f2 0xcd4416878d103a 0x6bc3258821199a) (w 0x1b243f487410b72 0x2a141fb8a9f0436 0xc3c1a98021061a 0x35b2623c34500f6)) (q (w 0x20740f485fb0ba2 0x333419a882d0f1a 0x16e40d7864b1042 0x86c36487e90e82) (w 0xc3454283f7153e 0xd4c1a2807b0042 0x1c5440c45d1861e 0x1ba407387071036))) (q (q (w 0x18ec12d85ad0efe 0x20a46238adf052e 0x11142aa8ad5102e 0x1e3440e85d107f2) (w 0x33343f48335105a 0x86c11088230d92 0xfdc3a085b9153e 0x19241878353035e)) (q (w 0x208401080f90c96 0xc3403d8a85068a 0x192c324873a8043 0x1c945148d3880f7) (w 0xfe61c38aec861f 0x1ee22e8c4f319a1 0x19242a78ca519d2 0x29dc38a473b8c96)))))) (q (q (q (q (q (w 0x192c53c4741870e 0x29de03580b48f1b 0x35dc66980a10ea5 0x20fa3a9c303060a) (w 0x45464a84a5070e 0x17fc2be4a7981f6 0x285439c896f0942 0xe1c20486f912ba)) (q (w 0x243448588df085a 0x192c4aa87b11406 0x2a7e03980f90686 0x1fd405a812502f5) (w 0x25141808cbd07de 0x13ac3a886c30776 0x191433586990b5e 0xb8c11685b904d2))) (q (q (w 0x17a42f7856f0c1e 0x161c4b789490c66 0x18d42cf80f90c92 0x2dec47641258876) (w 0x49607c812511b2 0x1eb41c384290811 0x1d6c4ae81250f56 0x1a043458a5712a2)) (q (w 0x1cbc39187290e4e 0x3e43258a9f0e76 0x23d2092c0730042 0x32cc2e883bb09d2) (w 0x234447289050ffe 0x1cc07c81251252 0x249c5bd8908824b 0x311e3dc88d511d2)))) (q (q (q (w 0xd0416d80e9024a 0x71c0cf82f905ca 0x25405381a103aa 0xa64039802101f2) (w 0x98c1a981af160a 0x34bc186829504de 0x17441ea881a824b 0xcec2dc87e90b5e)) (q (w 0xcc43ad8adf0bd2 0x1924295843b0e52 0x8441380f90c96 0xbe2626c3451056) (w 0xc646ac82cb01f6 0x1c7438b8675142a 0x16644bb4c5981f2 0x13641dd84150882))) (q (q (w 0x206c232814718b2 0x91432583ab1a5a 0x20740f087e903ce 0xa644d980ab189a) (w 0x209c41585870f42 0x20a440c88230042 0xc3414a826f04c6 0xd4c58281af1a5e)) (q (w 0x206a2ccc125068a 0x20b456f8c5719c6 0x1fa42cc8cd3066a 0x2ac626881d03c2) (w 0x2c1432586490f42 0xa644d98353035e 0xc3414a826f04c6 0x161c40c88291a5e))))) (q (q (q (q (w 0x208c01088271056 0x296a2ccc345024a 0x205c40e83870852 0x20642cc8a5303d2) (w 0x6bc09288271046 0xd14325864906a6 0xa64039802101f2 0xd141378cd2824b)) (q (w 0x23b45bd87bc8b33 0x1c9c4ae8b1711b2 0x6bc0ea8a9f0e76 0x1cc01080f90c92) (w 0x15d40af83dc94b7 0x35dc131875306f2 0x1d4e05381a704de 0x2c5e27285d51259))) (q (q (w 0x25b41dd88f50c22 0x4c21d8cb30ba2 0x234447289050ffe 0x24ac37587b51252) (w 0x192c3248a5b1222 0x7540d7807301f2 0xee4623819f038e 0x6bc0ea84590996)) (q (w 0x29c02183970ea6 0x166c2cc80950142 0xc1c182830305e6 0x1cc582812505f6) (w 0xc3414c82951a5e 0x25601080f9068a 0x3e40ce83f911d1 0x2952092c42b035e)))) (q (q (q (w 0x166621483f98c92 0x10b440e81e90f41 0x1b0c18047538852 0x13ac6074a558d32) (w 0xd4c178809494b7 0x158c1718c9096f7 0x158e393895d12de 0x311e49685871281)) (q (w 0x192c46a8b5311d1 0x25fe324897e989b 0x57c46f815911e1 0x454387890b1456) (w 0x19c2c081f50e7a 0x2e84502829706fe 0x10b44668a0318ea 0xd0c4aa89050f62))) (q (q (w 0x254110821301f2 0x10745bd81d103aa 0x31f627987ae98b3 0x2724515854b02be) (w 0x16040fa873d022a 0x281414b837f00ce 0x161c0538c751742 0x10ec3de87ab0f3e)) (q (w 0x192462c89850852 0x84c01080f90c96 0x71c0d780950442 0x316620e8b7b03a2) (w 0x23a447c85d1126d 0x1c0c08a8a2b02be 0x29c502829700ce 0x200c48487b919d2))))))))) (q (q (q (q (q (q (q (q (w 0x884010841d18b2 0x71c0ea81af012a 0x2bc262ccb7b03a2 0x13cc5e089d50776) (w 0x4d40af88e911f2 0x45432480a71456 0x23a41c3856495e3 0x84c07c8cdf09e6)) (q (w 0x159649388b910ae 0x57c0d680731899 0x2bc446a856511f2 0x249c11080cd022a) (w 0x1ee40e38803012a 0x153c3918a5703a2 0x3e401081d51212 0x192c5bd81af0c92))) (q (q (w 0x4940d64af198b2 0x119c4744c4d9a82 0x23e40a389d70aca 0x88407c88d5189a) (w 0x1ee44848927035e 0x15960338af288cf 0x3c04d8467052e 0x844018af10e06)) (q (w 0x71c0ea80950442 0x275e62c8b7b03a2 0x23fc47d89a111f9 0x19242a78bc115e3) (w 0x29844854bc18c96 0x2012626c8df11e2 0x1c8c3fb87f9194e 0x2aac626854f1782)))) (q (q (q (w 0xdc41b985271722 0xdfc2068a7d1ad6 0x3e4186864b0c92 0x2dec0e381d5035e) (w 0xeec0af813518b2 0x7d408a81ad15e6 0x29c63a82970aca 0x1fe2206c0950442)) (q (w 0x19243fb87fb13aa 0x135c4ee8c7893ab 0x2434478890b121e 0x2e4455589d51782) (w 0xfc455885ad0a4e 0xeec2068ba1178a 0x6b409a815f15e6 0xa5c2b281f5022a))) (q (q (w 0x3e432580a718ea 0x6bc04a82210042 0x2dec0e881c703aa 0x118c5d241f598b2) (w 0x1a7c48586a50942 0x107c09086fd0e1e 0x25fc2c0878d0e7a 0x1f5c46688df070e)) (q (w 0x21244558901120a 0x192c324890d12aa 0x2342206c0cd01f2 0x1ed4544815f15da) (w 0x254438384a1151a 0x192c324854f0e46 0x149e308851a883f 0x2c5c2b2c0f90c96))))) (q (q (q (q (w 0x6b403984070776 0x24a42e888f502be 0x4c48888d10f6a 0x153c3918a57022a) (w 0x1a7e325864901f2 0x232c46d85d50c89 0x235c2dc85d10aca 0x183c2f488cf0f56)) (q (w 0x1a7c4b78587070e 0x1ca43ad8013083e 0x3e42a7872712ba 0x2bb220fc64b0c92) (w 0x24f41c387150286 0x107c49588d90f7a 0x11641cb83b90016 0x74402180210b36))) (q (q (w 0x1c8c38384cb0436 0x7d4110840d0a9e 0x84c0ea81cd13ae 0x6bc32480f9012a) (w 0x107e62c864b16f6 0x158420383c11289 0x19ac47580790ea2 0xbf413486190ad2)) (q (w 0xe2c2bf85ef0bd2 0x161c546896b0706 0x23b43d689bd12de 0x23843e988e51192) (w 0x257420f88411146 0x1c9c52b89510eb6 0x10342a787230e52 0x3e43258649019a)))) (q (q (q (w 0x7540d780950426 0x31645bd81d1039a 0x4fa03cc1f513ae 0x184c3338ba507de) (w 0x15bc4e188eb0096 0xc0446483830716 0x1a6435c86c30556 0x8b417181ff0cd6)) (q (w 0x17bc2f4863304d2 0x257454689471292 0x1a2c52b89510eb6 0x1c8c39487270ade) (w 0x19242a783310e5e 0x84c07c83430c96 0x239447685870442 0x7540d7809511be))) (q (q (w 0x7d44eb8c5916f6 0x289c47e413f80f2 0x26c1fc85d101f6 0x2364486893d001e) (w 0x88407c892b0e5a 0x199c07f84a28557 0x20fc0ff85ff0096 0x8b417187d111ae)) (q (w 0xe1c1c6856f04d2 0x17a431989471292 0x2a344b7857f0bde 0x1c1c32586490b0e) (w 0x1ca43ad872312a2 0x304a1c5c72712ba 0x24b46a081ad0cbe 0x26c2e8856511ea)))))) (q (q (q (q (q (w 0x1bac3da8929001e 0x1c8c383838b1222 0x3e432586490a9e 0x6b21c5c2210426) (w 0x1e3447880fb0162 0x242c54f83870e82 0xe2c4aa8905119a 0xe5c26583b90556)) (q (w 0x166c10980f9027e 0x7341108043035e 0x275c62c80950436 0x840e881f508b2) (w 0x10e03c8b7b03aa 0x254454683870fed 0x1fd43fd854f0e46 0x7d402188070ffe))) (q (q (w 0x7540e38c5913ae 0x84c07c864b0c92 0x10e5bd81af012a 0x1e619c833519a5) (w 0xe0c1168619105a 0x257454685ef0c66 0x1ca439389510eb6 0x153c19885d30e46)) (q (w 0x84c07c864b0c92 0x202c40981af0436 0x254411882b0b0e 0x844138b7b0ea6) (w 0x156209fc3450086 0xdcc1bb848308ae 0x1024029866683eb 0xbf437e81ff080a)))) (q (q (q (w 0xaa439e80ff020a 0x2a343c6897f054e 0x1e8440c83871362 0x20740f381e90f86) (w 0x192440b8753027e 0x2dec10980f90c96 0x161c40f880b1026 0x209c04a88231056)) (q (w 0x14e1a280210086 0x25bc09fcadf1051 0x3e454689510ede 0x4fa155c3451056) (w 0x286c31e4383868a 0x25bc3b88a290c76 0x20b415583850706 0x192417f82fd00f2))) (q (q (w 0x204c10d821301f2 0x20ac01088271016 0x79c3e180951046 0xd145bd81e10fd2) (w 0x34b440d42ab8086 0x33543b9882509fa 0x25fc1bf882d0706 0xd14415858701f2)) (q (w 0xe0c10d80788707 0x84c0f087e90556 0x209c04a882316f6 0x14c1a280210086) (w 0x1e8404c84188557 0x153c2958383883a 0x25fc3bc837f1392 0xd1432586490c66))))) (q (q (q (q (w 0xe2e2c381af01f2 0x153c295837f0705 0x1de44a889c9151a 0xd1432586490ede) (w 0x158c672438381f2 0x152c2dd85c70e46 0x192c32485071ace 0x17ba1cbc58701f2)) (q (w 0x1f0c3ad81e3130e 0x152c4de822d0e52 0x19241c18507072e 0x204c0d780f90c96) (w 0x161c1a2881f1016 0xe1430c43838716 0x25443ad8a8d0bd2 0xbfc19887230e52))) (q (q (w 0x1e843e1843b134a 0xe0c3f481dd03b2 0x20741c58079105a 0x3e432586490556) (w 0x2dec0d7821b0426 0x20ac2c3880b1026 0x10c41380951046 0x206402983450042)) (q (w 0x21fa021c3450086 0x7459f84eb18f2 0x7541a9830715b6 0x1dc4514830d150a) (w 0x8443e85870c66 0x19241a180431102 0x10c01080f701f2 0x10c43c86350686)))) (q (q (q (w 0xce42c640538686 0x184c5d2407986a6 0x7340e88a80812b 0x14c44180791776) (w 0x10c010830d150a 0x1ac05d40538686 0x16f46248bf88177 0x21a443a887d0ac2)) (q (w 0x19c12f42ab90f2 0x21ec1c1c5b10b5e 0x16e4134866b0556 0x25bc30985e90bde) (w 0x21e443f886f0b0e 0x25443ad895d160a 0x269439187290e4e 0x1e9411282fd0876))) (q (q (w 0xce45f888730f92 0x1e45dd81cd03a2 0x2a1407c864b0c92 0x20bc010887d061a) (w 0xd0c021888110ea 0x7541a9407980a6 0x14c17d807901ee 0xc340108043150a)) (q (w 0x192465140218686 0x21c2021c34301f2 0x13ac27e81db1422 0xdb400e405390ee) (w 0x320c43b81db167e 0x414035817a80f3 0xe1c25280ff023e 0x1f245ad81bd10da))))))) (q (q (q (q (q (q (w 0x745be852d074e 0x2f742fa8b810b9e 0x16142c780791aaa 0x1a2c383895d0c5a) (w 0x20c43c5877f0f0a 0x21bc30880530c7a 0x2fc4441887f1102 0x192c32481d51906)) (q (w 0x21d4417887701f2 0x1e94435887910d2 0xccc3f782dd058e 0x8415e82c3185e) (w 0x14e1a1830d150a 0x220c43f85651101 0x1fbc16387a517e2 0xaf41618c2f0666))) (q (q (w 0xd0c02988730042 0x1e61a7802080a7 0x30fc072823305f1 0x25c0218115162a) (w 0x329c1f9876f0e8e 0x2a1401080f90c96 0x21c44358877061a 0x22042c3886f10fe)) (q (w 0xd0c029887d10f2 0x2fc4441404389d6 0x1e943cd82c10c22 0x10c436842d070e) (w 0x192c20e8bdd0aba 0x21fc232802101f2 0x21e4440886f10e2 0xd0c0ea805310fa)))) (q (q (q (w 0x318a021c30d150a 0x1c54436816f10aa 0x320c0218c3b0e0e 0x2a1407c864903aa) (w 0x21c44358877061a 0x22042c3886f10fe 0xd0c029887d10f2 0x27241cf85488087)) (q (w 0x192c32485ef0ebe 0xd0c010829d01f2 0x10ec38087a484d3 0x10c43980f704d2) (w 0x8443888810b0e 0xd0c029887d10f2 0x1ca43ad84dc8087 0xcec3f781c10a56))) (q (q (w 0x3dc38087a50876 0x3e4325864910e6 0x21f443c8021053a 0x2872134c34300a6) (w 0x144c19a855d167e 0x16405642ab90d6 0x2c540c487471366 0x14540aa8b931442)) (q (w 0xd04160823b0466 0x16613981d5185e 0x13ac308885918f1 0x81c6aa855d10fe) (w 0xaac441888100b2 0x21ac43c887704e6 0x220a02cc1d510fa 0x2cfc275851312b6))))) (q (q (q (q (w 0xc1c56d8881003a 0x754641805905f6 0x1924029804304d2 0xc34542802101f2) (w 0x13cc19f40438686 0x2cd41108c7280a7 0x16626d83d5147a 0x62608a811718e5)) (q (w 0x2e340338a3b1455 0x1eba134ca05014e 0x71c3cf85d100b2 0x6240d58a2b035e) (w 0xc343dd87ad04d2 0x1e845028c75014e 0x10c1a28021056e 0xaae0c481aa80b3))) (q (q (w 0x10a415b80590f55 0x107402180210876 0x31d40c489b480b3 0x45c00a433f814e) (w 0xe2e0ea89b515f6 0xcfc4da8afb168d 0x10b4466439783aa 0xbdc599439f8f62)) (q (w 0xe7c0ea89b50352 0x8404d8269056e 0x9a602c841d0086 0xe2e1c5842d072d) (w 0xe1c09a8a610f5d 0x1ed43dd8b1502be 0xee621680150f5a 0x3941e0c30305f1)))) (q (q (q (w 0x20fc08a8b150022 0x28414883b9119e 0xcfc2ae84eb0716 0x9a420e80f903aa) (w 0x10c15882ad056e 0x119452f433f8042 0x2c41108b348717 0x4d41c588f107aa)) (q (w 0x6241bf83bb1456 0xe7c63a8ba1140a 0x24144858a9f11be 0x3e418682b7067e) (w 0x16420e80430042 0xb6c17c426984d2 0x25bc3b3881a867f 0x1564387876f02b2))) (q (q (w 0x16041d3873d12a2 0xa4420c837f14fa 0x1416b82f90426 0x334c181841d01f2) (w 0x10b440b82b1055a 0x10c01082b70f42 0x20644148059103a 0x9a4411882b0b0e)) (q (w 0x31b4374438b868a 0xee620b83d707aa 0xfce052809f0dd1 0x1e6c206c33515bd) (w 0xee41bf881b08ca 0xc3432583f30832 0xab4669841d01f2 0x1e8421688170562)))))) (q (q (q (q (q (w 0x208c0218021056e 0x9a440c882b1052 0x10344b743b9868a 0x3e4383876f081b) (w 0x10c15882ad19a6 0x208c41588290042 0x20b220fc34504d2 0x20941dd85131572)) (q (w 0x206c696841509c6 0x107c2528d5906fe 0xe2c07d80df01c6 0x20a441588190772) (w 0x107407c864b1046 0xadc3d0842d102e 0x9a440e80430042 0x103202cc34500b2))) (q (q (w 0x161c2f7875912ba 0x334c41188291056 0xd1432482ad0562 0x10c010829d01f2) (w 0x2dfc3ac426980b2 0x242c48785ef0c22 0x3e43248955121a 0xe2e02c8021053a)) (q (w 0x1ed449485650ffd 0x96c15543b98b0e 0x27d42f0440d851e 0x2c14206841f8b62) (w 0x6ac17b8d0689bb 0x29c5928cda8ac7 0x2aac50884dd0ac6 0x29d22b2c20b09d6)))) (q (q (q (w 0x24f430b858b0b12 0x18f442f88c11256 0x17bc2f68c470772 0x1ca4392875b1452) (w 0xcd41c585650a92 0xc34325864900f2 0x1642f1829d01f2 0x10c01082b705ba)) (q (w 0x24f21c5c2690666 0x16ba1dcc9290b0e 0x137658284dd06c2 0x137449285871265) (w 0x17b462385b913be 0x8414e86490bde 0x9a402c85e30086 0xa4453c82f88acb))) (q (q (w 0x192c04d80a1014e 0x15a6021802101f2 0x44426e8adb0bc1 0x13760ea89b50ac6) (w 0x15a4375811505f1 0x137404d80a10522 0xb942b287550e0e 0xc341c581d5066a)) (q (w 0x9a42f180430042 0x44639438b8416 0xac41088cc1001a 0xbf467f44dd855a) (w 0x161c3838c3a8ac7 0x1374375872d0ad2 0x3304006884f0022 0xe2c134805901f2))))) (q (q (q (q (w 0x10c15882ad00f2 0x1ea447945658042 0x1ff42a489030a26 0x28c4509833b09d6) (w 0x27244ae896f0c22 0x17bc389875f0eb2 0x246c48f85871876 0xac451b85651222)) (q (w 0xd0c3258649055a 0x10c010829d01f2 0x1e603c838b00b2 0x1baa1a1c0e505f1) (w 0xab4660800d0022 0x45c17c438b8562 0x161c55d45658442 0x3e432486eb0e5a))) (q (q (w 0xbec02c8021053a 0xbc402182f31a06 0x6aa2b4c26900f2 0x842b480a106a2) (w 0x9a403c804305e6 0x3e43248aba84d3 0x16602c8021053a 0x15a648883030715)) (q (w 0x15a417d858700b1 0x166010804300f2 0x247c15683030021 0x1e411c826900b2) (w 0x1cb202cc0430042 0x1e6003800d0022 0xf645794239923e 0x16ec33942698006)))) (q (q (q (w 0x23c46ac88de8ad3 0x184447745899216 0xf0c2d5458b91d6 0x166e20e87a28b1f) (w 0x14e325864900a5 0x58c0c4834f0355 0x23a22e3c0a718ea 0x13cc49b8939199e)) (q (w 0xe5c0d58909035e 0x29c63a83ff0312 0x8402180590572 0xc0328af2872f) (w 0x200c2e388f9072e 0x10c02c82b9014e 0xaaa1cbc1350042 0x29c1cb81c702a2))) (q (q (w 0x14a155c04318ea 0xeec1eb88f9028e 0x71c57989091006 0x45c0c481af03aa) (w 0x31d415581ad0352 0xae402c80f9014e 0x2422029c0210086 0x6b40d4812503aa)) (q (w 0x235449382b70f72 0x8402182b900a6 0x10c04d812580b2 0x4416b83c08557) (w 0xa443818115072f 0xab415581250142 0x10c15c89170562 0x1c0a092c0590042)))))))) (q (q (q (q (q (w 0x28414881a3072e 0xae448b82b1055a 0xe1c2798a608347 0x23e440189371212) (w 0x57c0a789b511d2 0x249c07c8703022a 0x68c09a805311aa 0x10c02c82b9024a)) (q (w 0x19d418c42918042 0x24240d7873b0e5e 0x26d41658245081a 0x45c2b2829b138a) (w 0xc0c14880090442 0x3e418681a309ba 0xae40298917056e 0x4d402c80210086))) (q (q (w 0x119c0d541a3824a 0x1ee44da89090856 0x3c02988d5056e 0x200c04d80630536) (w 0xae409281a302a2 0xa4602c80210086 0x135c31483e7006d 0x24e427e863d0c7e)) (q (w 0x297451483351276 0x1e3438887090d0a 0x1f844748387094a 0x84c14880fb0222) (w 0x54414d88f91006 0x26c006806302c6 0x49409a81a30096 0x2454493805311aa)))) (q (q (q (w 0x1ee442b88b9122e 0xadc15c82ad0562 0x8407c864b0c92 0x16458e80590086) (w 0x861a280210086 0xa5401bc31d05f1 0xc9c1928ccd0436 0x204415c8c1f069a)) (q (w 0x20341ca40438042 0x307c0f480ab088a 0x14e00980050572 0x35da02cc4c312d1) (w 0xae460f8353064e 0x20a456f807a8137 0x4340298d43103a 0x344412c86e90b2e))) (q (q (w 0x2a8410d82951a5e 0x20b466987e9005e 0xc9c19583250652 0x204404d81af0086) (w 0x1622021c2b90042 0x18fc24a877f0e0e 0x2f1c47f409b8c92 0x24b4477893511b6)) (q (w 0x2f1c3fc40f9927e 0x1fd43fb88051002 0x16e407c809b0ffe 0x2640608b5f0bf2) (w 0x14c0f58d431aa6 0x86c12c8d110b2e 0xca400883231542 0x307c193832b064a))))) (q (q (q (q (w 0x14e0d7800b0572 0xcdc662821b05c1 0x2c15c80210666 0xbbc12982948137) (w 0x3e615c8c1f1aee 0x11945e684f10e3d 0x2ac4c6888d1136 0x60c19b82e11542)) (q (w 0xbc0ee809b0666 0x12d40d7800b0572 0x38c02987cb1116 0x43407d80df01c2) (w 0x125444f409b8042 0x49601085b90b9a 0x112444483f91129 0x60e0d78021083a))) (q (q (w 0x357c24a8335113d 0x16e413d80210436 0x35a20d1c2b90bf2 0x60c2fc81a3024a) (w 0x12d404d87f103d6 0x222c0d782b9111e 0x38407180530f96 0x8408680fb01be)) (q (w 0x3e42e68d748137 0x17ec14a8d6904a6 0x3e617b82b90bf2 0x9c455082ed05c1) (w 0x155c07880ab0922 0x307c01084450aaa 0x7a407c81e90572 0x434029809b03c2)))) (q (q (q (w 0x4c15c802f01f6 0x38c07080df0016 0xfdc6bb405381b2 0x26e15c8c1f06a6) (w 0x8441a82f71a5d 0x26c02982b9005e 0x13f44e8825681b3 0x211c20e81e7027a)) (q (w 0xdb435688390232 0xec4f087210b2e 0x34bc688832104b2 0x2a8410d8073052a) (w 0xcac1928329199a 0x9ec32483f701b2 0xbc07d81af183e 0x10c04d80530572))) (w 0xa7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1835103),(12,95663820357678),(14,8301953677456122576942),(16,516155),(23,96768768532615),(26,123705729695894),(27,842274296865013910),(28,693282995252667918627511648273),(29,873791246241448070),(30,1085481323139809415),(31,55616823422433217888854151),(33,1085463728067436574),(39,95668116103231),(40,95668317429823),(41,1085463728068157503),(44,299616551934913566875400273945),(53,16616688715103144019930474951534026758),(55,1541626551262151097847801211600902),(60,1026919682631073912),(61,37783211944479808920223773),(66,31243321878943707634555287773012210295862385197087),(68,38689906390261073732845630),(71,34760011924705551143452694),(74,1010195646379969729036085166146),(77,16174669984),(88,8265127720761850642528),(91,1135020363916157006),(93,203543699298603833271004418297796624095009789439967238),(98,9297857146967152361567),(101,70427603630808318149271692),(103,2268352339660451890939053325606752926706107787283620184089),(105,916177787583101432530488442964),(106,123156979982382),(110,116560246309013),(115,120960977551507),(120,8892357587952331268290),(123,1135039062526509102),(133,103367400751576146292432918),(135,87421443252359),(145,3189376806225323373304488776745499767196491790),(146,4888647569089928370474020306681885),(147,720663361889640587),(148,2028466290842674116885172300431366),(159,138549069258782),(161,5866762749257175728218),(172,12618090910408166268998),(173,990912328639144093),(181,837756402579759239),(182,981886983952629915),(183,8412728724089973891266),(194,8154433759264942268552),(196,7158124917955404873866),(210,5866758253904959512715),(228,9298240006267967611082),(229,139104395583661),(237,72846193360509895997669536),(239,2332702436106670082195404007612430),(246,2089335797133173826439968242941962),(250,72543851184605551442641040),(251,873792345753075846),(252,873796743799586950),(253,124804368777350),(255,14905419600110310195234),(256,9335137992516986142927),(257,873797843311214726),(264,107214464712872),(266,309519165923789313520106209297),(268,8892357566510042316975),(270,35063092006408789468790858),(273,95668787273862),(276,14020102025499160502380),(277,7302553858654636807934968194465862),(280,1364650067902414890),(284,98967590600824),(288,15532703509397612847192),(294,316950432973853928304224698400),(295,10994736881380184383498),(303,837765199746654346),(304,1053937981860438159),(305,1053944578930204810),(307,123709823778973),(308,129206508961931),(310,14630510679),(318,8620303888645783627377463232553007),(321,1022577161913338461127598268463),(337,101167016362023),(343,8892141388779454971934),(351,13318999609771288756258),(354,139104060408025),(360,1378133375302656018),(361,1378164161628233746),(365,102266662445202),(368,837768498281513018),(371,38689205319407381120532512),(391,1589839395522699356),(392,139104395952333),(408,299616552193190518950048956448),(414,15237433987234829746190),(415,6863017556718577172626),(417,828753601304379539),(420,1751934893556088862),(435,11693295535792812055505823179131254668426733699104),(436,14794739153262386675778),(449,8707921672960638042284),(453,1026919682966675558),(455,247614002861602096447494873094),(456,316950433158366410535554383914),(458,936862535504167106),(463,8265069165717538734161),(465,1026942225639629000),(466,68916852324294334302339214),(469,7342632900436203716742),(470,9335137988668561154249),(471,132506990485680),(474,65591900464948588764602508),(476,7651336297),(482,2028466291749516073564784185065478),(484,12175256455500821782538),(485,12175328513094859710474),(486,12175328519691929477130),(488,1085496717980852429),(494,8707921672962785788108),(495,1053955576194228362),(496,1053962173263995018),(498,12322848430735546228806),(505,7637740263321761865758),(507,16174669997),(518,71031550036293416108949663),(520,264948790594866604011866636302),(527,9298240006267967209642),(529,139104060408019),(550,8412728724089973784721),(556,1080987069898670224),(557,8265100726655300206736),(558,8855446083207178027152),(566,1085496717980950733),(567,132503500488849),(569,14631469267),(570,14228807826),(571,14631461010),(579,4868313150590490819415438712316054),(583,95668115595310),(586,37782916796574629567397917),(591,2596428235151942711924780267995153),(613,15034163352),(615,1013430876330262673),(622,1026919682966675598),(630,102816015515694),(631,87971601817747),(636,42041582015113887117391614792538095810),(646,2028478672963555933725056765018140),(653,37783211944483109132804113),(654,1544798451580813394),(657,8412728729037172129949),(659,309521584070576449057320050705),(660,1135030266232520860),(661,106389641527148872540094481),(666,4169401060405654708286),(680,2535581007247682056356713288040480),(689,299615645461932319828399562769),(690,828760199716397191),(691,8892393618396201476263),(692,2535581007247682065363910395166737),(699,16443449524),(708,12618581872587074895894),(709,138546586230870),(710,101716503920686),(711,13355924648408021327914),(714,13282196226605859799080),(716,2292167330180429690711001501270038),(717,100953017158786137765634127),(718,15638003880),(720,4650209049288385189583074884517069763633700946),(724,986376289995833483),(740,14610325769466728251436),(741,4103505916690493054526937070523963172245274690),(746,9335079443522806939842),(750,1080994218401956012),(751,1135037413930541228),(752,1135039063399170220),(757,111225898316026438285582384),(769,517286693199637728055689100903967705489437),(783,16443408564),(784,16913440948),(785,15637995688),(795,1562783159517790234),(800,130307833077937),(806,233105055793214),(813,14905550244087023403104),(814,14351864145614343323654),(816,14499438098204019736582),(817,14647012050793696149510),(818,14315123789751604543522),(819,14942159955973048975366),(820,15089733908562725388294),(822,2535581007247903430780451618676762),(823,68917073748282960456048834),(824,8412728729038447247554),(826,3547451),(827,113643749955257344492765209),(828,1135039063265132714),(831,3514641),(832,3547409),(836,3416349),(837,3547421),(838,115153652450311518537564174),(842,3514655),(843,157788509290558),(844,14499591230488700059682),(845,14647165183078376472610),(846,14499591248083033849922),(848,990912328437547147),(849,9335079418780842295464),(851,163421989308510949497330810886),(854,14698438810),(855,32644945174231755805507610),(856,68917073739274111799541920),(857,3481903),(859,3547439),(863,3350835),(866,3350841),(867,7505387898412236316570225952514146),(868,92369581219870),(869,262473514573395310948597170186),(872,287236849347507371761057022026),(873,237503102304318),(874,80273610948675),(875,132506990280809),(876,2028448957264014187361744988487686),(877,14647165200672710262850),(878,3285323),(879,2777395),(880,14942313105852063088706),(881,1010196855158188369478356107330),(882,15975159617400802197542),(883,8670987639222433071242),(884,711649014735487006),(885,80273610948710),(886,579422437386288075773136437442),(888,80273610948722),(890,76171219020326789786992841),(893,3481935),(894,3514703),(897,1080944184179867760),(898,1950092727471652890),(899,3383639),(901,21269980649851854681295169527417667606),(903,3514711),(905,3383643),(906,103367400792108542938767439),(908,132505715417249),(909,3514715),(911,10537107514),(912,702641815480746012),(917,3023201),(918,80273610948728),(920,1053922586415644778),(921,284758551601751309691831050254),(922,1085491220020134095),(923,1715928639545819174),(924,3449191),(929,114852565094406983399596124),(930,2580783),(933,264948790558054204299589271594),(935,316941063208429071974319644701),(937,5940563222603443593246),(939,4722789855323438333994),(941,3481969),(942,2596388616234354967852985130106902),(945,8634008574433944559759),(946,9298244509318241714379),(949,72543850995425226544849040),(950,15637995687),(953,37783396497491139637010488),(954,1414189110826229786),(957,3209999204295301636121),(958,4612122917624927993888),(960,209465555796030),(961,29319661174409643805589529),(967,3383667),(968,38690238436163497690366014),(969,230906032537662),(970,1544791853705740358),(971,188574834868286),(972,8892357580805304344770),(973,2454458798286921186300601679102022),(977,100949254004974105169363023),(980,856689267271199337875698573341),(995,684627416971264024),(999,12148146336),(1014,316950433268988321034756644893),(1030,76171219020332837100937416),(1048,37783396492987540009639992),(1050,837749804301860922),(1052,76171219020332837100945608),(1053,11584965139944509423645),(1055,927821796849270862),(1057,113643491624267574021652505),(1059,981864992377716826),(1061,14564253830),(1063,1026919683100868776),(1065,932333094467453073),(1068,14056963983500848717912),(1070,2454431560583041301546289728946210),(1072,87971601694743),(1074,1135006073687965820),(1112,4722929496601049923646),(1114,316950433158366405036788400176),(1185,8264925050529462878257),(1187,196819561537603),(1188,196819561537571),(1189,1026942225639678146),(1190,113813011112078),(1191,91276186993368266130579473),(1192,3383655),(1193,3383583),(1194,123152886472800),(1195,123155503693913),(1196,1080987066072694873),(1198,3449209),(1199,3088753),(1200,13909421554458692288560),(1201,2535581007247054731934273276076046),(1202,15637995654),(1203,2535600816102142132265419658395682),(1204,299616551934913580619765579808),(1206,2596448045819348736853068325781536),(1207,13872496542763753201752),(1208,708130114515660456140170567702),(1209,227057741840446),(1210,1085497267870892232),(1211,4706014259679983407852216439144582),(1212,38690090862203211029659704),(1213,194072393007166),(1214,38689205319405182097276960),(1216,36574286196931022469922886),(1217,37783101309053561691562010),(1218,1080943082252017745),(1220,3481959),(1221,207266532540478),(1222,1058466873409683663),(1223,1026940026280878283),(1224,13392912720395093475376),(1225,4722929496601989464126),(1226,38689795660254835611516976),(1227,3547423),(1228,1058448728715903115),(1229,8855419025868775497821),(1230,235304079048766),(1231,2482463),(1232,13023964332520536506431),(1233,846813858651195502013163159567),(1235,14020102025498623565916),(1236,10551947470165694996494),(1237,91277847263391892245962766),(1238,747772005199160331514836926478),(1239,98417969029258),(1241,837770696901910663),(1242,123705729663118),(1243,1139543212648366288),(1244,123709823844505),(1245,68917073743779359821660314),(1247,3121505),(1248,1085491219751624864),(1249,80273610948694),(1250,8633913992245169733770),(1251,86871955701790),(1252,3514721),(1253,316943783365292170086168641550),(1254,132503500562592),(1255,1085491219751575712),(1257,14631026783),(1260,3416379),(1261,2580767),(1263,13577366650333239574576),(1264,1134987379708313724),(1265,1008886590141939808),(1266,1135009372759793820),(1267,20106946762926914808466907235166257186),(1268,68917073748282960992862402),(1269,76472970819351584162988192),(1270,9335079445721024839833),(1271,9335079445721964413122),(1272,1139531116141191322),(1273,13651113095330943262770),(1275,1139498676923392091),(1276,711647911263723535),(1277,67705712620638843091812430),(1278,10551947470165694996502),(1279,1058460275534569666),(1280,9298167940976341516444),(1281,8264857495984155508782),(1283,138549069316191),(1284,13825720415),(1285,878304192523108507),(1286,15369715807),(1287,138550948733084),(1288,14765744323),(1289,16980418780),(1290,3449175),(1291,2810143),(1292,1906764406486890646808698917437462),(1294,76472675612895760893886644),(1295,173181672079422),(1296,123705729687688),(1297,76171219033846932370194600),(1298,76472970792326687528386754),(1300,3416445),(1302,97312550895662),(1303,837765196256469035),(1304,1135006074023149614),(1305,76472860116370792163573914),(1306,2089306092920087586909012038434833),(1307,98967590600790),(1308,14315123807345938333762),(1311,842261101920067731),(1312,1715930288477519914),(1313,87421443276936),(1314,986391133402873998),(1315,1085497267669557424),(1316,842260551895662682),(1317,1058448728581857446),(1318,62569069276470813987692694),(1319,316941063023831003756406972430),(1320,217903743633626957657296543758),(1321,932341891634348177),(1322,30225248653401504820248600),(1323,3383631),(1324,2596388618048038926270742946643982),(1325,123705796304977),(1326,3416411),(1327,27506309415048039130251290),(1328,34760011924706101771681818),(1329,1134993976173994014),(1330,104576326571191325424279578),(1331,9298172437973059895374),(1332,97315437125678),(1333,2744607),(1334,198094285153421644000561152017),(1335,16913268865),(1336,123155906568222),(1337,16107962497),(1338,2535581007851665260734022372622370),(1339,203543699298603833270842144165082365667243009937309702),(1341,62871780463815627174445190),(1342,13423403142),(1343,15369224287),(1345,990912328639307915),(1346,102266259619903),(1347,13087522911),(1348,119853613244499),(1349,8892344067255361183910),(1350,13208413754460270542886),(1351,6937411090658262013413604819386382),(1352,10604183647),(1353,783706608773414958),(1354,1697914241036337190),(1355,1053929181136314398),(1356,8634085096041432768608),(1357,15033442406),(1358,232747236229651964539936358414),(1360,11745435790),(1361,837756402579324955),(1362,38689094494794762149871630),(1363,132505715417264),(1364,104575551798932480008347677),(1365,1135030266030686301),(1366,76473450479740094625972418),(1367,138554573168849),(1368,1080987070167130256),(1369,3449203),(1370,76171182131347189529133243),(1371,3383659),(1372,309521584070648513799190675530),(1374,132506990280872),(1375,914318695957905547),(1376,128654538793098),(1377,3039547),(1378,113643749973274493660758104),(1379,1715930838837313578),(1380,1697927436652413036),(1381,3121515),(1382,1135030266098114719),(1383,1135009373095297180),(1384,15200693644016407478328),(1385,1085463729074946190),(1386,1135037413930401964),(1387,76171219020335036056862892),(1388,35063091988392191936053318),(1389,123708816752792),(1390,2028404384168011861222355525255174),(1391,1134993975368638494),(1392,3416435),(1393,8892262999713289330822),(1394,1085491219147604166),(1395,264948488215860274008162443278),(1396,463045191184095245005942309000),(1397,977373487780929670),(1399,981864992377716831),(1400,13024536342997982986303),(1401,113813010628742),(1402,120410416078987),(1403,14631419999),(1404,120407194837134),(1405,1013397887760097422),(1406,15369617503),(1407,7969930299079226622057),(1408,3121521),(1409,13355960682153647882282),(1410,227),(1411,932333094467453063),(1412,114852675792886373586575389),(1413,129207784136843),(1414,1711498159119638644),(1415,72846488503903778604712080),(1416,129207784038539),(1417,111225898279992692725637137),(1418,87971601793171),(1420,1139543212648317098),(1421,139104060407925),(1423,1139544862318485724),(1424,120407261962387),(1425,94018982895755),(1427,927821796849270879),(1428,990912328639144083),(1429,3481963),(1430,12349448352),(1431,139104060407989),(1432,11745468558),(1435,13355929156954310008879),(1436,32644945066127222806757402),(1437,139104597278829),(1438,3416427),(1439,123709823721632),(1440,932353985255563403),(1441,128656685744223),(1442,113259362115600),(1444,113261375381550),(1445,131955220676703),(1446,927828394320977935),(1447,14630568031),(1448,119858445148206),(1449,100949106390486919353589774),(1450,131956025983071),(1451,1013397337668722827),(1452,871548477747684348347026112544),(1453,1058466322915647686),(1454,21269615559050744104900861743958540310),(1455,8634062630277010899082),(1456,86441406115155582617075737),(1457,2842911),(1458,123709823754385),(1459,37783396492988639521259576),(1460,38689205319407381657403424),(1461,38689094629935189986885658),(1462,1058466873409741007),(1463,9298086833846011830353),(1464,70730278001252019864174786),(1465,132506990739625),(1466,13356005721448725102666),(1467,120410617364573),(1468,15385651980962586591324),(1470,8412728726838417309849),(1472,76171219020335037466517712),(1473,86441664356061815668711446),(1474,986402681496641730),(1475,5756068777307792465944),(1476,515043509127709532471063355532),(1477,62871780463815627778539664),(1478,114363102093451),(1479,1135020364117237831),(1480,139104060408020),(1482,120411087610010),(1483,871548477747684348347361263641),(1484,101166412464273),(1485,97318457368710),(1486,228707009282110),(1487,316950432568012044583183843357),(1488,936862535235526815),(1489,86441553675596823252877329),(1490,15052993570294320398402),(1491,38689094494809606832078874),(1492,12323339323644685369358),(1493,129207784521837),(1494,914318695958003851),(1495,13577744960948678787176),(1496,198094285153421643450671120401),(1497,114363102478471),(1498,123709823844433),(1499,1049453076279804103),(1500,1085491219147604103),(1502,36574286196931022201487422),(1503,284757342233196325944452268046),(1505,130307229155533),(1508,139099899150399),(1509,13208413754460270772294),(1510,240188176162233725026115518486),(1511,720663361621205127),(1512,284757342233196325944452268058),(1513,936862535235461255),(1514,8670987648019868237962),(1515,7600761199081552486428),(1516,96768365953177),(1517,71032804631083553853604034),(1518,123709555343519),(1519,123709823844511),(1520,72543260834744847966658703),(1521,129207717552333),(1522,12765561280205473407007),(1523,11342651537),(1524,1135028616763613340),(1525,12987016787981905813536),(1526,101166882218129),(1527,8080583734224185606283),(1529,16617195862012337906097615703833329682),(1530,5608467799828595417175),(1531,4722789855323438333978),(1533,86441553689108172293513230),(1534,99517480624262),(1535,13577744960948678754352),(1536,123709354016928),(1537,16443400372),(1538,9335137994165515296968),(1539,279798327893830694733579763729),(1540,1058470171206344843),(1541,86441110967250403264249873),(1542,5829873742162616893457),(1543,123709823385681),(1544,86441406115155032525709329),(1545,76472970792326687394119834),(1546,14056842373115293614106),(1547,15839617226),(1548,8634058125577939419334),(1549,9298244509318241714380),(1550,623994626214566606479017214155),(1551,16175112368),(1552,9335151511563212128460),(1553,67962582269071984779177599206112215050),(1554,309519165923766794971609817114),(1555,8117288055794293702795),(1556,190773858123838),(1557,123708816728209),(1558,1661898639633449068),(1559,810743601982406702),(1560,132506990272685),(1561,86441553801714655652192281),(1562,7727877866085110128723784175968303),(1563,71032730758509175053082758),(1564,70730278001249820706291850),(1565,124525262923408076350095440),(1566,8265082710607321956496),(1567,8855265913380808163472),(1568,846817485871376203669716557846),(1569,38689094494794762149904406),(1570,299616249518986732073845473305),(1571,138546787524713),(1573,136127403826747570550662301185919206703114),(1575,70730204164734479723225288),(1576,2068998919981883390543564107759622),(1577,316941063023831003756406980633),(1578,103668857163972541377855502),(1579,9298240006267967594703),(1581,87971601793039),(1582,12765709898993713274909),(1583,14056995511447220715608),(1584,299607786669183913019509448718),(1585,1022601344229814078840305811543),(1586,8412701700842472407194),(1587,1058466873409495179),(1588,12323339323644752551950),(1589,7158129430352400441490),(1591,132503500464273),(1592,990912328840200339),(1595,123709823778975),(1596,1711436585998639196),(1597,132506990485703),(1598,8043428987816261165072),(1599,120960977633482),(1600,8634067138824843673804),(1601,1013427025824710702),(1602,14020102025498824941675),(1603,13651113095330943262802),(1604,132506721845329),(1605,316947410474810426097557692478),(1606,4746475074996811395586201957580830),(1607,6862837375892594237487),(1609,14056995507048368701488),(1610,87421308977238),(1611,977395482241876162),(1612,1058466323519676623),(1613,9298244509316563935374),(1614,990912328773525709),(1615,871548477452536443168008413201),(1616,556749474090266561228193417926154849067022),(1620,68917073685218818488672398),(1621,68916409543866678024216671),(1622,111225898279992691517685777),(1623,119856901996639),(1624,316941062728683106823458512918),(1626,7600896314770914394139),(1627,8855274911783164182555),(1628,871548477895258300936769241117),(1629,1085496717980590253),(1631,810742502202163314),(1633,68915929865480813361356946),(1635,14020088512500852285469),(1636,941344690761965702),(1637,132502963724456),(1638,8412526042313250930856),(1639,2454456317570733495200563322945562),(1641,810742502202261534),(1643,9298244509318241452204),(1645,7158151948349799022735),(1646,2596457950851484377201857268244509),(1648,129207784284330),(1649,2596457949340327102683570799861789),(1651,8634067138824709456076),(1652,1080977166776803345),(1653,9298172442926029996188),(1654,8264857502583775559738),(1655,1013397337601654926),(1656,132506923172013),(1657,279807093454690238819551412241),(1659,6862891440531216744481),(1660,702645111263797276),(1661,72846340947976033335263408),(1662,2596433184796258281169247512297501),(1663,299615645461932319828600889361),(1664,299615645646399760565159534609),(1666,8264979100320718872634),(1668,1053911040402563178),(1669,1134986279055695888),(1670,8633787863964255625246),(1671,123705796304985),(1673,1080994218401956011),(1674,1711436585663078508),(1675,123709554950225),(1676,100949106403997718168330257),(1677,70729023428980979902275750),(1678,1378133375638200343),(1679,1139543212648267957),(1680,7490215850328657715346),(1682,104576031423286146071388186),(1683,3121495),(1684,13355929156955920621615),(1685,1058466322915647630),(1687,96768768655499),(1688,837753099548024890),(1689,95667712892974),(1690,123155503849561),(1691,123155503587415),(1692,1711436585461702748),(1693,11812544672),(1694,11745435808),(1695,1080981022584717456),(1696,8080547694432385982598),(1697,15033630809),(1698,927825092632322126),(1699,72846193360499449428967577),(1700,6641616091039436881950),(1701,86867928883230),(1702,1085466478122352670),(1703,8892344068353730928655),(1704,8634058125027780444298),(1705,9298167934925336166493),(1707,136126905203972540194209550650157849239558),(1708,12618090910408166268950),(1709,13208386729564038815782),(1710,71032804604059206437519502),(1714,1062191243945206863271234371613),(1719,38690238458685894813352024),(1723,1026922431678636204),(1724,41875570492507998084282132150068199580),(1725,23021338347661456369435631926623548306756984127644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1305685 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x366224844503d5 0x3332070c05d0155 0x86c07cc327064a 0x60e15c8c1f052a) (w 0xc7407c821b05f1 0x307c0c182511aee 0x22220c1c0530572 0x16141c385fb01b2)) (q (w 0x34c4081862d094a 0x227432586490f96 0x12cc24a41a38042 0x25740d181e7111e) (w 0x18ec3bf87850e0e 0x159c44586110b72 0x1fc444f889b113a 0x19241708333066a))) (q (q (w 0x26c0d782b9183e 0x8444a821b0086 0x862021c3f70306 0x25da0d1c2b9183e) (w 0xd042f8844303b2 0x9bc2d685cd082a 0x17e420785ae84a7 0xb841d5825304af)) (q (w 0x9bc58282d704c6 0x26441a81a305f2 0xa6414a8021014a 0x17e20d1c2b91a5e) (w 0x34c43f8888f024a 0x78c0ee81e90182 0x26cc13180ab1116 0xa540d7802104de)))) (q (q (q (w 0x68c15c8d2f0532 0x26c02981830086 0xae40c18c1f0432 0x35341a38c2e8087) (w 0x2a4c1a386e880a7 0x21bc09e8cce8137 0x220443887ef10e6 0xbe2092c34710fe)) (q (w 0x60e00280df0446 0x68e02183251509 0x14a027c043009d 0x68c02182bd0586) (w 0x34008809a80a7 0x352c03d409b800e 0x1fa440e882915be 0x2aac0928219905a))) (q (q (w 0xcac02781af0086 0xf72027c043150a 0x17e4222844b160a 0x31e46938714824b) (w 0x1f0c40b84bb09fa 0x206c3f488291046 0xd1c40c882d1056 0x1924222844f003a)) (q (w 0x12ec62f425383ce 0x206427e8adf18f2 0x206c3f488290f86 0x741a3882d1056) (w 0x9c632485850b2e 0x173c13882530bf5 0xcac0f381e1024a 0x14c60f83270136))))) (q (q (q (q (w 0x10c542804f0346 0xc9c182809a809f 0x2a1460f804f06a6 0x13e02981a30086) (w 0x163404dc34719a5 0x2a141a98327060a 0x49602981a30086 0x30ba129c0d90bf5)) (q (w 0x1194437409b8136 0x18f43bf871318ba 0x13f41a386490c22 0x21c444187ef10fe) (w 0x181a138c3471102 0x208c40c8a9708ca 0x2b7c31e877f0f1e 0x20b43f484fd1052))) (q (q (w 0xcac02882711036 0x10c5428649009e 0x12ec316404f824a 0x79c2c287c304e3) (w 0x257410c8cd71032 0x20ac0d786490f0a 0x339a148c82915be 0x117c2fc84450896)) (q (w 0x161413842ab8c0e 0x1dbc3248cd71032 0x79c3e182ab0f1e 0x16e42758507103a) (w 0x2a5c148863b0c7a 0x1fa4414882315be 0x13c324882b105a 0x14454283270656)))) (q (q (q (w 0x9c6021812500a6 0xa4669981e701a9 0x13345e185110555 0x79c641801d0f1e) (w 0x1ec31688730ede 0x335c2c285970522 0x21fc43c86110ac2 0x220443d88830fde)) (q (w 0x6bc3248271068e 0x2a14193832b009e 0x10c092805300a2 0x207469a807a84e3) (w 0x10245a68d4f03c6 0x6bc3258817070e 0x2064415841d024a 0xc8463242ab868e))) (q (q (w 0xaac1ea84430b6e 0xd1c3f48a85009e 0x2c14021812500a2 0x208c1a388788557) (w 0x6441f4817885af 0xe1c1f28409080a 0x21ca042c64b010a 0x21b4222829100f6)) (q (w 0x1fbc43f886f010a 0xaac407882f10d2 0x1dfc3458a570e0e 0x6bc324863b0f16) (w 0x167c092805109a2 0x21620e8043009e 0x64641683471105 0x864176c1e70f85)))))) (q (q (q (q (q (w 0x25742c2862d0976 0xaac2dc86f916e6 0x1440d78649010a 0x20ac1048191024a) (w 0x20a456f82711032 0x10c542832b068e 0x1f0c0f3881c810b 0x35ba10cc4bb0966)) (q (w 0x17ec2fc85850b72 0x2b7c10c82d7010a 0xd1c41588291032 0xcac0c881250c92) (w 0x2160218a8500a6 0x320c00e859719f5 0xaae435820917c6 0xaac43980d500f5))) (q (q (w 0x22043f7887f0c22 0x6bc3248271010a 0x6440928051009e 0x10c0298a850656) (w 0x10c54283270136 0x141c4b440438346 0x29d431d404f8986 0x158439b863a80a3)) (q (w 0x3112029c6490b76 0x296c2f7408589fa 0x3562b88d768137 0x247c48d86111245) (w 0x27843088cbe824b 0x1c00680110e5a 0x440fd4125824a 0x6462b88007001a)))) (q (q (q (w 0x24da0d1c2d5109d 0x23f20fdc93b0c22 0x1052138c80709fa 0x155c155cc9706be) (w 0xd841b68ab485af 0x3bc03542ef86ca 0x3b60bc817701da 0xc6609c81370cd1)) (q (w 0x15602a806902f1 0x1a63258649193d 0xc941a2c2c119a5 0x1e841b2c353064e) (w 0xbe21cbc1af0382 0x2c044ef43c1843e 0x277a1f4cd3907cb 0x2c142d843f78e56))) (q (q (w 0x84408825904f2 0x10161938cd287f3 0x119e0108811064a 0x34522b8c05d0dd1) (w 0x169c2e3cab70efe 0x173e41285bb152e 0x10122e8c82d027e 0x8440882e9060a)) (q (w 0x1f0c25d8818880b 0x192c3248b968ba7 0x185e27e8c248bff 0x334a30cc4bb1ab1) (w 0x10ec4b6465f865e 0x19ae32586490986 0x19ce004800f0dd1 0x192c27e8c1518f1))))) (q (q (q (q (w 0x20b4196865e8d0b 0x86c41484650d0a 0xbe43f4881b1032 0x4d406f815702ce) (w 0xb6441584050646 0x1a120abc0211022 0x2064414865f88ca 0xc8c09a81671036)) (q (w 0xca43f48bc9105a 0x8440882d902ae 0xca440841579056 0x87c23346858042) (w 0x197c40d81690dd2 0x20a409a882b105a 0xc8c34287e91032 0x5a60ab80211022))) (q (q (w 0x2f24196832f1a91 0x5a6010881102d2 0xacc1f9802901c1 0xcbc635829b19a6) (w 0x844088bc9065a 0x15c2070c1570ce6 0xa04029432f8052 0x107c2c385d1104a)) (q (w 0x203c0218327104e 0x20b409f832f0536 0x20a40b482f901c2 0x20ac2028b051046) (w 0x84408832302ae 0x5a6195881081c3 0x330c14a432f8042 0xb540ab86731042)))) (q (q (q (w 0x55e07080211022 0x15fc2c38c31104d 0x2a5c30487691312 0x68c41183f904f2) (w 0x2b7c0ab82130436 0xb2c4158821065e 0x8440880e11052 0x10c582841e82af)) (q (w 0xb560f383528347 0x1e3c3048a971045 0x20942dd863b0efe 0x20b456f88270346) (w 0x55c5e48043064e 0x192407082cb1052 0x14a070c0211022 0x10c41388230b0e))) (q (q (w 0x16c2029c6110426 0x1e820abc41f04ea 0x2c142db41a3854a 0x1c1c30c881a84eb) (w 0x18c4275876f1652 0x1924416813f0ee6 0x20ac25d80211022 0x205c62b881a865f)) (q (w 0x2a3463c838709fa 0x1dbc3b889511452 0x20641a9821912de 0x8cc4128823160a) (w 0x20b456f8cd300a6 0xca419583250fd2 0x2044109882b04de 0x209c07084050042))))))) (q (q (q (q (q (q (w 0x29d2029c8290086 0x128c31d838508c6 0x1dc43838a29094a 0xcbc4b782fd0ede) (w 0x38c08687c30ba6 0x192c324880b1026 0x208c07d8043104e 0x2b7c41688191056)) (q (w 0x206c22f8b768433 0x28a430c84a318f2 0x25bc3b787710e0e 0x1ba408987c30ba6) (w 0x2b7c66982250432 0xc841958325105a 0x10c41380e10c96 0xc9c17c80fb1052))) (q (q (w 0x20ac41180211022 0x14e20280531032 0x2ea10cc7070c31 0x18b431986150242) (w 0x1d843ac868112ba 0xc7402940bb8bde 0x14e07080211022 0x20a456f85cf1045)) (q (w 0x209c122832b105a 0x2044029825d0086 0x2ef2029c0e10042 0x1e0463c40e18976) (w 0x94c413432f8c9e 0x79c3e184bb12de 0x1e1400b8a0912ba 0x20640298c79065e)))) (q (q (q (w 0x25bc54b8a9487e7 0x94c4138c570b0e 0x94e40c87c30976 0x1bf42fd841d0811) (w 0xe1c5de899d104e 0x94c40b8b4d1412 0x79c0f487c30976 0x141c27e881d1036)) (q (w 0x20ac40c864f07e6 0x2c1409f83531052 0x8cc11b880f1046 0x1fa402982130436) (w 0xc14195882d0652 0x94e193832519a6 0x90c22780250089 0x18b21f9c2c30bf6))) (q (q (w 0x12ec1f985851316 0xd4c0f381e90f86 0xfce32780530586 0x12ec27589b90f85) (w 0x209c5de832f0952 0xfce411805307e6 0x141c2a589bf18f1 0xfcc40e83971a96)) (q (w 0xc1441483290fd2 0x4fc193832519a6 0x20b4415864f1032 0x11142fd43978656) (w 0x209c2c282c307e7 0x291a1fcc96f0c5a 0x315c68644058586 0x20b42dc8405104e))))) (q (q (q (q (w 0x12ec17686b0880b 0x1e144ae83f90952 0x2a1c50484050c76 0x193c1cb801713a6) (w 0x4fc411882b1032 0x208412982f9160a 0x334c182832b105a 0xfe2129c327064a)) (q (w 0x1e3c4ae860b0926 0x101431d877f0f0a 0x206441489d31412 0x2c32176c82d0c9e) (w 0x32344b985b10efe 0xbb400b439780a6 0x208c415864f072e 0x334c4168b05027e))) (q (q (w 0xcac1658327064a 0xe52129c253063a 0xbb61ea8b5b06be 0xd4c2ad823b0309) (w 0x12dc316418583ce 0xe5e3278a7512ce 0x18442c38c350c75 0xb521fcc5bb0ca2)) (q (w 0x290463c42d58616 0x58c5d684e8880b 0x45408b87c688cf 0x3400887c68ae3) (w 0x173e3ed80070fb6 0x4400680070e61 0x1c0fb45d19226 0x1c41f45d38022)))) (q (q (q (w 0x192e4678011001a 0x19ce00c802110cd 0x26a4342c13b0ff1 0x8c44d5469f832e) (w 0x222a118c0210496 0x226c44a888d0e66 0x92c59c46a5912e 0xf0c47846b98042)) (q (w 0x5343424701919a 0x1cae60f8ccc8d0b 0xb9a399c08111ad 0x13cc42347378cae) (w 0x44003872113c6 0x1c4f1473b801a 0x5239ec00d0022 0x1c3a0c7210382))) (q (q (w 0x1e723a3c00d0022 0x25f23a8c1c1037e 0x5343f4475f8cae 0x40c4454761828e) (w 0x26a23b3c7cb1022 0x1dce0108289133e 0x1cf23c5c00d0029 0x1c375473d9206)) (q (w 0x1e36488800d0022 0x1dca3edc011197d 0x1b94369477380fa 0x112622485fa8dcb) (w 0x20be01086510c99 0x233241fc02117ed 0x2d8c62e484f8116 0x219e387858890ab)))))) (q (q (q (q (q (w 0x2492434c34700a5 0x102420383870786 0x233e2dd8d2890eb 0x1fce3fe87f316f9) (w 0x65a31bc63709ad 0x256e0a6894580fa 0x1dca4b4c1d50351 0x1f440c47738496)) (q (w 0x140c27f8ba492d7 0x25b60398d2a8a07 0x39a4bfcb2b0b4d 0x22c0cb498787aa) (w 0x49e0a881269317 0x12524cfc1bf00f5 0x52c32e49a5837e 0x172634d85c89363))) (q (q (w 0x20ba34dc13b0fed 0x1b4a4bfc5bb12fe 0x1e642fc47058e0a 0x169c565863a9373) (w 0x28241ea89d2937b 0x156c28f844c937f 0x147e6158b7d0abe 0x1fdc283842b05cd)) (q (w 0x275619b8a3693a3 0xd4c19b830b146d 0x1ac24ebc1d90666 0x28da4eec1e716fa) (w 0x275c19982b1055a 0xddc2888c9c93af 0x275619989d493eb 0x8418b89db0335)))) (q (q (q (w 0x10ec28382e6940b 0x286e328801711be 0x289e1db83b10bf5 0x4b4095802715d5) (w 0x1752013c2e905d6 0x13cc5544a2b875e 0x5c28989d29477 0x5c6a18978947b)) (q (w 0x1574263844c948f 0x117420b4a5b8ab6 0x7345ec445d929a 0x29e634b8c0a929b) (w 0x1652540c339146d 0x160e2bf85830736 0x17e455383fb06f9 0x32e06585fc87f7))) (q (q (w 0x26c22cac2c70891 0x92c3ab41498292 0xcd454049b18042 0x21c04186669503) (w 0x2a4e2e685f8950b 0x2a560e984530ab9 0xfea267c1e9099d 0x1d5465643fb8912)) (q (w 0x2ad604088c8953f 0xc4a55dc9ef0ab5 0x15844bf4acb8496 0x159e2b3829492ff) (w 0x6aa575c29d1911 0x1adc01089ab00e6 0x2e7459e85aa95db 0x343c5de4b018ac2))))) (q (q (q (q (w 0x22c4d44b17865e 0x2c960108972963b 0x2cda599cb3d1a51 0x73c4fb4b358786) (w 0x7960f28a5a93ef 0x92c4d58745062d 0x81c01382f88e8b 0x9ac0374a5b85ca)) (q (w 0x3f408083ef009a 0x2e0c0bc83170c7e 0x265c34586751452 0x4ec010872f0e4a) (w 0x1be18289d4809b 0x1bc1a982c113a9 0x5e61828a8080df 0x5e41a982c11501))) (q (q (w 0x2014308880882f3 0x12cc21588d884d7 0x129a1f7c54b0a9a 0x6259bc35706b6) (w 0x1cc109827f0532 0x10dc281427f853a 0x24ea281c54b0a9e 0x29414d4b398876)) (q (w 0x152c25987bc8537 0x2f5c5ac43ef87de 0x2dbc5ac4b47900e 0xfbc5a385071282) (w 0x1eac21487b887df 0x126c2044b4799d2 0x26744be8aa50dfa 0x137626e8ccc96b3)))) (q (q (q (w 0x2d725bbc46518b9 0x10ec1734b5d827a 0x10ec259893896f7 0x1a25bfc54d0a96) (w 0x1c2a5c9c5071342 0x13c44584b9789e2 0x1df63be88ca9163 0x2eb6081808b0331)) (q (w 0xace159821b0531 0x174e108800d0ba5 0x13525ddc3191749 0x355a5e0c71b092e) (w 0x11ac23d83e3010e 0x265c26a84d717f6 0x1b4c5b48a5d073a 0x4f42798b9d05ce))) (q (q (w 0x1ee42e687b687c7 0x201c1f1893c88d7 0x11ee460891d10be 0x2da44ce8bc11885) (w 0x2d762798b5c9783 0x2e923edc91b0fb5 0x13c43d74bc39942 0x4f447c4bc58f7e)) (q (w 0x14045d24bc79006 0x84c14645058a0a 0x2f060a68bc09793 0x1c125ecca571a31) (w 0x15ac3164be38496 0xf8c475456f8ade 0x238442088dd0fee 0x443c54bf19146)))))))) (q (q (q (q (q (q (q (w 0x14bc273478b800e 0xd8c1b7836106da 0x2fde2798bc089cf 0x23f44a084f11781) (w 0x2fe651789329783 0x24aa612c9670bdd 0x12cc5624c2b9a32 0x1c82562c8d711b2)) (q (w 0x30c600680070022 0x1c0a0d2c1510349 0x30d600680070022 0x311649a84f111ed) (w 0x19243068ac30635 0x312613c85f69587 0x11946ac818d09a9 0x205c5a98822831b))) (q (q (w 0x65c5ac8cb4989b 0x78c5a68b47189a 0x1b4c4cb81af03b2 0x24925acc64d0df6) (w 0x65a38ac8d30e2a 0x31660da8c4d8276 0x27463d689d111dd 0x31ae1e1813d180d)) (q (w 0x1ed2636c4b312f1 0x256c3db4c738102 0x316263ac897104a 0x234c41288010116) (w 0x6d434f4c59912e 0x232c40d87f90116 0x34643db4c89911a 0x34643d34c8d924a)))) (q (q (q (w 0xcd40c84c91912a 0x6ec3cf4c978672 0xcd411c4c9d836a 0x68c4134c9f8672) (w 0x20ac09d87748347 0x3222651c89d100e 0x26ac4694c8997f6 0x92c4974ca59112)) (q (w 0xa943df4ca79132 0x81c10582c89967 0x11be0f1846e8417 0x303664e8c0d0f41) (w 0x32f6444808b1021 0x1eaa647cc8f1131 0x3da3d5c8d5054a 0x15d42e94cbf8086))) (q (q (w 0x6d45c14cc1883e 0x1a7c64487f09987 0x33160d987fa9913 0xa943d3813b0f3d) (w 0x1a6c4454cd1996e 0xe7c32889ca8d37 0x242446f890f120a 0xf6c01d49cb919a)) (q (w 0x4ec3824cd586c2 0x31d663a88f699b3 0x1ffc66fc5611a51 0x32fe65f801899cb) (w 0x440068007108d 0x33d621d897c99d3 0x22543ff8bf711e9 0x6e40da87c097ef))))) (q (q (q (q (w 0x1f0c0df87e89a07 0x245c61a4d079a06 0x343665a8c42986b 0x262e464869b1315) (w 0x34465288387124d 0x33a2644c8691911 0x130c3ce48f391e6 0x15346a2842b0f7a)) (q (w 0x1a040914ce98a96 0x1ecc3c54123932e 0x1f040e1879e9a47 0x6fc61847518ea2) (w 0x130c4a04d278b9e 0x32d45b04d2d8fce 0x141c4034d498fa2 0x1fd428388da9aab))) (q (q (w 0x357e03e81989aaf 0x358649d85071005 0x358e15d82c71869 0x357a6aacd551281) (w 0x1f43ce4d5f8206 0x20626b3c19716c2 0x139a4a2c7ad128a 0x3642fc44e79416)) (q (w 0x35ae0ee83529ad3 0x1f9c4778c331011 0x351421489589adb 0x15362a2854b0a9a) (w 0x35160dd81c30f85 0x24ca4e6c3051399 0x8563de8939042a 0x154649c85511265)))) (q (q (q (w 0x35be46580810f5d 0x35c63e881bf0fe9 0x200a6b9cb670fb5 0x1ff26bac7e1037e) (w 0x349e69385cf037e 0x135c4658d6f080d 0x1ef461588ec9afb 0x21d43d18c729857)) (q (w 0x162c31e47a3991a 0x2d1a639c8ef11da 0x1f6a646c2bb057a 0x360619b8d7f8666) (w 0x1e4c6218a151881 0x28544d14c418206 0x1b9a4d1c793154a 0x36166048d8387aa))) (q (q (w 0x17d26c3c1031345 0x2c363168585161a 0x18b26c4c1dd1659 0x1e4c4ae87910bca) (w 0x22c5c78a509b17 0x268a6c6c1b911b6 0x361a4d1c97d083a 0xccc4794d87883a)) (q (w 0xa942b44d8f866e 0x13c45e28c4511f2 0x32c468645698c6a 0x13ac6204c4590d2) (w 0x12d40dc8b691883 0x36462e683829a1b 0x34326c9c339160a 0x285c4fe4d0d90d2)))))) (q (q (q (q (q (w 0x222446588d71ab2 0x6e44348d0d1962 0x9a24fec103096a 0xf543738a179622) (w 0x21a44d189fc9b2b 0x27f608184b50372 0x32c425a877d1b19 0xd9a3bec1030372)) (q (w 0x2144459892909e2 0x24da1b3c8f5125a 0x2e5e49d88f9172e 0x21a468689a30ef9) (w 0xcac08184b50372 0x10745ad44b593fa 0x6540458cb48efb 0x10a44be41958332))) (q (q (w 0x10ec152896293fb 0x774037496380fa 0xb046b58a0e80df 0x2f142b48b389963) (w 0x31d22b4c54f0a96 0x4ec4c14b3990d2 0x35cc11c49838a0e 0x21a40ca4c7590ca)) (q (w 0x328e6518932832b 0x1eb4686c07d1549 0x235c21587ba9ad7 0x22644d488f89ae7) (w 0x153c5e2843b00fa 0x25ee34b897b0a96 0x23a4472858b1779 0x2f164768d431353)))) (q (q (q (w 0x363649d8b67126d 0x365e135896f0ffd 0x366644f824b1269 0x10743b7877f1619) (w 0x2f14308897d12e6 0x23ac47788ed1a86 0x6e408d88690a8a 0x25fc49c4d9b896a)) (q (w 0x24f4495893317f2 0x337a4bfc89d1282 0x1eec3df87a70b76 0x23b26cec7b70f72) (w 0x363449c4d9f8986 0x1ee4685896e9b1b 0x152a6d0c7bd130a 0x24c44028507061e))) (q (q (w 0x4ec18b430f927e 0x368e44e8bf9100e 0x2e42568c97315a1 0x169c2dc897506e6) (w 0x15842758b3d083a 0x2da45ce897d0496 0xcac6c8888b11ce 0x2c1419c88e311ca)) (q (w 0x6e4434827b11d6 0x15146a18d9b096a 0x161c5684da58236 0x226467f87a69b4f) (w 0x232267fc89d112a 0xb6a6d4c8e913fa 0x27f461a4dab866a 0x21a46d449fd8c96))))) (q (q (q (q (w 0x369425a81b91b3e 0x85c280838e9b5b 0x1bc2bf857d0fee 0x10bc69487ad0bca) (w 0x10d459e87390876 0x1e4c4be8b690ac2 0x23a444588e7173a 0xe3e47088eb11ca)) (q (w 0x2fc2217cd051119 0x1eb4373806f07aa 0x25f420e843b1812 0x2c140dc88e9071e) (w 0x36b46cf83ff04f6 0xcac6d284b510d2 0x3594367406f9b36 0x12d618286c8871f))) (q (q (w 0x32c43644d6598de 0x20a456f8b0c9b37 0x25cc20e876f0efe 0x130c41688690ebe) (w 0x1e82586c06f1056 0x2c346838d451aca 0x142586c06f0236 0xbf421a84ff0efe)) (q (w 0x1d7c5b4897305fe 0x202c4098adf16ce 0x20a441584c3105a 0x366a028c82710d2) (w 0x362c2a444b5896a 0x1e8227fc99d1392 0x1446838d45096a 0x146037811b161a)))) (q (q (q (w 0x334a25ac33b1a0d 0x17e2586c339165e 0x34a42dc8b0d0586 0x9ec6c98825152e) (w 0x17aa586c8231022 0x1b840ff82a11676 0x183c309861505fe 0x161c5de843515a2)) (q (w 0x13ac1f58b0d104e 0x204c3af8b69083a 0x130c028881f1016 0x2e7459e89730eaa) (w 0x20ac41188691052 0x14408d84b500de 0x30d2028c06f04a6 0x1dd2037c333066e))) (q (q (w 0x1bc65b8803071e 0xa8649d8899125e 0xe3e19983370ba1 0x32c42e783331a0d) (w 0x6bc1a982730f3a 0x1ecc199878a896b 0x31123c5c1bb193a 0x2512622c8691346)) (q (w 0x3222683c8690d36 0xccc2e74c89969a 0x64466083829a8b 0x17b2660c333066e) (w 0x287c6514c25984a 0x2dec3de4a1f90d2 0x2c4a5bdc9391aaa 0x308c2814b138b0e))))))) (q (q (q (q (q (q (w 0x65c0a587d31a86 0x25cc4ce87230d2a 0x1f9c3ce81bb00fa 0x1f643e287cd0f96) (w 0x52e02888690a8a 0x264a281c0330445 0x4941c189938b72 0xd4c19b82c310ca)) (q (w 0x308e13d81d90666 0x2aac6838d8507dd 0x2da43918695083a 0x9ec4b9899d12fa) (w 0x359660688690a8a 0x1ef4403807d1899 0x21a468384b3113a 0x359434b8c4d981a))) (q (q (w 0x2d32611c8691846 0x97c02f828904d2 0xcdc14e8157048a 0x9ec43481d906a6) (w 0x25ec62b83ee9acb 0x35946068d07189a 0x1b4c39186950d6e 0x2c146118973133a)) (q (w 0x35120a5c8690296 0x1f024bdcd891962 0x308e6a18b690a0e 0x15143f384b512f6) (w 0x1c1225ac0af10d2 0x9a40458cbd196a 0x97c02f86b70512 0xaec0ab86d3048a)))) (q (q (q (w 0x11bc1a98cc1053a 0x2c1425a81e317ce 0x144434827b0296 0x24944b187b480bf) (w 0x52e4938895125a 0x1edc3dc85bb0bd5 0x260c3ff44b58f7e 0x249c44a892d124a)) (q (w 0x25ee2dd8d0892c7 0x24a449286111909 0x21724c1c927125a 0xb7c1f385c308c6) (w 0x34a404486090c5a 0x15843088b671602 0x350c3f187e50496 0x1f9c3ef87dd0fa6))) (q (q (w 0x1dbc3e287cd0f96 0x2e745708b3d12e6 0x2d340c789a29963 0x12cc12589ab0e0a) (w 0x27541c782e10f16 0x21a436986b70472 0x329c144478b866e 0x52c25a807d1626)) (q (w 0x9ec3c582c312fe 0x1b4c35b89730eaa 0x260a0a5c29d10d2 0xb8443288cf0ac2) (w 0x358c4bf87db071e 0xcdc0a58c6f17ce 0x9ec0ec833306a6 0x2e7459e89730efe))))) (q (q (q (q (w 0x37417c414b90d2 0xecc1db8b8b025e 0x15cc41c83730752 0x32dc0cb40dd9836) (w 0x258c6d0807d1626 0x2aac2738b8501ba 0x2da41f780fb083a 0x341c6268c450ebe)) (q (w 0x1d54391827b181a 0x267434a89730ede 0x144658814b143e 0x37602f854510d2) (w 0x141c44f8d9919b1 0x1dbc5b482a11b2e 0x200a150c86912e6 0x1dbc15081b51b2e))) (q (q (w 0x23ba150c86912e6 0x12cc3fb8c730a0e 0x11bc5f382a1071f 0x32c40a58a1f01ba) (w 0x151402f89730efe 0xd4a02fc05110d2 0x3760ec83331a9a 0x3744138d4b1779)) (q (w 0x1443e1882b15be 0x17c41188691052 0x141c197882a81bb 0x20b441480dd0fd2) (w 0x291a02fc86900be 0x184417d88690a8a 0xc1c3f287e70fc6 0xcec02fc05f00a2)))) (q (q (q (w 0x52e5f187de81bb 0x9a61ea82690dcd 0x22c3e88b050296 0x1f5434a819700e6) (w 0x9ec3f183e3133a 0x1f343e287d910d2 0x3743e0813b1a06 0x52e02887cb0f86)) (q (w 0x30c2150c2a5093d 0x1ff419a83b78582 0x6d464e8353165a 0x78c0bc43e3835e) (w 0x22c13488d889cf 0x267434a819700e6 0x201c23d813b11fa 0x2c1443480dd113a))) (q (q (w 0x78c3de447b84f6 0x368a3c5c07d0ebf 0x9ec23d86d30cea 0x27f223dc0dd10d2) (w 0x2d1c64683350582 0x12cc5ac897d06a6 0x21a44ce86951316 0x25244a386d892c7)) (q (w 0x10d4041858708fe 0x266c34f8bf712de 0x41c60486e707aa 0x268c20e83eb0212) (w 0x12cc5b4897d0ade 0x267434a89730ede 0x11fe13d87930e72 0x2232273c4e71a0d)))))) (q (q (q (q (q (w 0x25f4682841d1b0a 0x139c259847f16d2 0x15144ce869512c6 0x364c13d8b0510d2) (w 0xc1c06e805f04f6 0x1b1a23fc47b0296 0x4d455189638ac2 0x2d346448d73032e)) (q (w 0x20024c5c86918b2 0x2a8c09d880512c6 0x92c5814a1f826a 0x1edc3da87bb0776) (w 0x1ede039807d082e 0x1edc34f8a1f032d 0x10dc5e147b790d2 0x1fc43d3850100fa))) (q (q (w 0x262c3db8833110a 0xfac20e84eb10d2 0xb8450f8be287d7 0xce419a873b0ba2) (w 0x13ac50983eb17ce 0x12cc5b4897d0ade 0x1a5459e8ae109ce 0x25cc4ce8b9d0ede)) (q (w 0x21a42a2847b08fe 0xf8c0a580dd00be 0x52c18380dd00be 0x13ac20e8b0c87c7) (w 0x2cf46a58b6912fa 0xf8c434805f173a 0xce419a834487d7 0x20aa1a2c1e306a6)))) (q (q (q (w 0x209c4b987551626 0x1e8460683eb1046 0x52c18383e3068a 0x17e434805f01ba) (w 0x2da206ec0510fc9 0x10c45e1414b9ac2 0xc9c03c434580fa 0xd143de8be7064a)) (q (w 0xe7434a88ed0956 0x201c5b482e7133a 0x217c48e891f1aaa 0x17c43483291182) (w 0xca4403407981ba 0x1e602f8079036a 0x308c06ec32900bd 0x1443f388690a8a))) (q (q (w 0x14406e8d0280a3 0x1cc4283874280a3 0x278438186f10e42 0x2d3425989a281bb) (w 0xb9e4348aa51ad6 0x1c8c1f789d11191 0x7dc2db434592e6 0xf5463380e71766)) (q (w 0x13ac555841d1422 0xe762a28b6912fa 0x23bc1ea8bab1611 0x12cc5f887f70b16) (w 0x25cc3bf8345073a 0xf8e3fe8c30873b 0x28dc2598b690a0e 0x21a4193832510ca))))) (q (q (q (q (w 0xfae03c805f0652 0x25f46d0843b1ac1 0x10c64b9876f16d2 0x23a43fb8a1b11dd) (w 0x151421884b30f5a 0x1844259851a88f7 0x24a43ff87b511ca 0x2034272447f925a)) (q (w 0x25f42758aab083a 0xc7c1c7854516d2 0x2b5c11b859705f2 0xd141ce877f01f6) (w 0xca4434897305ce 0x81403c8b0500be 0xfac1618be70412 0x13a2173c051060e))) (q (q (w 0x1c8a1c7c4e51402 0x1efc1f788db17b2 0x16dc190838e873b 0xe74496438f87aa) (w 0xf4c0e48c7e87df 0xb9c23d41c986ee 0x21a419483eb17ce 0x1e6028807900be)) (q (w 0x17c03c83291819 0xc9419383b685cf 0xca41dbc7fd06a6 0x6bc17381b507d7) (w 0x17c028830700f2 0x10ec5d9801480a3 0xcac0284079883a 0x14602f825300be)))) (q (q (q (w 0x15145558d4316d1 0xe0c010899280bf 0xb0c1708865024a 0x71c1998353066e) (w 0x360a173cb0504f6 0x9ec02f834515ea 0xe0a255c751160a 0x184403d44e78b72)) (q (w 0x1fc444d889d0a03 0x12ac39dc021113e 0x15146a182e70ea2 0x141c5eb42e780a2) (w 0x2da44be87b796de 0x34b42838cf88ffb 0x1c8c3a887fd19d2 0x1cc4d5498b92e6))) (q (q (w 0x1b4c6c786b715f2 0x4942e880211162 0xa7416182e110ca 0x71c1998353066e) (w 0x24b4580893e9163 0x141c1dd8d99126a 0x18b41b9826b18fe 0x2e1460d85850b3a)) (q (w 0x2b342758d55083a 0x17c5b4897d0ede 0x15146a189731316 0x283c39d805f8ea2) (w 0xb9c6a188b10ea2 0x3402173c0510a8a 0x10ec401473b8b76 0x10645a348b18f3e))))))))) (q (q (q (q (q (q (q (q (w 0x32444444993883a 0x33d449d49d19116 0xa9439d4a018f7e 0x1e9c44b8899113a) (w 0x2c8c12f473b8f96 0x1c0c5a088d484bf 0x12d45898d1906fe 0x28a450a8983094a)) (q (w 0x2e743c9875b0df6 0x15146a18bc50c9a 0x227a50dc27b12fe 0x107c50d80210e76) (w 0xbe407d811704be 0xcdc14e8b050466 0xccc1a98c3f05b6 0x14413d81c709de))) (q (q (w 0x2c4c3ce473b85ce 0x255c4ac875b0986 0x1514218864d16f6 0x1cec3a882e712af) (w 0x845c9889c92b3 0x1e9c3f8889b1132 0x24ea50dc021113e 0x22c2150c7bf0542)) (q (w 0x256250fc97d0a0e 0xb9e173873b1436 0xa8239dca1f16d1 0x16a2150c93b188e) (w 0x23455f4959811a 0x287e08b8bce9437 0x350c37586111779 0x1c0c4f080210e5a)))) (q (q (q (w 0x13bc09386f1106a 0x74450f854518de 0xcba55fc05105ce 0x1c8439680210a0e) (w 0x2b36378883513c2 0x222c3f8865f1119 0x35d429a8d7095af 0x2b5c44d4b0d96d2)) (q (w 0x4d45868021113e 0x286c0d48aab15e6 0x454566808d12b2 0x107c172897f05f2) (w 0xaec163834104be 0x2c141a98d430446 0x74450f8abf141e 0x1442a2827b05ce))) (q (q (w 0xbe40158b9a85cf 0x13bc199835305b6 0x286e0e681110356 0x286c1a98a5b13c9) (w 0x2b324f2c111039a 0x286c50782230686 0x6ac02e89e5021e 0xb9c0e68111034e)) (q (w 0x1f2a173c05104f6 0x2cd43fa434399fe 0x255a3fcc7f91002 0xaf462449578ea2) (w 0x3241d880489437 0x845684049818e 0x1c0c1d8c587018f 0x2afe375872d106a))))) (q (q (q (q (w 0x20d44f0802116cd 0x13a56bc6f10e5a 0x226c44e87f10c22 0x2c8e01087cb113e) (w 0x31d202fc4ab00bd 0x12ae19b82e10042 0x49401084c312f1 0xcdc2e782e10472)) (q (w 0xc14183830305f6 0x17c02844c385ce 0x130c3a88b23060a 0x17e17382fb060e) (w 0xd0c01084ab12ad 0xbec2a28d4300be 0xb9c18283070606 0x8467b8b2280bf))) (q (q (w 0x13bc0938ad68687 0x332c56744c3943e 0x15141638d430986 0xb9c182830705f6) (w 0x130e028805f03a2 0x2c32255cd430955 0x57c0d58aab012e 0xd0c0e88115162a)) (q (w 0xc1402f84c30956 0x350c17d80510606 0x130e17383070a8a 0x16c02482bb18e9) (w 0x130c566808d0352 0xd0c0e88a1f1a86 0xc0c182805f0956 0xbec183854500a2)))) (q (q (q (w 0x1c2c423405f85ce 0x45407d86f1192a 0x1ef404088d885cf 0x130e39987ba8957) (w 0x130c3858ab50f59 0x49402c47339ade 0x232a02cc5cf0472 0x235c3e8883d019e)) (q (w 0x2cdc544838711a6 0x23223e8cbcd094a 0x1fdc47388dd15ce 0x1c1c39987d10f5a) (w 0x152c391878f0e26 0x15c608885708e67 0xc5241ec2c11ac5 0x8418b43158042))) (q (q (w 0xc6e010831a862f 0xd22189c0210625 0x8441d43498042 0x211e01089aa9077) (w 0x2d4a1c5c9110715 0x27dc00b49578a7e 0x27de2988a3a9357 0x49a29bc5371985)) (q (w 0xdb45c24127838a 0xdb61b689fe838b 0x351a4d9c02b1365 0xc2c0c249ff86d6) (w 0x28ee3298b08830b 0x9a2f5c6550bd5 0x843a24027840e 0x2a2632a8b128e8b)))))) (q (q (q (q (q (w 0x60a0fac48103e9 0x6fc027418381ca 0x1a7e010869e809f 0x19aa31bc0210c6d) (w 0xd1c4ad466b8386 0x17262b685c892b7 0x147a174c2e914b5 0x14fc5d641d783ae)) (q (w 0x296e0d98c6a8a3f 0xfaa55accd10345 0x845d343eb83c6 0x127e32c849e959b) (w 0x2d7232cc53910e9 0x8438248758a62 0x14ce2998b7e8e0b 0x180a298c5310e15))) (q (q (w 0x15841fc46038042 0x150e2a18a7887f3 0x48a385c5411941 0x14e40c64123836e) (w 0x14e63278c24831b 0x33a076c1bd01d9 0x75457d40cf8042 0xdd61ba89fe94f3)) (q (w 0x2b2a29dc53b1a49 0x14f44ad49ff8042 0x147e1a3851e8a7b 0xfea45ac6511169) (w 0x6d443a43fb983e 0x72623681c890eb 0x1cca05dc6550175 0x149c4f0446d9556)))) (q (q (q (w 0x1bc439080150e5a 0x1ff45f7846c8a4f 0x149c12e80670836 0xc9460f85d30756) (w 0xbdc17a8323069e 0x7440e381af061a 0x3ec0e685451a86 0x45408b819d0342)) (q (w 0xbcc02f832700a2 0x1edc52c8d5688db 0x13ac27283bb07aa 0x31cc31f83ee8e67) (w 0x1ede61588d887df 0x101a4adcac511b5 0x256c2c54a598856 0x1edc3168d0b14b2))) (q (q (w 0xc742c285b70776 0xac00382f90486 0xe3c60f80ad0046 0xc9c588834f064a) (w 0x1c8c52b8b050392 0x1ccc2a5872712ba 0x59423681ad00e6 0x350c0d781c703a2)) (q (w 0x7342a2827b00be 0x10ac4ab473380a2 0x18b42c58d0b12b6 0x256e0308bee8857) (w 0x11d41bb8ad5161d 0x256c0fc80a316be 0x984191834f05b2 0x5940d686ad0e66))))) (q (q (q (q (w 0x1440e8827b0a8a 0x1cce02f832708da 0xae4d7802b05f1 0x5ea4d7cbd5015a) (w 0x1b2c332806d01de 0x41426983850cba 0x18642328159028a 0x218c4908ccf053e)) (q (w 0x23144a088ff1012 0x18fc49f87bf0fce 0x17dc3cc85b908f2 0x8dc12282870bf6) (w 0x89417c83230426 0x33400882d916d2 0x28c1b385270026 0x2c4460f89af07fe))) (q (q (w 0x1adc582827b0b3e 0x1c4c383872f0d16 0x152c3928a290e46 0x6b403985451556) (w 0x23ec3d188d680db 0x17f431e8611083a 0x10ac2dc839d0b0a 0x295c3db83ef08fe)) (q (w 0x31cc393895d0e46 0x2aac2a587251452 0x27429340ef8a8a 0xc8c16c80ef0146) (w 0xc94639806d04c2 0x7440d68073069e 0x1c94514832708da 0x71c3998aab0a96)))) (q (q (q (w 0x9ec02f8d43035e 0x1b602881cd0a8a 0xbe460f821f000d 0xc7c1a783250a4e) (w 0x15146a181d1038e 0x584193846d039a 0x17c028806d02ba 0x3be1b9845a80db)) (q (w 0x1ea036c34d00d9 0x146c4b987b30e8e 0x141c63c84b30efe 0x8e409283e3146e) (w 0xb0c16388650fb6 0xc9c1a98329064a 0xf8c6938cb882f7 0x18c43bc89c90652))) (q (q (w 0x219411c81251a86 0xbec1828303060e 0x1b4193854502f6 0x16ec51d406d80be) (w 0x30d4432812507c6 0x4540fb417b8ba2 0x2dc4b74261822e 0x6b205bc8d511a2)) (q (w 0x19e412e82610056 0x1b4177827b160a 0x24da015c05100be 0x103c63187bb054a) (w 0x31cc31f85b90b5e 0x1c9435b8a29050e 0x152c578872f0e46 0xbe455582130862))))))) (q (q (q (q (q (q (w 0x7dc05682d918ae 0x9840d680730056 0xbbc33c824504ba 0x9ec02f8b05038e) (w 0x7346a1806d0542 0x1440e881af0a8a 0x18fc4bd81fa8057 0x15420fbc2150c7a)) (q (w 0x368210ac7bd0876 0x161c49242878876 0x85414389df0bde 0x1c9451481f6842b) (w 0x15145558569063f 0x19c5f743678542 0x45417a83231582 0x7346a1802b06ce))) (q (q (w 0x71c0e8827b0a8a 0x17c03681af00a2 0x120c1bb8c38873b 0x7e40518b5f08ea) (w 0x1ab44ad8ac10646 0x2c3b180ac87df 0xe740d683ef000a 0x71c0d7802b06ce)) (q (w 0x9ec02f806d03a2 0x151402881cd1a86 0x152c18f82a08057 0x7440d7831f9a86) (w 0xac0b28aab039a 0x151402881c700be 0xc8420f436780da 0xd9c1cecb05064e)))) (q (q (q (w 0xae02f806d0056 0xc7e2a28aab063d 0xa943dd89a10f79 0x2574394875b042a) (w 0xaa10ac2a10e4e 0x564451402b869a 0x19da1abc357117a 0x1f8449c88e903f6)) (q (w 0x31cc085893e86cf 0x2bc43838a2903ee 0x10c42b487230e4a 0x69c07d81111a86) (w 0xc7a085c5451556 0x7dc150431f80da 0x15a43928a2900da 0x7de2a28aab00da))) (q (q (w 0x8c39684b31385 0x6ac0fb84a90262 0x5840ae831f0222 0x1b402f80510216) (w 0x2c541f7410b8056 0x2ba20fbc1650352 0x6ac0b087410046 0x1d440888a3f034e)) (q (w 0x9ec19481f70216 0x42e015805f00a2 0x2340888d4305cd 0x287c2a281a9034e) (w 0x184466787908543 0x270c4f086f10b76 0x292439687310e06 0xa8409a816102ba))))) (q (q (q (q (w 0x6fc390431f943e 0x69c58a808d0ae2 0x30521f7ca1f0352 0x270c37880dd08ca) (w 0x5840ae8a490e5a 0x2aac18f83ef026a 0x287c2a2832903ee 0x17c028827b0216)) (q (w 0x24fa06ec02b00da 0x2bc42dc85310c7e 0x28a41a285b518e6 0x1c9404e825d00c2) (w 0x4446a1854b05ce 0x6a40d3802901f6 0x1cea085c5451556 0x270c4f086f1199e))) (q (q (w 0x58409a8a490e5a 0xe7408541f782ba 0x144036802b01ba 0x12cc0fb40dd80be) (w 0x5740b0872d1386 0xfe01f8c3e83ef 0x256c13081f90645 0x6a40d38b150052)) (q (w 0x1d02173c1650d5a 0x28fc0d38161007e 0x9ec06e87510222 0xac173806d0652) (w 0x2da201fc05100be 0x270c37884b3199e 0x5840ae8a490e5a 0x37650f82a1026a)))) (q (q (q (w 0x1c5c4ae896f0dd5 0x12cc308846509aa 0x1c0c4e189e10de2 0x5840ae8a490e5a) (w 0x2aac06e83ef026a 0xb9c01f8a1f0a8a 0x1b402f80510652 0x8541b3403f8056)) (q (w 0x2aac2b4872712ba 0x350c17d87510862 0xc1c03683290a8a 0x17c01582e7007e) (w 0x6fc3e3421580a2 0xfbc0b0815d0e42 0xb9c2a28aab063e 0x14410a8329143e))) (q (q (w 0xc1c015806d00be 0x2bfc1be4161807e 0x16d42dc85d70bd2 0x1641dd820d04aa) (w 0xd9c011802d1afa 0x6ac5a384591316 0x1c4c3ad895d0922 0x2408b8b0714ae)) (q (w 0x1ca4393847701ea 0x4d40ae81f70e46 0x2aac294810b0a96 0xbec03683290ea2) (w 0xc1c6a184cb060a 0xfc18186210a8a 0x584028802b05ce 0xc9c693405980be)))))) (q (q (q (q (q (w 0xc142a28aab01ba 0xb9c01f83070606 0x144015805900be 0x23e2015c05f0652) (w 0x10ec63e403f8bd6 0x2da44be899b1162 0x17e195802a80b3 0x1f6c1f18cfd05c1)) (q (w 0x2002036c8f3146e 0x23da06ec80519ca 0x13cc47a88fb19be 0x161c24f40dd81ba) (w 0x22743d382a501eb 0x84085c899112a 0x1e9a0fbc05902c3 0x226444a889d1512))) (q (q (w 0x2da439480210eb6 0x177421142158a96 0x844be8b4713e2 0x85427584e30216) (w 0x27f401082e084ab 0x95612a81f68543 0x1c1c389878f019d 0x223421785ff0e46)) (q (w 0x226c419889d0f96 0x225c4458885112a 0x33e2a28d430042 0x10742fc85b901b9) (w 0x2e744be842f167a 0x15146a180cf16d2 0x145c32189b8819f 0x2adc3c789d10d8e)))) (q (q (q (w 0x22542b086ad14ae 0x128c68e860c81bb 0x1d243198a151566 0x17ec35f85a50b0a) (w 0x14141dd845f0b72 0x10dc27284e30bf2 0x152c2a784eb083a 0x158406e87230ede)) (q (w 0x224444e87f10f4e 0x222c44288951136 0x239206ec209112e 0x128c47588e712c6) (w 0x11c416d82f901f6 0x17ec11b859706fa 0x107418884e308be 0x13ac50a8ab3167a))) (q (q (w 0x2da43c98b9d12fa 0x33c35680dd0042 0xce412a834f0412 0x15140e68d43066a) (w 0x6bc02881c703a2 0x1baa06ec02b00be 0x4400680070ac2 0x2acc59e8a130d8e)) (q (w 0x2da43c98b9d09d6 0xb843ed85d10042 0x6bc02f80dd00da 0x1440e68d43038e) (w 0xac19c83350a8a 0xc7e0108b6881bb 0xf541cecb4712f9 0x16418f84eb09ca))))) (q (q (q (q (w 0x9ec6c9810b0042 0x164c4f3431f8056 0x19ac13285bd0b22 0xb841528cf3093e) (w 0x224444e87a70f96 0x2264442889b1066 0x372211c021112e 0x6bc02f831f069a)) (q (w 0x7346a181d1038e 0xea06ec54500a2 0x13ac50882db0782 0x7dc10a816302be) (w 0xcc4c943c1840e 0x57c6d582f90446 0xf040b0805912fa 0x6bc02f802b04f6))) (q (q (w 0x7346a181d1038e 0x3740cf819d0a8a 0x33542db403380a2 0x2c1416d82f9043e) (w 0xd340194161840e 0x35043218a108067 0xbe411b821f16e6 0xb0c067815f05b6)) (q (w 0x7340e381af040e 0x364c02880dd033a 0x9ec02f802b0066 0x6bc19a806c8067) (w 0x15140e68d43038e 0xac19c805f00a2 0x284c00340cf8066 0xbe45b4822309d6)))) (q (q (q (w 0xcd417082db0042 0x350c0d780cf02be 0x3740ce8545039a 0xce402f827b00a2) (w 0xce1a680330056 0x17c0fb82c100d9 0xce419a83530676 0x5c2067c02b0066)) (q (w 0x6ac096805d01b6 0x12a46a18111034e 0xcc02f8545019e 0x33e01580510676) (w 0x13ac08b8a110075 0x8540b1815f0782 0xcec02f82c104aa 0xcc19c835300a2))) (q (q (w 0x1c12067c02b019e 0x25c12581a9026a 0x30fc15082e10ba2 0x9ec02f8051019e) (w 0xac0198339066a 0x350c0888486819f 0x36aa06ec3530952 0x4440d382f901b6)) (q (w 0x8cc11d87511486 0x67e1a9833b0582 0x4440108aed0da5 0x67c69382e10ba2) (w 0xce414e80dd019e 0x151419d8353066a 0x17c019802b00a2 0x10ec00a40cf84f6)))))))) (q (q (q (q (q (q (w 0x30d4008800d000e 0x25f427583391426 0xc6a0fbc42316d2 0x2cf469481350c02) (w 0x25f42f281a90cea 0x92c04b86d3173a 0xa840108c6d15a2 0xb8411c87db0ba2)) (q (w 0x7dc0bc8339186a 0x1d420bcc5451a86 0x49c55f41f78676 0x287c19c8d2709de) (w 0xc1c6a1817903ee 0x33c17d83050606 0x17c01580510a8a 0x45c0b040cf8066))) (q (q (w 0x164373815f19aa 0xc7c0858b0b0042 0xcec13d8b050582 0x9a2085c02b00a2) (w 0x325c150806d012e 0xce412f810b187e 0xd4c19d805f019e 0x9ec2a2805101ba)) (q (w 0x1b60158033066a 0x1cc16582a30515 0x1b4c0d5883f0d6e 0xfbc0108111026a) (w 0x67c61f82e11a4e 0xd4c19a829d00da 0x17c028827b0676 0x1b601583390066)))) (q (q (q (w 0x25f417988531309 0x33e17080210542 0x33c085c33b1a4d 0x350c0108ad10b0e) (w 0xc1c61a82e10472 0x1b417d83050606 0xac02885450672 0x211a036c03300be)) (q (w 0x1c1435b813518b6 0x1744010824b0da6 0xcd414e82c305c2 0x1baa067c33906a6) (w 0x3400385b919be 0x13ac50986450022 0x2e745b4860f167a 0x1f6c2e8802118da))) (q (q (w 0xbec1708239146e 0xc1c6a18303060a 0x1b413d8d93019e 0x144015805f0066) (w 0xc1c19c810b0a8a 0x364c06783050606 0x14413d803300da 0x211a015c05f0056)) (q (w 0xce47388e9054a 0x1466a1830701b9 0x18ea02fc2c11a75 0x28a4284862d12ce) (w 0x2e7419782fd12ba 0x18440108b670f26 0x23c45558c6280db 0x233420e890718ae))))) (q (q (q (q (w 0x17ac65685ef0b76 0x18b43b787770eb6 0x18445828955120a 0x24343d881c71216) (w 0x243c46f81cd1a6e 0x9ec0e889091286 0x2efa067c1d50056 0x37646688f10e02)) (q (w 0x256a085c51d0941 0x42c22f8b5f0016 0x297457085a082c3 0x1c04232874a82f3) (w 0x2fbc57988f11556 0x278c191824500ce 0x67408b811505ea 0x24142b088df0342))) (q (q (w 0x1cc53b40679216 0xbf417f80ff0242 0x18c42c4841b083a 0x1c241bf838d082a) (w 0xeec38087710cfa 0x119436881790216 0x22ac3fd88f11556 0x184446f89011092)) (q (w 0x42e4858561121e 0x2bd43b180a313c5 0x23341c3816082f3 0x42c0b28a4502f2) (w 0x6bc483856100ce 0x242c30888df0fae 0x278a033c905121e 0x45c08a82f51332)))) (q (q (q (w 0x15e4303410b833a 0x257455981618c5a 0x119426a8a610e2e 0x25740b0815882f3) (w 0x1dfc3c287070f1e 0x2aac0b0cc7908ca 0x2414487861111e2 0x25d45bc86f6833b)) (q (w 0xeec1b980ef0816 0x354c27184e90a5e 0x139437d8ba8833f 0x11d425084830e1a) (w 0xe1c002819f08be 0x2c441c788cd015a 0x59452281c900e6 0x71c033810b033a))) (q (q (w 0x34dc48181d10f62 0x242c30888df039a 0x2414582890d121e 0xe0c483406783aa) (w 0x21742dc82650b86 0x142c284862d0c76 0xcbc3b7877f05fa 0x223c0108b2516ce)) (q (w 0x1844582890500ce 0x71c3fd827b1216 0x21243eb890d1156 0x243c46f81cd1a6e) (w 0x19e067802b03aa 0xa7420e85850bf9 0xe1c42389570afa 0x16fc48340cf8102)))))) (q (q (q (q (w 0x1b8419c81ff0706 0x17bc2dc84330872 0x185430982ff0bd6 0x2c945de8ad10eaa) (w 0x2554195888f0042 0x7443d889091286 0x21243eb890d1156 0x237c0e68d371202)) (q (w 0x7544828b051216 0xe1433480948217 0xf1c07f81050112 0x23c42c4846502b2) (w 0x237c48088491156 0x1e4c50a890b0ac2 0x67e1a78a2a833b 0x110c51241c98c8a))) (q (q (w 0x2242c2845f0bea 0x6740e4860f0c5a 0xeec1f380cf119a 0x1bf42d38b010b72) (w 0x92c35b8739167a 0x2e744ce876f0ac2 0x2c9448386d30f26 0xcac4478d930042)) (q (w 0x9ec48589050216 0x1f5c48681d10f62 0x73469b88ad1206 0x19c01581d511be) (w 0x20c2348c5080cf 0x66425184a5010e 0x18b4081851f0b22 0x22ac69b87d7177a)))) (q (q (w 0x25cc3b78849121a 0x1e4c50a86d3132e 0x12b425b86e28107 0x24143858bbd0bd6) (w 0x1ec44a187fb00fa 0x265c04181e303b2 0x9ec4b986d30eaa 0x240442488ab035e)) (w 0x21e015890d0c22 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1835103),(12,95663820357678),(14,8301953677456122576942),(16,516155),(19,6678473543791827665040),(21,70375254507567),(23,96768768532615),(25,747788327911010132292324696078),(26,123705729695894),(27,842274296865013910),(28,693282995252667918627511648273),(29,873791246241448070),(30,1085481323139809415),(31,911196412506542171149054984240),(33,16174530623),(36,435805674616520401644369838214),(38,32245807291462555348314668855016078309596625838096),(39,309521584107469920160161439769),(40,8855446057365366104153),(41,10603716638),(42,85837127731335800146763787),(44,39881261825121890560614788444459614240),(47,11342708881),(51,725166959771762735),(52,106389641527147771350720529),(53,16616688715103144019930474951534026758),(54,1427417853996326543444152058703159640096743449),(55,131952670908528),(60,512568232405135836324976926801),(61,37783211944479808920223773),(65,20462717953511577184426626832530232938371184066591),(66,2535600816705940878192147867844633),(67,304919754071033983733147698177370426302495),(68,38689906390261073732845630),(71,34760011924705551143452694),(74,1010195646379969729036085166146),(77,911191876894927831685579644976),(88,8265127720761850642528),(91,113648325283765460423868494),(93,407816507271813973339533161295000989058997432497122033091269533769734),(98,9297857146967152361567),(99,38690090808160015501189176),(101,596758433233548811791408177292),(103,32704823770828254429652385815063218008570221420561),(105,916177787583101432530488442964),(106,1022418832051265708),(108,72845492303137862524829848),(110,37222805957337297256416767353769615374),(112,299616552525258933874517852185),(115,120960977551507),(118,386577386038278509654456906192164514570246),(119,1008923428546789520),(120,8892357587952331268290),(122,2454451367624149564053492215316497),(123,1135039062526509102),(124,1026923531190263976),(135,87421443252359),(145,71946372038738822674740844661039046670),(146,1135006073687965813),(147,87421711687819),(148,2028466290842674116885172300431366),(159,138549069258782),(161,5866762749257175728218),(164,117570471193471488694116358),(165,41875550031805708413145556999003947040),(171,9298240006267967250602),(172,12618090910408166268998),(173,990912328639144093),(176,21270183533375663024309815441009344599),(180,139098824589342),(181,837756402579759239),(182,981886983952629915),(183,8412728724089973891266),(188,174244678790001011511763133071718060056602),(189,7707939643711617656605253402067041),(193,828758000223346835),(194,123709555024025),(196,7158124917955404873866),(198,7018560508610361091499881717309471),(200,124806650757288),(202,47524079486250547640262190856686264342),(207,626470506366924345523415040161),(209,8855148803289835233310),(210,5866771764703841624203),(226,120410483581133),(229,139104395583661),(235,8412728714190879137937),(237,72846193360509895997669536),(239,2332702436106670082195404007612430),(242,8412728728487013326993),(246,2089335797133173826439968242941962),(250,8855450582408893153424),(252,873796743799586950),(253,1135039055613829232),(256,9335137992516986142927),(257,873797843311214726),(261,1080963428250927248),(264,107214464712872),(268,124826055505240290765250582),(270,35063092006408789468790858),(273,95668787273862),(276,14020102025499160502380),(277,7302553858654636807934968194465862),(280,32644945066125572801159182),(284,98967590600824),(288,15532703509397612847192),(294,316950432973853928304224698400),(295,10994736881380184383498),(297,12550651934),(299,72846488553454369823391887),(303,6862972516324592582815),(304,873792346625597578),(305,1053944578930204810),(307,123709823778973),(309,1134992876125462556),(310,14630510679),(312,981870489063325789),(314,15772237994),(318,8620303888645783627377463232553007),(319,423372453121941519),(321,1022577161913338461127598268463),(323,931007080724327424217991282769),(328,95668316872750),(333,932341341542989959),(336,326705303637966283191929257871357973823520),(341,119310971953354),(343,8892141388779454971934),(345,96218610016398),(351,13318999609771288756258),(354,139104060408025),(360,1378133375302656018),(361,1378164161628233746),(362,123706870669465),(363,1013429227063165089),(365,102266662445202),(368,837768498281513018),(371,120409073909919),(372,815239503753166992),(374,1058466322915647688),(375,1135039063264878779),(391,41875428337348086576982048854042673184),(392,139104395952333),(393,172627285393450),(394,172627285393434),(395,172627285327898),(396,123615100178952994481725446),(397,1414162721943142426),(407,4612231017210527318078),(408,299616552193190518950048956448),(414,15237433987234829746190),(415,6863017556718577172626),(417,76169189527162169223274552),(418,5111677298569826727285816853774368),(420,213859239837726),(427,188022595977283),(434,6899911033870343086110),(435,113648325283735774079877176),(436,14794739153262386675778),(438,129206576603341),(442,1085491218744606873),(449,8707921672960638042284),(453,98967926202470),(456,316950433158366410535554383914),(458,936862535504167106),(459,4192710258614144095408718211193115768867061794),(462,4868288379698638787930965489991712),(463,8265069165717538734161),(465,1026942225639629000),(466,68916852324294334302339214),(469,7342632900436203716742),(470,9335137988668561154249),(471,132506990485680),(472,316949224232528776009641058360),(474,65591900464948588764602508),(475,6899911033870208868380),(476,7651336297),(482,2028466291749516073564784185065478),(484,12175256455500821782538),(485,12175328513094859710474),(486,12175328519691929477130),(488,1085496717980852429),(494,8707921672962785788108),(495,1053955576194228362),(496,1053962173263995018),(497,810742502202245148),(498,14056981996249687916592),(500,4612194984015327526960),(501,842274295656882204),(505,1085495068646301872),(507,13023964328121953026096),(508,309521584070648513799190732847),(509,8892326058356624605360),(514,309521584070621487252885815338),(518,71031550036293416108949663),(520,264948790594866604011866636302),(527,9298240006267967209642),(536,41875550031810544706719825874408423456),(548,1085495067438088337),(550,8412728724089973784721),(558,72543814313632103021019278),(563,986403777853776011),(565,9335119933581074186256),(567,132503500431505),(569,14631469267),(570,14228807826),(573,41875550031810544706827913915135410208),(583,95668115595310),(586,37782916796574629567397917),(597,927820696128970767),(602,61149599567608196705190767746540240912),(609,927820695726317583),(615,123709823770769),(622,8412526041763293757582),(627,8670987630425534726253),(630,102816015515694),(631,87971601817747),(636,42041582015113887117391614792538095810),(639,21270183533375662950495818647985651774),(640,309521584070576445757107470365),(641,109413085282471),(642,123314123386407213708361757),(646,2028478672963555933725056765018140),(654,1544798451580813394),(657,8412728729037172129949),(659,5111553501543583685278091444994136),(661,106389641527148872540094481),(664,2596433184796295188168745448374294),(665,871582327928887973896339587089),(666,4169401060405654708286),(667,10551974491763392094230),(668,61147023406922231373257586619848196130),(669,12765628834750780792858),(670,86441553675605619815735313),(673,38688541092472550863355921),(678,7140002453969533068627279159722016),(689,299615645461932319828399562769),(690,828760199716397191),(691,8892393618396201476266),(695,1693423836756484184),(699,16443449524),(705,891425031574052344718489354278),(708,12618581872587074895894),(709,138546586230870),(710,101716503920686),(711,13355924648408021327914),(714,132506722099345),(716,2292167330180429690711001501270038),(717,100953017158786137765634127),(718,15638003880),(724,986376289995833483),(739,1634875391997780076),(740,277331515939561726010775109666),(741,4103505916690493054526937070523963172245274690),(743,810742502202212376),(744,1053941280395296874),(745,1026919682631098536),(746,9335079443522806939842),(750,1080994218401956012),(751,1135037413930541228),(752,1135039063399170220),(757,13577348635934797389872),(769,63145348290971402350547985950191345693),(779,309519165923762284773838659610),(780,103367622207080622914215958),(783,16443408564),(785,15637995688),(795,28413151371721600143802394),(800,130307833077937),(805,927840490828922958),(806,233105055793214),(812,100953939423923432374001678),(813,14905550244087023403104),(814,14351864145614343323654),(815,309521584070549423609587408922),(816,14499438098204019736582),(817,14647012050793696149510),(818,14315123789751604543522),(819,14942159955973048975366),(820,15089733908562725388294),(822,2535581007247903430780451618676762),(823,68917073748282960456048834),(824,8412728729038447247554),(825,102266259095598),(826,3547451),(831,3514641),(832,3547409),(834,981870484633411611),(836,3416349),(837,3547421),(838,115153652450311518537564174),(842,3514655),(843,157788509290558),(844,14499591230488700059682),(845,837755298369495067),(846,14499591248083033849922),(847,708167594684214036332414230542),(848,990912328437547147),(849,9335079418780842295464),(850,70730204065589858589425678),(851,163421989308510949497330810886),(854,14698438810),(855,32644945174231755805507610),(856,68917073739274111799541920),(857,3481903),(859,3547439),(860,3984978645767281827866),(866,3350841),(868,92369581219870),(873,237503102304318),(874,80273610948675),(875,132506990280809),(876,2028448957264014187361744988487686),(877,14647165200672710262850),(878,3285323),(879,2777395),(880,14942313105852063088706),(882,38689094494803559316799526),(883,8670987639222433071242),(884,711649014735487006),(885,80273610948710),(886,579422437386288075773136437442),(888,80273610948722),(890,76171219020326789786992841),(893,3481935),(894,3514703),(896,8265123242997524987979),(897,1080944184179867760),(898,576512433309696026),(899,3383639),(901,67962582269071984779177599206112337934),(903,3514711),(905,3383643),(906,846821716632224094443428053079),(908,132505715417249),(909,3514715),(911,10537107514),(912,702641815480746012),(917,8892141388229699272872),(918,80273610948728),(920,1053922586415644778),(922,1085491220020134095),(923,36573585135081780064796704),(924,3449191),(926,1008905284121591904),(929,114852565094406983399596124),(930,3947868970543292301326),(935,316941063208429071974319644701),(936,702645114417979425),(937,5940563222603443593246),(939,4722789855323438333994),(941,3481969),(942,2596388616234354967852985130106902),(943,88520954675216),(944,711654509138894875),(946,9298244509318241714379),(947,837756402310529047),(949,72543850995425226544849040),(950,15637995687),(953,264946673646399610962649014289),(954,1414189110826229786),(957,3209999204295301636121),(958,1058466322848464977),(960,209465555796030),(961,29319661174409643805589529),(965,5940540708451315343375),(966,98967590600806),(967,3383667),(968,38690238436163497690366014),(969,230906032537662),(970,1544791853705740358),(971,188574834868286),(973,2454458798286921186300601679102022),(980,856689267271199337875698573341),(981,8855364976073895190575),(999,12148146336),(1000,18582342366509293046831938256777348584982434083638665166454806),(1005,98967590600818),(1014,316950433268988321034756644893),(1017,8302012226449093894172),(1020,7342811698354348181614135569932316),(1022,41874860429884020549925411667864698912),(1030,76171219020332837100937416),(1047,1909594969065898043),(1048,37783396492987540009639992),(1050,837749804301860922),(1052,76171219020332837100945608),(1053,1414180314733232157),(1054,98967925956720),(1055,576512433309761562),(1057,113643491624267574021652505),(1059,11142315338119512449038),(1061,14564253830),(1063,8265069139324829949967),(1066,10588994098295986184221),(1068,14056963983500848717912),(1070,2454431560583041301546289728946210),(1072,87971601694743),(1074,1135006073687965820),(1075,15828315341412536877078),(1076,10603716655),(1082,316941969865886777400950497302),(1114,37783101309054662612598832),(1127,109412398870107956040917039),(1145,981883686357368922),(1186,5801160379221589802771945644883994),(1187,196819561537603),(1188,196819561537571),(1189,1026942225639678146),(1190,96768365944985),(1191,91276186993368266130579473),(1192,3383655),(1193,3383583),(1194,123152886472800),(1195,12322888959833724805134),(1196,986376289995858059),(1198,3449209),(1199,3088753),(1200,13909421554458692288560),(1202,15637995654),(1203,2535600816102142132265419658395682),(1204,123705729695886),(1205,711616023278788623),(1206,1058466322915647503),(1207,13872496542763753201752),(1208,708130114515660456140170567702),(1209,227057741840446),(1210,1085497267870892232),(1211,4706014259679983407852216439144582),(1212,38690090862203211029659704),(1213,8633639242977797611629),(1214,38689205319405182097276960),(1215,76171182126821597655269470),(1216,36574286196931022469922886),(1217,114857251103395483231395942),(1219,1058466873409659027),(1220,3481959),(1222,1058466873409683663),(1223,1026940026280878283),(1224,13392912720395093475376),(1226,38689795660254835611516976),(1227,3547423),(1230,235304079048766),(1231,37783211944479808920199193),(1233,34396370779552746250343794276424736790),(1234,37782916796574629567373337),(1235,14020102025498623565916),(1236,76171181617864256455884862),(1237,1139498127167578203),(1238,747772005199160331514836926478),(1240,4722848419710780194863),(1241,102266930585735),(1242,123705729663118),(1243,1139543212648366288),(1245,68917073743779359821660314),(1246,38690238436163498562830378),(1247,129206240657503),(1248,1085491219751624864),(1249,80273610948694),(1250,8633913992245169733770),(1251,86871955701790),(1252,3514721),(1253,5111761499046524534915390230741006),(1254,16174620832),(1255,1085491219751575712),(1257,14631026783),(1258,11275575382),(1259,96217804775510),(1260,3416379),(1261,2580767),(1262,68917073739269163795890329),(1263,13577366650333239574576),(1264,1134987379708313724),(1265,1008886590141939808),(1266,76169189653275057579040912),(1268,68917073748282960992862402),(1269,76472970819351584162988192),(1270,9335079445721024839833),(1271,9335079445721964413122),(1273,13651113095330943262770),(1274,123709756661965),(1275,12765583798204147130397),(1276,711647911263723535),(1277,67705712620638843091812430),(1279,1414189110826254383),(1280,41875550002095147913018288170454204448),(1281,8264857495984155508782),(1282,28411933665912711857487886),(1283,138549069316191),(1284,13825720415),(1285,878304192523108507),(1286,15369715807),(1287,138550948733084),(1288,14765744323),(1289,16980418780),(1290,3449175),(1291,129207784562827),(1292,1906764406486890646808698917437462),(1293,16175136941),(1294,76472675612895760893886644),(1295,87971601719431),(1296,123705729687688),(1297,76171219033846932370194600),(1299,132504641470601),(1300,3416445),(1301,626470506366924345523415040176),(1302,97312550895662),(1303,837765196256469035),(1304,1135006074023149614),(1305,76472860116370792163573914),(1306,2089306092920087586909012038434833),(1307,98967590600790),(1308,14315123807345938333762),(1310,139103053267039),(1312,1715930288477519914),(1315,67705454285144922029277240),(1317,1058448728581857446),(1318,62569069276470813987692694),(1319,316941063023831003756406972430),(1320,217903743633626957657296543758),(1321,932341891634348177),(1322,30225248653401504820248600),(1324,100948885029553636389298190),(1325,279806791001833873330267201553),(1326,3416411),(1327,27506309415048039130251290),(1329,1134993976173994014),(1330,104576326571191325424279578),(1331,9298172437973059895374),(1332,97315437125678),(1333,2744607),(1334,198094285153421644000561152017),(1335,16913268865),(1336,123155906568222),(1337,16107962497),(1338,2535581007851665260734022372622370),(1340,123705729638542),(1341,62871780463815627174445190),(1342,13423403142),(1343,15369224287),(1344,16979918934),(1345,990912328639307915),(1346,122406174417886809864421391),(1347,13087522911),(1349,8892344067255361183910),(1350,13208413754460270542886),(1351,6937411090658262013413604819386382),(1352,10604183647),(1353,1139543212648169648),(1354,1085491220019667089),(1355,1053929181136314398),(1356,8634085096041432768608),(1357,15033442406),(1358,232747236229651964539936358414),(1359,124524082295753612439453713),(1360,11745435790),(1361,837756402579324955),(1362,38689094494794762149871630),(1363,132505715417264),(1364,104575551798932480008347677),(1365,1135030266030686301),(1366,76473450479740094625972418),(1367,138554573168849),(1368,1080987070167130256),(1369,3449203),(1370,594267439737468380210417491995),(1371,3383659),(1372,309521584070648513799190675530),(1373,76472970819351583693226144),(1374,132506990280872),(1375,4868238862701899384060636616654904),(1377,319423290368873197568212156442),(1379,1715930838837313578),(1380,1697927436652413036),(1382,4722789853673566847002),(1383,1135009373095297180),(1384,38690090808160015501213752),(1385,1085463729074946190),(1386,1135037413930401964),(1387,623978000237514578751136661560),(1388,35063091988392191936053318),(1389,123708816752792),(1390,2028404384168011861222355525255174),(1391,1134993975368638494),(1393,8892262999713289330822),(1394,1085491219147604166),(1397,132506721067057),(1399,981864992377716831),(1401,113813010628742),(1402,120410416078987),(1403,14631419999),(1404,120407194837134),(1406,15369617503),(1408,316947410622438425180424880170),(1409,13355960682153647882282),(1410,227),(1411,932333094467453063),(1415,72846488503903778604712080),(1418,87971601793171),(1419,37387782876508927300238417574989905982),(1420,1139543212648317098),(1421,139104060407925),(1422,86441553765684210439553055),(1423,1139544862318485724),(1424,120407261962387),(1426,227057741840443),(1427,927821796849270879),(1428,990912328639144083),(1429,3481963),(1431,139104060407989),(1432,11745468558),(1433,15385071005063971299375),(1435,1540282755446235158),(1436,47524647472956074956047890093449797664),(1437,139104597278829),(1438,3416427),(1439,123709823721632),(1440,932353985255563403),(1441,128656685744223),(1442,113259362115600),(1443,1080977169931051089),(1444,113261375381550),(1445,131955220676703),(1446,927828394320977935),(1447,14630568031),(1448,119858445148206),(1450,131956025983071),(1451,1013397337668722827),(1453,1058466322915647686),(1455,8634062630277010899082),(1456,86441406115155582617075737),(1457,2842911),(1458,123709823754385),(1459,37783396492988639521259576),(1460,38689205319407381657403424),(1461,38689094629935189986885658),(1462,1058466873409741007),(1464,70730278001252019864174786),(1466,13356005721448725102666),(1467,104576695600647841765384221),(1470,8412728726838417309849),(1472,76171219020335037466517712),(1473,86441664356061815668711446),(1475,5756068777307792465944),(1476,515043509127709532471063355532),(1478,114363102093451),(1479,1135020364117237831),(1480,139104060408020),(1481,309521584070648508298947698705),(1482,120411087610010),(1483,343044507118061758746891969220571591606294),(1484,101166412464273),(1485,97318457368710),(1486,228707009282110),(1487,316950432568012044583183843357),(1488,936862535235526815),(1489,86441553675596823252877329),(1490,15052993570294320398402),(1495,13577744960948678787176),(1496,198094285153421643450671120401),(1497,114363102478471),(1498,123709823844433),(1499,1049453076279804103),(1500,1085491219147604103),(1501,16617053857906804222867422093791944710),(1502,36574286196931022201487422),(1504,343040849915636674325380043952710234669087),(1506,76171182081766904314904638),(1507,8855419025868774957083),(1508,11142585555746354970638),(1509,13208413754460270772294),(1512,284757342233196325944452268058),(1513,936862535235461255),(1517,71032804631083553853604034),(1518,123709555343519),(1519,123709823844511),(1520,72543260834744847966658703),(1522,12765561280205473407007),(1524,1135028616763613340),(1525,12987016787981905813536),(1526,101166882218129),(1529,16617195862012337906097615703833329682),(1530,5608467799828595417175),(1532,1053944579064004651),(1533,86441553689108172293513230),(1534,99517480624262),(1535,13577744960948678754352),(1536,123709354016928),(1537,16443400372),(1538,9335137994165515296968),(1539,279798327893830694733579763729),(1541,86441110967250403264249873),(1542,711654512695975969),(1543,123709823385681),(1544,86441406115155032525709329),(1545,76472970792326687394119834),(1547,15839617226),(1548,8634058125577939419334),(1549,9298244509318241714380),(1550,623994626214566606479017214155),(1551,16175112368),(1552,9335151511563212128460),(1555,8117288055794293702795),(1556,190773858123838),(1558,1661898639633449068),(1559,810743601982406702),(1561,86441553801714655652192281),(1562,1080962878159519856),(1563,71032730758509175053082758),(1565,124525262923408076350095440),(1566,8265082710607321956496),(1567,8855265913380808163472),(1568,36390212765802177592532319560156831769),(1569,38689094494794762149904406),(1571,138546787524713),(1573,136127403826747570550662301185919206703114),(1575,70730204164734479723225288),(1577,316941063023831003756406980633),(1578,103668857163972541377855502),(1579,9298240006267967594703),(1582,12765709898993713274909),(1583,14056995511447220715608),(1584,299607786669183913019509448718),(1585,1022601344229814078840305811543),(1586,8412701700842472407194),(1588,12323339323644752551950),(1592,990912328840200339),(1593,1711506405456576598),(1594,623976187808150934638456979512),(1595,123709823778975),(1596,1711436585998639196),(1597,132506990485703),(1599,120960977633482),(1600,8634067138824843673804),(1601,1013427025824710702),(1602,14020102025498824941675),(1603,13651113095330943262802),(1605,316947410474810426097557692478),(1607,8855274904080005603375),(1609,14056995507048368701488),(1610,87421308977238),(1612,1058466323519676623),(1613,9298244509316563935374),(1615,16979918968),(1617,94909310753731288864063535),(1618,6125867118507732276264404146053134),(1619,8855491099955487432747),(1620,68917073685218818488672398),(1621,68916409543866678024216671),(1622,111225898279992691517685777),(1623,119856901996639),(1625,9297807599673259991087),(1626,7600896314770914394139),(1627,8855274911783164182555),(1629,1085496717980590253),(1631,9298167915134260592686),(1634,8264843959342521901073),(1635,14020088512500852285469),(1636,941344690761965702),(1637,132502963724456),(1638,8412526042313250930856),(1641,810742502202261534),(1643,9298244509318241452204),(1645,7158151948349799022735),(1646,2596457950851484377201857268244509),(1648,129207784284330),(1649,2596457949340327102683570799861789),(1651,8634067138824709456076),(1653,9298172442926029996188),(1654,8264857502583775559738),(1655,1013397337601654926),(1656,132506923172013),(1661,72846340947976033335263408),(1667,47523673768733227501240772875176378399),(1669,1134986279055695888),(1670,316941062101426246076518809617),(1671,123705796304985),(1672,39879111721326829139870044884622843918),(1673,1080994218401956011),(1674,1711436585663078508),(1675,123709554950225),(1676,100949106403997718168330257),(1677,70729023428980979902275750),(1678,1378133375638200343),(1679,1139543212648267957),(1680,7490215850328657715346),(1681,810742502202146832),(1684,13355929156955920621615),(1685,1058466322915647630),(1687,96768768655499),(1688,837753099548024890),(1689,95667712892974),(1690,123155503849561),(1691,123155503587415),(1692,1711436585461702748),(1694,11745435808),(1695,1080981022584717456),(1696,8080547694432385982598),(1697,15033630809),(1700,389317259151364486271167869979800128192543),(1702,1085466478122352670),(1703,8892344068353730928655),(1704,8634058125027780444298),(1705,9298167934925336166493),(1706,1134992876058189917),(1708,12618090910408166268950),(1709,13208386729564038815782),(1710,71032804604059206437519502),(1711,5801001905668187577310696190451729),(1714,3367755569485587199752518467155471921421877295),(1715,47522984132125641791178723186801106970),(1716,596758433196655324194147631256),(1717,2920983923988827478572259577421846),(1718,708177870553942005196874301471),(1721,927820695726727249),(1723,1026922431678636204),(1724,41875570492507998084282132150068199580),(1725,23021338347661456369435631926623548306756984127644),(1727,94569275564146),(1728,11275575410),(1729,71032730817082911062605962),(1731,34396370772123292588981580938084605977),(1732,101166680875153),(1734,76171181577331859809353784),(1735,119858043002970),(1736,76473450479738993033724076),(1737,1139543212647989422),(1738,8670987648569691291822),(1739,113648324905416361943695388),(1740,9298212957725321977899),(1742,7342856270845887615980403117383696),(1747,316949224232528776009641082936),(1748,4868288374861791797825781247754272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1305685 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170c23182cd10b9 0x34a404486090b82 0x193459586110ac2 0x1cf2085c7931566) (w 0xc9c1928cd70586 0x22ac483810b111e 0x184431685851092 0xac48789730ede)) (q (w 0x93c2bd828c833b 0xc0468e81fd0c12 0x436186a90d76 0x1fec09c86610cc6) (w 0x42408187d703b2 0x6bc5528197020e 0x193435988491156 0x1e4c55986d3132e))) (q (q (w 0x16543d841c9845e 0x7de045807d119a 0x4ec3eb81d90ff5 0x65c0e481fd8206) (w 0x6742cf81f7154a 0x6bc4bc862d0b0a 0x265c4b9876f0c22 0x676015890f0da6)) (q (w 0x1c2c5d2850b065d 0x1ec43fd807d0393 0x12b425b81e303b2 0x1b4c4cb819d1a86) (w 0x242c0438909120a 0x240446f881d121e 0xac455890d1092 0x21e0338869035e)))) (q (q (q (w 0x184403e8a4f0fcd 0x6764348adf1a16 0x1f843dc8d5f104d 0x1f452741f790d2) (w 0x8563cf87c103ff 0x9563da81ff0fb9 0x1ef43f281ff11d9 0x9a643482659056)) (q (w 0x7dc2c382551045 0x6743b789970c5a 0x9a443489730da6 0x1eec0ff87e28547) (w 0x21a415181ff9052 0xa8e13488691352 0x4ec16583231a61 0x359c3058245026a))) (q (q (w 0x265c55984970512 0x1b4c3c98aa50d66 0x184403e82a50c9a 0x1f8c3f387e10f3a) (w 0x21a425d87c10f86 0x10cc5dd894485eb 0x35ac09189970202 0x131403e82a50da6)) (q (w 0x20643d688e9097e 0x210447088a30fee 0x9a415182f50fa6 0x353466b412390d2) (w 0x42c4088327064a 0x202c2c28869104a 0x2d6a151c82d1026 0xe1c40d8817088a))))) (q (q (q (q (w 0xbd62528d5906fe 0x2d60598aeb0169 0x16e440d84fd0f21 0x353c5a685f51a56) (w 0x48403580b500e6 0xa8c17a80ff020a 0x1fa43d082fd1046 0x202c40987c3105a)) (q (w 0x15bc3c98a150cf6 0x1dbc316822f0b0a 0x2d6434897912e6 0x454281091549) (w 0xb7c16886bb0d7a 0x224304835b03e2 0x93a000c7931566 0xa3414586ab053e))) (q (q (w 0x40c0c786670f3a 0x15e42bd84a50212 0x40f9835d0ac2 0x4dc09c813b04aa) (w 0x18b405a82151ace 0x1acc4cb8a1512f2 0x1b4c3c9819d0ede 0x643489730c9a)) (q (w 0x24b43ff80850fb9 0x48a042caa311ea 0x643481ff0002 0x12b44ce86950391) (w 0x1f143ec87cd096e 0x2d625d879d00fa 0x1f9a09bcce30fa9 0x1f043e187e3016a)))) (q (q (q (w 0x643480010976 0x251414f813915b9 0x19fc34a806b0166 0xbfc08080fd0242) (w 0x2d9c552899d05fa 0x228c470884110d2 0x2ce40c87ad00fa 0xc645d2850b18e5)) (q (w 0x1dfc25f84c5128a 0x25cc05981010d2a 0x1eb403e8aa5133a 0x228c3fb881911d6) (w 0x1f4c477884111c2 0x994000c8690002 0x21c0f081e903ce 0x21e0338869035e))) (q (q (w 0x2ce3de84bb0f39 0x16aa05ac4bb0fcd 0x20441258acd0c0a 0x137c09a83bb0656) (w 0x206c22f851309c6 0xac40e8d590946 0x1934595899d0e1e 0x4864348829104a)) (q (w 0x68c6b480cf102d 0x252067c7a1053a 0x11940ac8089070a 0x1dc33486f30792) (w 0xf9c06782890102 0x2a5c5808d290b72 0x1e8440f88131016 0x1bf440c87c30976)))))) (q (q (q (q (q (w 0x1b4c35b899d0e1e 0x20a43268b2b1312 0x208c412824b10d2 0x7a40f0832b1022) (w 0x12ec090810501fe 0x79c3e180871056 0x19c40c802b103a 0x144c4c68816812b)) (q (w 0x128c40d838708be 0x17aa067cd59094a 0x1d54582882309ce 0x364c0d1882712e6) (w 0x9ec04a83390656 0x20740f4808710d2 0x256033882b0056 0x48609d832b111d))) (q (q (w 0x40c3eb81d90ff6 0x1a540d78aa5032e 0x4845b0418f933a 0x78c0ee87d70ff6) (w 0x1a540c7807d0f62 0x6bc01588df133a 0x63e19580868243 0x4ec3b38d0d0f4d)) (q (w 0x341c6b38215033b 0x63c0e4c99d0d2a 0x4840f081e903ce 0x21c0338869035e) (w 0x7f40cb4067812a 0x267434a81af154a 0x1a540ce8d66810f 0x256434899d042a)))) (q (q (q (w 0x15842d382810afd 0x63e0818b828243 0x25ca0cec8690391 0x1d544a88ab70242) (w 0x33b2090c5bb0bd6 0x162407d81a7160e 0x1dbc1c38707119a 0x23c4232896f0f36)) (q (w 0xb9c028890b11be 0x146484890d061a 0x350c0e4c30713c9 0x1444478021177a) (w 0x2434485890f0c22 0xac13d89051212 0x2344f1405180ce 0x7c650f81a9162a))) (q (q (w 0x1fec277812713c5 0x2c447884650fda 0x7c650f81f119da 0x273419383250e79) (w 0x9cc273863a83e7 0xbec0858353120e 0x9ec6a18a470c5a 0x184446f88491156)) (q (w 0x1dbc010890d121e 0x223c4828b250efe 0x242c582802b03e6 0x1440f981c90056) (w 0x242c487861103e2 0xac13d890d11be 0x331c47b405180ce 0x1dc40908a291002))))) (q (q (q (q (w 0x726308896f0b0e 0x200c47c84fd02c1 0x23420b0c6110392 0xfa420e842d18c6) (w 0x23d44c184fd0efe 0x1ed43ff8927124a 0x161c09041c982c2 0x1f743f087df0243)) (q (w 0x30020e4c1c90976 0x24cc1be83e9083a 0x724461893904e2 0x7f61308a4c83e3) (w 0xbbc20f83dd04ba 0x33ac2f08b0503e2 0x55c50b81fc83e3 0x107422b83e91262))) (q (q (w 0x23ec1be84fd1802 0x7c445f8805126e 0x33ac14e8adb160a 0x3fc05d415785ce) (w 0x1c1c0ac8d59071a 0x12ec600841d1876 0x311c49681bd06fa 0x1efc3f3893b11fe)) (q (w 0x218c4908941127e 0x55c4628809118e 0xa74104822519d6 0xd4c61f83270652) (w 0x14456d827b05ce 0x20c45b340bb80ce 0x8e447984bb09fa 0x55e19385cf07c6)))) (q (q (q (w 0xc0c18282fb05ce 0x7c603380bb0652 0x3004319841d12c1 0xdf415284bb03fb) (w 0x1efc3f3893b188e 0x7fe49188c71282 0x12ec15283b903f9 0x24f43dd893706fa)) (q (w 0x7c448d88bf0fc6 0xbec1948ceb03fe 0x14456d82e70176 0x107464940bb80ce) (w 0xdf427e8c0118e6 0x23bc1948ceb0fee 0x237447488e3114a 0x239447482a50b0e))) (q (q (w 0x2b6c05d88ed0f5a 0x2ee03382e700a2 0x7c62af8c010999 0x14413d876b0175) (w 0x48439840bb80ce 0x115c0f841fd8dd6 0x86444641ff95b6 0x31e4010877f0f96)) (q (w 0x309c01d4215865e 0x2cfc266848d06de 0x843cb42198ab6 0x1f9c44f88ff0c32) (w 0x211a12ac215049f 0x24dc498882f0d66 0x239a12ec89b127e 0x23bc47288e90242))))))) (q (q (q (q (q (q (w 0x98428a825484c3 0x6040d4807304ba 0x3ec08b821909d6 0xb6c1c182f912fe) (w 0x8cc2f0834109de 0x30fc14e82730416 0x1443b58adb06a6 0x9ec58280bb00ce)) (q (w 0x8661f287428303 0x1f7c47b84bb02f1 0x5e63088219124a 0x843ac89df112d) (w 0x12a45b3863112ba 0x18440bc84eb0ab6 0x9ec0e4897e82f3 0x8666878b668393))) (q (q (w 0x8ce6478021065e 0x2d9c01086a51111 0x2c1c2af80730952 0x5e408b841d136a) (w 0x1dba0bcc06703fa 0x95644c8367164a 0x13bc09a815102f1 0xbcc01a415180ce)) (q (w 0x8cc13081c902a2 0x1dac0c082fb04aa 0x9ec4bf806700a2 0x12ec06341518176) (w 0x31e3f3889f188e 0x9544bf815111de 0x1dac05d818105f6 0x54613d806700a2)))) (q (q (q (w 0x2abc567826f0b61 0x5e63b58ceb03e2 0x8425d8b6710c9 0x275417085cf0472) (w 0x1dac0a88179066e 0x2c1405d806700a2 0xc0c18282fb04f6 0x48444b41518302)) (q (w 0x345c4ef4121912a 0x1d6c25484bb0fbe 0x484010882f12f2 0x31e13080c70c22) (w 0x25fc06382331965 0x222a063c27b04aa 0x8441881219a62 0x9bc6704179865e))) (q (q (w 0x7fc59f8515159e 0x1dac0a880c718ae 0x2ec13d806700a2 0x31e0c082fb160a) (w 0x12ec01083b915a1 0x23ac49e889b126e 0x60417d80c70fc6 0x9ec03380510ed6)) (q (w 0x2fd456b40bb8176 0x34c409b87c0818f 0x845b541378976 0x23f4138889d08ca) (w 0x1c4c27e8a6482a3 0x843b787f1111a 0x6063088b670c62 0x23e209bc611026d))))) (q (q (q (q (w 0x4dc0c041c98c06 0x8ce27e832e8303 0x54212ac0211851 0x8411941518302) (w 0x23744ea81818fee 0x8ce47788ed1116 0xcbc0d481350cbd 0x28dc0f884fd0186)) (q (w 0x1f6c432823911e6 0xca41928ceb076e 0x28da061c32706a6 0xc9c194886502ae) (w 0x30c17d83030fb6 0xc9c03382e700be 0xd4a061c0510176 0xc1c5108cef017a))) (q (q (w 0x7f438140bd8222 0x55e50f8b1516ae 0xd0461a812703f9 0x1ffc30b88b483fb) (w 0x2344493892511ea 0x29f45a08161083a 0x33ac0b8813703e2 0x4d40c181fd0666)) (q (w 0x2f450f827b02ae 0x8cc1a98273053a 0x20220abc06700be 0xccc38281fd828e) (w 0x227c47f88651b32 0x30c02f897f02ae 0xd4c13980bb017a 0x55e13d806700a2)))) (q (q (q (w 0x17aa132cb050705 0x24c441785bb0eb6 0x226c49f89371252 0x9ec132897f02ae) (w 0x9cc2f0829d0186 0x2ec05e8adb06a6 0x1fc20abc06700a2 0x2aa2140c88d09fa)) (q (w 0x9c444e846504aa 0x2ef4375425591fa 0x20d45fa86110042 0x270c396870313c2) (w 0x55c4ac8b210de2 0x2ec05e80c3143e 0x25e20abc06700a2 0x8e451b80210976))) (q (q (w 0xa3617085cf024a 0x16442048bf3080d 0x843268ad10df6 0x24ec47f88db0976) (w 0x24844a087e7113e 0x4d423c815110c6 0x4c0668b1506fa 0x23404b841d018e)) (q (w 0x33ac0248b8900e6 0xa34106833704ee 0x8cc1a58adb143e 0x17c0ab82fb0606) (w 0x14405d80bd0186 0x31c4e1404980ce 0x31e50f89591642 0x1dfc30d89670c7d)))))) (q (q (q (q (q (w 0x11e44b9897915a2 0xdf425d802109fa 0x24fc49b88fb100a 0x1f8c475893d1136) (w 0x12445e88bf10b6 0x83419b80c719d6 0x55c17d8303051a 0x17c05e8adb0186)) (q (w 0x12602880670176 0x135407d81350069 0x1dfc38387130c32 0x28dc27e846518f2) (w 0x21942e7823911e6 0xca419283e30fb6 0x8c05e80468177 0x4441ba8a2119de))) (q (q (w 0xb9c05d40bd939a 0x2ee05e89cd064e 0x26cc061c05d0159 0x3ec22289b5006a) (w 0x1c3c27586190aba 0xb84010899d065e 0x173c11c88f3146e 0x2f44e6827b10ca)) (q (w 0x31e033835304e6 0x211446584691895 0x1294025839b07da 0x18ec6ac8b370946) (w 0x2854101862d0ade 0xdbc23c876f0efe 0x8426689730f26 0x85427582810ab6)))) (q (q (q (w 0x4dc30880fb022a 0xb945fe82f882a3 0x33ac0a8824e82af 0x9544a0415181f6) (w 0x5440ab424f900e 0x26cc4da4151849e 0x9ec0a84255822e 0x222c0c088dc82a3)) (q (w 0x11140a888ef11da 0x31c1998ceb03e2 0x12405d8255017a 0x18fa063c05100ce) (w 0x1dfc1de80390b92 0x25cc3a782470d06 0x130c46b87450e0a 0x51c27e81bd088a))) (q (q (w 0x33ac40280fb03e2 0x8416e833302ae 0x24fc3ed88fb0976 0x23ac49e87bb1136) (w 0x954063885b0fc6 0x9ec1a9829d04e6 0x2ec05e89cd0bc6 0xe603380510092)) (q (w 0x5e44bc80210501 0x24b2063c611026e 0x299c25d80211916 0x31c3f3889f11fe) (w 0xcdc675824f03e2 0x5e2063c5e3051a 0x23744ea87f709fa 0x31e06388ef11da))))) (q (q (q (q (w 0x8413c86d715a1 0x24f444d87db0976 0xd2c06387e311d6 0x2f44e682fb0606) (w 0x19c02880490176 0xd4c1638038818f 0xe60248067018e 0x13342468c270159)) (q (w 0x15742ad8b3f088a 0x80a056caf90a2a 0x7c423a836b08ce 0x120427040c79802) (w 0x143c0d4855b00c2 0x221c41a80f102c6 0x6a403084e082a3 0xdbc101815782c6))) (q (q (w 0x6062ad84cd0902 0x231c461832f117d 0x604275850f01e2 0x31c22781510042) (w 0xb1c0568341041e 0x9ec1a9825504e6 0x7c2056cb21017a 0x31e2af85fd0766)) (q (w 0x332a0a8c21902f1 0xc0c1468179857a 0x2ec01c80ad05f6 0x14402489cd017a) (w 0x219c4ce403980ce 0x20746a187d70206 0x311a024c86911be 0x9a2028cad116ce)))) (q (q (q (w 0x1ef43f2882b036e 0x2ee60887e6815b 0x6a64168d6d11fd 0x1f52101c1030c31) (w 0x86640d87af036e 0x23ac4148c331009 0x6dc3cf42698fc6 0x13f43f487c10547)) (q (w 0x48c10c8269065e 0x267434a81a9015a 0x30cc1f1421990d2 0x334c47985cf146e) (w 0xca4192821900be 0x19c4ce8695064e 0xcba173c03910d2 0x2434485890f1556))) (q (q (w 0x1f40c68bfa85df 0x20b43df88ff1012 0x1fca0c6c86918f2 0x5bc21e88a909fa) (w 0x5844c142f3898e 0x2d3414482450b6a 0x63432686b305e6 0x29744ce86950952)) (q (w 0x1dfc3c98a15173a 0x131c4c7886912e6 0x1f40d98bfa82c3 0x1efc47f8809031b) (w 0x1fda179c869105a 0x16e40b088dd09fa 0x1844275863b0aba 0xbcc4b9877f065e)))))))) (q (q (q (q (q (q (q (w 0x586434899d0d2a 0x1eec47d818d1009 0x20aa0c6c8691052 0x23b440388fd16ee) (w 0x614179818d02c2 0xd4c14e8c3f0412 0x1a545ce8a5d060e 0xca413d82ef133a)) (q (w 0xe4434806705ce 0x2ddc51b41618056 0xd9447987db10ca 0x29740b0805f07d6) (w 0xc9c1838869173a 0x19c01c82e7064a 0xb9e20e853882c3 0x23fc17ac1031745))) (q (q (w 0x14f218cc7e7113e 0x1eb444588dd036e 0x23ea18fc7d31032 0x20a43dd889b05ea) (w 0x42c44c42f58fc6 0x18b445c8857125e 0x13ac2ad84a912de 0x20b2085c32f0c22)) (q (w 0x260c6ce810b0632 0x1dbc13d8b050706 0x2e7459e89730efe 0xc66434899d0d2a) (w 0xd2e17d83050519 0xcdc2f0831905e9 0x584056831f0432 0x19c015804915b6)))) (q (q (q (w 0xe4434899d0d2a 0x1fac09487f48433 0x1364068801f0736 0x35640ac84fd107e) (w 0x29d200fc76108ca 0x23e445388450b22 0x156c2668479003e 0x13ac140863b045e)) (q (w 0x1844223856f0c5a 0x7c409b8151065e 0xd0467581a905ba 0x28544b9877f0ede) (w 0x1a545ce8a5d0f26 0x80c2e7401f933a 0x7c19986c91b1e 0x54200fc793142a))) (q (q (w 0xcdc1a981a905f6 0x267434a801f0576 0xccc19b8238803f 0x8cc00f824f01a3) (w 0x3604134401f90d2 0x86402f801f11f6 0x21a4033899d0d2a 0xac01c804902c2)) (q (w 0xb341128396803f 0x18ec27a883f0e7a 0x1844197814d0666 0x242447882ef111e) (w 0x237c485890f103a 0x1dbc455890d1092 0x1d12024c9730efe 0x23fc49a807d029a))))) (q (q (q (q (w 0x3674085882d113e 0x35944bf82611306 0x9ec1058b050682 0x2cf44b9877f0ede) (w 0xa7432686b3173a 0xc1c1a982730092 0x21a40b0801f00ce 0x1fca094c02b0072)) (q (w 0x13ac27e855b16ca 0x13ac5544159865e 0x231c44f880903ca 0x7920acc46502b2) (w 0x23fc454832f09d6 0x5661a0820f02b2 0x22bc16682e70ab9 0x20fc27584f5109a))) (q (q (w 0x8440a6832f03ae 0x1b246c782e110ca 0x1d540ac806f0666 0x21a45ce8a5d12e6) (w 0x230c0eb824e82b3 0x17c1198159123e 0x9cc024829d0252 0x7c033830706a6)) (q (w 0xac01c886902c2 0x131c5ed88d68253 0xee40c28cad0992 0xd4c14e8c3f0f76) (w 0x24dc45f891b060e 0xda421283ca82b3 0x14e416986bb0dba 0x135c23080d70b8a)))) (q (q (q (w 0x13ac16e8c5d0c7e 0x75c0f287db100a 0x924498815900be 0x534382883f0496) (w 0x226c49f893711f6 0x2464475893d1052 0x22f448d88bf10b6 0xa7413980490252)) (q (w 0x19c015827b06a6 0x1d5400f830702c2 0x2e7452e89730efe 0x1fea00fc03910d2) (w 0x1f5c04181b10652 0x2332024c02b11be 0x2c144aa8c57195a 0x16ec02f89070f62))) (q (q (w 0xc9414e863b0e7a 0x1241838353064e 0x18444b987550efe 0x242c487881d1212) (w 0x21a4033802b121a 0x1f0a024c01f0072 0x6c44044083970e 0x6c44014129905a)) (q (w 0x260c2c38161904e 0x13340ff862d1932 0x1dfc2ad8b3f0952 0xcbc4b984eb0ede) (w 0x48c04181290c22 0x21a403380ad0652 0x80e024801f0072 0x31d42e784bb146d)))))) (q (q (q (q (q (w 0xcbc25d8c408433 0x334c4328a370362 0xca419283e30b9e 0x8e2119c05f064e) (w 0x8cc140c327064a 0x21a4033820300be 0x56a101c01f0072 0x48c630851508be)) (q (w 0x21a43dd81b700fa 0x20a449e88eb0fc6 0xc9c19287da8247 0x19c101812300be) (w 0x48e024801f0072 0x56e2ae898f18fd 0x27a4463832f1185 0x1324263815b09d6))) (q (q (w 0x2442101c209030a 0x156c0f284a9177a 0x494108832f09d6 0x30fc11c8c3510ca) (w 0xc1c19283270406 0xaee4f4815a8467 0x1f6c0c284c9098e 0xc94119891b117e)) (q (w 0x9ec0248123064e 0x7c01c886900ce 0x48e199873c8093 0x8ce3088bbd1209) (w 0x243448789091a86 0x20b2169c8690056 0x4d46ce810b0176 0x28444dd898304c2)))) (q (q (q (w 0x17841a085150706 0x9cc1058b050412 0x9ec1a98c3f053a 0x25cc3bf876f003e) (w 0x267434a8b9d167a 0xb4c0568adb10d2 0x2ee03380390092 0x20b43f381290339)) (q (w 0xc0c1a58151066e 0x21a405680bb05f6 0x19c01c804905a6 0x164436a850c815b) (w 0x1c006801102e6 0x209a05dc341186a 0x20644058813072e 0x6540d8850c8217))) (q (q (w 0x259a0b9c103166e 0x16440b987cd0f8a 0x5ca0cac3ed0ada 0x1f8404584090702) (w 0xfb42b6819511aa 0x228c29c88e882e7 0xccc08581731082 0x11e411780bb05ba)) (q (w 0x12a4266862d06f6 0x156c59f84cf083a 0x13ac2b683ed0aba 0x18440a8832f0c76) (w 0x25cc3bf876f0eaa 0x193437d8793142a 0xa74434899d0d2a 0x4a45c140bb84e6))))) (q (q (q (q (w 0x219408183331012 0x20b447787e7113e 0x267434a82730176 0x4a40c740bb90d2) (w 0x23bc3f3889f1012 0xd2c0a88337105a 0x2ec3e7835305f6 0x1a5400f84d10056)) (q (w 0x1241698869133a 0x19c056805f0072 0x42e0d88b828177 0x40c08580d1100d) (w 0x23b43f2889d1056 0x19c056805f0176 0x21a4024899d0d2a 0xee461d40ad8072))) (q (q (w 0x201428a855d083a 0x24dc25d81030216 0x23ac49e88291136 0xac056890b0fc6) (w 0x1a544b9801f00ce 0xe44348049133a 0x2c1462b89ca815b 0xa2a05dc7b100fa)) (q (w 0x16d411383d5109e 0xe5c4b382450c5e 0x1fec09d85090e0a 0x17c39e82dd0666) (w 0x16e42dd89070176 0x223c3088c790c76 0x237c487881d1212 0x1dbc01588ab1092)))) (q (q (q (w 0x193435989730efe 0xd4c139829d10d2 0x9cc10182c88177 0x75a094c30706a6) (w 0xd04108896f1222 0x13820a8c273107a 0x7944c783631416 0x131c0a8820f0666)) (q (w 0x13ac2ae855b0952 0x1dfc3b7861118f2 0x11345be855e82a3 0x5ce0f2850f0a22) (w 0x17c0a88923118e 0x7c13d80bb0252 0xe4434804912e6 0x19c056830706a6))) (q (q (w 0x230c0b981288177 0x9ec05d890d123e 0xe443480670056 0x97205dc0ad003e) (w 0x9ec3dd815900fa 0x21a402489730eaa 0x2b41838353053a 0x20a4015890b00ce)) (q (w 0x22fc0b980390176 0x2b405d891b1216 0x7e00f80670056 0x1fea024c20504c9) (w 0xd4c08582730246 0x40c4ce82fb0d2a 0x350c3eb888f16ce 0x242c487881d03e6))))))) (q (q (q (q (q (q (w 0x2b64e6890d11be 0xbec18182190471 0x6c416380008177 0xf8c6a682390b9e) (w 0x2ec1a98329064a 0x7c05689cd064e 0xac033803910d2 0x1fa40de80008177)) (q (w 0xe43e187a10d92 0x42e00f8067139a 0x48e04181b10545 0x1742000c0390002) (w 0x17cc6a788470706 0xa7413d85150aba 0x1f6a094c19105c2 0x40c0948d8f0c32))) (q (q (w 0x44ea83330b9e 0x19c4e680390216 0x54600f82c704e6 0x1ef408181b71a19) (w 0x54447687e51056 0x285401580ad058e 0x2ec32686b30f26 0x19c01c8869003e)) (q (w 0x6000810a82a3 0x20ac3de81b70129 0x114c00088ed0fca 0xd2c19b8279018e) (w 0x2ec0a887cf06a6 0x21a4033802b015a 0x2e0a000c01f0072 0x3ec34a80958366)))) (q (q (q (w 0xccc174899d0ff6 0x7cc3d8873d111e 0x9cc23789cd103a 0x31fa056c30706a6) (w 0x353c263864b18d2 0x156c479841d088a 0x13ac27e86fb0aba 0x219411c832f0c9a)) (q (w 0xca419283e30fb6 0x131c0ed40bb90d2 0x20a419784eb0ab6 0x31e4108815105a) (w 0x66c54783890291 0x221c45288a10d82 0x11146a78355106e 0x15740ed8301083a))) (q (q (w 0x2d9c31684eb045e 0x42e4348611065e 0x231c17989e903b5 0x1eec04a88048293) (w 0x131c0a4810b1136 0x44c02381330952 0xb7417582e901f6 0x11bc08d8341041e)) (q (w 0x28544b9876f06ea 0x1a5432686fb0f26 0xd4c13980bb133a 0xac05680c7139a) (w 0x21a400f8001060e 0x174204ac0670072 0x168c12283bb0b66 0x16e4044870509b2))))) (q (q (q (q (w 0x23cc31d8465029a 0xb8443281250322 0xccc4ea81290fb6 0x25cc3bf80c7012a) (w 0x19343598b9d14ba 0x9cc01580ad0176 0x2734000830706a6 0xe44348067003e)) (q (w 0x3ec0d98aa48113 0xccc174807d100e 0x22441582390f7a 0xc1c237835304e6) (w 0x273401c88690002 0x7b2000c01f00ce 0x1b9416782cd00ee 0x92c4d888470b7e))) (q (q (w 0x17ac2dc8049120e 0x1ec448287550d66 0x8402f89730c9a 0x242c484888f0e7a) (w 0x9ec455890d1202 0x7e1a9829d0056 0xe62ee84f90589 0xec2ae840f14f1)) (q (w 0x1242db8a170c86 0x2c1410489eb0072 0xce4195825f04aa 0x10b41418c3a80ef) (w 0x2bd441a40898b0e 0x22444480771642 0x221c44c88951a62 0x17c445889d0f4e)))) (q (q (q (w 0xcac12a8adb04f6 0x2ef431485ee8113 0x2afc38186eb083a 0x229446181f117ea) (w 0x1d541b5800f0026 0x1ea43fa409592e6 0x23d2056c8cb1192 0x12946ac80bb870e)) (q (w 0x1f742cd87d4818f 0x12a425d855f0fbe 0x26d406180348217 0x12ac20e89568187) (w 0x12a4085855f1256 0x20401940c7818e 0x30c07d80c70f5a 0x13ac3218049015a))) (q (q (w 0x9ec03b81ff167e 0x95456d805f0676 0x58c01d40338656 0x2b62898b211376) (w 0x1acc37d80950066 0x2e743268a1514ba 0xa7404480210f26 0x7c12a83530412)) (q (w 0x419a832b0672 0x2a7c46b403380ce 0xd4c14e807712e6 0x8402f87bb117e) (w 0xcac49b83b91136 0x95401988bf015a 0x7c56d820904f6 0x419a832b0672)))))) (q (q (q (q (q (w 0x6dc413403380ce 0x2263dc87e103ee 0x16e43218c0f0bd9 0xe601c89ea815b) (w 0x1a94423871511ed 0xa246528bf90216 0x30e434827b169a 0x30c01c80090129)) (q (w 0xc7c04480ad0092 0x285435986fb0d2a 0x1e4c326899d0eaa 0x2b6c13d820912e6) (w 0x3264320403990d2 0x2cfc0ad82c503fe 0x126289855d0ab6 0xe44ce86950319))) (q (q (w 0xcec01988690092 0x82419c801f053a 0xcac19a835300be 0x1572019c00100ce) (w 0x1a7a01cc9ef143a 0x1ab2024c99d0d2a 0x1f40d980491416 0x205444380150e42)) (q (w 0xe4004800f0026 0x288426484c710d2 0x17c11d8033030a 0x7c19d83530412) (w 0x419a832b0672 0xb142ad401580ce 0xca01cc5130067 0x23cc2328aa909d6)))) (q (q (q (w 0x1d5452e80ad0072 0xf8c0108973173a 0x2a0417087db186a 0xcec14e801f002a) (w 0xcd41a9832b0672 0x1b6200ac0670002 0x1c1427d805703de 0x2aa426c80ff020a)) (q (w 0x119430c814706ae 0x29743c98a150976 0x2afa00fc021173a 0x284c003800d0022) (w 0x184c00f88f30a26 0x2b444bc856b0b22 0xb841f184bb0042 0x1cf43ed8c350b9e))) (q (q (w 0xce419d8c9f1502 0xbec18283070656 0x419a802b002a 0x23cc2898a32802b) (w 0x92c3828135028e 0x364c17083e30ba2 0x1cf4108832b0676 0x9ec00a8339139a)) (q (w 0x19c00083350056 0x157c1da8b888003 0x239c25d87de802b 0xce289855c803f) (w 0xe62f5895f12dd 0x21e430885bb0522 0x21fc43e888110f6 0x81c14e82b11462))))) (q (q (q (q (w 0x28a43e88c728093 0x1c9438387130f1e 0x241202bc54d0e46 0x237c485890701ba) (w 0x38c5af8d5300ae 0x7ac6a181190132 0x68407d8073035e 0x1cb4259852680af)) (q (w 0x78c033c9e31386 0x94c5528057021a 0xbe407d802f0342 0xc7418683290642) (w 0x34bc14a807304c6 0x6bc07b821b1542 0xc140008049040a 0x226564896e80af))) (q (q (w 0x21e469986110b76 0x21f4440887b1106 0x4f462a409590fe 0x184447f8d59015b) (w 0x4f4346863e8187 0x24fc47d85bb09fa 0x23fa061c26b0186 0x15846ac85a70b76)) (q (w 0x31c642893e818f 0x1dc43838ab71452 0x161c061862d0ede 0x200c32f88f88187) (w 0x31e49b893b178e 0x23d406ec13d0cbd 0x3fe49689290ffe 0x24d440080dd11ed)))) (q (q (q (w 0x3743ea41059262 0x12ec3e087e30fce 0x31c07f81050186 0x16ec2b089bc8187) (w 0x23ac47488e711ca 0x14a063c58b11de 0x18643e140c38186 0x2a9450a881b1052)) (q (w 0x1a9a061c0c30f26 0x12942bf8139071a 0x265c50a87390326 0x20242d5874d0e92) (w 0x2ae42b08863118a 0x16ec56340ff8b0e 0x3fe07f892d1306 0x249c49d85610809))) (q (q (w 0x317c63c40ff81fe 0x24bc49a85870c22 0x34e207fc0ff124a 0x1f743f385611482) (w 0x3fc25d801f0fc2 0x2b1c69c40ff818e 0x24fc49b89310b76 0x20940298b00820b)) (q (w 0xeec08280ff1046 0x30c59484e909d6 0x9c2061c0cd018e 0x1dfc69c84eb09c6) (w 0x16ec2b085a7156e 0x250449c89331256 0x46407180c3127a 0xc8417c80fb005e))))))))) (q (q (q (q (q (q (q (w 0xa540398245063a 0xd0404a821b1542 0x15c16a81e103aa 0x81c0d780010092) (w 0x1261828225040a 0x21c41bf877d10d9 0x18642528cad0bde 0x1dbc3bb87070eb6)) (q (w 0x12ec2c3810312de 0x7543e48879101e 0x21bc3d2861103ce 0x21fc43e80f71102) (w 0xa741588a310582 0x15e02482070002 0x1d9c44684f10429 0x222c38f889b111e))) (q (q (w 0x13c429840958042 0x30e40d881d105a 0x16242a78287172d 0x254c4ae8a150e46) (w 0x30c41440c78d22 0x1d5a061c0c70332 0x3ec3b382f90596 0x350c04a8bc50186)) (q (w 0x22740108bc0812b 0x25448688ed1056 0x7740e380ab18ae 0x9641a089b303b2) (w 0xa546978073048a 0x6bc07b821b0532 0x2c141828205040e 0x1fbc06e8870812b)))) (q (q (q (w 0x292a061c87f1106 0x10b419e40c78436 0x21b43b7838700fe 0x161c25d8c570c5a) (w 0x1f2440780c30c22 0x220c43787a510f2 0x21fc43e80191102 0x7540f48341018e)) (q (w 0x2c1404a82d503c2 0x12410282070002 0x10ec1fb404980ae 0x24e449987bd0a66) (w 0x15e48688ed1282 0x2562dd86110071 0x242c4848907120a 0x13c1f140cd921e))) (q (q (w 0x13e09288650b9e 0x22543d380f5111d 0x23e206ec0211132 0x25f43b784f1050e) (w 0x6bc4b98b691402 0x8cc48440f59a86 0x223a07fc90f1216 0x374082c88b0966)) (q (w 0x33743fd40dd8042 0x237c48588f1111e 0x34d2085c47b121e 0x2d1c1a2897d03b2) (w 0x3d462b8129835e 0x12ec3f040f5960a 0x1441dc413991d2 0x12ec3ee405195a2))))) (q (q (q (q (w 0x9a447d414991ca 0x2520a6c1a90c22 0x226c44c88950976 0x225c3e5888b113e) (w 0x54609d8b60812b 0x16ec2c5882d0fce 0x56601085eb177a 0x2ef40ac897b1269)) (q (w 0x846cb89830bd6 0x16ec05a88ee82b3 0x56400f81490bd6 0x32dc5b08826816b) (w 0x1a5405a88e90fc2 0x26743aa876f0efe 0x2d604a802112e6 0x840acc13b1885))) (q (q (w 0xe1c62b888882e7 0x1c1c6ac84a5111a 0x12ec308896f0ede 0x226c44c88950ece) (w 0x22743e5888b113e 0x315c05b418d960a 0x1dbc34a8cad029a 0x25cc4ce8d0b0eaa)) (q (w 0x64e5828587177a 0x23444728c570109 0x2a8c41187b50a86 0x21658281931252) (w 0x29745148c570391 0x28d434788d513b2 0x209c40181031822 0x23a43dc87e1196e)))) (q (q (q (w 0x21449389371276 0x1f9a042c021160a 0x31ca0cac7e318f2 0x13ac0cac1950976) (w 0x1dfc2f7841d0ab2 0x842c389730eaa 0x52409c819d8952 0x314a042c18d010a)) (q (w 0x1f9441588070276 0x267c23d41a991da 0xf8c09288650b9e 0x350c19283270e7a) (w 0x1e9c5c987f08393 0x227c44d8899111e 0x1b444741d78042 0x242c48487d70ff6))) (q (q (w 0x7964558849121e 0x350c0e481d708f6 0x7be2dd84948393 0x24e449988070862) (w 0x350c0e4890d1282 0x6bc0e381cd03a2 0x12cc03d84fe83e7 0x4944328c350a0e)) (q (w 0xc9c39e83e3146e 0x7ba03dc329064a 0x226444787f10966 0x8444b888b113e) (w 0x7de187890a83df 0x2b7c3f38151113d 0x365c5de81f70c22 0x5440a5890882a3)))))) (q (q (q (q (q (w 0x1a543b78d43178a 0x25cc3bf8983133a 0x16ec68a414b83de 0x242c48489070c22) (w 0x52c0f1847b121e 0x6bc0f789730efe 0x8408189a28297 0x1cf417085cf0542)) (q (w 0x1b2419983371a86 0x1ec0a581d913aa 0x34da0a5c1f3035e 0x272424a80690ebe) (w 0x18fc3bf878912e6 0x24340d78d55100e 0x24cc2dd80d11282 0x52c47689411272))) (q (q (w 0x1fc4259850080d3 0x222c44f889b111e 0x107a03dc02100f6 0x7920a5c32704b2) (w 0x1f5a0a8cd4301ea 0x22ac424890b00da 0x63c3f341e5973e 0x1a546cb81e5105a)) (q (w 0x7964b9899d0ede 0x200c283804d0a95 0x22e449d87e1104e 0x6340f2890910ae) (w 0x2f140a880af03a2 0x2332026c1af1a86 0x272c3d8881d00fe 0x7340858c570252)))) (q (q (q (w 0x6bc03d804d03c6 0x8407a404d960a 0xccc19b818d0e7a 0x1340ec81dd038e) (w 0x2fac62b88d8809b 0x23b449e8d55049e 0x844b987231272 0x2434068807b913a)) (q (w 0x2c14034814b009a 0x12400080f7035e 0x25744b7878c809b 0x16ec25d863b0f0a) (w 0x4944328c350b9e 0xc9419385d1146e 0x34c4308808880d3 0x226c44c88950b76))) (q (q (w 0x22644b888b113e 0x1b0c180818f027d 0x342c17182a70d32 0x15bc6cb822d0b16) (w 0x25cc3b78051177a 0x161c4a4899d0d2a 0x2be01087930e72 0x2e0c2b0849b1795)) (q (w 0x12ec3e087c30fc6 0x162c64288ee81a3 0x1dfc057801f01a2 0x1a543c9873912e6) (w 0x200a068c021133a 0x3d63f08827031e 0x1a544c180d111d2 0x844b9899d0efe))))) (q (q (q (q (w 0x2d603480b50112 0x40c14081731139 0x23b440387e51056 0x52c61740b5816a) (w 0x1f72068c325064e 0x22cc496892900da 0x1dbc6cb80af10a2 0x3522057c02112e6)) (q (w 0x4ec09b854318ae 0x1f043e187e30fce 0x42e01084bb0f3a 0xbf425f84c514e9) (w 0x1f4c31d862f0552 0x251c2c588ef0f5a 0x5242c3810b1292 0x1dfc39c8695015e))) (q (q (w 0x25cc3c9899d0ede 0x2be0c68021160a 0x1f8465b8c53104d 0x214057810b91d2) (w 0x840d4818d0042 0x2c1405a80d1031a 0x2be2768672810b 0x79c0ea81e90109)) (q (w 0x4024804d03c2 0xd0c4474049835e 0x18444cf404d8042 0x220c43987c90fde) (w 0xda068c87f0032 0x86c55082950342 0xd3c1a68c1f01f2 0x3460688880806f)))) (q (q (q (w 0xc7417c80fb1549 0x2a8414a807304a6 0x307c02180f90436 0x46a180d1006e) (w 0xd3c1a68049035e 0x43403340378652 0x34bc18e82f9005e 0x307c07c821b052a)) (q (w 0xd340f181cd197e 0x401b8329069e 0x288c55e40378092 0x1fc44d287ca80cf) (w 0x346010889f111e 0x4a614c81a105f1 0x6b43fe80b105dd 0xa4c2d68ae305ee))) (q (q (w 0x242a058c0010ce6 0x1ff43bf890f0452 0xa5c053813792e6 0x16e400086730162) (w 0x25046aa824c8163 0x2c40944151921a 0x433981d10aca 0x2c60d785b902a2)) (q (w 0x2e7c3bf826b0c75 0x1dec447412992e6 0x237c3eb881d0ff6 0x34414b82450252) (w 0x21c44741738b72 0x1cc09488df103a 0x16e406881af02e6 0xdfc5ad8b8e8253))))))) (q (q (q (q (q (q (w 0x1d743c188ff083a 0x227c081813b10ea 0x23bc404882d0fce 0x5440588129121e) (w 0xd04172806701a2 0x6bc55e85b904f2 0x350c0008673069e 0x1241a68037141e)) (q (w 0x17c422189768163 0xeac12b85ad082a 0x34bc4d980ab04c6 0x333410d8aa1052a) (w 0x7740e38333066e 0x2c141a78c1f0162 0xd3400080370ce6 0x149c4f140b18092))) (q (q (w 0xbe44d9810d01a3 0x2bca094c2991a5e 0x11ca0b9c2970b5a 0x17ec075859d06e6) (w 0x16dc1ea840f02da 0x27c0688b05021a 0x88409b81730526 0x19c2dc81510252)) (q (w 0x2af413c834105d6 0x1c8409d8a04813f 0x3ec08686e9106a 0xbe412280731366) (w 0x34614a82991a5e 0x4ba023ca27008d 0x344110804705ee 0xb94175809f0952)))) (q (q (q (w 0x283c55e82790682 0x78c0e681d90086 0xd3c01b86730162 0x1240d78001069a) (w 0x2b9406c880c806f 0xbe401783ab0156 0xa546978597063a 0x31c10d8aa119ae)) (q (w 0x7841a6832701f2 0x307c0f481d503ce 0x25942fd402f8572 0x26cc0558ae501b2) (w 0xa5414c8d2f0b5a 0xdcc5538d78808f 0x1db42ce8b5b06d6 0x27e60f80d90bf6))) (q (q (w 0x1dfc34a814d0c75 0x1bc2058c973133a 0x18ec275861101ce 0x2942068c7810c7e) (w 0x1f9c46d8b8f00fe 0x366477882d0f7e 0x1f94415877b1139 0x2c2075c8ed100e)) (q (w 0x12ec06c40b181a2 0x2c447787e701a3 0x91412d85ad01d6 0x16e400080430032) (w 0x2c461b82968163 0x19c0238221013e 0x283c5828abd04f2 0x6415c802f069a))))) (q (q (q (q (w 0x79c0ea81e90086 0x6bc024803703c2 0x1a414040378002 0x2c14023c2b10296) (w 0x8e40278c748093 0xc9c17d83050e7a 0x350c02487cf06a6 0x1e1425982408093)) (q (w 0x5ec11c81250716 0x52c5168c350e7a 0xd4c19382b1064a 0x3dc5828049060e) (w 0x401b8329061a 0xbec181828c8093 0x332027c2ad0562 0x27e6a181c90ea2))) (q (q (w 0x201c3f281bf00ad 0x27e04f890d1aaa 0x75c07f875108f5 0x24343a8807a8163) (w 0xa74582809f0162 0x27e6a182b70562 0x1fec447869512e1 0x37423d899d103a)) (q (w 0x1ec4662881c8163 0x355402b40cd981a 0x15e06680b1121a 0x2432058c0cd0161) (w 0x33402b80b100f6 0xd0417480fb0222 0xadc1568b05013e 0x35544d34057853a)))) (q (q (q (w 0x14448689411266 0x16c44b98d8d0efe 0x1341378279160a 0xd0417d83071a86) (w 0x13602b87cf06a6 0x4941c580211779 0xccc1708c350472 0xab4158804d1a86)) (q (w 0x842598bbc80af 0x1cf411c81250716 0x275c199806f05c2 0x13415882ad00ae) (w 0x1ee183834a80af 0x15c3e78353066e 0x407b8049009a 0x28a463c4049806e))) (q (q (w 0x2cfc4b784eb0ee2 0x1f2400e86110976 0x2204441886f10f2 0x2b6c000887f10fa) (w 0x2c1402380370092 0x203c15d80c2803b 0x17c0c2876b0992 0x21dc4408c83015e)) (q (w 0x124000801910d6 0x30b42f54047806e 0xe2c0a585d10b76 0xac461a829d160a) (w 0xa040928273064a 0x28b451880470562 0x400e8273064a 0x1a200ec329061a)))))) (q (q (q (q (q (w 0x163406a82390296 0xd4c1938307060a 0xdc000801d0f9e 0x157c1d38ba0803b) (w 0x32b420e80b703e2 0x1dbc3aa85871876 0x14242e1885c808f 0x31e431d862d0a16)) (q (w 0x24ec401892f03f6 0x11c49b88571172 0x1363bf89830ede 0x24dc49d84eb18f1) (w 0x15e254819d0ab6 0x20c0db81bd0fd1 0x12d402b804d016a 0x25cc3aa877f1306))) (q (q (w 0x31e2026c0950042 0x1ddc514875b0136 0x18442c3896f0ee2 0x226c44c88951a62) (w 0x1a6010888b113e 0x25cc5de80471a15 0x2cfc5908180808f 0x31e430184eb11f2)) (q (w 0x24dc49d88031132 0x1dfc4ec8a5d008e 0xd0415b8973173a 0x95414e8069055a) (w 0x43398037009e 0x2252023c01d0092 0x249c3ee87ff00da 0x2144459892d1252)))) (q (q (q (w 0x208a023c01d008e 0x5840c987ff0362 0x13402380850106 0xadc156834105ba) (w 0x433980690562 0xdc024801d053a 0x15c6988c72808f 0x1e04254855b09d6)) (q (w 0x12403480470292 0x11e01b801d053a 0x9543968cdb0b51 0x6f412780851642) (w 0x230c40387e50f7a 0xd04023893d11da 0xab415b82b10092 0x400e8673009e))) (q (q (w 0x840704047806e 0x173c61a8239024a 0xccc4ea82e10716 0x19cc15682b1008e) (w 0x1b62023c001003a 0x11a41c683850a16 0x128c2528c7908c6 0x1dbc3b887071452)) (q (w 0x20d4308804b12de 0x224444288330fe2 0x222c44f889b1132 0xaac26483a28097) (w 0x107405b855d0abe 0x1d543b78c3b195a 0x161c5de89731a16 0x13e0d98c42809b))))) (q (q (q (q (w 0x200c3dc8827196e 0x12e0258021009a 0x1362af8cc90265 0x208c5518021009d) (w 0x12c3ff87b5112a 0x44c088804d0952 0xbac17480fb021a 0xac414e8341041e)) (q (w 0x12e18382ad056e 0x4943ed8021162d 0x1bc51882e10716 0xac4024804b0666) (w 0x400e8673055a 0x562025c037008e 0x3ec088882b0366 0x8419982e9100e))) (q (q (w 0x12c44e82390f7a 0xac415b82ad008e 0x400e8673006e 0x842d88088808f) (w 0x1446c6404b960a 0x13ac3c08194809f 0x12c02784a90ab6 0x12e1a0827904de)) (q (w 0x157459f8be11661 0x6c40c7404f95b6 0x34e4275804f1056 0x1dfc34a85b11266) (w 0x201c0108973133a 0x250449c87e5113a 0xcdc137804b11da 0x124582807b04f2)))) (q (q (w 0x1f3c000801d0ce6 0x11c1a9830705f6 0x1f3c395401d806e 0x11e4e680af0572) (w 0x19cc13c826f0acd 0x11c10682bd064e 0x760008037003a 0x1f743ff818f1045)) (q (w 0x226201bc8e5112a 0x20aa024c8e901ea 0x1f9444e8807031e 0x14ac3d3404b91da) (w 0x332c033404f911e 0x28c2b9141e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8590704687),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,557135888315051691075982991500),(11,1835103),(12,95663820357678),(14,16912482398),(15,1053925883809448025),(16,516155),(19,6678473543791827665040),(21,70375254507567),(23,9298244504367419220129),(25,1139534415481405600),(26,123705729695894),(27,708157923351723369902740586528),(28,36574286196933771584536624),(29,873791246241448070),(30,1085481323139809415),(31,911196412506542171149054984240),(33,16174530623),(35,1085462078934466606),(36,5801363414084115209633526560047136),(37,708157923351723369903948546080),(38,4564077006535383658608659358941318),(39,7139962833843351622924513080459296),(40,9298244509315154436252),(41,10603716638),(42,85837127731335800146763787),(44,39881261825121890560614788444459614240),(47,11342708881),(51,9298244509314483323048),(53,16616688715103144019930474951534026758),(59,2821370976075327387642386829798384794898530463),(60,512568232405135836324976926801),(65,5829873772406635765784),(67,37221649666865500105352687783472521230),(71,34760011924705551143452694),(86,849255280063983366013995630606),(89,684626314170916880),(93,981834202629136455),(94,1085491215993135257),(98,9297857146967152361567),(99,1058448728581857449),(101,596758433233548811791408177292),(103,3813771833754696856494170984067064684613976086),(104,343038856682194527429620403550577699848217),(105,916177787583101432530488442964),(110,4868332958234364571471216277585952),(115,120960977551507),(118,386577386038278509654456906192164514570246),(119,1008923428546789520),(120,8892357587952331268290),(130,1008908579233275962),(133,39880612792969961527344924142053343264),(135,87421443252359),(144,102264782659642),(145,5829873772406635765791),(147,87421711687819),(156,1080947481573720153),(159,138549069258782),(161,5866762749257175728218),(164,83571004719193),(171,8117553796210056487051),(173,68917073743779361365590176),(176,8855148809891132743705),(180,139098824589342),(181,837756402579759239),(183,8412728724089973891266),(188,16174653608),(193,828758000223346835),(196,7158124917955404873866),(199,708130115437997659825648148505),(200,124806650757288),(207,626470506366924345523415040161),(209,8855148803289835233310),(210,5866771764703841624203),(226,120410483581133),(229,139104395583661),(237,72846193360509895997669536),(239,2332702436106670082195404007612430),(246,2089335797133173826439968242941962),(248,1013424278790733976),(250,8855450582408893153424),(252,873796743799586950),(254,9297861642867312123931),(255,72543851139562404920361104),(256,9335137992516986142927),(264,107214464712872),(270,35063092006408789468790858),(273,95668787273862),(277,7302553858654636807934968194465862),(280,32644945066125572801159182),(284,98967590600824),(299,72846488553454369823391887),(303,6862972516324592582815),(305,1053944578930204810),(307,123709823778973),(310,14630510679),(314,15772237994),(318,8620303888645783627377463232553007),(319,423372453121941519),(320,12550733944),(333,932341341542989959),(336,326705303637966283191929257871357973823520),(341,119310971953354),(343,8892141388779454971934),(345,96218610016398),(351,13318999609771288756258),(354,139104060408025),(360,1378133375302656018),(363,1013429227063165089),(365,102266662445202),(368,837768498281513018),(374,1058466322915647688),(392,139104395952333),(393,172627285393450),(394,172627285393434),(395,172627285327898),(397,1414162721943142426),(408,299616552193190518950048956448),(415,6863017556718577172626),(420,213859239837726),(427,188022595977283),(438,129206576603341),(442,1085491218744606873),(449,8707921672960638042284),(453,98967926202470),(456,316950433158366410535554383914),(458,936862535504167106),(462,4868288379698638787930965489991712),(463,8265069165717538734161),(465,1026942225639629000),(466,68916852324294334302339214),(469,7342632900436203716742),(470,9335137988668561154249),(471,132506990485680),(472,316949224232528776009641058360),(482,2028466291749516073564784185065478),(486,12175328519691929477130),(488,1085496717980852429),(494,8707921672962785788108),(495,1053955576194228362),(496,1053962173263995018),(497,810742502202245148),(505,1085495068646301872),(508,309521584070648513799190732847),(509,8892326058356624605360),(518,71031550036293416108949663),(520,264948790594866604011866636302),(548,1085495067438088337),(558,72543814313632103021019278),(563,986403777853776011),(565,9335119933581074186256),(567,132503500431505),(570,14228807826),(583,95668115595310),(597,927820696128970767),(615,123709823770769),(622,8412526041763293757582),(631,87971601817747),(641,109413085282471),(642,123314123386407213708361757),(654,1544798451580813394),(657,8412728729037172129949),(665,871582327928887973896339587089),(666,4169401060405654708286),(667,10551974491763392094230),(669,12765628834750780792858),(689,299615645461932319828399562769),(695,1693423836756484184),(699,16443449524),(705,891425031574052344718489354278),(709,138546586230870),(710,101716503920686),(711,13355924648408021327914),(714,132506722099345),(716,2292167330180429690711001501270038),(718,15638003880),(739,1634875391997780076),(741,4103505916690493054526937070523963172245274690),(743,810742502202212376),(744,1053941280395296874),(745,1026919682631098536),(746,9335079443522806939842),(750,1080994218401956012),(751,1135037413930541228),(757,13577348635934797389872),(780,103367622207080622914215958),(783,16443408564),(785,15637995688),(795,28413151371721600143802394),(805,927840490828922958),(806,233105055793214),(812,100953939423923432374001678),(813,14905550244087023403104),(814,14351864145614343323654),(818,14315123789751604543522),(820,15089733908562725388294),(822,2535581007247903430780451618676762),(823,68917073748282960456048834),(824,8412728729038447247554),(825,102266259095598),(826,3547451),(832,3547409),(834,981870484633411611),(836,3416349),(837,3547421),(842,3514655),(843,157788509290558),(845,837755298369495067),(846,14499591248083033849922),(847,708167594684214036332414230542),(848,990912328437547147),(849,9335079418780842295464),(850,70730204065589858589425678),(855,32644945174231755805507610),(856,68917073739274111799541920),(857,3481903),(859,3547439),(860,3984978645767281827866),(866,3350841),(873,237503102304318),(876,2028448957264014187361744988487686),(877,14647165200672710262850),(879,2777395),(880,14942313105852063088706),(883,8670987639222433071242),(884,711649014735487006),(885,80273610948710),(886,579422437386288075773136437442),(888,80273610948722),(890,76171219020326789786992841),(893,3481935),(894,3514703),(896,8265123242997524987979),(897,1080944184179867760),(903,3514711),(908,132505715417249),(909,3514715),(918,80273610948728),(920,1053922586415644778),(922,1085491220020134095),(923,36573585135081780064796704),(924,3449191),(926,1008905284121591904),(929,114852565094406983399596124),(930,3947868970543292301326),(937,5940563222603443593246),(941,3481969),(944,711654509138894875),(946,9298244509318241714379),(947,837756402310529047),(949,72543850995425226544849040),(953,264946673646399610962649014289),(954,1414189110826229786),(957,3209999204295301636121),(965,5940540708451315343375),(966,98967590600806),(967,3383667),(969,230906032537662),(970,1544791853705740358),(980,856689267271199337875698573341),(981,8855364976073895190575),(999,12148146336),(1005,98967590600818),(1020,7342811698354348181614135569932316),(1030,76171219020332837100937416),(1052,76171219020332837100945608),(1053,1414180314733232157),(1057,113643491624267574021652505),(1061,14564253830),(1066,10588994098295986184221),(1068,14056963983500848717912),(1072,87971601694743),(1074,1135006073687965820),(1076,10603716655),(1127,109412398870107956040917039),(1145,981883686357368922),(1187,196819561537603),(1189,1026942225639678146),(1190,96768365944985),(1191,91276186993368266130579473),(1192,3383655),(1194,123152886472800),(1195,12322888959833724805134),(1198,3449209),(1202,15637995654),(1204,123705729695886),(1205,711616023278788623),(1206,1058466322915647503),(1207,13872496542763753201752),(1209,227057741840446),(1210,1085497267870892232),(1214,38689205319405182097276960),(1216,36574286196931022469922886),(1219,1058466873409659027),(1220,3481959),(1222,1058466873409683663),(1224,13392912720395093475376),(1226,38689795660254835611516976),(1227,3547423),(1230,235304079048766),(1237,1139498127167578203),(1238,747772005199160331514836926478),(1241,102266930585735),(1242,123705729663118),(1243,1139543212648366288),(1245,68917073743779359821660314),(1247,129206240657503),(1248,1085491219751624864),(1249,80273610948694),(1250,8633913992245169733770),(1251,86871955701790),(1252,3514721),(1254,16174620832),(1255,1085491219751575712),(1257,14631026783),(1260,3416379),(1261,2580767),(1262,68917073739269163795890329),(1264,1134987379708313724),(1268,68917073748282960992862402),(1269,76472970819351584162988192),(1270,9335079445721024839833),(1271,9335079445721964413122),(1273,13651113095330943262770),(1274,123709756661965),(1275,12765583798204147130397),(1276,711647911263723535),(1277,67705712620638843091812430),(1279,1414189110826254383),(1281,8264857495984155508782),(1282,28411933665912711857487886),(1283,138549069316191),(1284,13825720415),(1286,15369715807),(1287,138550948733084),(1288,14765744323),(1289,16980418780),(1290,3449175),(1291,129207784562827),(1292,1906764406486890646808698917437462),(1293,16175136941),(1294,76472675612895760893886644),(1295,87971601719431),(1296,123705729687688),(1301,626470506366924345523415040176),(1303,837765196256469035),(1307,98967590600790),(1308,14315123807345938333762),(1310,139103053267039),(1320,217903743633626957657296543758),(1321,932341891634348177),(1322,30225248653401504820248600),(1324,100948885029553636389298190),(1325,279806791001833873330267201553),(1326,3416411),(1327,27506309415048039130251290),(1329,1134993976173994014),(1331,9298172437973059895374),(1332,97315437125678),(1333,2744607),(1334,198094285153421644000561152017),(1335,16913268865),(1336,123155906568222),(1337,16107962497),(1340,123705729638542),(1341,62871780463815627174445190),(1342,13423403142),(1343,15369224287),(1344,16979918934),(1345,990912328639307915),(1347,13087522911),(1349,8892344067255361183910),(1350,13208413754460270542886),(1352,10604183647),(1353,1139543212648169648),(1354,1085491220019667089),(1355,1053929181136314398),(1356,8634085096041432768608),(1357,15033442406),(1358,232747236229651964539936358414),(1360,11745435790),(1361,837756402579324955),(1362,38689094494794762149871630),(1363,132505715417264),(1366,76473450479740094625972418),(1368,1080987070167130256),(1370,594267439737468380210417491995),(1371,3383659),(1372,309521584070648513799190675530),(1373,76472970819351583693226144),(1374,132506990280872),(1377,319423290368873197568212156442),(1383,1135009373095297180),(1385,1085463729074946190),(1386,1135037413930401964),(1388,35063091988392191936053318),(1389,123708816752792),(1391,1134993975368638494),(1394,1085491219147604166),(1399,981864992377716831),(1401,113813010628742),(1402,120410416078987),(1403,14631419999),(1406,15369617503),(1409,13355960682153647882282),(1410,227),(1415,72846488503903778604712080),(1420,1139543212648317098),(1421,139104060407925),(1422,86441553765684210439553055),(1423,1139544862318485724),(1424,120407261962387),(1426,227057741840443),(1427,927821796849270879),(1431,139104060407989),(1432,11745468558),(1433,15385071005063971299375),(1436,47524647472956074956047890093449797664),(1437,139104597278829),(1438,3416427),(1439,123709823721632),(1441,128656685744223),(1442,113259362115600),(1443,1080977169931051089),(1444,113261375381550),(1445,131955220676703),(1446,927828394320977935),(1447,14630568031),(1448,119858445148206),(1450,131956025983071),(1453,1058466322915647686),(1457,2842911),(1460,38689205319407381657403424),(1462,1058466873409741007),(1464,70730278001252019864174786),(1466,13356005721448725102666),(1467,104576695600647841765384221),(1472,76171219020335037466517712),(1473,86441664356061815668711446),(1478,114363102093451),(1479,1135020364117237831),(1480,139104060408020),(1482,120411087610010),(1484,101166412464273),(1485,97318457368710),(1488,936862535235526815),(1495,13577744960948678787176),(1496,198094285153421643450671120401),(1497,114363102478471),(1498,123709823844433),(1499,1049453076279804103),(1500,1085491219147604103),(1502,36574286196931022201487422),(1507,8855419025868774957083),(1508,11142585555746354970638),(1509,13208413754460270772294),(1512,284757342233196325944452268058),(1513,936862535235461255),(1517,71032804631083553853604034),(1518,123709555343519),(1519,123709823844511),(1522,12765561280205473407007),(1524,1135028616763613340),(1526,101166882218129),(1532,1053944579064004651),(1533,86441553689108172293513230),(1535,13577744960948678754352),(1536,123709354016928),(1537,16443400372),(1538,9335137994165515296968),(1539,279798327893830694733579763729),(1541,86441110967250403264249873),(1542,711654512695975969),(1544,86441406115155032525709329),(1545,76472970792326687394119834),(1547,15839617226),(1548,8634058125577939419334),(1549,9298244509318241714380),(1550,623994626214566606479017214155),(1551,16175112368),(1552,9335151511563212128460),(1561,86441553801714655652192281),(1562,1080962878159519856),(1565,124525262923408076350095440),(1566,8265082710607321956496),(1569,38689094494794762149904406),(1575,70730204164734479723225288),(1579,9298240006267967594703),(1584,299607786669183913019509448718),(1586,8412701700842472407194),(1592,990912328840200339),(1595,123709823778975),(1597,132506990485703),(1599,120960977633482),(1600,8634067138824843673804),(1603,13651113095330943262802),(1607,8855274904080005603375),(1610,87421308977238),(1612,1058466323519676623),(1613,9298244509316563935374),(1615,16979918968),(1617,94909310753731288864063535),(1619,8855491099955487432747),(1620,68917073685218818488672398),(1621,68916409543866678024216671),(1623,119856901996639),(1626,7600896314770914394139),(1627,8855274911783164182555),(1629,1085496717980590253),(1635,14020088512500852285469),(1638,8412526042313250930856),(1641,810742502202261534),(1651,8634067138824709456076),(1653,9298172442926029996188),(1656,132506923172013),(1661,72846340947976033335263408),(1672,39879111721326829139870044884622843918),(1673,1080994218401956011),(1676,100949106403997718168330257),(1677,70729023428980979902275750),(1679,1139543212648267957),(1680,7490215850328657715346),(1681,810742502202146832),(1684,13355929156955920621615),(1685,1058466322915647630),(1687,96768768655499),(1694,11745435808),(1695,1080981022584717456),(1696,8080547694432385982598),(1697,15033630809),(1700,389317259151364486271167869979800128192543),(1703,8892344068353730928655),(1704,8634058125027780444298),(1708,12618090910408166268950),(1709,13208386729564038815782),(1710,71032804604059206437519502),(1716,596758433196655324194147631256),(1721,927820695726727249),(1723,1026922431678636204),(1725,23021338347661456369435631926623548306756984127644),(1727,94569275564146),(1729,71032730817082911062605962),(1731,34396370772123292588981580938084605977),(1732,101166680875153),(1736,76473450479738993033724076),(1737,1139543212647989422),(1738,8670987648569691291822),(1740,9298212957725321977899),(1747,316949224232528776009641082936),(1748,4868288374861791797825781247754272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1305685 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e3f181b11009 0x1fc43d3807d17f5 0xfc47e4069911a 0x1b6195801c807f) (w 0x356a037c9ad1049 0x242c482890712aa 0x6f43d0407b9212 0x20e09180830fd2)) (q (w 0x603680010ce5 0x21601080dd1139 0x84044c33505c1 0xaa42b18664812b) (w 0x1f2c44787a7054e 0x22644488833112a 0x841a48085113a 0x6b41108d408137))) (q (q (w 0x2bd405389c50312 0x25f42758a11168e 0xa6204fcb6900b2 0x2f2c1c3834f1406) (w 0x241c03d85610426 0x24244858905121a 0x1e4c39c809f11be 0x7440e68d430136)) (q (w 0x62c13d81af03aa 0x1b400e833b0002 0xe1c5d0864a80f7 0x1ce420e8bcb06fe) (w 0x161c3aa87930bde 0x8e42b08b250042 0x28dc2e882e1186a 0xe2c14e82b10fb6)))) (q (q (q (w 0x1b403d833506a6 0x1ee000801d0672 0x34ac22e8ab118fd 0x1641ce80a707aa) (w 0x350c00e807b0676 0x7540e881cd0136 0x413d818b035e 0xe7c4ab409f80da)) (q (w 0x2a8403980a71406 0x267437e83350e7a 0x27c46f8909120a 0x73404d801d0672) (w 0x62c0d781d503a2 0x26e036800104f6 0x17ac2dc840d0b61 0x8e4010864d0eb6))) (q (q (w 0xac410882e1186a 0xcd41a9838b053a 0x1b4582807b0136 0x1ee000801d0672) (w 0x8e43c684bb0761 0x173c51b82e1186a 0xc0c18383050672 0x1b400e807b05f6)) (q (w 0x26e19d81ea80f7 0xac410d8d1b0529 0x8419c8089013f 0x226000806d003a) (w 0xa82057c04f1131 0x1cf42e7897d1b0e 0xcd4058ccd3146e 0x2240d7807b1a86))))) (q (q (q (q (w 0x400e8339013e 0x1b1428240b580da 0x15fc1138301086a 0x25f42a58615128e) (w 0x15bc4b785871b4e 0x8e43c6873d0ac2 0xf8c3ed85d1186a 0x1ce44ae899d1392)) (q (w 0x27c19a80b78f26 0x1b4000801d0672 0x8e4259873c8187 0x1d433440cd946e) (w 0x65c08481070a0a 0x12c409d85370a66 0x2274403882b0f7a 0x23b442f88c1123a))) (q (q (w 0x30c19a80cc81ab 0x6bc05a811b03b2 0x7419c809f0112 0x173a05ac06d0002) (w 0x334c1f182e1031e 0x79c061c3351502 0xce404f80b503c2 0x6bc03d8001003a)) (q (w 0x1b4044899d0d2a 0x12c6d380368113 0xacc17040b58092 0x166444483350132) (w 0x226444a888f0ece 0x6bc010809b1116 0x352440b40999a86 0x255c52887528137)))) (q (q (q (w 0x3660d7809b070e 0x1f5a06ecda911bd 0x26c06c89570852 0x294c039803701ba) (w 0x86c55086950dfa 0x350c0d780b1133a 0x12204dc1eb056e 0xcd44ce809b0d2a)) (q (w 0x1ec19c8099035e 0xcec00e806d0002 0x29543194049803a 0x1c9c198895d0c2a) (w 0xa9c02785870876 0x223c3d38105044a 0x22644488833112a 0x254042889d1136))) (q (q (w 0x39c03c404f8042 0x2d1c27583d5142e 0x2c144be8b6900b2 0xcd45508ccc80f3) (w 0xd3c46f808700e6 0x1ec03c8903103a 0x272405781d90002 0xce408d804f133a)) (q (w 0x1240f1801d0112 0x2d1a042c06d035e 0x1640cb841d12da 0x242465b882712fa) (w 0x1ec4ce8695010a 0x46c0f1804f03b2 0x6bc04483390092 0x1cda02cc01d00da)))))) (q (q (q (q (q (w 0x23943d6843b0b96 0x130425988a311c2 0x272434a80d5097a 0x216326875b133a) (w 0x28e413f84330bdd 0x126c083865d151a 0x2e0c00dc01b00ea 0x255404384b7095a)) (q (w 0x21243fd881d0f62 0x241448689011156 0x6bc042888f11be 0x1e4c39c899d0d2a) (w 0x242203ac64d0eb6 0x1d449c88e90966 0x78c0ec804f00b2 0x1b431a80490236))) (q (q (w 0xce42cf81af00f6 0x1862024c089003a 0x144c4c3404f815a 0x2ac01d804f111a) (w 0x2a8469780731366 0x224c19a8ccd0436 0x1fc41a78d77110e 0x222c44d87cb0ece)) (q (w 0x84029889d1126 0x79c0f08339035e 0x1d9c552405383d2 0x33c41440599022) (w 0xb2c17c80fb154a 0x1cc12280590626 0x30c10d8aa1052a 0x2d401b82fb069e)))) (q (q (q (w 0x1b4c34a870f0cea 0x78419c81af133a 0x1ac0ba403783ce 0x1a1c08080fd023e) (w 0x2c9462182e305fe 0x1f4c34d8da7177a 0x206444587f70f5a 0x228c47088ed11ca)) (q (w 0x7840d780371082 0x6bc08581e903ce 0x1b402981e703c2 0x74044807b0002) (w 0x6c0cb40378092 0x1a5439c875b1886 0x26743c9864d0276 0x1f343e087c30f3a))) (q (q (w 0x12ec2c387d90f8a 0x8425b84ad0292 0x12e34b804a8037 0x65c0398aa10185) (w 0x206434d899d0d2a 0x840d7804b0036 0x4e449c401b8242 0x79c0f480370036)) (q (w 0x7419c804903c2 0x6e03d800100da 0x1cf42e781b90161 0xde170802119a6) (w 0xcec15b8c0d016d 0xdc17d811b06a6 0x8e43c680211b4e 0x1b404f873d05c2))))) (q (q (q (q (w 0x6c19c833500f6 0x1e201bc01d0002 0xd4c19d82b7181a 0x1ec01b8da705f6) (w 0x1b417080210472 0x34f439e8c350f1a 0x6c19a80010672 0xce419a80cd003a)) (q (w 0x400d8d3d003a 0x144c3d488f2806f 0xcec2ae83e309d6 0x25cc38d8c3b083a) (w 0xb8401087db133a 0xcd469e8a370b0e 0xa744ca40498672 0x173c20e830706a6))) (q (q (w 0x12425484bb0abe 0x1e340108587006e 0x30d41708a370472 0x6c19a83391a7a) (w 0x6e000806d003a 0xde19c8d3d1869 0x2aa024c0691021 0x3041f8845503aa)) (q (w 0x2a4c12b85af075e 0x27c69789b30b9a 0x2c14182821b1542 0x307c19a8ccd008e) (w 0x413d82b90396 0x600e806d0036 0x27da00dc21b1a5d 0xf54579401d88ca)))) (q (q (q (w 0x24a41c388d68097 0xdf2029cd59094a 0xad400d4059980a 0x36441378b188037) (w 0xde41fa897480d3 0x1ae60c841506e2 0x1b61bb843f00b1 0x1d615a821b0529)) (q (w 0x2af203cc6431455 0x17ea03dc29d0b72 0x60c17c82371736 0x2bca042c0df01ca) (w 0x2c0a032c06500ba 0x28c4da40878776 0x5c0e98a1e8113 0x2663588016812b))) (q (q (w 0x274c57b8caf0111 0xd204dc0170006 0x150447340ad822e 0x16ec4c840af904a) (w 0x11d2058c647119e 0x59401a40b583ea 0x1c2f987ce816f 0x283c2ce8a1b0706)) (q (w 0x157459f81ff00d2 0x25400186e709b6 0x2840ea8b0515fa 0x45c4da80231442) (w 0x236a034c155002e 0x7fc3368b3f0a26 0x30e00b8b4b0f56 0x27343a2807b0d5d))))))) (q (q (q (q (q (q (w 0x234412585610186 0x1aba03dc88911ae 0x2d2c1828abd0b72 0x1d1414e82a506a6) (w 0x239444585610496 0x2d0c03d853f11d6 0x8c5a48a2100d2 0x7544da80730142)) (q (w 0x2d1408b8017026a 0x45c00b8035012a 0x22408b8017016e 0x281a034c017022e) (w 0xa943a2407b8162 0x4ec47480af00fa 0x68c03d40899032 0x300c59d85ea80f7))) (q (q (w 0x133c27181a3066a 0x20b455b8a3d0eaa 0xe941dd8ab90b56 0x282453f8009002e) (w 0x208c2b0848f1522 0x25603488271052 0x145419d84cf00f5 0x209c2c3809502d6)) (q (w 0x158424788110496 0x360c05788291046 0x1f0c25d8003160a 0x29fc00489dd0a82) (w 0x2a44504801713ea 0x5ac5ca407b80d2 0x7c451e81e10e6a 0x111401e880d00b2)))) (q (q (q (w 0x29fc00480171772 0x7a465440959412 0x1fdc19d88ee8143 0xa9404480b78162) (w 0x15842c380a10f5a 0x23ac472888b11d2 0x244ee809500f6 0x2bc2478a9114fe)) (q (w 0x5c4fa8b051b06 0x1ee03480031412 0x28f427289c702d5 0x2c4208882d0776) (w 0x92c41381a30b0e 0xbec4d940959022 0x25742fd85851086 0x16ac2088749053a))) (q (q (w 0x2545dc84450776 0x208c3e1824b0ac2 0x2a442a088111052 0x1ec0498073091e) (w 0x27d453f800913ba 0x2560348a09002e 0x2242c382a5016d 0x1ae2044c0af11d2)) (q (w 0x123c44588190d36 0x5c22285f90b72 0x145413340a19412 0xeec208829d0142) (w 0x92c0448bb9088a 0x239444587ad0ac2 0x5c057809511d6 0x24c039848f1522))))) (q (q (q (q (w 0x360c03d80691412 0x2c140348a090006 0x32640be86b080f7 0x34ac6ae816f02d6) (w 0x1ec11080a5138a 0x29fc0048003002e 0x2b62001c0691412 0x18b403dc4930932)) (q (w 0x2b7c2dd827d0eee 0x20a454b832b140e 0x161c24780af0c8e 0x15044138a911046) (w 0xe603d80388127 0x24e03480930005 0xb4204ac32b0005 0x11f406b80d30dbe))) (q (q (w 0x181c4f9874305be 0x1ddc3b487870c5e 0x281c2c585bb04fa 0x23a42b08587012a) (w 0x191c04988eb11ca 0xc1868a9109a2 0x24e034848f015e 0x165c1928327000d)) (q (w 0x111419588390eca 0xc53f80931772 0x5c0348a0913ea 0x300c1b98c128127) (w 0x19145c88321065a 0xe204aca7f147a 0x4fc2dd8587152e 0x150441388231052)))) (q (q (q (w 0x15842c383908073 0xe447588e511d2 0x191c6898095140e 0x27d40578a910012) (w 0xa7414d8245002e 0x29400182210532 0x260348a090126 0xad441c832d000d)) (q (w 0x9440048445007a 0x884052829b0532 0x29fc00b89f50126 0x2600180691412) (w 0x2c141ea83210b6d 0xf545d9844118ca 0x29fc50480030012 0xe04d801700d2))) (q (q (w 0x1ba2004c06512d1 0x208a01cc9c30a82 0x209a01ec8e50a82 0x321a034c8e90a82) (w 0x26043b7849d0f1e 0x18b2049c07b12de 0xce44ae85dd1636 0x92c25d85ab0e92)) (q (w 0x150454b88110f86 0x22204dc5870c8e 0x23ac44587ad0ac2 0xcac4ee84cf0136) (w 0x28244fa8a7f150e 0x2bc03489d3002e 0xeec51e848f1522 0xe44e98a3d01ce)))))) (q (q (q (q (q (w 0x1ddc4b740898006 0x2a5c09f827d00f6 0x26e2c385411052 0x16ec04d83f911d5) (w 0x2bc2478089140e 0x22601e80691522 0x4204dc3390bb9 0x2e4430e8339013e)) (q (w 0x252008c09b0c8a 0x59c16c83231a26 0x5c50489f5150e 0x29fc51e801113a6) (w 0x274c00b8a0913ea 0x4604480030072 0x20a454b813f0125 0x2dd2044c5870a82))) (q (q (w 0x24e2b085bb0b8e 0x1dfc1bf89511795 0x13ac3378743082a 0x2562b0801701ce) (w 0x162c04a83bb0125 0x44503808911d6 0x29fc54380af1522 0x1a401e89d31412)) (q (w 0x39a008c0030072 0x441ea8c57147a 0x274c58280030072 0x143c23a40119412) (w 0xf600b84e909ca 0x274c00583d700ca 0x4650480030022 0x2eba032c4a91769)))) (q (q (q (w 0xeec3bb82ab0eb6 0x191c2548ab912de 0x1052034c5870b76 0xb12044c35f06c2) (w 0x1772049c51304f2 0x144c162809316da 0x26204ac01713ea 0x2844509809503aa)) (q (w 0x25600b80110a26 0x1a8204cc15f18e1 0xfd463f409b82c6 0x58c59340a186ee) (w 0xd2052c0e7007a 0x2c9c057c11502be 0x24c05085dd07b6 0x144c04a80a5058a))) (q (q (w 0x2f7c0018011002e 0x25600880170a26 0x1bac378861100d1 0x2784381872d0e62) (w 0x315c0018017015e 0x4404d8b05012a 0x1a6008801717be 0x26e00880af002d)) (q (w 0x161c2b0807b10b1 0x1bc430885bb0c72 0x270c39687310dd6 0x1ee32389e10e06) (w 0x1ec0b183d70079 0x315c00880030136 0x1a42758b05012a 0x440b1896880d3))))) (q (q (q (q (w 0xc04d8b27002e 0x18401e407b80d2 0x26c593816300f6 0x1a603480110006) (w 0x2740018009002d 0xd400b40098022 0x28dc1828076806b 0x26ac19a8adb0672)) (q (w 0x29c0ea88a511ba 0x5c1368c95136a 0x1d6c1528bfe80ef 0x1dac3c387ad03e2) (w 0x3146638cab19d6 0x26d40538b5100ee 0xd40a787f703aa 0x237450680170c8e))) (q (q (w 0x270c47588a516aa 0x9b44768c950006 0x2d5400488ed0b0e 0x1a41368011169e) (w 0xf2004c06915ee 0xc01c83d7171a 0x274c0048017088a 0x2e5411f80848023)) (q (w 0x112455380590b3a 0xd620c8a7b017e 0xcd401cc09f1999 0x212c01a82b90656) (w 0x1cd42ae8aad0126 0x29fc54380030a26 0x2400b8445038a 0x307201ac01113a6)))) (q (q (q (w 0x71453f82d7137e 0xf64e98017088a 0xaac4f489bf0de9 0x29fc54389c10aba) (w 0x274c00b8445038a 0x326c0f480a880b3 0xf439a850f06fa 0x11140e28a8700b2)) (q (w 0x1a653f89d3002e 0x2a44b280bf19f5 0xc034804b16b6 0x2c53f8a87088a) (w 0xf439a850f0022 0x274c004803500b2 0xbc0284011802e 0x16401e87350a2a))) (q (q (w 0x5c00489d3006a 0xa3c67d402f8022 0x12c5ad85b712ca 0x44582802f137e) (w 0x16401e87350a1e 0x5c2228003006a 0x29fc54389d30012 0x20342b987648023)) (q (w 0x11142898c76805f 0xd600480170022 0xf5401783b30ec9 0x11145ee803d8556) (w 0xd400480170022 0x1b4556806a806b 0xc5ee83ad1096 0x440048017088a)))))))) (q (q (q (q (q (q (q (w 0xd413688a5141a 0x29f41b88c1a8097 0x5a028c06b12ca 0x13bc296405998ee) (w 0x5c02c85530912 0x1641ec8aee80b3 0xdb40ea89c10556 0x5c222800300a2)) (q (w 0x12c01a80110012 0x15cc2ba85f48023 0x4463b8a08806b 0x11d4233404b802e) (w 0x143c2a98b21164e 0x5c57b80030096 0x28245ee80111412 0x2c9a025c0170022))) (q (q (w 0x2c9a007c00f0026 0x155c2408b2102ae 0x2bdc2878a090006 0x3c42878bdf002e) (w 0x282457e800f0096 0x5c004800315ee 0x19d418b40038022 0xf6c26f40098e9a)) (q (w 0x7544dd400f99ce 0x4e2e683dc8023 0x5e32a864f1275 0x2025c1fd11fd) (w 0x194449c40518c9e 0x29bc00040598c9e 0xf0c3b0863680d3 0x51c31b40778006)))) (q (q (q (w 0x2161e1807b8006 0x193c000c0030001 0x1de1258076812b 0x14ea034c00300d1) (w 0x1954000409b96c6 0x5e00b8940813b 0x146001805111b1 0xeba052c4510abd)) (q (w 0x92c18d40a78b9a 0x236432a88d4815f 0x24cc32a892e8163 0x23f432a88f8816f) (w 0x233432b88d8817f 0x1cf432b82388187 0x20ac32a8826818b 0x33e32a87bc819b))) (q (q (w 0x92c5fc8657120d 0x34e001830d0ce6 0x249a052c1e90149 0x1ef206ac92b0caa) (w 0xc5206bc655085a 0x16400b40d98ec2 0x204442a8048802f 0x126446889f0fe2)) (q (w 0x166001809b032d 0x128204dc0030331 0xc0cb40dd8006 0x3ae001819a81c3) (w 0x135207ac00309ad 0xc26940f78006 0x3f6001854881f3 0x129a07fc0030949))))) (q (q (q (q (w 0xc25141018006 0x41e00184d8820b 0x1022084c003080d 0xc205410b8006) (w 0x46e0018a9c821b 0x6208fc0031339 0xc34f40198006 0x49600186728247)) (q (w 0x2ce2094c0031409 0xc015412f8006 0x4ce0018a588057 0x11a09bc003031d) (w 0xc02940478006 0x13e001804e80a7 0x313a001c0031431 0x11142fc839507ea))) (q (q (w 0x4fe5b180f48273 0x4fa0a5ca5d01e9 0xa09fcc330776 0x372001c6490206) (w 0x22c528414d8f2a 0x192446d8b8f105a 0x84c14c801882a3 0x255c2c080731a9e)) (q (w 0x107432486fb1312 0x19644734157870e 0x276c5fd41598786 0x1fdc40c888b1076) (w 0x1194024416391ba 0x25ac3d64049911a 0x1ebc03e881a82db 0x5d603f809a82e7)))) (q (q (q (w 0x3820bdca6b0215 0x53c378417d8276 0x43e0d2810f034e 0x246048808d0de1) (w 0x3f608f89c901f9 0x70c088c1110fc5 0x1bc208fc1270f76 0x47e08a811f022e)) (q (w 0x47c40281bf0221 0xc2c18487da8223 0x35fa093c353023f 0x201419b81270582) (w 0x6ec0da87e30f76 0x6bc08888290372 0x49e1838d888223 0x47c0798b990fb5))) (q (q (w 0x1046bf40f3824e 0x47c07980418256 0x6d43dd8805024e 0x6bc0d388290376) (w 0x47c02040f38222 0x1eec402812702fe 0x4440d781bb036a 0x13c407e404181e6)) (q (w 0x4c449f84a90ca6 0x846b983070676 0x226c47d80a30046 0x54c0aa810f0de2) (w 0x8e0d5805d029e 0x1762a2833900d1 0x4b449b84a90a69 0x13cc02e811f08de)))))) (q (q (q (q (q (w 0x57c44d88fb0042 0x24446b815d01b6 0x20140e087bb012e 0x10441481ab0046) (w 0x8e08881af01e6 0x69c0a780910355 0x6fc41487bb100a 0x8c3f181b90386)) (q (w 0x24f2011c1af0222 0x27343ed4041813a 0x10449b83370666 0xb0c1fd405d835e) (w 0x25604a893e8123 0x2443ed82770029 0x114c54a87cf0abe 0x1eec0208937058e))) (q (q (w 0x201402b81bd1052 0x6bc45f87e300ba 0x24f202bc0231216 0x246c2ae89ef012a) (w 0x242c0d78375117e 0x20a202ec0570046 0x148c40281b3017a 0x3c43dd84c70ab6)) (q (w 0x246c1ba805d08a6 0x8c48581af117e 0x10449b402380ae 0xa944a740238046) (w 0x24f2020c18b10d2 0xe3436c40578cae 0x1194083405d8972 0x19242168bb08123)))) (q (q (q (w 0xdfc0398a50812b 0x38204bcae5082e 0x5d204ec6ff132e 0x28e324807f02f6) (w 0x172048c3bb0121 0x4040a0814509f6 0x285408380f91ab2 0x1194347869114ba)) (q (w 0x11940a38a5e80bb 0x3ce2898c8081b7 0x37207cc5210621 0xf1408440fd8a3a) (w 0xe0450a86fb020a 0x28c34886930712 0x40603f86490136 0x2aea051c1030145))) (q (q (w 0x1cfc115410f939e 0xefc3b4869d1312 0x15ac31583a106b2 0x2b6407e821d0c0e) (w 0x302a088c561070e 0x42208fc10914d6 0xe1c051409d813a 0x49e20e81088147)) (q (w 0x23e44d808f1119 0x262095c9db062d 0xf8404cc37d0baa 0xf72096c03b15e6) (w 0x412098c5af07e2 0x4220a0c4bb0206 0x34bc055414582b2 0x5d20a7caa10436))))) (q (q (q (q (w 0x79c3cf87c10206 0x6aa0a9c1af03d2 0x13cc07a41599366 0x2b542ef80a082bb) (w 0x57e32788ec8143 0x1bb20baca631055 0x1bd20bdc37d0ce2 0x1fc08f417f889e)) (q (w 0x6bc09580e0823f 0x572070c02106a6 0x113c338415d828e 0x6161d383a28303) (w 0x2fa0c4c4170832 0x3fc28987090296 0x100c20088e9002e 0x13ac254818911aa))) (q (q (w 0x15742af80fb026a 0x245c0ea89b512d2 0x174a0a5c073083a 0xd4c3e78b31046a) (w 0x21f415b82970532 0x245c03f808b0f72 0x6142af418980e6 0x235420b84190aba)) (q (w 0x61603989170312 0x12ec2898bc70005 0x6bc4748939002e 0xdfc0f387e103c2) (w 0x2e541be4189904e 0x22ec09a8bc7079e 0x23a20c6c827122e 0x12a41d3818d0006)))) (q (q (q (w 0x10641bf81890ab2 0x1f8403f88d5082e 0x7a40f081e70f72 0x52c4138185035e) (w 0x5a0a5c073083a 0x5a0c2c55d0a4a 0x4fc20a41898a26 0x27bc4f683a70fc2)) (q (w 0x23e45e388e9002e 0x61427581891006 0x245c45d855d0abe 0x584688413f8c92) (w 0x4fc46a818b0c92 0x24e425d841d0296 0x157a09fc41d030a 0x245c45d89ef0992))) (q (q (w 0x1f842ae841d002e 0x24ba09fc41d027e 0x2c140a385b10e8a 0x190c14e889904be) (w 0x30d418283530656 0x157419c887d066a 0x5c19a803711f2 0x15740c281891006)) (q (w 0x1074474813f104e 0x177201bc9090296 0x235404983f507aa 0xe1c26f8559058a) (w 0x23e422f8a510a26 0x23a40278c610976 0x5c20e89371272 0x19240a588271006))))))) (q (q (q (q (q (q (w 0x24c08188e88127 0x7a43dc87e1104e 0x6bc0ea81e103ce 0xcac65b4093924e) (w 0x24240498036827f 0x137c69084e2806f 0x52e32480008127 0x586000832b002d)) (q (w 0x61649a84fd1001 0x62613c86430bbd 0x2af20c6c33914dd 0x24f20c7c2050bb6) (w 0x49c2ae41938c9e 0x17340fa8c7e824f 0x139426f80630b6a 0x26a031c6f107b6))) (q (q (w 0x42437f89970296 0x20a40118559083a 0x3184010889a832b 0x23ac3f1893d0656) (w 0x138c4dd845f03ce 0x20a403f88bf1236 0x255c49441978a26 0x2ab42ac841d11d6)) (q (w 0x301c34989370df6 0x59c44d80211816 0xeec1e98197026a 0x8c45f891b01ce) (w 0x235c414807f0a26 0x8e3dd851300c6 0x20a40218c611279 0x31fc1dd81948087)))) (q (q (q (w 0x40c03f804303ea 0x79c0f487e30f76 0x144c41488d70ab6 0x8a021c45f11d6) (w 0x3cc0ad800503d2 0x246c021848108ea 0x26da011cce70a26 0x23ca021ca93047a)) (q (w 0x46a031c3050606 0x252c1fd411b80fa 0x59e54c890482b7 0x656289852107c1) (w 0x8e42c686570055 0x65e18283030e7a 0x2720ccc1030135 0x29c4015419b8786))) (q (q (w 0x195c447419d903a 0x22820d1cbf901a6 0xadc1a940898112 0x1d9c08d41a583d2) (w 0x66208dc7a71022 0x1e7c3e087f700fa 0x323c08d41998fd2 0x30d432a82388237)) (q (w 0x6a619a81a78672 0x29cc00b81e900be 0x30620dcc001036b 0x190c1d38b050706) (w 0x1574019852113de 0x3320b7c9eb02de 0x285409b810510c2 0x41c38e8717132e))))) (q (q (q (q (w 0x51c23283bb081e 0x263450b80bf0dce 0x5c5828c21127a 0x122424088ed113a) (w 0x5bc1bb8c010916 0x12a419d8807037a 0x1f9410289eb1a7a 0x5c53988c313da)) (q (w 0x2fe402041058412 0x24401f40418032 0x285c2dc8d830dce 0x640208383054a) (w 0x1cc1228128807f 0x86c1588aa1052a 0x29743ad86b3007e 0x40c608868f0d26))) (q (q (w 0x2c14476893d01aa 0x754403882b0276 0x27b43f2810503c2 0x195444e87bd1186) (w 0x5c5398209040a 0x91409f8128807f 0x2a8414a81e100e6 0x62c10d8d3d0562)) (q (w 0x2dc6538b028083 0x144c26f898d0776 0x1a3c22f80bf167a 0x1f404d8c6103be) (w 0x6dc08180410032 0x12ec06a89371132 0x22ec4f687e111d2 0x24e4104801714e6)))) (q (q (q (w 0x29e408b87028083 0x285c2db840f0356 0x5bc60084891842 0x34f456d857704be) (w 0x10406681d513d6 0x1ee41028207160a 0x29cc01f88bb13da 0x52c0588209002e)) (q (w 0x5a01fc1b90002 0xfe01f80010352 0x8e4020c64f10c9 0x2c60be81988123) (w 0x41614586b50d2a 0x41e111850317a5 0x1f043ea80db0fc5 0x36e0b18a510f96))) (q (q (w 0x1e9c3ce86850005 0xe06d807d02da 0x2ce03e80b302d9 0x48c34789d90629) (w 0x48434280b301b7 0xd4417c82cb0006 0x30040d781e703c2 0x16542fd83d517b6)) (q (w 0x26d42ce802f02ea 0xdfc01a80310726 0x111420b83bb0832 0xf54296400394de) (w 0xdc41b98c9b03c2 0x212c53e89c10e6a 0x111420c84170006 0x2fa439a400394de)))))) (q (q (q (q (q (w 0xb6016884b14fa 0x226a017c68501b5 0xbe0b1802f0092 0xc0c1a88cf1000d) (w 0xa401782cb05f2 0x64016806b14f6 0x1cc2228107006a 0x5d40f081e9035e)) (q (w 0x24fa014ca6f03aa 0x2c43b3402d8326 0x3664043402f8136 0x193c20a892d126a) (w 0xd45c08ca30752 0x2cf46ca8a6f088a 0x19c4017868f13b2 0x5d4014803d0e6a))) (q (q (w 0x7a40f381e103aa 0x111401a8019035e 0xa6537802d00e6 0xaf467583330121) (w 0xaac01e83fb0746 0xc01489c10aba 0x11140448035020e 0x64582800114de)) (q (w 0x1a2001c03f0296 0xc50789cd03c2 0x1f45284003807e 0xa63de87e511da) (w 0x273419c83350189 0x2fe45828b188063 0x195c64f403d848a 0xb3415f40498002)))) (q (q (q (w 0xa141898583053e 0x1d2435b86750e72 0x17dc2dc8d290e9a 0x8942f18213046e) (w 0x9419f40878ac2 0x90c2218045000a 0x9616182070bf6 0x1b3c47e871b0039)) (q (w 0xb2c16d89ff0132 0x76461891f113a 0xeec47e84f300f5 0x45c0968af315ea) (w 0x1b400e82f90342 0x1ef404380250b2e 0x227402b8bed129a 0x230c42f891d123e))) (q (q (w 0x23b416182071266 0x1f9200ec0010cae 0x4ec3bd80e10f16 0x2a6c476801d033a) (w 0x201c01e80490586 0x364c00c8657113a 0x65c00080310676 0x1f40f187b0803b)) (q (w 0x4ec3bd80e10fae 0x87c08b833e804b 0xea01ec207000a 0x6b4478811515ea) (w 0x19d418b8135028e 0x2bcc1dd85ab0e9a 0x165c04c403b915a 0x17e42fd806b0bb2))))) (q (q (q (q (w 0x39a022c40f0826 0x2f2417c404980f2 0x2b0c36682cb0d66 0x23c40a38465062e) (w 0x1cc0d080450092 0x29c401e803b13f6 0xb0c0b388df004a 0x240c00080310296)) (q (w 0x22b401f890b111e 0xcd439e4025920e 0x65c00e87fb004a 0x68c0a5833b0032) (w 0xfc00180011b26 0x106200ec0030672 0x75453d40258c46 0x654209855d099e))) (q (q (w 0xec5db8ae48077 0x176c003800d004a 0x111401a83f30bf2 0x1332003c3050606) (w 0x27ac0198c01075a 0xd44f6800706a2 0xeb44f74007888a 0xd44f580330aba)) (q (w 0xeac53d400d888a 0x4e45ca823702d6 0x17e42ec837d0b3a 0x27bc39a834f07e6) (w 0x1c22280350676 0x340ea81e91b26 0x206c25d8096804b 0x111447e88dd0faa)))) (q (q (q (w 0x1eb43b988e68077 0x48c037403d9032 0x3da022c6b7132e 0x119402287610e3a) (w 0x4840ef403d807a 0xf43e588111116 0x1dcc414403d8032 0xf444d87bb1262)) (q (w 0x6403980610076 0x20945f288f68077 0xf602282310e3a 0x265c33a80af025d) (w 0x5cc3b080f50e3a 0x23c445403d807a 0x105c1dd803d0ece 0xbe416581f90076))) (q (q (w 0xee22280190232 0xec00580a91aa1 0x17ec2dc8b9b053a 0xdfc1d48c7b0726) (w 0x1cd410084eb1832 0x75401283710e32 0x1c00681af03d2 0xcec044803513da)) (q (w 0xc6c9801d088a 0x234a001c03f0296 0x1a3c4ec8cb50eea 0x1fd40d7881702fa) (w 0x7545a6888903c2 0xc0a5801903d2 0x192a003c03f1b26 0x1c4e68339066a))))))))) (q (q (q (q (q (q (q (q (w 0x236a003c003007e 0x1e001800700a2 0x1c46680c30055 0xe0a580190006) (w 0x53a003c0c30001 0xcd46668aa11366 0x75402888db0672 0xae460f8353034a)) (q (w 0x1e003803f0006 0x144666818f11b5 0x307c0038303060a 0x1e01f80030572) (w 0xc1466682f11515 0x7615c8c1f0606 0x333400e818f14dd 0x307c18183050002))) (q (q (w 0xce4351401d8572 0xae460f8069004b 0x29bc2e682568057 0x2a8401c8b050002) (w 0x307c0158207040a 0x173401c402b8572 0xae460f8207141e 0x2a9c1d48d7a806b)) (q (w 0xfcc60f859d06e6 0xd40128067088a 0x78404485f904f2 0x741a9802b088a) (w 0xc15c8c1f000e 0x29cc0004003807e 0x760b08002800f 0xc012c32b00d1)))) (q (q (q (w 0xc9402082808057 0x23f41dd805c8077 0xbb41ca809b08f2 0x40c2cb807d06fa) (w 0x1ef43f288071256 0x247442f88c11186 0x57c22283d107e6 0x40a580510c9e)) (q (w 0x23fa01ec01d183e 0x12ec2cb81df05da 0x1f9c47783f300fa 0x250446d8a670f7e) (w 0x52c1a7803b007a 0x79c0f481af0bc6 0x5d4001801d03c2 0xcac01681d50002))) (q (q (w 0xc193802b0002 0xf6582814b0032 0xfe2cb80a10271 0x193c1f98d691186) (w 0x7840f3800100a2 0x74161802b03aa 0xfcc01f8d688083 0xb0c02088c711b6)) (q (w 0x7840f380010122 0xae00e802b03aa 0xc9c01e83250656 0x31c015403d8006) (w 0xae419583250076 0x740018327007a 0x844006402b8002 0xec19a80310c96))))) (q (q (q (q (w 0x401589cd064e 0x3202001c01d0006 0x361888ce7090a 0x4da00ec45f19cd) (w 0x1464188402b8362 0x86010817c807b 0x27a01fc1cf0179 0x2a0c0074041840a)) (q (w 0x11627e8084801f 0xea024cc1f02b5 0x6dc05140518656 0xd6102803480af) (w 0x412027c103009d 0x6c4027405d8106 0x186158814e809f 0x207202ec34700b9))) (q (q (w 0x19e04589f9014a 0x144c271845f01f9 0x20143fd8561070e 0x62c4008aa30d36) (w 0x7407e406b826a 0x22542b08513070e 0x226c44b888f1116 0x144c011401d87fe)) (q (w 0x4ec03540239216 0x444411406b81c2 0x92c4fc806b1032 0x7a41a78039024a) (w 0x178c087834d03aa 0x284c50883390006 0x2412035c5b9066a 0x16e403588df0222)))) (q (q (q (w 0x117c240864508f2 0x178c673800d1902 0xf400e83ff0676 0x67a035c0030002) (w 0x190c4818031115a 0x1ae000806b0a26 0x8c3ed81d51399 0xffc19a806b1216)) (q (w 0x1ae19c803d0006 0x265c3ef802b1049 0x43c38881e703aa 0x339c22f848101ba) (w 0x200428980f3070e 0x22dc48388e7124a 0xf400e806b1226 0x7600183ff0676))) (q (q (w 0x1fdc40c813b01c1 0x524088802b8496 0x178c00e801f0242 0x8c0f3845f0676) (w 0xd3423c80010cae 0xe40928d4f0b72 0xcd450983390c8a 0x15640ea800d069e)) (q (w 0xf467380f30902 0x76289800307fe 0x37200fc02b1115 0x8e1c381570e1a) (w 0x208c3ee8c610f69 0x239a011c6490046 0x18943138023003e 0xe40928d4f003a)))))) (q (q (q (q (q (w 0x156419a834d069e 0xce400080f30902 0x339c22f8a130676 0xc1ff803d0a26) (w 0x43c0f481d503ce 0x339c07984810656 0xffc2898a111426 0x53200ec03d0006)) (q (w 0x16e408886250c4e 0x32040b3864508f2 0xffc2f18907001a 0xf446f8905070e) (w 0x3632b890b14de 0x7e58f8d1f1805 0x7c001845f0019 0x163a006c00114de))) (q (q (w 0x10406981470012 0xcec39e888f0ff6 0x241c00183350656 0xce4485801302ce) (w 0xffc4788b050622 0x2603480010006 0xffc01e800d19cd 0x3ba006ca730006)) (q (w 0x2a4c30f8aa10182 0x1cf40068b1f1b26 0xcd41958339069e 0xffc53986570062) (w 0x3603480010006 0x453986570011 0x71c4034009801a 0x297458e815d1056)))) (q (q (q (w 0x6bc37f86f7132e 0x20ac3b08058801b 0x1ef42a381d103ba 0x6bc32481330212) (w 0x20aa011c3c30cae 0x8c04584ab03a2 0xf0c32b83ff001a 0x16bc0608c3c801b)) (q (w 0x98c01a8043014e 0x6c03a832b0676 0x2c1419a8ccd1542 0xc1ff82b90396) (w 0x6e03480010062 0x34642dc8b330ded 0xf44768561161e 0x23f449583ff127a))) (q (q (w 0x22046c98933001a 0x243444e891f0036 0xc00080690062 0x3464476400d8f7a) (w 0xa7414486b50dfa 0xffc25587bd001a 0x24ac324890d0006 0x444e80d31102)) (q (w 0x1a448f801b1b26 0x22c0958020801b 0x77441588070276 0x364c069800d03a2) (w 0xc40d78003113a 0x6c44080690002 0x1c034832b123e 0x8e19a8068801b))))) (q (q (q (q (w 0x195c011818d0e79 0x1ea011c00d0002 0x1fec03c88f10e02 0x241c01182c30676) (w 0x946c9888f0346 0x195c48188ad0036 0x13ac003800100d2 0xc1ff800d0012)) (q (w 0x8409d812a800f 0x7542a9817500ce 0x157a004c545035e 0x64001800902fe) (w 0x400b80070c92 0x3606888ee8013 0x6444f8d990011 0x60428a88090c92))) (q (q (w 0x1444287892306fa 0x144c00b864f118e 0x3200dc0070002 0x3632787e70c92) (w 0x6bc0f381d503d2 0xb0c2cb85fc8043 0x62419388650047 0xdf40c0801b064a)) (q (w 0x143c3278923118e 0x428980170a22 0x624011401b800e 0x247c1be81810502) (w 0x6c46185110a1e 0x1c0008513002e 0x22745fc80088047 0x201c1be81810046)))) (q (q (q (w 0x143c00d891f1186 0x144c00b85110a2a 0xeba004c0070002 0x307c46186710312) (w 0x144c00b80090572 0x3200dc0070002 0x2940d781e703aa 0x231c3388049139e)) (q (w 0xae460f801b0c9e 0x5c00183ff0012 0x2600380010a26 0x2f740d781e70019) (w 0x32ec0248047014a 0xc1ff827b0572 0x3632788c7160a 0xf6c26d80ad13c1))) (q (q (w 0x54412f8b210b6e 0xb1c01d87bf037a 0x12a402487e7057a 0x842af89cd06ea) (w 0x19c4078800d0032 0x248c463880911de 0x192400183ff0c9e 0x2458285150a1e)) (q (w 0x1c0008513002e 0x136c056872c801b 0x97c59085b707b6 0x1ef40de80291056) (w 0x29a415e82b9058e 0x12a402487e50502 0x19242af89cd06ea 0x14544038941160a))))))) (q (q (q (q (q (q (w 0x143c46180f10ce2 0x24ac4768387123e 0x144c00b8009001a 0x6e00180070002) (w 0x1bbc08680550799 0x1a4c36d86890df6 0x26c21084af0d1e 0x1fc081805714a2)) (q (w 0x7a43f281750f7a 0x6c0d781e703aa 0x23b433883870732 0x230c48e88071256) (w 0x167c006891f1182 0x13ac28985150012 0x432484d10006 0x1945284009800e))) (q (q (w 0x1fc324838700ae 0xc006c92b11da 0x79c3f281af0012 0x1ef400081d502ea) (w 0x56200dc00703d2 0x5540a18acf022e 0x20ac5ca800f1436 0xc495859d00ae)) (q (w 0xddc4768b3f09a2 0x27341408481083a 0x1f942ae84530f7a 0x6c0ed855b098e) (w 0x247c0048001002e 0x156a007c0071186 0x6e00183ff0042 0x131c20e80570fcd)))) (q (q (q (w 0x248c0ed855d11de 0x114c3df4023918e 0x8e010855d0046 0x193c496800307fe) (w 0x2400b800f0036 0x5ea012c0070002 0x2b6c00d800307fe 0x193c49188c7007e)) (q (w 0x7540048b3f001e 0xa60038001002e 0x9ec3e785f30705 0x286c582804710ca) (w 0x273459f859d0052 0x9441681d50aba 0x3c32780170012 0x42012c0070002))) (q (q (w 0x8c0ba401182ca 0x24b400d80250022 0x3c3278923118e 0x400183ff002e) (w 0xcac007c009000e 0x62c05a80928023 0xffc004801103c2 0x6e00381e90006)) (q (w 0x8e04e85e7006d 0x22c08d805d156a 0xbe403082130032 0xc1ff80e301d2) (w 0x62c00086490a8a 0x440f081e7035e 0xeec002830503d2 0x1c004801b01ce))))) (q (q (q (q (w 0x46c011805c804b 0x84c10d80190116 0x4d406f80e505f2 0x39c1dd802509c6) (w 0x151400183050036 0x62c00480010c92 0x440f081e7035e 0xda00dc00703d2)) (q (w 0x33c235402381ae 0x339c2cf811f004b 0xce426e8b2f07ea 0x192427181350306) (w 0x8c00d81af1426 0x1405585450002 0xc1ff800b0316 0x2407383bb03d2))) (q (q (w 0x1f9200dc00f000e 0x1a6c65b80570caa 0xf7c2cf8025023e 0x11c45c880d507ea) (w 0x62c32483ff0036 0x440f081e7035e 0x151400081e90046 0x39c1dd800b0006)) (q (w 0xd3400780070012 0x201c09d889c8017 0x6e0c58cb70caa 0x963de86550f71) (w 0x1f8449c814111d1 0xe1c476865508be 0x302c3488a1501aa 0x24c00d802514da)))) (q (q (q (w 0x151400180230016 0x62c00480010c92 0x440f081e7035e 0x182005c00703d2) (w 0xae40498abd000a 0xffc2e68d93003e 0x3c00880090006 0x1f9400687bc800b)) (q (w 0x79c0d78001003a 0x7840f4800b000a 0x1c004800f0316 0x2ab45b8400b8006) (w 0x284c0ed844b0902 0x2872006c0331422 0x2cfc00681b51a7e 0xffc019855b066a))) (q (q (w 0x3c50880010006 0x72004c009000e 0x2c41580cd000a 0x240ea81e103d2) (w 0x160038001001e 0x20a440c84bb17a1 0x208c41581470006 0xc002881b0786)) (q (w 0x26000817502d2 0xabc2fc8b050261 0x347c2e6832b1b26 0x40ba8009104a) (w 0x1fa4002800307fe 0x7540f387c303c2 0x15542fc4009800e 0x190c0038009069e)))))) (q (q (q (q (q (w 0x754004800102ea 0x3340004009800e 0x2600381d50012 0x2e47e864f11fd) (w 0x3627d84f70dc1 0x3e3df864f0f79 0x1a3c0168a5d16ed 0x193c40388ed17f6)) (q (w 0x2c32481e1035e 0x4007807f000a 0x24001800703d2 0x4401089408023) (w 0x1c00183ff0002 0x12ec08180528023 0xc1ff88eb0fc6 0x19245fd8691142a))) (q (q (w 0x6bc002880511f6 0x2400381e103ce 0x12ec08181008037 0x943f0891510ae) (w 0x173460b401d8caa 0xc08483bb003a 0x1c0f481e7035e 0x2a4a00ec0110012)) (q (w 0xc20e8023069e 0x4400381e90a8a 0x265c5fd8152803f 0x6bc001801d0dfe) (w 0x1924004800703c2 0x66c497401d803e 0x23a200fcbc7006e 0x195400280bf003a)))) (q (q (q (w 0x3e45828012803b 0xc1ff801d0027 0x760088005000e 0x23cc1f1804f0b9d) (w 0x2ec46e4021946e 0x23da014c1450216 0x92c47387df009e 0x16e434287f9062e)) (q (w 0x156425482c50d4a 0x190c2fc402b87fe 0x1bec014841d0056 0x1a3c34989d9167a) (w 0x6bc0028003005e 0x7a40f081d503ce 0x641618009000e 0x6c008832b0082))) (q (q (w 0x82014c649003a 0x1419c8029066a 0x2400381e103ce 0x2fa00dc01b0022) (w 0x195400e801b003e 0x6bc00285450006 0x1924004800703c2 0x301c1dd82748037)) (q (w 0xc49c8a5b016e 0xc5c12281e90f7a 0x2764008832b113a 0x6bc3248bfb0d1e) (w 0x1c0f08807027a 0x1400d88fd0012 0xc1ff8012803b 0x4e00280070022))))) (q (q (q (q (w 0x16408f84270019 0x24ca006c13d0786 0x178c32d800d0026 0x201c3de88fd003a) (w 0x192400d88c1123a 0x6bc00285450006 0x2400381e903c2 0x3600080110c6a)) (q (w 0x2a8419a818f1999 0x1ecc00080250572 0x1cc045807f0f4a 0x7a40048011001a) (w 0x11a004c0070006 0x2400780250672 0x6d45988046801b 0x22c03f8019001a))) (q (q (w 0x192403980090006 0x29e402d8170801b 0x144669833b12d2 0x3243e782770122) (w 0x6d402f8453058e 0x460048005000e 0x20400783351a45 0x340088003008e)) (q (w 0x4e00489cd00e6 0x2041378ad30031 0xc0098339001e 0x1cc00680110c92) (w 0x6469e81a6801f 0x9400b8081066a 0x19240068011001e 0x403980090006)))) (q (q (q (w 0x364c03b85d0801b 0x244275852505c2 0xc000855d00a2 0x1f3c0038453139a) (w 0x14163835300c6 0x3e004804704f6 0x61c1fe808d00e1 0x2a5400080150022)) (q (w 0x114c4e6800f0316 0xb1c1a98307000e 0x9e4065400f8012 0xd4c183800f04ee) (w 0x240038453058e 0x24d46cc8084801f 0x28bc02240119012 0x4432788071266))) (q (q (w 0x193c44f401184f6 0x27340bc4013913a 0x193c40340158012 0x6600581470096) (w 0x9a008c1850021 0x23840f6401b85ee 0x356414582cf11ca 0x2854359835701b2)) (q (w 0x1a4434984a913b2 0x13412382490d1e 0x3ec089812901d6 0x5d4016801b05f2) (w 0x3c0068007007e 0xb740058649008e 0xa7417282eb0606 0x4c00c80910f9e)))))))) (q (q (q (q (w 0x5400489cd0076 0x4a007c0050002 0xffc09840118022 0x33ac00781f10be6) (w 0x643a28011000e 0x2443e7829d0026 0x2c4e6803b001a 0x540238001000a)) (q (w 0x2e58280030012 0x1b3427586fb024d 0x92c0a3831700f6 0xb846c885d10786) (w 0xf8c195819104f6 0x1c005833511e6 0x11c4e6800d000a 0x2e0018009002a))) (q (q (w 0xccc000833b0121 0x5400489cd0016 0x200a007c1610017 0x5a008c8070caa) (w 0x4e00580010676 0x5644c86551139 0x1a2c145821701d9 0x2cfc37f84eb0d6e)) (q (w 0x23b40ff87e512ae 0x9432483ff1442 0x8940098011028e 0x8c00a80d50476) (w 0xa740038545036a 0xc006830506a6 0x3c0048d3d024a 0x40058005017e)))) (q (q (q (w 0x6648e885f1182 0x33404a838711d9 0x51c01286550032 0x5406a80130022) (w 0x2fc0078003036a 0x66000800b000a 0x6cc536838711d1 0x51c0128649019a)) (q (w 0x5406a80130022 0x1c2a281b50046 0x1405f800f0006 0x6e00c80010016) (w 0x5dc05c811d01fd 0x13ac340868b142a 0x12ec0de86ff0df2 0x1f841c38957167e))) (q (q (w 0x6c51088e903fe 0x8ec06a80191272 0xffc1828353053a 0x8c012800d0012) (w 0xc0038545036a 0x2fc0098011028e 0x3c0008015000a 0x5c19a81a70016)) (w 0xb0002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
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
  intro h55 h61 h91 h94 h96 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s1305685 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3956,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z901 82),Z1962,Z2921⟩,⟨⟨Z310,(R Z4032 u124 124),Z310,Z310⟩,Z1140,(R u98 Z2145 98),Z3399⟩,⟨⟨Z517,Z4133,Z517,Z517⟩,(R (R Z1415 u27 27) u32 32),Z2342,Z3703⟩,⟨(R u94 Z707 94),Z1751,(R (R Z2619 u55 55) u59 59),Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3974,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u91 Z960 91),Z2015,(R (R Z3013 u121 121) u124 124)⟩,⟨⟨Z343,Z4080,Z343,Z343⟩,Z1186,(R Z2191 u59 59),Z3496⟩,⟨⟨Z573,Z4151,Z573,Z573⟩,(R u94 Z1481 94),Z2369,Z3756⟩,⟨Z755,(R u34 Z1813 34),Z2706,Z3897⟩⟩,⟨⟨⟨Z184,(R Z3995 u107 107),Z184,Z184⟩,(R u82 Z1012 82),Z2042,(R u94 Z3221 94)⟩,⟨⟨Z388,(R Z4099 u124 124),Z388,Z388⟩,(R u96 Z1225 96),Z2240,Z3581⟩,⟨⟨Z625,(R Z4167 u124 124),Z625,Z625⟩,(R u94 Z1551 94),(R u63 Z2401 63),Z3799⟩,⟨Z792,Z1856,Z2761,Z3918⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4014 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1072,Z2065,Z3319⟩,⟨⟨(R u65 Z446 65),(R Z4116 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1297 18),(R Z2324 u111 111),Z3639⟩,⟨Z658,(R u98 (R u65 Z1692 65) 98),Z2499,Z3832⟩,⟨(R u96 Z819 96),Z1903,Z2805,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3960,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z909 82),(R Z1983 u55 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z318,Z4053,Z318,Z318⟩,(R Z1153 u55 55),(R u98 Z2154 98),Z3452⟩,⟨⟨Z530,Z4137,Z530,Z530⟩,(R u96 Z1432 96),Z2348,Z3718⟩,⟨Z719,Z1764,Z2653,Z3878⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3978 u121 121),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z973 18),Z2019,Z3086⟩,⟨⟨Z347,Z4084,Z347,Z347⟩,Z1201,Z2223,Z3521⟩,⟨⟨Z590,(R (R Z4155 u115 115) u121 121),Z590,Z590⟩,(R u96 (R u94 Z1529 94) 96),Z2378,Z3761⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3905⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3999,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1037,Z2047,(R u63 Z3236 63)⟩,⟨⟨Z403,(R Z4103 u107 107),Z403,Z403⟩,Z1231,Z2267,Z3591⟩,⟨Z630,(R (R Z1574 u27 27) u32 32),Z2456,Z3805⟩,⟨Z807,Z1874,Z2776,Z3922⟩⟩,⟨⟨⟨Z249,Z4020,Z249,Z249⟩,(R u18 Z1089 18),Z2080,Z3327⟩,⟨⟨(R u65 Z452 65),(R Z4120 u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u94 (R u82 Z1325 82) 94),(R (R Z2328 u111 111) u125 125),Z3654⟩,⟨Z664,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2551 18) 34),Z3839⟩,⟨(R u96 Z823 96),(R u34 Z1912 34),(R Z2880 u55 55),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3965,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R Z916 u66 66) 82),Z1991,Z2966⟩,⟨⟨Z331,Z4057,Z331,Z331⟩,Z1161,Z2166,Z3463⟩,⟨⟨(R u91 Z544 91),(R Z4142 u115 115),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1464,Z2357,Z3724⟩,⟨Z738,Z1769,Z2664,Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3982,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z986 18),Z2026,(R Z3094 u59 59)⟩,⟨⟨Z356,Z4090,Z356,Z356⟩,(R u96 Z1213 96),Z2228,Z3539⟩,⟨⟨Z616,(R Z4159 u121 121),Z616,Z616⟩,(R u94 Z1536 94),(R u63 Z2385 63),Z3765⟩,⟨Z778,(R u98 Z1838 98),(R (R Z2748 u119 119) u125 125),Z3909⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4005 u115 115),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1051,Z2055,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z420 1),(R Z4108 u115 115),(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1256 u27 27),Z2276,Z3596⟩,⟨Z646,(R u96 Z1649 96),Z2461,Z3817⟩,⟨(R u96 Z811 96),Z1881,Z2783,Z3928⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4024,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1109 82),Z2097,Z3335⟩,⟨⟨Z472,Z4124,Z472,Z472⟩,(R u123 (R u91 Z1376 91) 123),Z2332,Z3666⟩,⟨Z669,(R u98 Z1735 98),(R u98 (R u82 Z2577 82) 98),Z3859⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),Z2897,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3970 u107 107),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z938 u27 27),(R (R Z2009 u111 111) u119 119),Z2977⟩,⟨⟨Z336,Z4061,Z336,Z336⟩,(R (R Z1180 u95 95) u119 119),Z2175,Z3488⟩,⟨⟨(R Z560 u107 107),(R Z4147 u121 121),(R Z560 u107 107),(R Z560 u107 107)⟩,(R (R Z1472 u30 30) u61 61),Z2363,Z3738⟩,⟨Z749,Z1799,(R (R Z2694 u115 115) u124 124),Z3886⟩⟩,⟨⟨⟨Z158,Z3991,Z158,Z158⟩,(R u82 Z1007 82),Z2030,(R Z3198 u61 61)⟩,⟨⟨Z378,Z4095,Z378,Z378⟩,(R u96 Z1217 96),Z2232,Z3546⟩,⟨⟨Z620,(R Z4163 u124 124),Z620,Z620⟩,(R u96 (R u94 Z1541 94) 96),(R u63 Z2394 63),Z3787⟩,⟨Z784,Z1850,Z2753,Z3914⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4010,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1064,Z2061,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z434 65),(R Z4112 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1273 91),(R Z2302 u61 61),Z3632⟩,⟨Z651,(R u34 (R u1 Z1666 1) 34),(R (R Z2482 u111 111) u128 128),Z3828⟩,⟨(R u96 Z815 96),Z1894,Z2793,Z3932⟩⟩,⟨⟨⟨Z304,(R Z4028 u115 115),Z304,Z304⟩,(R u94 (R u82 Z1120 82) 94),Z2117,Z3375⟩,⟨⟨(R Z510 u66 66),Z4129,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R u91 Z1388 91) u95 95),Z2337,Z3683⟩,⟨(R Z695 u30 30),(R u98 Z1740 98),Z2597,Z3863⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1943 98),(R (R Z2909 u119 119) u128 128),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3957,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z903 82),Z1965,Z2922⟩,⟨⟨Z314,Z4033,Z314,Z314⟩,Z1146,(R u98 Z2148 98),Z3432⟩,⟨⟨Z519,Z4134,Z519,Z519⟩,(R u96 (R u91 Z1421 91) 96),Z2343,Z3704⟩,⟨(R u94 Z713 94),Z1752,(R (R Z2620 u55 55) u59 59),Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3975 u115 115),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z966 u115 115),Z2016,(R (R Z3015 u121 121) u124 124)⟩,⟨⟨Z344,(R Z4081 u107 107),Z344,Z344⟩,Z1188,(R Z2193 u59 59),Z3500⟩,⟨⟨Z574,Z4152,Z574,Z574⟩,(R (R Z1499 u95 95) u125 125),Z2370,Z3758⟩,⟨Z761,Z1824,Z2707,Z3899⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3996 u107 107),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1021,Z2043,(R u94 Z3223 94)⟩,⟨⟨Z389,(R Z4100 u124 124),Z389,Z389⟩,(R u96 Z1226 96),Z2242,Z3582⟩,⟨Z626,(R u63 Z1568 63),(R u63 Z2402 63),Z3800⟩,⟨Z795,Z1866,Z2762,Z3919⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4015,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1074,Z2067,Z3321⟩,⟨⟨(R u65 Z447 65),(R Z4117 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1303 18),(R (R Z2325 u111 111) u125 125),Z3641⟩,⟨Z659,(R u98 (R u65 Z1694 65) 98),Z2511,Z3833⟩,⟨(R u96 Z820 96),(R u34 Z1906 34),Z2859,(R Z3937 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3961,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z910 82),(R Z1984 u55 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z320,(R Z4054 u107 107),Z320,Z320⟩,(R Z1154 u55 55),(R u98 Z2157 98),Z3458⟩,⟨⟨Z539,(R Z4138 u121 121),Z539,Z539⟩,(R u96 Z1437 96),Z2349,Z3719⟩,⟨Z724,Z1765,Z2654,Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3979 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z974 18),Z2020,Z3088⟩,⟨⟨Z348,Z4085,Z348,Z348⟩,(R Z1203 u32 32),Z2224,Z3524⟩,⟨⟨Z612,(R (R Z4156 u115 115) u124 124),Z612,Z612⟩,(R u96 (R u94 Z1530 94) 96),Z2379,Z3762⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨Z194,Z4000,Z194,Z194⟩,Z1038,Z2051,(R u63 Z3246 63)⟩,⟨⟨Z405,Z4104,Z405,Z405⟩,Z1235,(R (R Z2272 u107 107) u124 124),Z3593⟩,⟨Z632,(R u96 (R u94 Z1643 94) 96),Z2458,Z3806⟩,⟨Z808,Z1875,Z2778,Z3924⟩⟩,⟨⟨⟨Z261,Z4021,Z261,Z261⟩,(R u18 Z1095 18),Z2083,Z3328⟩,⟨⟨Z455,(R (R Z4121 u107 107) u121 121),Z455,Z455⟩,(R u94 (R u82 Z1331 82) 94),Z2329,Z3658⟩,⟨Z665,(R u98 Z1730 98),(R u34 (R u18 Z2557 18) 34),Z3840⟩,⟨Z825,(R u34 Z1916 34),(R Z2881 u55 55),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3967,(R u65 Z32 65),(R u65 Z32 65)⟩,Z917,Z1997,Z2968⟩,⟨⟨Z333,Z4058,Z333,Z333⟩,Z1167,Z2171,Z3464⟩,⟨⟨(R u91 Z546 91),Z4144,(R u91 Z546 91),(R u91 Z546 91)⟩,(R (R Z1469 u30 30) u61 61),Z2358,Z3733⟩,⟨Z746,Z1779,Z2665,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3985,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z997 82),Z2027,(R Z3096 u59 59)⟩,⟨⟨Z374,(R Z4091 u115 115),Z374,Z374⟩,Z1214,Z2229,Z3540⟩,⟨⟨Z617,(R Z4160 u124 124),Z617,Z617⟩,(R u96 (R u94 Z1538 94) 96),(R u63 Z2388 63),Z3774⟩,⟨Z779,(R u98 Z1839 98),(R Z2749 u119 119),Z3911⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4006 u115 115),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1053,Z2057,(R u63 Z3267 63)⟩,⟨⟨(R u1 Z421 1),Z4109,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1259 u27 27),(R Z2297 u61 61),Z3606⟩,⟨Z647,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2474,Z3823⟩,⟨Z812,Z1886,Z2787,(R Z3929 u107 107)⟩⟩,⟨⟨⟨Z300,Z4025,Z300,Z300⟩,(R u94 (R u82 Z1113 82) 94),(R (R Z2111 u107 107) u121 121),Z3337⟩,⟨⟨Z497,Z4126,Z497,Z497⟩,(R u123 (R u91 Z1377 91) 123),Z2333,Z3670⟩,⟨Z671,(R u98 Z1736 98),(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),Z2901,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3971,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z948 91),(R (R Z2010 u111 111) u119 119),Z2978⟩,⟨⟨Z340,(R Z4062 u121 121),Z340,Z340⟩,(R (R Z1181 u95 95) u119 119),Z2179,Z3489⟩,⟨⟨Z565,(R Z4148 u121 121),Z565,Z565⟩,(R Z1473 u61 61),Z2365,Z3739⟩,⟨Z750,(R u34 Z1802 34),(R (R Z2695 u115 115) u124 124),Z3891⟩⟩,⟨⟨⟨Z159,Z3992,Z159,Z159⟩,(R u82 Z1008 82),Z2031,(R (R Z3199 u30 30) u61 61)⟩,⟨⟨Z379,Z4096,Z379,Z379⟩,(R u96 Z1222 96),Z2233,Z3559⟩,⟨⟨Z621,Z4164,Z621,Z621⟩,(R u96 (R u94 Z1542 94) 96),(R u63 Z2396 63),Z3789⟩,⟨Z786,Z1852,Z2755,(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4011 u121 121),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1065,Z2062,(R Z3290 u32 32)⟩,⟨⟨(R u65 Z437 65),Z4113,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1286 u121 121),Z2311,Z3633⟩,⟨Z654,(R u34 (R u1 Z1668 1) 34),(R (R Z2484 u111 111) u128 128),Z3829⟩,⟨Z816,Z1898,Z2794,Z3933⟩⟩,⟨⟨⟨Z307,Z4029,Z307,Z307⟩,Z1129,(R u34 Z2119 34),Z3392⟩,⟨⟨Z512,(R Z4130 u121 121),Z512,Z512⟩,Z1394,Z2338,Z3684⟩,⟨(R Z697 u30 30),(R u98 Z1742 98),Z2598,Z3866⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),(R (R Z2910 u119 119) u128 128),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3958 u121 121),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z906 82),(R Z1979 u55 55),Z2932⟩,⟨⟨Z315,Z4051,Z315,Z315⟩,(R Z1151 u55 55),(R u98 Z2151 98),Z3439⟩,⟨⟨Z521,(R Z4135 u115 115),Z521,Z521⟩,(R u96 (R u91 Z1425 91) 96),Z2344,Z3706⟩,⟨(R u94 Z716 94),Z1754,Z2647,Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3976,(R u65 Z116 65),(R u65 Z116 65)⟩,Z970,Z2017,Z3082⟩,⟨⟨Z345,(R Z4082 u107 107),Z345,Z345⟩,Z1192,(R Z2195 u59 59),Z3503⟩,⟨⟨Z579,(R Z4153 u115 115),Z579,Z579⟩,(R u96 (R u94 Z1527 94) 96),Z2371,Z3759⟩,⟨(R Z771 u95 95),(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3997,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1023,Z2045,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z399,Z4101,Z399,Z399⟩,Z1227,Z2243,Z3587⟩,⟨Z627,(R u63 Z1569 63),Z2435,Z3801⟩,⟨Z805,Z1867,Z2767,Z3920⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4016,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1076,Z2076,Z3323⟩,⟨⟨(R u65 Z449 65),(R (R Z4118 u107 107) u115 115),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u94 (R u82 Z1319 82) 94),(R (R Z2326 u111 111) u125 125),Z3644⟩,⟨Z660,(R u98 (R u65 Z1695 65) 98),Z2513,Z3835⟩,⟨Z821,(R u34 Z1910 34),Z2871,(R Z3938 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3962,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z912 82),Z1985,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z328,Z4055,Z328,Z328⟩,(R Z1155 u55 55),(R u98 Z2158 98),Z3460⟩,⟨⟨(R u91 Z541 91),(R Z4139 u124 124),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1447,Z2351,Z3721⟩,⟨Z725,Z1766,Z2655,Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3980,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z981 18),Z2021,(R Z3092 u59 59)⟩,⟨⟨Z349,Z4086,Z349,Z349⟩,(R u96 Z1210 96),Z2226,Z3536⟩,⟨⟨Z614,(R Z4157 u115 115),Z614,Z614⟩,(R u94 Z1533 94),Z2380,Z3763⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1836 98),Z2736,(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4002,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1043,Z2052,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z406,Z4105,Z406,Z406⟩,Z1242,(R (R Z2273 u107 107) u124 124),Z3594⟩,⟨Z634,(R u96 (R u94 Z1644 94) 96),Z2459,Z3809⟩,⟨(R u96 Z809 96),Z1877,Z2781,Z3926⟩⟩,⟨⟨⟨Z262,Z4022,Z262,Z262⟩,(R u82 Z1103 82),Z2086,Z3331⟩,⟨⟨Z460,(R (R Z4122 u107 107) u124 124),Z460,Z460⟩,(R u94 (R u82 Z1332 82) 94),Z2330,Z3661⟩,⟨Z667,(R u98 Z1731 98),(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),(R Z2883 u55 55),Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3968,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z924,(R (R Z2005 u111 111) u119 119),Z2969⟩,⟨⟨Z334,(R Z4059 u115 115),Z334,Z334⟩,(R (R Z1177 u95 95) u119 119),Z2172,Z3465⟩,⟨⟨(R u91 Z550 91),Z4145,(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R Z1470 u30 30) u61 61),Z2359,Z3735⟩,⟨Z747,(R (R Z1796 u107 107) u115 115),Z2673,Z3884⟩⟩,⟨⟨⟨Z139,Z3986,Z139,Z139⟩,(R u82 Z998 82),Z2028,Z3177⟩,⟨⟨Z375,(R Z4092 u115 115),Z375,Z375⟩,Z1215,Z2230,Z3542⟩,⟨⟨Z618,Z4161,Z618,Z618⟩,(R u96 (R u94 Z1539 94) 96),(R u63 Z2390 63),Z3784⟩,⟨Z781,(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125),(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4008,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1058,Z2059,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z423 1),Z4110,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u91 Z1262 91),(R Z2299 u61 61),Z3613⟩,⟨Z648,Z1659,Z2476,Z3826⟩,⟨(R u96 Z813 96),Z1892,Z2788,Z3930⟩⟩,⟨⟨⟨Z302,Z4026,Z302,Z302⟩,(R u82 Z1115 82),(R (R Z2114 u107 107) u121 121),Z3339⟩,⟨⟨(R Z506 u66 66),(R Z4127 u115 115),(R Z506 u66 66),(R Z506 u66 66)⟩,(R u123 (R u91 Z1383 91) 123),Z2335,Z3680⟩,⟨(R Z692 u30 30),(R u98 Z1737 98),(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1937 98),(R (R Z2906 u119 119) u128 128),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3972,(R u1 Z101 1),(R u1 Z101 1)⟩,Z949,Z2011,Z3010⟩,⟨⟨Z341,(R Z4063 u124 124),Z341,Z341⟩,Z1182,Z2181,Z3491⟩,⟨⟨Z567,(R Z4149 u124 124),Z567,Z567⟩,(R u94 Z1478 94),Z2367,Z3741⟩,⟨Z751,(R u34 Z1810 34),(R (R Z2697 u115 115) u124 124),Z3895⟩⟩,⟨⟨⟨Z173,Z3993,Z173,Z173⟩,(R u82 Z1009 82),Z2039,(R (R Z3200 u30 30) u61 61)⟩,⟨⟨Z385,(R Z4097 u121 121),Z385,Z385⟩,(R u96 Z1223 96),Z2235,Z3560⟩,⟨⟨Z622,(R (R Z4165 u121 121) u124 124),Z622,Z622⟩,(R u94 Z1545 94),(R u63 Z2398 63),Z3791⟩,⟨Z788,Z1854,Z2756,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4012 u121 121),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1069,Z2063,Z3317⟩,⟨⟨(R u65 Z440 65),(R Z4114 u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,Z2320,Z3635⟩,⟨Z656,(R u34 (R u1 Z1669 1) 34),(R (R Z2485 u111 111) u128 128),Z3830⟩,⟨(R u96 Z817 96),Z1900,Z2802,(R Z3934 u115 115)⟩⟩,⟨⟨⟨Z308,Z4030,Z308,Z308⟩,Z1130,(R u34 Z2122 34),Z3393⟩,⟨⟨Z513,(R Z4131 u124 124),Z513,Z513⟩,Z1410,Z2339,Z3686⟩,⟨(R u94 Z700 94),(R u98 (R Z1745 u66 66) 98),(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨(R u18 Z894 18),(R u98 Z1949 98),(R Z2911 u128 128),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3959 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z907 82),(R Z1982 u55 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z317,Z4052,Z317,Z317⟩,(R Z1152 u55 55),(R u98 Z2152 98),Z3451⟩,⟨⟨Z525,Z4136,Z525,Z525⟩,(R u96 (R u91 Z1426 91) 96),Z2345,Z3716⟩,⟨(R u94 Z717 94),Z1763,Z2652,Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3977,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z972 18),Z2018,Z3083⟩,⟨⟨Z346,Z4083,Z346,Z346⟩,Z1198,(R Z2196 u59 59),Z3505⟩,⟨⟨Z588,(R Z4154 u115 115),Z588,Z588⟩,(R u96 (R u94 Z1528 94) 96),Z2377,Z3760⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3998,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1025,Z2046,(R u63 Z3235 63)⟩,⟨⟨Z400,Z4102,Z400,Z400⟩,(R u96 Z1228 96),Z2262,Z3589⟩,⟨Z628,(R u63 Z1573 63),Z2449,Z3803⟩,⟨(R u96 Z806 96),Z1872,Z2768,Z3921⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4018,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1077 18),Z2077,Z3325⟩,⟨⟨(R u65 Z450 65),(R Z4119 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1322 82),(R Z2327 u125 125),Z3651⟩,⟨Z663,(R u34 Z1719 34),(R (R Z2538 u115 115) u121 121),Z3837⟩,⟨(R u96 Z822 96),(R u34 Z1911 34),Z2879,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3963,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z914 82),Z1988,Z2965⟩,⟨⟨Z330,Z4056,Z330,Z330⟩,Z1158,(R u98 Z2161 98),Z3462⟩,⟨⟨Z543,Z4140,Z543,Z543⟩,Z1458,Z2356,Z3722⟩,⟨Z735,Z1768,Z2656,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3981,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z985 18),Z2025,(R Z3093 u59 59)⟩,⟨⟨Z353,Z4088,Z353,Z353⟩,Z1212,Z2227,Z3538⟩,⟨⟨Z615,Z4158,Z615,Z615⟩,(R u94 Z1535 94),Z2381,Z3764⟩,⟨Z777,(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4004,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1048,Z2054,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z417 1),Z4107,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1254,(R (R Z2274 u107 107) u124 124),Z3595⟩,⟨Z645,(R u96 (R u94 Z1646 94) 96),Z2460,Z3813⟩,⟨Z810,Z1880,Z2782,Z3927⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4023 u107 107),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u94 (R u82 Z1107 82) 94),Z2089,Z3333⟩,⟨⟨Z471,(R Z4123 u107 107),Z471,Z471⟩,(R u91 Z1375 91),Z2331,Z3665⟩,⟨Z668,(R u98 Z1732 98),(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1924 34),(R Z2884 u55 55),Z3943⟩⟩⟩,⟨⟨⟨⟨Z88,Z3969,Z88,Z88⟩,Z936,(R (R Z2008 u111 111) u119 119),Z2971⟩,⟨⟨Z335,Z4060,Z335,Z335⟩,(R (R Z1179 u95 95) u119 119),Z2174,Z3467⟩,⟨⟨(R u91 Z555 91),Z4146,(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R Z1471 u30 30) u61 61),Z2361,Z3737⟩,⟨Z748,(R (R Z1798 u107 107) u115 115),Z2692,Z3885⟩⟩,⟨⟨⟨Z146,Z3990,Z146,Z146⟩,(R u82 Z1000 82),Z2029,Z3194⟩,⟨⟨Z377,Z4094,Z377,Z377⟩,(R u96 Z1216 96),Z2231,Z3543⟩,⟨⟨Z619,(R Z4162 u121 121),Z619,Z619⟩,(R u96 (R u94 Z1540 94) 96),(R u63 Z2392 63),Z3786⟩,⟨Z782,(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),Z3913⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4009,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1063,Z2060,(R u63 Z3270 63)⟩,⟨⟨(R u1 Z426 1),(R Z4111 u121 121),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u91 Z1264 91),(R Z2300 u61 61),Z3620⟩,⟨Z650,(R u34 (R u1 Z1663 1) 34),Z2479,Z3827⟩,⟨Z814,Z1893,Z2789,Z3931⟩⟩,⟨⟨⟨Z303,Z4027,Z303,Z303⟩,(R u94 (R u82 Z1119 82) 94),(R (R Z2116 u107 107) u121 121),Z3341⟩,⟨⟨(R Z509 u66 66),Z4128,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u123 (R u91 Z1387 91) 123),Z2336,Z3682⟩,⟨(R Z694 u30 30),(R u98 Z1739 98),(R u98 (R u82 Z2587 82) 98),Z3862⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1942 98),(R (R Z2907 u119 119) u128 128),(R Z3950 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3973,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z951 91),Z2014,(R (R Z3012 u121 121) u124 124)⟩,⟨⟨Z342,Z4064,Z342,Z342⟩,Z1185,Z2185,Z3495⟩,⟨⟨Z568,(R Z4150 u124 124),Z568,Z568⟩,(R u94 Z1479 94),Z2368,Z3745⟩,⟨Z752,(R u34 Z1811 34),Z2700,Z3896⟩⟩,⟨⟨⟨Z175,Z3994,Z175,Z175⟩,(R u82 Z1011 82),Z2040,(R (R Z3201 u30 30) u61 61)⟩,⟨⟨Z387,(R Z4098 u121 121),Z387,Z387⟩,Z1224,Z2239,Z3561⟩,⟨⟨Z624,(R Z4166 u121 121),Z624,Z624⟩,(R u94 Z1546 94),(R u63 Z2399 63),Z3794⟩,⟨Z790,Z1855,Z2757,Z3917⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4013 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1070,Z2064,Z3318⟩,⟨⟨(R u65 Z443 65),(R Z4115 u107 107),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1290 18),(R (R Z2323 u111 111) u125 125),Z3637⟩,⟨Z657,(R u98 (R u65 Z1689 65) 98),(R (R Z2486 u111 111) u128 128),Z3831⟩,⟨Z818,Z1901,Z2804,Z3935⟩⟩,⟨⟨⟨Z309,(R Z4031 u121 121),Z309,Z309⟩,Z1135,(R u34 Z2134 34),Z3397⟩,⟨⟨Z516,Z4132,Z516,Z516⟩,Z1414,Z2341,Z3688⟩,⟨(R u94 Z703 94),Z1746,(R (R Z2616 u55 55) u59 59),Z3873⟩,⟨(R u18 (R Z900 u2 2) 18),Z1958,Z2920,(R Z3955 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
