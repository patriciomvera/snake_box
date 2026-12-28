import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2404417 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138552827412566) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 132503030849681) (lf 14832803989) (lf 1693419988130267192)) (node (lf 936845489248256140) (lf 12416524441) (lf 68725987057755) (lf 3522871)) (node (lf 14698111123) (lf 118210990497927) (lf 66528037642343) (lf 3506553)) (node (lf 11879653543) (lf 1071970524325265550) (lf 1974385) (lf 119858445107246))) (node (node (node (lf 13355901063) (lf 15436914790) (lf 13355901063) (lf 13355901063)) (lf 133603213615283) (lf 1108004270019068054) (lf 942187)) (node (lf 14161240211) (lf 103366643826842) (lf 16980386013) (lf 3490127)) (node (lf 14832607381) (lf 14564335817) (lf 9150666052578913616040) (lf 128652524994576)) (node (lf 102816082649227) (lf 132506252353743) (lf 7852679251) (lf 12214640694))) (node (node (node (lf 13624270987) (lf 138554169589866) (lf 13624270987) (lf 13624270987)) (lf 16443154611) (lf 136904298930391) (lf 139104597278908)) (node (lf 12282175639) (lf 1548461) (lf 1859683) (lf 3514795)) (node (lf 319523) (lf 129207314800843) (lf 1071986469458493610) (lf 128653061865496)) (node (lf 11879686285) (lf 50033618231379) (lf 1108019114164240562) (lf 128655343566906))) (node (node (lf 11745222795) (lf 1107986675685277846) (lf 9150593986187708924056) (lf 3522841)) (node (lf 101715094462613) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 3375473)) (node (lf 1876149) (lf 15906513101) (lf 132507057627309) (lf 15033720928)) (node (lf 792729753094504590) (lf 1089988771796639890) (lf 9298262528114529304756) (lf 123159127523406)))) (node (node (node (node (lf 1204363) (lf 128657491050586) (lf 1204363) (lf 1204363)) (lf 11879653521) (lf 1540279456911474710) (lf 136905641238745)) (node (lf 3422724115) (lf 9150418326558640242840) (lf 123709890977997) (lf 3350935)) (node (lf 12550627475) (lf 127008023044231) (lf 136905372803303) (lf 3416479)) (node (lf 11879653513) (lf 62128917192783) (lf 1657386792259289136) (lf 126455514972206))) (node (node (node (lf 92919001325703) (lf 16242221170) (lf 92919001325703) (lf 92919001325703)) (lf 133603213598867) (lf 53332287348821) (lf 876603)) (node (lf 12147925139) (lf 1423205656064065580) (lf 1843297) (lf 3293523)) (node (lf 120958896783500) (lf 14564270217) (lf 7181459531) (lf 138548129792016)) (node (lf 6862972516324592599178) (lf 123709085556881) (lf 135806129692899) (lf 131953610063926))) (node (node (node (lf 9731940491) (lf 136355683172466) (lf 9731940491) (lf 9731940491)) (lf 12685058197) (lf 136904298930389) (lf 2023663)) (node (lf 14429642899) (lf 16980091053) (lf 1089997568963535010) (lf 3309923)) (node (lf 1400995) (lf 981897982156300426) (lf 68727060930667) (lf 138548666662936)) (node (lf 15906218125) (lf 102158438020455122562727954) (lf 68727597867061) (lf 138550948364346))) (node (node (lf 113811198697607) (lf 66524279136309) (lf 6107586635) (lf 3359023)) (node (lf 828746454143238280) (lf 1745101) (lf 131407277777095) (lf 3482023)) (node (lf 100617059377319) (lf 15906480269) (lf 9298240007367613317292) (lf 16107044899)) (node (lf 1071952929991475342) (lf 6241820755) (lf 16712130775) (lf 133054732320846)))) (node (node (node (node (lf 1543626759) (lf 138553095848026) (lf 1543626759) (lf 1543626759)) (lf 8855234388183685070992) (lf 135804250415315) (lf 1121531563521933496)) (node (lf 82814444134824463330082835) (lf 3959775259) (lf 14832853205) (lf 3260741)) (node (lf 14698373275) (lf 1035945575865442438) (lf 136904835915945) (lf 100065222246416)) (node (lf 1400875) (lf 62128917192777) (lf 132507057660081) (lf 136351119769646))) (node (node (node (lf 900812294115631238) (lf 128658296356966) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482805) (lf 66526426882073) (lf 8389501021)) (node (lf 1237015) (lf 16980091067) (lf 1585320401323032608) (lf 3473751)) (node (lf 10335993998) (lf 50033081294923) (lf 130307900334283) (lf 102264782405656)) (node (lf 1417261) (lf 132505178546321) (lf 134706483716275) (lf 12482797626))) (node (node (lf 43433863553039) (lf 1396146674501828646) (lf 123709622395033) (lf 3326211)) (node (lf 14429905047) (lf 1540280) (lf 958565) (lf 3457383)) (node (lf 1384611) (lf 6241755211) (lf 139104396091627) (lf 12215148598)) (node (lf 1360113478899417102) (lf 120410819158163) (lf 136905641320629) (lf 15033172035))) (node (node (lf 79724190736521) (lf 136901614297269) (lf 120410684874907) (lf 3506479)) (node (lf 972878684850667656) (lf 1630279) (lf 131407143297191) (lf 3277173)) (node (lf 127005875314855) (lf 1504246261309030414) (lf 16175194287) (lf 16644333688)) (node (lf 62125695688721) (lf 14564368595) (lf 16577880247) (lf 123159664394326)))) (node (node (node (node (lf 10134610055) (lf 131956428636256) (lf 10134610055) (lf 10134610055)) (lf 92487031319405306755432466) (lf 135804116164759) (lf 1024115)) (node (lf 10403111059) (lf 103916399583387) (lf 139103322218709) (lf 3342667)) (node (lf 14832328853) (lf 14027399367) (lf 132506789159081) (lf 117657408552976)) (node (lf 102816082665643) (lf 114912858316945) (lf 1085498367650955440) (lf 113261912113206))) (node (node (node (lf 10403029131) (lf 138553901154406) (lf 10403029131) (lf 10403029131)) (lf 7852236853) (lf 123709622509781) (lf 139104664395965)) (node (lf 10256777027746147745798) (lf 139100906021037) (lf 123709823844560) (lf 3375457)) (node (lf 1228942) (lf 120410416455883) (lf 131407411765419) (lf 119856968712216)) (node (lf 11879686315) (lf 8855446076609906966672) (lf 1108019665061036242) (lf 123157785346106))) (node (node (lf 113809185431687) (lf 101717107957911) (lf 8265118743802991411352) (lf 3514795)) (node (lf 31338296188951) (lf 614467) (lf 2007269) (lf 3244397)) (node (lf 1482921) (lf 14832738507) (lf 139104127639725) (lf 14362001443)) (node (lf 97318524477583) (lf 133605092909203) (lf 139104933028021) (lf 16643981379))) (node (node (lf 114910844559501) (lf 136901614297257) (lf 120410617757850) (lf 3408183)) (node (lf 1269899) (lf 118211393167559) (lf 9076843046387410583718) (lf 3375481)) (node (lf 6715398561535624495238) (lf 1071971074416656582) (lf 16040911055) (lf 102266258800686)) (node (lf 11879702697) (lf 14832836821) (lf 9150697582724241866934) (lf 128657222615126))))) (node (node (node (node (node (lf 1138823) (lf 123159932829786) (lf 1138823) (lf 1138823)) (lf 11879686289) (lf 16443416725) (lf 1693419988130136120)) (node (lf 936845489248256136) (lf 16711622825) (lf 68725987057749) (lf 3391803)) (node (lf 12550627467) (lf 127007083520135) (lf 62129454243913) (lf 3539321)) (node (lf 12416524455) (lf 1712209) (lf 1657386792527921232) (lf 123156980039726))) (node (node (node (lf 13356032135) (lf 15704342629) (lf 13356032135) (lf 13356032135)) (lf 102816619585683) (lf 1108004270018969750) (lf 942171)) (node (lf 14161436819) (lf 103366643761306) (lf 16980353237) (lf 3539279)) (node (lf 103364428988556) (lf 15638077641) (lf 1925227) (lf 131951059927056)) (node (lf 129205167055019) (lf 123709085573265) (lf 7852679219) (lf 15369420854))) (node (node (node (lf 11476885643) (lf 133057014022256) (lf 11476885643) (lf 11476885643)) (lf 12685090997) (lf 136903762043081) (lf 139104060407996)) (node (lf 14429659287) (lf 16980091053) (lf 106994141370980030466244642) (lf 3539297)) (node (lf 417827) (lf 120410416439435) (lf 1062978719843958954) (lf 131951596797976)) (node (lf 15906250925) (lf 47834460741651) (lf 2007157) (lf 131953878499386))) (node (node (lf 13892706443) (lf 1107986675685179542) (lf 1794139) (lf 3260709)) (node (lf 119307280507029) (lf 1679561) (lf 1612345298024710182) (lf 3408241)) (node (lf 1026919682631073954) (lf 14027432077) (lf 139104127393965) (lf 15435874339)) (node (lf 1071953480082866342) (lf 1089990970819895442) (lf 9298276040562678857908) (lf 15369617486)))) (node (node (node (node (lf 1335435) (lf 131956025983066) (lf 1335435) (lf 1335435)) (lf 16174686377) (lf 1540279456911376406) (lf 136905641107641)) (node (lf 5570207763) (lf 1531963) (lf 139103322218715) (lf 3547567)) (node (lf 14698111123) (lf 963883583378350214) (lf 132506789404873) (lf 3383707)) (node (lf 15637815465) (lf 53331750412305) (lf 132507192107217) (lf 128654538260526))) (node (node (node (lf 92919001391241) (lf 16644874360) (lf 92919001391241) (lf 92919001391241)) (lf 6863008549520194945170) (lf 53332287348809) (lf 745531)) (node (lf 12147957909) (lf 12685107381) (lf 53332555800609) (lf 3342675)) (node (lf 990895282450497676) (lf 15638012041) (lf 131407546245347) (lf 10939990040)) (node (lf 8633913991695816810658) (lf 132505178579089) (lf 135806129692883) (lf 133053121708086))) (node (node (node (lf 13758734477) (lf 138554706460786) (lf 13758734477) (lf 13758734477)) (lf 16443220149) (lf 123709622493337) (lf 2015470)) (node (lf 118209782145171) (lf 12685090993) (lf 1089999767986790562) (lf 3342691)) (node (lf 1466531) (lf 1053955576194228362) (lf 68727060930637) (lf 11677319203)) (node (lf 8707709976289488486540) (lf 120410953392339) (lf 112434676543674628493180980) (lf 13825065027))) (node (node (lf 13892968591) (lf 66524279136297) (lf 121510733439179) (lf 3408175)) (node (lf 972861642219094152) (lf 1876173) (lf 131407277777063) (lf 3506545)) (node (lf 96218610196615) (lf 1695823) (lf 16175194347) (lf 16107462768)) (node (lf 1450033) (lf 7852433491) (lf 16712130743) (lf 136353267253326)))) (node (node (node (node (lf 2617434119) (lf 15369764960) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 119311441748119) (lf 1121531563521802424)) (node (lf 10134659219) (lf 11584825526706189451290) (lf 139103053766861) (lf 3293509)) (node (lf 120409073868947) (lf 1646665) (lf 128108608430249) (lf 102264245534736)) (node (lf 32438747504683) (lf 62128917192721) (lf 1085498367919587536) (lf 138550143057966))) (node (node (node (lf 1138699) (lf 131956831289446) (lf 1138699) (lf 1138699)) (lf 3825639475) (lf 66526963769429) (lf 14020088509751603462204)) (node (lf 47830433718291) (lf 12685107381) (lf 1585320401054597152) (lf 3490135)) (node (lf 10335993998) (lf 58829979639883) (lf 130307900137643) (lf 10201096216)) (node (lf 4094042157) (lf 8855446076609906966728) (lf 134706483585203) (lf 113262180548666))) (node (node (lf 9731956875) (lf 1396146674501828630) (lf 136904298930329) (lf 3350935)) (node (lf 118209782145159) (lf 1540272) (lf 1876195) (lf 3506535)) (node (lf 1417379) (lf 6241787981) (lf 132507057873101) (lf 12483584058)) (node (lf 1360113478899384334) (lf 133604958691475) (lf 139104664576213) (lf 15435874371))) (node (node (lf 97316511015053) (lf 12416639145) (lf 120960977617098) (lf 3522863)) (node (lf 972878684850651272) (lf 56630151028807) (lf 9076870068535266394310) (lf 3309941)) (node (lf 100617059360903) (lf 1504245711217672206) (lf 16040943847) (lf 16912449571)) (node (lf 11879702701) (lf 14832804051) (lf 16577781975) (lf 14362124374)))) (node (node (node (node (lf 11208351879) (lf 133055940280416) (lf 11208351879) (lf 11208351879)) (lf 102816619602099) (lf 135804116066455) (lf 1024107)) (node (lf 12013723795) (lf 102816351084699) (lf 15101305045) (lf 3359055)) (node (lf 12684845197) (lf 14564270279) (lf 136904835670185) (lf 119856431841296)) (node (lf 129204361732267) (lf 123709085573321) (lf 1085497268139327664) (lf 117659958689846))) (node (node (node (lf 13624254603) (lf 131957099724906) (lf 13624254603) (lf 13624254603)) (lf 7852171285) (lf 136903762043093) (lf 139104127525053)) (node (lf 10268893331) (lf 16980091067) (lf 15101296856) (lf 3440993)) (node (lf 10335993998) (lf 129206509478091) (lf 129207851638955) (lf 123155503644696)) (node (lf 12684992683) (lf 8855446076609906933904) (lf 1108019665061036210) (lf 12483076154))) (node (node (lf 11745239183) (lf 100617327796375) (lf 9150593986187843240088) (lf 3547567)) (node (lf 84628054252200188107210772) (lf 680003) (lf 1892455) (lf 3309933)) (node (lf 1876137) (lf 15906480331) (lf 130307900154029) (lf 14362632278)) (node (lf 131403519221927) (lf 133605361344659) (lf 139104664330421) (lf 16912449603))) (node (node (lf 792713258540826760) (lf 12416622745) (lf 1810525) (lf 3424567)) (node (lf 1532059) (lf 127007486189767) (lf 9076870068535266164902) (lf 3424633)) (node (lf 8486285992611741450374) (lf 936862535504150670) (lf 16040911023) (lf 11677491246)) (node (lf 132503030849705) (lf 16443449557) (lf 2039929) (lf 131955757547606))))) (node (node (node (node (node (lf 1204359) (lf 15369715802) (lf 1204359) (lf 1204359)) (lf 16174686381) (lf 1761367) (lf 1693419987324829752)) (node (lf 936845489248239752) (lf 16711622809) (lf 68725987057741) (lf 3522875)) (node (lf 14698111115) (lf 127008023109831) (lf 62129454243881) (lf 3187075)) (node (lf 15637749927) (lf 62127843434573) (lf 1657386792527921200) (lf 11677769774))) (node (node (node (lf 84122371432583) (lf 15705350250) (lf 84122371432583) (lf 84122371432583)) (lf 133603213631667) (lf 1108003719927611542) (lf 942139)) (node (lf 10268876947) (lf 102816283967642) (lf 16980353229) (lf 3162451)) (node (lf 120956615032972) (lf 14027399305) (lf 7315742819) (lf 133050571571216)) (node (lf 129204361715851) (lf 132505178595473) (lf 64329148424243) (lf 126456051843126))) (node (node (node (lf 13624369291) (lf 136355548954736) (lf 13624369291) (lf 13624369291)) (lf 12416622741) (lf 119311441666201) (lf 1139544861982818492)) (node (lf 118207768879239) (lf 2072765) (lf 133606435250403) (lf 3162467)) (node (lf 811043) (lf 129206509461643) (lf 1071985919098699946) (lf 133051108442136)) (node (lf 12684992653) (lf 50033618214931) (lf 68727597867123) (lf 133053390143546))) (node (node (lf 11745222791) (lf 1107986125593821334) (lf 6241869907) (lf 3309861)) (node (lf 101715094446217) (lf 1745097) (lf 131407277777123) (lf 3441009)) (node (lf 1368103) (lf 15906611405) (lf 8855504637150434525356) (lf 15436374118)) (node (lf 1071953480082866318) (lf 1089990970954113170) (lf 16712130803) (lf 126457662455886)))) (node (node (node (node (lf 1335443) (lf 133055537627226) (lf 1335443) (lf 1335443)) (lf 132503030800529) (lf 1540278906820018198) (lf 136904835801273)) (node (lf 1812127763) (lf 4094124083) (lf 15101305051) (lf 3178821)) (node (lf 12550627467) (lf 1035941177416278150) (lf 132506789404841) (lf 10939924496)) (node (lf 12416524425) (lf 62127843434513) (lf 132507192107185) (lf 131953073193006))) (node (node (node (lf 110511187435657) (lf 16912449637) (lf 110511187435657) (lf 110511187435657)) (lf 8929043885775664726162) (lf 66526963769431) (lf 2072701)) (node (lf 14295441557) (lf 12685107373) (lf 1585320401323098192) (lf 3359063)) (node (lf 120958896734348) (lf 8560262142083443769480) (lf 131407546245323) (lf 95667712540696)) (node (lf 8633859947400709554314) (lf 132506252353737) (lf 135806129692851) (lf 136351656640566))) (node (node (node (lf 918828891648401546) (lf 138555109113976) (lf 918828891648401546) (lf 918828891648401546)) (lf 16443154581) (lf 136903762026649) (lf 3162371)) (node (lf 12282159239) (lf 12617973936) (lf 827491) (lf 3359079)) (node (lf 1859747) (lf 1053962173263995018) (lf 68727060930605) (lf 11678277678)) (node (lf 1433647) (lf 133605092925651) (lf 139104933028083) (lf 14362001475))) (node (node (lf 7600842263877932630150) (lf 66524279136281) (lf 121510733439131) (lf 3440943)) (node (lf 972878684850667668) (lf 1876181) (lf 131407143526599) (lf 3539313)) (node (lf 127005338443943) (lf 1504246261309063238) (lf 16175194343) (lf 16241680498)) (node (lf 26941189365777) (lf 6241853525) (lf 16577880295) (lf 138552290541646)))) (node (node (node (node (lf 4764917767) (lf 126458870415456) (lf 4764917767) (lf 4764917767)) (lf 32439284441139) (lf 119311441649815) (lf 1121531562716496056)) (node (lf 10403094675) (lf 103916399648939) (lf 14832853197) (lf 3162443)) (node (lf 120409073868939) (lf 4899528713) (lf 136905372803273) (lf 9664225296)) (node (lf 32438747488267) (lf 123709085573325) (lf 1085498367919587504) (lf 102266795671606))) (node (node (node (lf 5033287691) (lf 133056342933606) (lf 5033287691) (lf 5033287691)) (lf 7852171315) (lf 66526963769417) (lf 139104664527069)) (node (lf 47830433718279) (lf 139100906021045) (lf 12986944727638820388896) (lf 3539287)) (node (lf 1261718) (lf 50033081278475) (lf 131407411962059) (lf 113259898847256)) (node (lf 7315267629) (lf 8265082710607389065360) (lf 135805995344083) (lf 117660227125306))) (node (node (lf 113809185431691) (lf 1396146674501730326) (lf 136903761928345) (lf 3449251)) (node (lf 7896026202252887867526) (lf 1507504) (lf 1908965) (lf 3539303)) (node (lf 1482915) (lf 7315628109) (lf 132507057873069) (lf 1335363)) (node (lf 1360112928808026126) (lf 133605361377491) (lf 139104664576181) (lf 15704342595))) (node (node (lf 97316511015049) (lf 12416639129) (lf 120960977617050) (lf 3309875)) (node (lf 1269787) (lf 56630687948871) (lf 9076870068535266394278) (lf 3342709)) (node (lf 127005875364007) (lf 131405532717199) (lf 16040943823) (lf 16912769148)) (node (lf 97318524526737) (lf 16443416787) (lf 16577781943) (lf 15369683030)))) (node (node (node (node (lf 13355835527) (lf 136354475212896) (lf 13355835527) (lf 13355835527)) (lf 100617462112403) (lf 1108004270019068102) (lf 1024091)) (node (lf 14161207443) (lf 846779546229620890) (lf 139103322218701) (lf 3440975)) (node (lf 14832607387) (lf 15638012103) (lf 8855486620552901755048) (lf 123154966773776)) (node (lf 102815948431499) (lf 132505178595529) (lf 1990771) (lf 119858981978166))) (node (node (node (lf 10403045515) (lf 133056611369066) (lf 10403045515) (lf 10403045515)) (lf 12416622771) (lf 119311441764505) (lf 139104597410012)) (node (lf 118207768879251) (lf 1548469) (lf 15101296848) (lf 3473761)) (node (lf 53328528744465) (lf 129207314784459) (lf 1071986469458690250) (lf 15369175064)) (node (lf 15906218155) (lf 8855446076609772716176) (lf 1108019665060905138) (lf 15369453626))) (node (node (lf 13892722831) (lf 828762948696850582) (lf 9150562459341049888920) (lf 3391763)) (node (lf 84628054252200188107210760) (lf 811075) (lf 1612345848116297798) (lf 3342701)) (node (lf 1482925) (lf 13758980237) (lf 139104396091597) (lf 14630469667)) (node (lf 131403519221903) (lf 1089990970954121427) (lf 9298276040563618513076) (lf 117661569302606))) (node (node (lf 936828446616682632) (lf 16711622837) (lf 53332555817045) (lf 3473719)) (node (lf 1794203) (lf 113812943986823) (lf 9076870067985174806694) (lf 3449251)) (node (lf 8486322021408760414342) (lf 1071971074416656526) (lf 16040714415) (lf 113261375242286)) (node (lf 11879702673) (lf 14564368533) (lf 66528306077753) (lf 133055269191766))))) (node (node (node (node (node (lf 1335431) (lf 126458467762266) (lf 1335431) (lf 1335431)) (lf 132503030833297) (lf 1540279456911474758) (lf 136905775554745)) (node (lf 1204243) (lf 136901614182553) (lf 123709890978005) (lf 3277117)) (node (lf 14698373275) (lf 118211393151111) (lf 66527500755017) (lf 3391869)) (node (lf 12416589993) (lf 62127843434569) (lf 1657386792527724592) (lf 15369355310))) (node (node (node (lf 110510650499207) (lf 16108003440) (lf 110510650499207) (lf 110510650499207)) (lf 133602945163411) (lf 1777753) (lf 876635)) (node (lf 117108257235091) (lf 1548349) (lf 9298167940976811344076) (lf 3277139)) (node (lf 120958896783508) (lf 15638143177) (lf 7315742795) (lf 136349106503696)) (node (lf 129205167022219) (lf 132506252353741) (lf 7718199347) (lf 128655075131446))) (node (node (node (lf 13624500363) (lf 138554572243056) (lf 13624500363) (lf 13624500363)) (lf 16443187381) (lf 136903762043033) (lf 1139544861982818492)) (node (lf 12282159251) (lf 16980091061) (lf 1053968771944571042) (lf 3260771)) (node (lf 1368227) (lf 129207314768011) (lf 1941613) (lf 136349643374616)) (node (lf 15906349229) (lf 102158438020456222141603906) (lf 68727597867093) (lf 136351925076026))) (node (node (lf 13892706439) (lf 1515577) (lf 6241869899) (lf 3326245)) (node (lf 119309428007061) (lf 1876169) (lf 128108608643271) (lf 3457393)) (node (lf 56628540203047) (lf 14832738445) (lf 9298226494919463764140) (lf 15704809578)) (node (lf 1071953480082833550) (lf 1744981) (lf 16712130791) (lf 131955220676686)))) (node (node (node (node (lf 89070240874630) (lf 136354072559706) (lf 89070240874630) (lf 89070240874630)) (lf 16174686353) (lf 119311441748167) (lf 1121531563521933528)) (node (lf 5570224147) (lf 3959840811) (lf 139103053766869) (lf 3227973)) (node (lf 14698111115) (lf 1035945575462789254) (lf 136904835915977) (lf 95667175669776)) (node (lf 15637881001) (lf 62128917192781) (lf 132507057856721) (lf 133052584837166))) (node (node (node (lf 110512261243017) (lf 16913309820) (lf 110512261243017) (lf 110512261243017)) (lf 8929061900174174208146) (lf 53332287348761) (lf 8389566573)) (node (lf 954862087250813074) (lf 1548475) (lf 1585320401323098144) (lf 3424599)) (node (lf 10403111055) (lf 1663051) (lf 131407546245291) (lf 100065759117336)) (node (lf 8633913990596238000266) (lf 123709085524113) (lf 134706483716307) (lf 138550679928886))) (node (node (lf 1171471) (lf 1499191) (lf 136904298930377) (lf 3293443)) (node (lf 14429642887) (lf 12617973936) (lf 893029) (lf 3424615)) (node (lf 10773348927599370633250) (lf 1679437) (lf 110016824868412175078228012) (lf 12214255651)) (node (lf 1360113478899417126) (lf 133605361361107) (lf 136905641320661) (lf 14630469699))) (node (node (lf 26940249612303) (lf 12416639157) (lf 121510733373595) (lf 3457327)) (node (lf 7969822186296669536392) (lf 125358554317000) (lf 131407143526567) (lf 3178869)) (node (lf 100616656707719) (lf 1504246261309063182) (lf 16175194319) (lf 16643981347)) (node (lf 62125695688749) (lf 7852499029) (lf 16577880279) (lf 119861129461846)))) (node (node (node (node (lf 9597689991) (lf 128657893703776) (lf 9597689991) (lf 9597689991)) (lf 32439284424723) (lf 118211661586583) (lf 1121530463204868280)) (node (lf 14161191059) (lf 103916399648923) (lf 16980353243) (lf 3293515)) (node (lf 12684845205) (lf 7047094345) (lf 136905372803241) (lf 113259361976336)) (node (lf 58827831894059) (lf 132505178595533) (lf 1085498367919390896) (lf 12214362166))) (node (node (node (lf 9597722763) (lf 136354877866086) (lf 9597722763) (lf 9597722763)) (lf 7852204085) (lf 66526963769369) (lf 139104664527037)) (node (lf 47832447000599) (lf 12685107373) (lf 123709890961617) (lf 3318163)) (node (lf 1261710) (lf 99740291233316286277107722) (lf 131407411962027) (lf 117657945423896)) (node (lf 7315365933) (lf 8855378520966094717072) (lf 135805995212979) (lf 119859250413626))) (node (node (lf 9731956871) (lf 1396146124410372118) (lf 9150593986187843240136) (lf 3482023)) (node (lf 1253401) (lf 581699) (lf 1941733) (lf 3178861)) (node (lf 1417385) (lf 14027432139) (lf 139104127639757) (lf 13825761358)) (node (lf 97318524510375) (lf 120410953375891) (lf 139104933028053) (lf 16107044931))) (node (node (lf 114908697059465) (lf 16711622839) (lf 120960977551514) (lf 3359031)) (node (lf 1269907) (lf 56630151012359) (lf 8781695141208057757862) (lf 3252619)) (node (lf 127005875298439) (lf 131405532684431) (lf 16040943791) (lf 100067235512366)) (node (lf 132503030849709) (lf 14295916693) (lf 16577650871) (lf 126458199326806)))) (node (node (node (node (lf 11208417415) (lf 138553498501216) (lf 11208417415) (lf 11208417415)) (lf 133602945179827) (lf 972895731106496662) (lf 1024059)) (node (lf 12013756563) (lf 103366643826858) (lf 15101305037) (lf 3457359)) (node (lf 12684796045) (lf 13490512009) (lf 9150634525732254580904) (lf 15369109520)) (node (lf 129205167038635) (lf 114912858284177) (lf 7852679267) (lf 123157516910646))) (node (node (node (lf 11476787339) (lf 136355146301546) (lf 11476787339) (lf 11476787339)) (lf 12685058227) (lf 123709622509769) (lf 139104597409980)) (node (lf 10268893319) (lf 16980091061) (lf 15101264080) (lf 3490145)) (node (lf 1335331) (lf 120410282221707) (lf 1071986469458690218) (lf 126454038577176)) (node (lf 12685025453) (lf 1728595) (lf 1099011914909499570) (lf 126456320278586))) (node (node (lf 113811198713999) (lf 1107986675685277862) (lf 9150593986187843141784) (lf 3293463)) (node (lf 84122774184073) (lf 696397) (lf 1612345848116297766) (lf 3285391)) (node (lf 1876141) (lf 14832771277) (lf 139104396091565) (lf 14631067738)) (node (lf 131403384971431) (lf 981902380739747986) (lf 9150688575524852891828) (lf 119860592590926))) (node (node (lf 7674638247921714299016) (lf 136901614280857) (lf 53332555817037) (lf 3506487)) (node (lf 12550627475) (lf 127008023060679) (lf 1908841) (lf 3473785)) (node (lf 3825606697) (lf 1071971074416623758) (lf 8855513644349823500462) (lf 117659421818926)) (node (lf 16174686383) (lf 16443482325) (lf 1693419988130267224) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0a427c3d50839 0x153a428c71d03e2 0xe241b644cf899e 0xb5c16e84dc90a7) (w 0x5040a284de90ab 0x216619082ee90af 0x216e1c0831906f9 0x207242ec70b0d99)) (q (w 0xdf242fc8150a02 0x1bf437d43998732 0x218e37e86e490c3 0x131427948658df6) (w 0x21a622282ee90cf 0x1aea334c70b0cd1 0x12cc435c6fb0dfa 0x17fa437c60310db))) (q (q (w 0x1c2c37c48718a02 0x21d642e86f890e7 0x21de280887109ba 0x19da43cc6570da1) (w 0xd04239487b90e6 0x14860c2852090fb 0x216243fc01906fd 0x220e1bf888186ae)) (q (w 0x1b62442c70b0dc1 0xb842a7868f0dee 0x1b660d181e88d1f 0x1b8237bc5af0a79) (w 0xbc41c048878cd2 0x4e404c81369113 0x223605f81389117 0x1eda447c0c50845)))) (q (q (q (w 0x11d2448c6270c52 0x220c1c048938216 0x52c114800e9107 0x225e12385e2912b) (w 0x226618c83210845 0x226e2c188850d99 0x22760f280410a81 0x18fa44fc23d0455)) (q (w 0x164a450c1bb037a 0xb1409448a38aa2 0x229e1f88880914b 0x11dc23a84bb097a) (w 0x22ae22386149153 0x1f22456c5cd0b79 0x9ec0b148af855e 0x22ce22884be9163))) (q (q (w 0x22ba45ac1ff05a9 0x145430748af858a 0x22e60618134916f 0x4da45dc0c30271) (w 0x1d6c00748bd80d6 0x1ddc0358798917f 0x1d44030800e9183 0x1b0435f48c38eee)) (q (w 0x231e374869e918b 0x20ac14284530c2d 0xb52464c4d509b2 0xeb425f48cb8416) (w 0x1a8636086a0919b 0x195433d48cf8ce2 0x404082800e8cab 0x2346162812c8cf7))))) (q (q (q (q (w 0x234e3db861d0f91 0x3a341c7090d05 0x3fc081875f8ebe 0x1dd400748d5820e) (w 0x23663b0800e91af 0x3e43a9c753001d 0xbba46dc0fb01ee 0x127424c88dd8736)) (q (w 0xde246fc4bb097e 0x122446e48e1860a 0x12741ca84bc91bb 0x237c228844b05de) (w 0x127424c82ee91bf 0x23960e182d291c7 0x22c2473c2c30c86 0xce423b48b18502))) (q (q (w 0x10f443448e98926 0xf542f7841c887b 0x1e0403587de90d3 0x19be32b866e91d7) (w 0x19da476c39505dd 0x17dc13046778e16 0x196632c867e91df 0x23c626b84d90c79)) (q (w 0x122c25e84731102 0x23d637e86ae91e7 0x1be447bc70b0d59 0x162432d86ec91f3) (w 0x23f632d86b491f7 0x3a23a8c751001d 0x19ca47fc2750182 0x23d434e49018cb6)))) (q (q (q (w 0x24160f982d29207 0x124c17749078586 0x1e6c21687ac9213 0x23dc35c490b8f3e) (w 0x1c1e3848706921b 0x4da487c06b0275 0x244e086891180c6 0xac441787751161)) (q (w 0x7cc0b14915855a 0x1fd43ad8162922f 0x246634682e08eb7 0x246e0a4814b053d) (w 0x247626b84d90c7d 0x58a458c91b1162 0x22c43bac82f0eea 0xb4a458c27b0502))) (q (q (w 0x194c333491b8586 0x17c43254653829e 0x247e03081368ccf 0x424490c0bb0269) (w 0x24962e686129247 0x16ea48bc1f9122d 0x24a6269892789b2 0x4ea495c2b10541)) (q (w 0x52c132492d8222 0x68c0f1492f828e 0x434030813a9263 0x24d60ff82ce9267) (w 0x14fa49bc5cd0b75 0x42c09a4939898a 0x24f6385869a9277 0x1734307493f8d72)))))) (q (q (q (q (q (w 0x23f420549418bca 0x245c48d48fd8d02 0x204c40f878302c6 0x21e435847618ec2) (w 0x92c0c581629237 0x250e0df86130c2a 0x97a4a2c20505a5 0x250c4a3c1470296)) (q (w 0x17ec22985eb1192 0x232613a82d105aa 0x245c0ed823f04bd 0x18ac4044917928e) (w 0x1a72448c8910f82 0x45c09a49438dfa 0x9d416880c111fe 0x25261a18472928f))) (q (q (w 0x3a4a5c74d001d 0x3a497c5f7125e 0x13642dc47578eae 0x51c0bd494d89a6) (w 0x1654191851e82f7 0x86c14f494f8b2e 0x136430849518556 0xc9c2cc495389aa)) (q (w 0x195c37349558642 0x1dfc21687908caf 0x6ec0e3854092af 0x135c1b0856892b3) (w 0xb9417483bc92b7 0xa240c382d292bb 0x1812303c2470c0e 0x25862c1895f90ca)))) (q (q (q (w 0x11e24b1c0fd026d 0xd5c1a64965877e 0x16541b0856692cf 0x25a60ad818f0b32) (w 0x11d423c83590695 0x25b607b813492d7 0x324007496f8192 0x135c2b34971819e)) (q (w 0x17cc2f7883492e7 0x1fdc2f687fc92eb 0x90c150497592ea 0x32449d4977847a) (w 0x1936382864c92f3 0x4d24bdc4370c05 0x32409a497d8136 0x2606058813492ff))) (q (q (w 0x4d24c1c0c70269 0x17c43fe49858032 0x17bc3d549878f36 0xdfa4c3c9870bee) (w 0x21ec30249898042 0x6e40d7487b84aa 0x263608884749317 0x6a24c7c2a705a1)) (q (w 0xfc083867b00d2 0x264e1ce82ee9323 0x180a32dc65b0d09 0x33c09c468584da) (w 0x265e1a0853c932b 0xf824bdc26d12f5 0x4d24ccc135013a 0x2c409d499b813a))))) (q (q (q (q (w 0x267e0b384e2933b 0x26860a684d30991 0x15124d1c0670271 0x19244d2c043008a) (w 0x26a61a08380934f 0x16542cb83230769 0x15124d6c6491357 0x18124d7c03f0082)) (q (w 0x14fa25ac4b510d6 0x221434d49b18aa2 0x26ce2e1863c910b 0x4da4dac5510c79) (w 0x26e602189b7807e 0x26ee2f385e50991 0x26f62f885f50991 0xe041be82f90779))) (q (q (w 0x123c48449bf8c92 0x11e24e0c4731213 0xf5c23c49c38cf6 0xfec2ef49c58226) (w 0x26ce2a389b2938f 0x11d24e4c46d0545 0xbe448449cb8226 0x6f40e181e4939b)) (q (w 0x6fc0f249cf8c92 0x19244e786430376 0x27460c081e4939f 0x274e09d841908f1) (w 0x27562a385c30c7d 0x275e24783cf08e5 0xd8423985ab0c79 0x275e4eb82ef0926)))) (q (q (q (w 0x19042df823f0455 0x7c09c49d98be2 0x27761fa83e093b7 0x11d24efc273059d) (w 0xe741bf49e181fa 0x16462c8856493c7 0x279605f80bb001d 0x7424f3c50b0b25)) (q (w 0x125c23b41d1910e 0x27a615d82a2910f 0x9424f5c1110549 0xffc32149ed82ce) (w 0x1a3438286a493df 0xe4c28084b48d4b 0x1a563828694896b 0x12ec25f848711b9))) (q (q (w 0x19c035894a91bb 0x1df4032875693e3 0xf4475810b13e2 0x2232475c139026a) (w 0xac4320488d80ce 0x27d647b86e093e7 0x161a4fbc3d508f1 0x1bf436749f98a92)) (q (w 0x23862bc88e093f7 0x10924fec48905dd 0xbba4ffc01f0046 0xbe41bc4a0187f2) (w 0x21ce439869a9407 0x164c2cb818b0a3d 0x281e1fd82ee940b 0x282621c843f05dd))))))) (q (q (q (q (q (q (w 0xc1c2124a0b8842 0x283e22782ee941b 0xbba508ca090845 0x121c4fe4a1387e6) (w 0x285e2188602942b 0x183c309818f0a39 0x286e0c586149433 0x4d2476c39b11d9)) (q (w 0x71c4724a1d81fa 0x1ac1c0495b92b6 0xe841bc4a1f8afa 0x23ec3394a218ade) (w 0x23ee0c1817a8ce7 0x3a511c26504c2 0xfcc20e472b8e56 0xb5412182d2944b))) (q (q (w 0x5640ae8211144f 0x28ae37285889453 0xb84000864d0d19 0x8ac11f82d08c9b) (w 0x15dc2634a2d913e 0x92c2f14a2f8af6 0x3e409b4a318c72 0x28d61f984ba9467)) (q (w 0xa220a8c151001d 0xa2616982d1030e 0x12ea1d6c3ad05dd 0x14c09b4a37891a) (w 0x28ee160812c9473 0x12ea51ec22504c9 0xba422e84bf06be 0x159431e4a3f85c6)))) (q (q (q (w 0x23b2520c2ef07f6 0x13fc3084a438936 0x291e04c8138948b 0x292625e88810975) (w 0xa8a525c2250549 0x6fc1684a4d855a 0x12344544a4f85aa 0x12f419084ba94a3)) (q (w 0x29561fd863c94a7 0x131a52bc0fd1151 0xc6c18544c789a6 0x296e1c984b294b3) (w 0x11da52ec6c10dd5 0x223a52fc493067a 0xffc2dc488f887a 0x298e1e7847514c3))) (q (q (w 0x27c01e801b1295 0x2492532c1350272 0xd041bc49258bca 0x122c3204a678aea) (w 0x146c221860e94d3 0x183c0c7861294d7 0x29be320879294db 0x159249cc5731271)) (q (w 0x16e41ad81c70a62 0x11d2538c6410c7a 0x1702539c47906b2 0x8741304a75844a) (w 0x29de1d484bc843b 0x13262f785f30991 0x29e619883350c99 0x13ee191831909f5))))) (q (q (q (q (w 0xd2a53dc1c70c79 0x29f623a8473008a 0xa822b3c3650acd 0x14ec1524a7f8222) (w 0x1652540c11108f2 0x24fc2564a838416 0x2a1e48684b2950b 0xf043264a898816)) (q (w 0x179c308464d878a 0x114422582ee9517 0x283e2248a0e951b 0xa7a1d6c3a70759) (w 0x1812547c2410496 0x21b6280843710da 0x2a4617783cb0691 0x7a2549c3050849))) (q (q (w 0x2a562be89d193a2 0x2a5e022803d06f9 0x14f20c6c18d0061 0x297435f4a998aae) (w 0x2a6e11285ba94bb 0xe4628183910b05 0x12cc54ec93f06d9 0x196632c86b2953f)) (q (w 0x13c0984aa184a6 0x2a961c485829547 0x1372553c18102f5 0xb42554c6c90986) (w 0xaec3c94aab858a 0x12045378aad8902 0xabc1684a6f88f6 0x2ac630e8792955f)))) (q (q (q (w 0x3b43964ab38ba6 0x227c30940d981b2 0x2ade061872c956b 0x140426e88750c09) (w 0x192a43ac7890f1a 0x2aee2f78ab98aea 0x2ae244dc89b09b9 0x15445584abd8bca)) (q (w 0x12a402e83bd157f 0xc3c1bc838105d2 0x112c0764ac18aea 0x99c136872d014e) (w 0x6340754ac38eee 0x10c439680a701da 0x29e5618605084e 0x1cb4218826d0c09))) (q (q (w 0x18c00780a713ca 0x1bfc55c85f10eee 0x14042c186e70dd2 0x1e0c51083a30f1a) (w 0xe0c55e87911582 0x1dfc187838106f2 0x151c3a685751576 0x2582053c7810f12)) (q (w 0x192a0c6c5010712 0x25862dc83a38a56 0x27962f7841d07f6 0x14ac510c5e50c95) (w 0x2aee2f285cf0b72 0x2af628083891135 0x2582560c6c10d65 0x18b42e54ac39566)))))) (q (q (q (q (q (w 0x1bfc2b486ef10e2 0x1b1437481bd0e0a 0x130426186e70a8a 0x63455e858304d2) (w 0x1dec3c685010712 0x148c3c387850e96 0x2afc1f382e90a8e 0x2b0c32485f10eee)) (q (w 0x1dfc17a859d12ae 0xffc25d418d8f22 0x1e0c4b083e787f6 0xc344f28abb031a) (w 0x1e243c080a70efa 0x8ac00481a892c3 0x238c320823f052a 0x16fc2a281bd0ad2))) (q (q (w 0x12ec31d895a958b 0x1cb422584bf05a2 0x130443a826704da 0xba43c3874d158a) (w 0xf9c55f895b8eee 0x6343c1879105ea 0xc344f2877f1576 0x1e243c080a70efa)) (q (w 0x25864b085f10c92 0x2b16213849b0975 0x2aec0c6878312c2 0x29c3be830d13ca) (w 0x19ea053c7890f02 0x270c053418d8e9a 0xd1400740a78e9a 0x1074210830d0136)))) (q (q (q (w 0x2586296864a8cf7 0x21942c149c3814e 0x1e243c6850110e2 0x279630e878090cb) (w 0x2b1e2e98abb8f26 0x255c564c4bb0f05 0x3c04f897c9597 0x10409b497d8e9a)) (q (w 0x14c44be89a7159b 0x2b3e158877892fb 0x25f42df4ad18c56 0x29c4e18531158e) (w 0x1a063458680814f 0x11d24bec4271595 0x29e0538491031a 0x270e20e80210841))) (q (q (w 0xde2561cac30f01 0xe02565c37d003a 0x2b4e50683070032 0x1641c082f11135) (w 0x14045658383077a 0x1df417a8abc95ab 0x2b563c1878d15aa 0x11ca56bcacb0ef9)) (q (w 0x2b0e5618ad98922 0x21963c6838910c9 0x2b1a561c9611585 0x12b256dc3ff13c2) (w 0x2b5a56ec58314ba 0x29bc56e83830712 0x13042a281bd0352 0x1d343c68ad50a02))))) (q (q (q (q (w 0x1e0c00187890a8e 0x2b5e157829e95ab 0x2b6c4ab8abf15a9 0x17bc3bf85e50f22) (w 0xba40538ac30c92 0x4e256ac7810f06 0x16456fc37f0042 0x1e341c183930e1e)) (q (w 0x29bc4ec879295c3 0x29be3a6847b0902 0x1e34570850115b9 0xb52570c7890a8e) (w 0x82c2cc8ae3831e 0x154455d4ae58c92 0x14c41a48a6f15c2 0xba43c1895715aa))) (q (q (w 0x1e4432480050006 0x1e040538adb0bca 0xe02537cac30bde 0xbc417a877d00ce) (w 0x17c4324878912b6 0x2b6c2f287910efe 0x29bc56185ef014e 0x29bc5628781157e)) (q (w 0x2afe07d82a292b7 0x1e1c3168569038e 0x1e4c47189f2958b 0x1902562c787158a) (w 0x57411f856911c6 0x1e1c3a68ac50456 0x27c456f4ac5800a 0xc1748ac50742)))) (q (q (q (w 0x16fc2f88649000a 0x256c29885330692 0x2b6c00182e914de 0x2b644adc0a71586) (w 0x214c442858294df 0x109c25d4ac58712 0x27640ae856895ab 0x121c23a81110456)) (q (w 0x1e342808ac50f06 0xba42a387870e9a 0x16fc2f287910be2 0x17bc3bf877d05ea) (w 0x444248847493b3 0x2b1430f8778958b 0x27642a88793158b 0x29bc19785310682))) (q (q (w 0x145618adb12b6 0x192a053c789014e 0x27662f6895b8ae6 0xc3420e40a7814e) (w 0x2043874a6f9386 0x1be027806f03d6 0x2061bc8acb061d 0x1852561c0d10849)) (q (w 0x155c5584ad984f2 0x1e1c05382ef15b7 0x2b9e2208a1895bf 0x97c130801f02f5) (w 0x2bae27f889a95d3 0xd6c56f84730f01 0x1e1c05382ef06ca 0x2b7e1fa8a18814f)))))))) (q (q (q (q (q (q (q (w 0x1e1c56d82ef07e2 0x27d42034aed814e 0x27d61c482f50b06 0x36613380b101b1) (w 0x1af430284090966 0x1b9c37486ff0d62 0x15d404083830b06 0x1dfc4ab89f50efa)) (q (w 0xbbc1e683f707e2 0x2bb43c8850115b6 0xefc2a387870f1a 0x1b9e3c18789014e) (w 0x1b9c56dc56b0c95 0x27d4570877c8dcf 0x151c3c4878d0a02 0x1b9e4b086e695c3))) (q (q (w 0x12cc2c3806f06e1 0x1bf435c86e10d3a 0x101c35686af0e16 0x130c575406f8712) (w 0x1adc14386c90c2a 0xb842e8869302c6 0x10bc2148a190e5a 0xbd403784270856)) (q (w 0x1dec2ba877d0712 0x1e1c3c2874d0e96 0xefc2a385230b3a 0x2bae3c68789014e) (w 0x151402181070351 0xd9423b874d0b5e 0xd6c1a7855b15d6 0xbbc1b083690aa6)))) (q (q (q (w 0xf543bf8787079e 0x1e0c05386e70f02 0xbd403784271432 0x156c57580810efa) (w 0xda43c6835b069e 0xf543bf878906c2 0x154c2a383bf0f06 0x1b9c3c083cf05de)) (q (w 0x1de2037c787014e 0x2bb630f8aeb8222 0x1df4577c5750101 0x1e444ab850113ea) (w 0x154c1b0878d00de 0xf3c3bf82ef06b6 0x1e0c373878107aa 0x29c1df85470f0e))) (q (q (w 0x283c56f406f8f12 0xd9425e46e785de 0x1c143464adf86c2 0x130c346c2e10d8a) (w 0x21c426e83870b8e 0x1b8437c86d30b06 0x1ab4359870b0d82 0xe1e17a8501080e)) (q (w 0x28d2359cadf00dd 0x2b7e1778a3587e2 0x1bc05387870d66 0x1ace28084dc80df) (w 0xe1435788630b05 0x140417a8387080e 0x1aec47a8408870f 0x218e139825e8d5f))))) (q (q (q (q (w 0x16ea037c95b00dd 0x1cb2578c5d1043e 0xc2a579c42f050a 0x8e27984f50046) (w 0xc2e279852109f9 0x1e4c3be897d070d 0x155c1b283610102 0x1e143a5877b06b6)) (q (w 0x1dfc3c485470a46 0x3a1c3c78d0f22 0x1e4c1a2848115c2 0x1d340de85590a8a) (w 0x15a456886408a43 0x255c4fa877d0a42 0x14043bf85470f0e 0x2b243c487910f1a))) (q (q (w 0xf3c1f883f30f02 0x1e1c1c382ef07a6 0x16ac32483bf0b3a 0x17bc2f680a70b6a) (w 0x2792037c06f0bca 0x154c3c982ef079e 0x1e1c053806f0aa2 0x29e15782a280df)) (q (w 0x8fc3a682b10455 0x17342de863f1586 0x1bc186861d0f26 0x7409c43878aea) (w 0xc3a68971084a 0x3242124387870e 0x15d41c38005061a 0xf4e2e6863c870f)))) (q (q (q (w 0x1502290c74d12e1 0xe1c3254971865e 0xcf424a8472870f 0xbbc1c3897d8f02) (w 0x2c409c43878f0e 0xbbc30e897c9587 0x3ec09b497d8f0e 0xcf4244847295c3)) (q (w 0x2bde30e878115eb 0x1ab44298469080d 0x12b435c870b0d36 0x1e0c3be82f50712) (w 0x12742138aef0f02 0x11ec1ac835f1212 0x1e4c2e683d31432 0x1dfc3c382ef12fa))) (q (q (w 0x1e24037878d070e 0x140c35b8aa8870f 0x44000864d0c9e 0x101c2058335078a) (w 0x1a6c356885306e2 0x1ae4360870b0da6 0xe2417a84ad0d7e 0x12760c2851c866b)) (q (w 0xe0c25e45038c2a 0x25f656a84068c9b 0x2aa62e8821f0b79 0x2b56205890d0959) (w 0xbcc349c69305c1 0x130433284dd0d6e 0x17240bf85b9029e 0x18142c485c30b8e)))))) (q (q (q (q (q (w 0x1c0436986eb10e2 0x12b42a686bf0d82 0xbce1c4850115ba 0x12043c0833d08e5) (w 0x29bc21382f308f6 0x1dec3c18ab90efa 0xd3c3c487850e96 0x1e443c6878705de)) (q (w 0x9042f1454d870e 0x15322e4c5b90b82 0x15363c382ef15ee 0x1e0c3be895705e5) (w 0x11ec1af848915de 0x18743c0833d08e6 0x1e143a5877b0a9a 0x1e1c177834f0f12))) (q (q (w 0x15361c387910f1a 0x1a74256846710a5 0x1b3c38586fd0d72 0x28aa332c3890d9a) (w 0x153c37e8701836a 0x17fc43286d70df6 0x16e436285c30e0a 0x1d2c3bd84c10986)) (q (w 0x1404291859d0f0a 0x153e3c683890f12 0x1ae4256847b0c79 0x21dc36685c30e16) (w 0xe243c4850109ba 0x30c21246d78f1a 0x11842a786d705e2 0x2ae43be8a6f084e)))) (q (q (q (w 0xbbc1a7806f0f06 0x1e4c1c387910f0e 0x2b443214a2b8a9a 0x1bc5158ad191c6) (w 0x28ae2a687930f0e 0x1b5a57cc33d1381 0x2ae43be82f50a9e 0xd3c3c4806f12ae)) (q (w 0x153e3c9877f0f22 0x28ac2a78ad10f05 0x15343c98af90f02 0xe1c3c382ef00de) (w 0x15360da868e870f 0x12b42a7c86b0bfd 0x190c31f847b0b86 0x108405e872c8d1f))) (q (q (w 0xe1a515c427086e 0x83c387438795b6 0xf141e08a7895a3 0xdb420385070026) (w 0x1a6c35684dd09c6 0x1ae4360870b0da6 0xbd42568ad50d7e 0xf1616286428027)) (q (w 0x141e1e486a505c1 0x15040d380d11569 0x26c33d8575001e 0x10ec21089c314de) (w 0x1a6c429467b8e9a 0x1ae419886a58e16 0x1e4c24084ad066a 0xe2421383f907a6))))) (q (q (q (q (w 0x1df43c68a1905ea 0x1d2c3bd85750ad6 0x148c2ce87870f0a 0x192c2e7878900de) (w 0x286235fc7830efe 0x19ec35f8a0f15b6 0x16f4174806f0f0e 0x11ca33dc3870b9e)) (q (w 0x15ac29a8a1907f2 0x1b0608a84788d7f 0x19ec3c086bf0c95 0xe1c2e785b90f0e) (w 0x1afe54288528cf7 0xe1a53cc2c105a5 0x15ac5024ab39566 0x214c4398870956b))) (q (q (w 0x180c06c840a90e7 0x1c2c37486f90d62 0xdb454f869b0d3e 0x1e342b58a050706) (w 0x1dfc4ab82f510e6 0xcbc1a0877d14de 0x1e1c559878108e6 0x1e2433d879100de)) (q (w 0xffc20183fb0b86 0xffc1fd8ac9070e 0x152c56e40d9870e 0x14043c0848105e6) (w 0x14d43c684730712 0x1e143a5877b0ad6 0x2ae43be864b05e7 0x19ec3c884390f06)))) (q (q (q (w 0x1e4c21385b90f12 0x3641c383f90c7a 0x2994131469b80de 0x1ac43bb840b0162) (w 0x1b4439686e904da 0x1e0c26e82670896 0xbd4179850110ea 0x15d42b5877d0f1a)) (q (w 0x16e426085bd0f12 0x1dfc32583f9084e 0xfe431e87930d36 0x19ec3c8838700de) (w 0x255c36b42f381b2 0x1e4c31e84990f06 0x16e426087910c3a 0x1df43bf82f50ad6))) (q (q (w 0x12b234dc7890aea 0x121c3c189570712 0x1a6c3c0847308f6 0x1374366870b0d72) (w 0x1e343bf850105ea 0x15ac29a877d14de 0xe1c3c4806f0aea 0x16e4260867b0f22)) (q (w 0x21da06cc2f301b2 0x14041c4889b0c5e 0x18f2179c7890f1a 0x3643254387891e) (w 0x14f4023834881b3 0x27c09a467b8a7e 0x1e24359878c8d37 0x214c4a186ce8d3f))))))) (q (q (q (q (q (q (w 0x1092366c78d0d3e 0x126431e46cf819e 0x18f43c946d78ba6 0x4c43bc47b0902) (w 0x226e3c2874b0ef6 0xa824a1c32f0a79 0xabc1694a6581f6 0x12f41fc84be9567)) (q (w 0x1e4c251863c9593 0xa8257dc06f0c3a 0x2bfe07d8afd855e 0x2a0c580c20b15c5) (w 0xbd41c486be9607 0xcbc1a0847b0efa 0x1e0235fc47908ea 0x1e041c38793158a))) (q (q (w 0x12f2562c06f15f6 0x18f257dc35906ae 0x2bdc3c94b0591c6 0x2b14177806f160a) (w 0x18f45584af78f0e 0x1df419d8aef06be 0x1d2c3bd8877066a 0xd3c3bf85230f0a)) (q (w 0xbca43bc7890f1a 0xd7c577877d05ea 0x14f423987930982 0x21dc3c0833d15f2) (w 0xbce3bf87890f0e 0x11cc260889b0f01 0xd5c1af877d0a7a 0xbcc5028383072e)))) (q (q (q (w 0xbbc57b878312ae 0x1bc2ce8787158a 0x17bc3bf86490f12 0xbce06c85e50f22) (w 0xbba43bc2f506d9 0x14f43c383e715f6 0x192403782f30b52 0xbd44294ac581b2)) (q (w 0xd0456382ee95df 0x1a74577877d0676 0x1e1c43886fb0dfa 0xd2237dc32f0b86) (w 0xd044f246fd93c2 0xffc3c986fd158f 0x28141ab82ef0ba6 0x1e0c4ab86fb0f1a))) (q (q (w 0x14fc29e8047158a 0x1bc3c382f30b52 0x1e443bf86490f12 0x36606c85ef0bca) (w 0xbce14a81bb0351 0x107237dc5ed0c95 0x276406c46fd860a 0x4d2562ca3501b3)) (q (w 0x2bde1ef809d0142 0x2be609a803d0271 0x2b1457dc49f05dd 0x2c1455d4b078f0e) (w 0x3643c3806f0b5e 0x1ba4358897c9613 0x1dfc17a869f0da2 0xefc5838b0907aa))))) (q (q (q (q (w 0x13042ba877d0f12 0x11da368c56b01b2 0xfc457b848915da 0x1e4450c8ae70dce) (w 0x14d458287930da2 0x36403787870b5e 0x2b1457b46d18ad6 0x23e420346e781b2)) (q (w 0x1e1c1e68afa8dd3 0x190a373c0d90dce 0x1e4c3bc897d8562 0x1e04373861d0c56) (w 0x6e416946e780de 0x1d3414d82f30352 0x122425d42f38086 0x173457687928e9b))) (q (q (w 0x1c2c37c88710f22 0x1d3421384070d5a 0x11dc17985bb0b86 0xbd419e84890a86) (w 0xf541e7877f05de 0xefc03787870dce 0x15d43be878901b2 0xbce368856b0f1a)) (q (w 0x184a356c0450691 0xbcc32546d184ee 0x131e0a684c685e7 0x5e2117c14b045d) (w 0x13642ef4179828e 0x178626c85e08bbf 0x8b2265c14d0995 0x5240d4422d8296)))) (q (q (q (w 0x6ae0a481aa8353 0x6b20d7c149035d 0x51c0be41ad8292 0x177626c85dc82fb) (w 0x225a115c14b0455 0x13642f146e789b2 0x159626b85648bc7 0x15a228ec4d50a39)) (q (w 0x135428f456989ae 0x1c2e0a5889e8a3f 0x271a3a6c06313e1 0x5344dd489789b2) (w 0x262e0a4898a913f 0x28ba4ddc14d1379 0x17c453a49bd829a 0x27c61ff8a30938f))) (q (q (w 0x2a4a264c14d0991 0x17c451e4a2f8be6 0x134626885ca9463 0x86219bc2d9066d) (w 0xb6c1e441438286 0xf1e16d83c68433 0x16421e4c1450985 0x17a453544c389ae)) (q (w 0x172e48a88b08b23 0x245a458c14b1459 0x5244c849158c92 0x4e2168012922f) (w 0x2327c64f0001 0x197404840018ca2 0x53e331814e8123 0x242170c69105c1)))))) (q (q (q (q (q (w 0x1a2c33040918e12 0x197638286c48ca3 0x53a330c6df0d8d 0x1b7c170414f8dbe) (w 0x197e35b865e85c3 0x1aa2331c6b70d2d 0x1adc327468b8d6e 0x1a4635b86928c9f)) (q (w 0x3a000c6890001 0x5540074147828e 0x5360a6800e82ab 0x3a09fc13f001d) (w 0x52c00741498292 0x54e0a9800e8297 0x3a344c755001d 0x1db400746938eca))) (q (q (w 0x1aa63b5800e8d2f 0x3a35bc771001d 0x1c3400746c58ece 0x1e0038162801f) (w 0x58a005c00b02c5 0xb741e4400d801a 0x134c2654163899a 0x132e26989bc8793)) (q (w 0x130a266c4d913e1 0xb2c48a44c386c2 0x1b7e48d84dc8d8f 0x1c1606c878715bd) (w 0x21c2384c3590971 0xcf44f246e98dd2 0x16d4582853d0f26 0x1c1417986490b56)))) (q (q (q (w 0x276406c806f0f0e 0xcce199887685e7 0xbcc26383e70b71 0x1524582879287cf) (w 0x1e1c28085830a8e 0xbba2a4c2f30f16 0xbbc51a878707ce 0x28c2dd43e78f0e)) (q (w 0x2c003814a8e0b 0x16e438283de8e1b 0xe9c1ca857e8e0b 0xf9c24f864b097a) (w 0x33455343a785e6 0x6b21f3c26104be 0x23ec13247558086 0x1404e8a228ecb))) (q (q (w 0xa840dd81ac8ecf 0x24050876b854a 0x180c47c84088edb 0x21de19c80808ee3) (w 0x1e1c47dc49b05dd 0xabc07d8126922b 0x26f631387809323 0x19024f8c2f30f16)) (q (w 0x1a041294a23858a 0x2dc13682130dda 0xfec39685bf0a92 0xe843c688dd0896) (w 0x131c3c487870706 0x1dfc2f8877705e6 0xf3c2f287910bde 0xf3c1798a7d1592))))) (q (q (q (q (w 0x27c43c382ef090e 0x240c1b943a1874e 0x4dc058804f0816 0x186c3c94487826a) (w 0x1e2c3c3835713ae 0x27c424484bd05e6 0x29821d0c3a70742 0xfd42e043a787e6)) (q (w 0x1041a645498b76 0x22c2376c37f06f2 0x239c52049d7852e 0x1e2c25d861b0f26) (w 0xbcc3c382ef0936 0xe842f6864b0ada 0x28b62bc864a93e3 0x71c2b24a3d8efa))) (q (q (w 0xbc41854a418c82 0x4dc01b812494c3 0x2741ef4a6b81f2 0x24c12480ae94eb) (w 0x2a4e09a81250252 0x29da562c0010d95 0xfc0d64a77893e 0x2b9e313878a95bf)) (q (w 0x15b437d4aed85e6 0x34003894a95ef 0x9ec1028afb8016 0x1e1c16882d30502) (w 0x3d607a899c960f 0x89c4cec0c704c1 0x2c2e31487789613 0xbcc3c58b0d8222)))) (q (q (q (w 0xd5c23b8aed0f02 0x27c457687810912 0x2c3e184894a85e7 0x12f2588c56d0b25) (w 0x27c457687810912 0x186c3c542f385e6 0x2bb6058840c93e3 0x1e023b8c0b70ee1)) (q (w 0xa0c57d4b138c46 0xdb258ac78704fa 0xb4258bc583110a 0xfd43204b198b96) (w 0x2c760de85689637 0x2c8629e8b1f8a8a 0x160a591c0b70811 0x195c31e8b258a8e))) (q (q (w 0x101c2e286b10f26 0x171628082f50dd2 0x2c9e17986230f1d 0x1e223b8c26d0ee1) (w 0x19ea594c7770bea 0x17d43254b2b8aa2 0x252a597c56d165b 0x15cc5964b318082)) (q (w 0x2cce02b8138965b 0xbbc25d83f113c1 0x2c9c3c089150f0e 0x270c04c894a922b) (w 0x1144a54b278842 0x270c23984750132 0x2cde1e58b358842 0x11c454b8acb1295))))))))) (q (q (q (q (q (q (q (q (w 0x2b8e0c58ae2952f 0xb5459cc1eb0b11 0x8422fec2670bfa 0x2cee16a82d1037e) (w 0x1b8437c85fd0c09 0x252a2fec6f90bfe 0xab41694b3d8216 0x90c57d4b3f840a)) (q (w 0x184c31e86410ab2 0x2d063c385d714da 0x18f25a1ca410c79 0xd045904b458bae) (w 0x2d1e13982109643 0x190a3b3c0a30ecd 0x92c2ef4b498496 0x2d3613a82d09697))) (q (q (w 0x4b40948095015d 0x2d4600e8424969f 0x2d2e31e8b4b0c85 0xdca5a9c3590a79) (w 0x226a5aac137009e 0x16bc3c48a050706 0x1e443c384c1098a 0x226e2b580d900de)) (q (w 0x6fc57dc78715f5 0x28141af89b496af 0x2d662b584c50b5e 0x2d6e23d8aad0c85) (w 0x15cc0d38b0f0615 0x1bc3c38939098a 0x2bea49cc0d907b2 0x164c4da850d0baa)))) (q (q (q (w 0xd5c1ac819f140a 0x1e1c33d853d0a7e 0x165a587c56b00de 0x2d762a8856b041e) (w 0xe0c1c58ad10b2d 0x2d7e061842095a3 0x128c5b0c4a505dd 0x29561fc8a5496c7)) (q (w 0x2d2a5b2c5ef0c95 0xb141694b6794aa 0xb4a5b5c1eb16d3 0x4f438782c5041e) (w 0x2dbe061842296db 0xb8c33d4b718bde 0xc7418c859296e7 0x165c191859496eb))) (q (q (w 0x219e2b9886696ef 0x15cc5bcc4c50a79 0xb8c530885296f7 0x131429e867b065e) (w 0x1342530c36b0ae6 0x16e25bec605046e 0x2dfe2f785d3079a 0x16ea2ffcb7d0bfd)) (q (w 0x2e0610f8b7d8baa 0x2e0e1a9835106d9 0xdb401a80110001 0x23c10c4b8586e2) (w 0x1aaa5c3c4070816 0x102c0478219170a 0x3f423b46ab880e 0x2e2e1a384769713))))) (q (q (q (q (w 0xc4c1704b8d820a 0x2e1c1df86a701b2 0x1e3c3bd8785080e 0xbbc1e780d885c3) (w 0xfd44f046a78f0e 0x2e3e1048afa970f 0x99c5554b91857e 0x154c19e853c9727)) (q (w 0x2d2c1fd8b36972b 0xb5259bc551136a 0xd419b4b97841e 0x228a5ccc37106da) (w 0x148421248a38ad6 0xd542a6452185e2 0xd5628085830b12 0x15361ea85ef1669))) (q (q (w 0x1a9a59ac4970f25 0x4144fb4b9b867a 0x228c2858908820b 0xc9c20e4b9d936a) (w 0x2e7e06c82ff10ce 0x10dc396842716bd 0x4161a3810496bf 0x190c14c81bb0351)) (q (w 0x11ec4c64ba188ea 0x2e2e08a8b8a9747 0x1e3c310895b0f15 0x188456d878a974b) (w 0x101c2d08870974f 0x1ae435d88f710c2 0x167c43c869e9753 0xefc20386e90d62)))) (q (q (q (w 0xe245d484ad1746 0x1e2417a8ba70f1a 0x255c3bf8791174a 0x167e3c786250ef2) (w 0x242457d85db1695 0x2e96285850d040e 0x177a5d3cb850d31 0x2e942cb4bab8482)) (q (w 0x1c3c2a88b9d1146 0xe0c1c4838b0f1a 0x125c4be4b9d8f0e 0x644a54ba58aa2) (w 0x4444918137026a 0x13c197836e975b 0x2ebe088813b08ee 0xefc4c64bb18162))) (q (q (w 0x24f447b8bb10812 0x170c4f94bb18d72 0x1cb41df87711767 0x2ec42568bad1746) (w 0x1ddc5ce84971716 0x255c3bf87910bea 0x18943bc86190f26 0x19243c786210f16)) (q (w 0x11bc1504b9d8b3e 0x2bec5a5821b056a 0x834103853d05ca 0x1c3c2a88a050b2e) (w 0xe0c1c4838b0f1a 0x2e825d6c9a10f0e 0x26d429f8b4b07ea 0x170c3744bb18aa2)))))) (q (q (q (q (q (w 0x12b45d183bf0b8a 0x2e2c5d8878d1752 0xbd44d089570f22 0x17e45d6877f0f12) (w 0x1e2c2cf8649173a 0x1e4c31287790c42 0x250a2e2c78f0c32 0x24f43c6836d0aa2)) (q (w 0x11ec25686b91752 0x17e417a8bad0b8a 0x19245ce87891342 0x1e4c3bc878b0b3e) (w 0x1e3c30c86250c42 0x167e4ab877f0f22 0x1bc0de82e30ad1 0x15cc2628b790a8a))) (q (q (w 0xbc427f88668b8b 0x23dc32b84070b06 0x250e2f686b90d7a 0x6b25cec9d90b3d) (w 0x25f25d1c2a50572 0x11da5d4c34b06b6 0x1e4c5d48bad820e 0x1e2c31487790c36)) (q (w 0x4545668476976b 0x1e2c3148779176a 0x12ba566cb9d06d6 0x125c56646af8d5e) (w 0x2e743c5861b0f26 0x29c42e18872959b 0x1e1c325856b0f1a 0x16a429f4a71865e)))) (q (q (q (w 0xd1c2a889b51742 0x2c5a5cec64908e6 0xe2428088731366 0xcbc5388b9d0f1a) (w 0x2d5a439c78908e6 0x190c5bb85d50a32 0x1e342a889b51146 0x1e2a4d9c3830712)) (q (w 0x187c314879310e6 0x26343c482f50ef2 0x1dfc4ab859f159a 0xfac43848738f22) (w 0x23dc43086ab080e 0x12b435c86bb127a 0x121a538c2f50712 0x255c566878905ea))) (q (q (w 0x41c23c832f0efe 0x125c3c9861f0ef2 0x83c041448790e6 0xe0c1c5870f004e) (w 0xdb4353878d009e 0xcbc19e8aef06e6 0xf6c5c5894b08ee 0x1e2c35888c70b3e)) (q (w 0x187c3bc81070c36 0x121c1df84070f26 0x1dfc566878905ea 0x15ac4d9402792ae) (w 0x1a9c577836d0f1a 0xbd423b8a5f065e 0x154437b89b490e7 0x198c5cc46f78ad6))))) (q (q (q (q (w 0x29c40b18b830d92 0x1bdc3c6869f0712 0x1dec3c5887308e2 0x231c2ce84630e96) (w 0xefc20386b110f2 0x27a237bc78905ea 0xdac23b8ba9008e 0x148c3148779020e)) (q (w 0x167c3c880270dee 0x1dfc5668957090e 0x192c2db8afc804f 0x1e2c30f87790ad6) (w 0x1e3424b87930c36 0x9c23d846d14e2 0x16745668789090e 0x1d2c3bd84630b3e))) (q (q (w 0x9e4ab877f0f22 0x276426080130f11 0x15445ad89b30cf6 0x1d2c3bd87850ad6) (w 0x4e171878106d6 0xf04256886b0bfd 0xf0630e862308ca 0x1aec3228aad0959)) (q (w 0x27d447a85c30a8e 0x1bbc1e084070dd2 0x199426e81630cba 0x27643c482f50a02) (w 0x364009878d0712 0x188c3c7862b0ef2 0x189c3c5861d0f26 0x226c58743c18f02)))) (q (q (q (w 0x1dfc3c8836b0026 0x1e3c315877912ae 0x1e2c30e87930c46 0x4e01387810c4e) (w 0x1aec1b684670959 0x101c35888f5118e 0x188c4ec878e88cf 0x9c3c086270f16)) (q (w 0x121c17a8788890f 0x4c3c6838908ce 0x1dfc3c883c1077e 0x4e013878112ae) (w 0x26d42d78b73161d 0x16a432543c18aa2 0x15ac2a8867b0c7e 0x18d42dc448786d6))) (q (q (w 0x167e2f684c514c2 0x1e2419a833115dd 0x12b435c893d0b3e 0xaec243878d0712) (w 0x1e143c380d905c6 0x255c3bf874b0ef6 0x188c3c7862b0ef2 0x189c3c5861d0f26)) (q (w 0x4c23d80270f02 0x2de41ac867a866b 0x2b442334487898a 0x1544243878905ea) (w 0x188c3c7836b0ad6 0x189c3c5861d0f26 0x151c4a1459f8f02 0xbd43c48573090e))))))) (q (q (q (q (q (q (w 0x1e341c484ad08ce 0xdac19a83bf0b3e 0x188c3c789570efe 0x9c3c086270f16) (w 0x2ec2009c01308f6 0x1e1c59b856b0992 0xcd62f9895a804f 0x21922cfc6210f16)) (q (w 0x1e445a585471766 0x9c4c683cb0b3e 0x1e2c31287791716 0x1e3c30c87930c42) (w 0xc24211459f8026 0x8fc11645b78be6 0x2eba322c2a50546 0x151c2c186e1127a))) (q (q (w 0x1e3c31287790712 0x16dc3c485011696 0xf5c1e5894b018a 0x109c21b872d131a) (w 0x2e2c013878d0b3e 0x18843c987790f16 0x1e443c786190c4a 0x33c4a540278026)) (q (w 0xc6c21280990b3f 0x17bc314878b01b2 0x11d4239804515d6 0x4c01383d50a9a) (w 0x19965ba841c804f 0x1bd426782df0bfd 0x5fc11b86530dba 0x16244388605036a)))) (q (q (q (w 0x1af435d865710c2 0x5fe28084ad15ba 0x228a0dac61f1669 0x2cd211bc321064e) (w 0x1b76013878f0c32 0x1bbe18088950549 0x107419083270b25 0x27dc29d85310dde)) (q (w 0x41417285c9020e 0x186c3c580d90ad6 0x17bc1ea87870f26 0x154411b86648deb) (w 0x9b412946658ad6 0x1bde10982250eee 0x170431a8b11098d 0x1b0c34086f70b7a))) (q (q (w 0x2c43968b6d095e 0x10942228321064e 0x17bc332847b083a 0x27dc02382a290cb) (w 0x16e444a8639022a 0xc0417f84c70b82 0x21ce1ea85ef0cca 0x21cc20e842710c9)) (q (w 0x1e443c386f51212 0x1b3237ac5ef07aa 0x41c4fb832f0a42 0x41417285c90982) (w 0x186c3c580d9173e 0xf543c887870f26 0x149436645218bde 0x1e140bf8add0a4e))))) (q (q (q (q (w 0x1e2428083890e96 0x125c29045258f1a 0x6d43bc86dd0dea 0x17fa013c013004e) (w 0x1a4437286f310c2 0x5fc23f847d06aa 0xcc434641b58a02 0x140455e8b1702c6)) (q (w 0x2d7c0da43318712 0x19943c4878d0712 0x1e1406c8b9f0626 0x1e4c3c0874b0ef6) (w 0xd563c785ef0f16 0x5fa1e0c56b0781 0x188c3a5878516b6 0x1e4c31587790c4e))) (q (q (w 0x1c02290c3890c3a 0x133e34f84cf13f6 0x30c21182f10662 0x1cb436486db02c6) (w 0x10d421984370d22 0xd3c2808521084e 0x24e403782ef0f12 0x17bc3bd87850f0e)) (q (w 0xf043c68389079a 0x1e2c3c8801306aa 0x1e3c30e87930c4e 0x1e0431587790c46) (w 0x16ea290c36b004e 0x156457d85d50442 0xbfc433867b0a26 0xb8c2f784c50ae6)))) (q (q (q (w 0x188c5b8878e8a27 0x10dc39684270f02 0x150c02282a48a4f 0x18f40d385af0b66) (w 0xc04198894b0a8e 0x6d4219852705e2 0x148418985130f12 0xf641e0878d0712)) (q (w 0x1d2c3bd878506aa 0x1de4009879106d6 0x1e4c311878f0c56 0x1e04313878b0c3a) (w 0x2d641774355804e 0x1e1c06c8b0f079a 0x16bc31f43c18aa2 0x199433d82bb0a43))) (q (q (w 0x15ac2a883c105c6 0xf345b043c18bde 0x1e2c3c9878701b2 0x2adc21145278f1e) (w 0x1e240bf8427086e 0x1d2c3c285270a26 0x1e3423d85ef0f22 0x1e3c3c9878b0782)) (q (w 0x1b6c0b184ce8a4f 0xd3c19886910d92 0xbbc28084350866 0x24e41e687890a4a) (w 0x1dec3c2878701b2 0x18ac3bc861d0f22 0x1e3c2f786270f16 0xcc63c683890c46)))))) (q (q (q (q (q (w 0x69c21ac1030545 0x28aa2ffc2bb099f 0x14942ff894b07b2 0xbc419885130602) (w 0xf043c683890a4e 0x18ac3bc879106d6 0x189c3c5861d0f26 0x1e04311878f0bde)) (q (w 0xd5423d8013004e 0x9e290867a8027 0xcc623b80a107c1 0x12f21aaca8d0975) (w 0x123452943c1875a 0x1486051876c8a27 0x17b4433452587c2 0x15a22ffc7890a4f))) (q (q (w 0x1a7e2a2853d033e 0x1b36168812101e5 0x1b6e156819f0545 0x1e0400985130f05) (w 0x18643c782f30c3a 0x144e00987830f26 0xe161c2854b0b05 0x1b761e084390975)) (q (w 0x1bd63c986190f1d 0x24541b082e91695 0x144c2508a53097a 0x11da380c0130f06) (w 0x89412f476d8696 0x128452948658be2 0x1e0c38082f30a26 0xae457d40138026)))) (q (q (q (w 0x4d41df8aec8a27 0x179c4ad470188ea 0x125424882ee90e7 0x15141b28b1c8923) (w 0x33c2db489b8a7a 0x24e606784228b6f 0xbbc57d85151505 0x175c2ec833d0376)) (q (w 0x26d4321853d0a7e 0x250e3c385510ad6 0x2e6434ac6951231 0x10ac17a83511367) (w 0xfb61f6838915de 0x228a4fac3010845 0xe0c1c4878d0a2a 0x298613b82ce9457))) (q (q (w 0xdbc538c04f026d 0x98c11e822e955b 0x3340bb8ab784ca 0x250e4a18012957b) (w 0xbbc068844313e9 0x175c4a583e1045a 0xa9431e823f0146 0x192c29c852d0546)) (q (w 0x23d438045398f0e 0x250c3c68aef0d3a 0x1e2417a8477065e 0x17a43bf801310e6) (w 0x2e2c23a84770a72 0x21cc4d0811114be 0x1de43c584970026 0x186431286210f26))))) (q (q (q (q (w 0x14e63c187810f1e 0xbba2ebc5530a79 0x10ec17747018a2a 0x10c0d449438886) (w 0x14f42a2855b159b 0x120c21484ac95a3 0x13cc18d802295d7 0x115422682ee8047)) (q (w 0x2c3e14282d495db 0x21661fc835f10b1 0x2bea588c5530b25 0xcc42394b17830e) (w 0x2c761218afa8663 0x25662ac89590c85 0x2a6259ac2850c29 0xae43214a99867a))) (q (q (w 0xad43204b378ab2 0xa642a14b578bb2 0xcf452f85570c86 0xa8c04f822c96b3) (w 0x15cc4d04b5f853e 0x2dc625d853896c3 0x2dc2000c0010d31 0x2dc629c8781091a)) (q (w 0x12f25b9c48b0975 0x122422483311102 0x11043c08787141e 0x14e629c801316e2) (w 0x15645b8c2c90c85 0x179c2888ad89707 0xb94174891495b3 0x2e7605b8776922b)))) (q (q (q (w 0x2e7e13c82870e5a 0xb1c5d0c2c915f5 0x2e0a5d4c641058f 0x228c3c64baf88f6) (w 0x3d25d8c3830712 0xeb458840f5809e 0x1e3c31185389623 0x8c20780d88a73)) (q (w 0x219c26285730636 0x219e18e841c881f 0x9dc16a4bb381b2 0x2ece1ea8bb2976b) (w 0x2e6e2878b9b0b89 0x18fa5dbc3db0b81 0x2bec5dcc5590592 0x1bc24383d29777))) (q (q (w 0xf4a243c5730a1e 0x1e1c0378bbd9212 0xd941ad8472977f 0x2f0e24983d29783) (w 0xe245e2c54715b9 0x1424484878d07a6 0x109c3c384ff064e 0x2f261978b88978f)) (q (w 0x250a5e5c1c10259 0xb1a5e0c3d51782 0xd7c1774bcd8a22 0x2f4611282a0979f) (w 0x15341ea88671211 0x179456d48678f0e 0x110c06c89f097a7 0x18743c0801307aa)))))))) (q (q (q (q (q (q (q (w 0xe245cc4bd58a72 0x1b242b586630f1a 0x137426081630a7a 0x101c35888c710f2) (w 0xcf45bd878905ea 0x1bc35383bf069e 0x1e042ce852301b2 0x13fc19389f117af)) (q (w 0x14e430e84270f06 0x1afa5eccbd50efe 0x1a525edc4270222 0xd443188b990722) (w 0x1aec57784ad15d6 0x1ac447a88c70cae 0x1de45ed83bf080e 0x1dec3c283890c3e))) (q (q (w 0x18743c084270f06 0x103c3c482f50a46 0x14e400985e517b2 0xd465ea877f06d6) (w 0x1e3234ac32f08ed 0x14e4009835117a6 0x2f4e57586aa86a3 0xd463c9835113e1)) (q (w 0x250c2ab84a507a5 0x14e41a880130f0e 0x130443c84dc97ab 0x28c20385bb0d62) (w 0xefc1f883df05ea 0xc9c24380d90f12 0x109c2f2836b09fe 0x2e72243c77f0b9a)))) (q (q (q (w 0x16f422a872d044a 0x2b541df85e501b2 0x18ac233877908ca 0x2ec43c482f5084e) (w 0x17941b58487081e 0xd4400985cd0f06 0x118c5ea877f0a72 0x1a6416f8b9888cf)) (q (w 0x24f447b8b850d56 0x12b456a86b90166 0x121e2ac8b148167 0xbd4059847b07a6) (w 0x1cb4308840f0f12 0x2efc22a83271456 0x2f543bf84670f02 0xdac3a5877b0a46))) (q (q (w 0x109c3c185e50b3a 0x14e41a880130b9a 0x2f0a207cae70167 0xa8a233c9431782) (w 0x228415c86998222 0x1ddc1298b9f15f6 0x1734109823d044a 0x158c57d4a2b84ce)) (q (w 0x242417783d316ae 0x13bc32545638f0e 0x1cb405b87771462 0x2c45cf856308aa) (w 0x16f41df83f10812 0x1a0447b8a2b0b76 0x109c2f286c30d72 0x1e1c233877f0b9a))))) (q (q (q (q (w 0x2d5e13f8afa8ac7 0x1664396855f041a 0x1c3c2b68b6d0b26 0xe0c1c4838b0f1a) (w 0x1de42b184ad095e 0x17945e386110c52 0xd442e684270f06 0x2cc3c580130a72)) (q (w 0x18422b1c40f0f02 0x19040e38bcd162a 0x17942b1847b07a6 0x4c29c83510b9a) (w 0x1574429878c8ac7 0x2424177852907a6 0x184427f832709ba 0x21e431487791456))) (q (q (w 0x1ad43588681118e 0x16ec1df83f1080e 0x1e2426382f50b72 0x1e04233877f0ac6) (w 0x1734059878b081e 0x17943c3842706a2 0x2ce3c180130a72 0xd4617882f50bfd)) (q (w 0x103e2178b350e59 0x2e6420383c3174d 0x152c49e88f705c2 0x12b456a8add0d72) (w 0xe243c5874b0ef6 0xe1434681628a53 0x24f44fd86e109ba 0x263c31945638d3a)))) (q (q (q (w 0xa1438386130b86 0x26cc2a583850dc6 0x10a4217872d0ac6 0x1e2417a85290856) (w 0x1e142c083891736 0x13fc3c9859d0ef6 0x1e2c3c08bb30efe 0x2d5c30943858bca)) (q (w 0x15042d7872d033e 0x1bc5ca833d085e 0x15ac3538bd701b2 0x1dfc27f85170a2a) (w 0x10a62f287811766 0x23dc46283ed17a5 0x160c37086eb127a 0xe143c4863105ea))) (q (q (w 0x10a43c68b9b0712 0x1e1427f8bb30efe 0x17942ce874b0ef6 0x1de430d878b0f02) (w 0x1bba1c2c7930c3e 0x22544fb85c10a76 0x270c06c841d164e 0xcda1f6c3d5020a)) (q (w 0x4416f83c30002 0xdc43558407006a 0x1ae449e88f710a6 0x61c484ad15aa) (w 0x16743a5877b081e 0x1de41f6877f06a2 0x1e2c2f287810c3e 0x2ac41c287930c36)))))) (q (q (q (q (q (w 0x14e400987830166 0x15540cf89708023 0x2e7c49e8afb06da 0x15ac2568ad50d72) (w 0x16642aa8b16806b 0xd219bc56b0b26 0x174419b8383081e 0x443c6860f0c2a)) (q (w 0x17941f6877f06a2 0x1de430d878b0f02 0x2ac41c287930c3e 0x4c29c87830166) (w 0xe442e287888023 0x195c42989b3065e 0x1e2c3bd8785118e 0xb8201ac3890b02))) (q (q (w 0x167401a86b1081e 0x121424186310bca 0x11ec2a6877f06a2 0x186c3c587810022) (w 0x2cc55883850f26 0xd629c80130f06 0x1ac4463869506d9 0xe0c207878105c2)) (q (w 0x183c30a85d1066e 0x41c1a880350f1a 0x120c242854d0efe 0x1de41c2801108f6) (w 0x1e0430d861f0f16 0x17942ce87931562 0x2cc3c180130a72 0xd615d863e8023)))) (q (q (q (w 0x1e2c3bc84870b9a 0x184c3c086270c56 0x2e821a8c5e50b9a 0x2b742a3863f0486) (w 0xd44433877f15e6 0x184c53687830712 0x2cc2e6860f09fe 0x4c00885390bca)) (q (w 0xe162af863e86a3 0x144a1c8cb15058e 0x15741e943ed8486 0xe443c6440f85de) (w 0x17343098a6d06a2 0x14e42f280b30022 0x71c58e43518026 0xd4423d83d30c82))) (q (q (w 0x442e68a6d0c26 0x4c29c85e50166 0x2ce32b8b248023 0x2ba21a8c2ad059d) (w 0x63423c4391844a 0xbcc2278a36831b 0x18743c080130a72 0x12e2214c0110f26)) (q (w 0x173430783230942 0x14e4179844f0bca 0x4621480110026 0x4e0088ab90ef9) (w 0xcc2214c05d026d 0x10ae590889b05d2 0x13ca241c18b0a39 0x10a2243c579060a))))) (q (q (q (q (w 0x144e09e870f01fa 0x14a61bc831b0101 0x1e2a29cc3f110f9 0x158e2ba854b8c42) (w 0x242417783390661 0x152a2ffc455089a 0x1162318c78f0026 0x14a419088590a72)) (q (w 0x17fc310878b0682 0x179c2f486230f02 0x1e1c37a86310c92 0x14a63c780110efa) (w 0xbc420383bf0319 0x6a20c6c3791596 0x21fc21145ff837a 0x1544a54633860e))) (q (q (w 0x1d341c0405580b2 0x1a360088a3c80b3 0x1a561ff83f510f9 0xbba371c42f1645) (w 0xdfa375c909168a 0xc1447086331662 0x10ae1a0842a8c67 0xacc19b85e10c2d)) (q (w 0x28c150863b1642 0xcc40d4811308f2 0xb9418e803f1296 0xde41be8acb05c6) (w 0x151429e81bd0102 0xac416840818682 0x18943bc8b150567 0x6f42f4878f0856)))) (q (q (q (w 0x1df41a0853d0a8a 0x19243c3889f0022 0x1bbe24884768857 0xbbc34a8b150c2d) (w 0xd84215839d0b1e 0x14f42a281bd0102 0x1924008877d0682 0x1e1c44f85e90bce)) (q (w 0x14a431886230f02 0x2ec3a640818f1e 0x1e3c040854a8857 0x18cc04e84228103) (w 0x2d2a294c6fd060a 0xdf22c7c2ef0aae 0xd142a28617807e 0xfc42c746338aea))) (q (q (w 0x1bd6190885910fa 0x222229cc3f90a71 0x2844ae840700aa 0x21f423b858f077e) (w 0xd042ba87871212 0x15d419d85d68b1f 0x21f41eb874c8baf 0x6a44e2894a8dfb)) (q (w 0x15140de86331596 0x18ce2ba83410a7a 0x11dc383c0a1152d 0x219e1a0857510fa) (w 0x284203874d1111 0x15d443e8477077e 0x32c517487f8682 0xbbc4a581790796))))))) (q (q (q (q (q (w 0xc9c19c83430036 0x1e1c29488e106fe 0x14a60c283050af2 0x192a435c86b095d) (w 0x80c5c848898ade 0x2f1244fc2d505a2 0xd04319853d0706 0x1e3428086230f02)) (q (w 0x18ce3c480110efa 0x1e4c3c08551132d 0x1df431986190c46 0x1e443c787830022) (w 0x1e1c26486490102 0x2eea319c6310be6 0x2c62470c28104f6 0xd0429e85590562))) (q (q (w 0x18943c987810ef2 0x443be86190c46 0x1cb43c384c90c92 0x1e3c3c18633086e) (w 0x132631880810f22 0x152a319c2b1053d 0x1b32264c78f0992 0x63443f858f064a)) (q (w 0x263e1a0826712e3 0x9b437185a504a5 0x23dc3618681016e 0xd044b845a58d72) (w 0x2386008877d11c2 0x26d24b8c4971445 0x227a4cbc9090d2a 0x21c459449c584ce)))) (q (q (q (w 0x18ec150497b92f6 0x1e2429e86bf0146 0x17d44dd81110e9a 0x1e1c4bd85a50eee) (w 0x1de430c87930c92 0x188c3c083410c4a 0x443be86210f16 0x180a2d2c6bb10c2)) (q (w 0x1bd435d8861131e 0x19243c88341031a 0x443be86b911ee 0x1bd447046bf8f0e) (w 0x19241a0818d0f0e 0x443be86b911ee 0x169439686bf0b86 0x21fc2c783190702))) (q (q (w 0x18c43248791031a 0x20426489570efe 0xd0430c87930f06 0x18843c586230f02) (w 0x1e34008877d0f1e 0xaca2c7c6b911ee 0x91c2ef45a584ce 0x1c3c4b8848f113e)) (q (w 0x12b41c1839310ce 0x443be878d0b1e 0x1e0c04084c912ae 0x188c3c086190f26) (w 0x2e943c786210f16 0x1e4c3c087790f16 0x186431186250c42 0x9dc16840818f1e))))) (q (q (w 0xbc402e837e8993 0x1e4c00989f08b1f 0x16e41ea89bc8c63 0x443be8a2d098e) (w 0x18c4009878b0b9a 0x24b235fc0810f22 0x1e043bc80b10e9a 0x28c31386290812)) (w 0x131c2dc85bb077e 0x1df435c88f70d1a 0x4c3c585cd0022 0xdeb))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1271296301560332348942882221340195510901293090),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,11677589550),(9,135255702224942),(17,609138438975003871660796985550),(19,42041764581562445830645806811278049468),(26,139104597409979),(42,7637735753124997619758),(44,8781582535272575418414),(55,8966185102140568354862),(64,1089994266803666990),(72,126033542186047456325828627),(83,12550750362),(89,1914160141344505936),(108,8966176081197418266670),(122,1812127759),(130,1094503916765896843),(159,80273610948643),(161,11289920815357093109778),(163,91819019944070),(164,94018043199622),(165,98416089710726),(166,124804368777350),(167,14794739135668052885538),(168,92918531571846),(169,95117554827398),(170,99515601338502),(177,194621209395299),(188,819750800968704134),(189,1035923583082487942),(190,1035927981128999046),(191,1382810917918279483686216491992761506644754466),(198,56829324575571431651677041699593052206),(212,837765199746654346),(213,1053944579064430763),(214,1053937981860438154),(215,1053944578930204810),(218,92798869828292980984688521235699284040369778903760930),(232,1661854653933240334),(268,12470512453668838203410),(270,9076626847213997441171),(277,837769598330101906),(278,1089971177462849682),(279,1089973376486105234),(283,1139543212648243401),(324,1116996073896181912),(345,16980074680),(355,1139514621251878958),(368,465545327549641548490088692914034854903854),(377,1094498417932353582),(389,5030646720749273539747878333382854),(408,8929215044004330766538),(409,100949254004974105169363023),(410,15772475607),(411,596758131887681752606023467054),(424,102816686669997),(426,1026944424864219289),(450,1139544862318100653),(451,1139544861982810325),(456,609139950058293232176796647592),(460,8781582536922111287438),(464,8966153571445618622510),(465,135255836942563),(467,1108019114164330709),(470,1085492869623087313),(480,1085492869623152852),(482,16980476124),(483,12470512453668972429395),(484,16242262243),(489,1139547611231781084),(499,74357424237336549335113902),(502,76471531802160004332847150),(519,626472924476876542457211945160),(532,13892796561),(533,932329245639827502),(538,103366643761291),(542,1026940026482163865),(563,76473745663674071132086487),(577,1080992019110232241),(579,9076843046387410723023),(584,125359158419656),(590,8855486620552901755047),(602,2454451367624149555046293497446417),(609,1067481768574460076),(611,15705358563),(612,16711647415),(613,16040878255),(614,136355885326525),(615,129205234262155),(616,13724936101522781667380),(637,9076870067984033980582),(641,5050929130352630048749248535003303),(643,2312442310028077872559061452996626),(649,66196326359627127633223705),(654,1080992019110232232),(655,1117020816129196200),(656,1053958323832209555),(658,73148646126798443791212718),(659,1094503917638443206),(660,40878487243818308702507248992612835374),(668,1058466323519676623),(676,1108019114164265138),(677,128654538334254),(678,73450361095388234645880878),(679,1589837196700745816),(689,1076474122072907822),(690,1080994218401956012),(691,9298226494919463903404),(692,1135039063399170220),(711,1071971074416189511),(712,1121530462063894697),(719,7932883661053196582958),(722,16980074553),(731,127008090284167),(738,623995230898868875571689275438),(740,623996742277540349892034724050),(741,842274846687830140),(747,1085496717980852429),(750,1135043461982863540),(751,1117027414004367540),(752,1135041812513849524),(753,1135043461982617780),(766,15200662114420969373776),(767,1067455377946534026),(771,9113795057687733911704),(779,8781587041621250498699),(792,138554975305774),(793,139100771729578),(802,8929066404872709161106),(806,15101296721),(807,14942159955973048975366),(808,3547417),(809,15089887040847405711394),(810,3449143),(811,3481969),(812,2810167),(813,3547451),(814,3187043),(815,3318039),(816,3285347),(817,3318091),(818,76473634974206277642240201),(819,16309403831),(820,3383599),(823,3481903),(825,1364652816480206896),(827,3383607),(829,71939794188743398680805580),(832,3547447),(833,3416379),(834,13872496542762075086873),(836,80273610948675),(837,3318099),(838,135255433789486),(839,626468993438280446671082684496),(840,14942313105852063088706),(841,1035908187906162790),(842,1103511116020621519),(843,1089951383434608754),(844,120409141239978),(845,12013715603),(847,623994324130717185556325417147),(848,3514703),(850,15237519564973598654534),(851,73450914497703847856029742),(852,1080944184179867760),(853,3813882065134267505692918882532686877061300258),(854,981897982156300443),(855,29319845722928921511723030),(857,13208413754460270772294),(859,1116972981198831736),(863,74357203016014301573644334),(864,986403780672577675),(866,1053922586415644778),(867,8818570591864337342639),(870,995414277253963912),(871,1108003719927611527),(872,1121531563521802423),(875,1139544312227045589),(876,8781708627814261244046),(877,129205167038618),(878,1085492869623152855),(879,1544791853705740358),(881,12618009843415447429145),(883,1135043461982617785),(884,299616552525258930575983132742),(885,76473745632148873740386504),(886,71939720325196013834436806),(887,1026941125121343642),(890,7160317063013627225637782754615342),(891,6288148672514997311292409513189398),(893,16309403879),(894,71032509456158426003529774),(896,9187564044325960188108),(898,74357941011906633402073300),(899,589325655173927773438353825838),(900,1013428677374484683),(901,837771247731761298),(902,8412526043962317013138),(917,684627416971264024),(934,113809252540462),(936,819735405792378934),(937,837749804301860922),(938,1053937981860438171),(939,927821796849270862),(941,963869287847886934),(943,981864992377716826),(944,8264952085322104832046),(946,609136019389154500300470665350),(947,9076834028190153687187),(949,8633918497494601515146),(950,70730278001249820706291850),(952,36574286084332234618626073),(954,1135006073687965820),(1063,9076892579385570943174),(1064,8264925050529462878257),(1065,12322934001327489499206),(1066,196819561537603),(1067,196819561537571),(1068,125359158403281),(1069,1071970524325290126),(1070,3383655),(1071,9150621011627119288416),(1072,3449209),(1073,1107986125593845926),(1074,1094477526137757862),(1075,71032509456154577713086510),(1076,1094495120471548102),(1077,1697910392007360544),(1078,299615645461932312132019552281),(1079,36574286124865180886564896),(1080,13872496542763753201752),(1081,16712032487),(1082,4868347809887209883377147409006638),(1083,589328980015106640997672132808),(1084,3481959),(1085,36573843362457421347078166),(1086,1058466873409683663),(1087,846822019380656262050971574318),(1088,1026940026280878283),(1089,71939498959765728715653262),(1090,3023183),(1091,139102919409818),(1092,16510755023),(1093,1204366),(1094,13892788359),(1095,74357350589983389159465095),(1096,15705260218),(1097,120960977617043),(1098,1094477525801844870),(1099,1117027414004408500),(1100,1108003719860527254),(1101,76171182144862937690120394),(1102,71939794188715908004135051),(1104,139104596893867),(1105,1139543212648366288),(1106,139102986125452),(1107,1026940026213769419),(1108,1026944424864342170),(1109,9187586561773468582041),(1110,9335174032860487762098),(1111,12684591162),(1112,102266796662930),(1113,123709018415257),(1114,16174743727),(1115,9187586568372283441353),(1116,14429667481),(1117,14429659278),(1118,13892968602),(1119,963850593868234838),(1120,819733752497750062),(1121,6715272446999947296814),(1122,3514721),(1123,3481935),(1124,136904298651801),(1125,16174743721),(1126,132506252411081),(1127,2744623),(1128,139102986076300),(1129,138553096355898),(1130,102814740168794),(1131,1134987379708313724),(1132,1008886590141939808),(1133,10402971706),(1134,1026944424797208783),(1135,1139536065151492249),(1137,1139536065151606984),(1138,15906341037),(1139,16980345005),(1140,1139531116141191322),(1141,82469412519982),(1142,1026944424327389391),(1143,968375087236792470),(1144,16980418780),(1145,9335065931624279081170),(1146,3449175),(1147,3383639),(1148,3088727),(1149,1026944424931328200),(1150,1400667868462891030),(1151,100615582810248),(1152,3547439),(1153,2810191),(1154,12617900205),(1155,16979976365),(1156,1139536064883155144),(1157,9150593984536427307062),(1158,2892119),(1159,113811198787734),(1160,13892796555),(1161,13893066891),(1162,123709353738286),(1163,8080606243977126174863),(1164,14315123807345938333762),(1165,2941271),(1166,16980418748),(1167,11745312907),(1168,10336018579),(1169,12550611091),(1170,1139547611231617208),(1171,1108019114365698226),(1172,135256239546546),(1173,139100771729562),(1174,120409073827982),(1175,7932924192900087103622),(1176,8781708627814328426662),(1177,102816082477195),(1178,132503769120943),(1179,9335174032860487893170),(1180,1108004270018969735),(1181,14698070163),(1182,3383631),(1183,2892111),(1184,1139547611231748312),(1185,1121521666105204940),(1186,16174776493),(1187,12282175624),(1188,990912328639307915),(1189,783706608773414958),(1190,135256239546578),(1191,614091106047893552814687125672),(1192,102816619602090),(1193,136905708314808),(1194,1085498366644265136),(1195,9150548926544216793134),(1196,9335124487215729164461),(1197,16510705895),(1198,1080987070167130256),(1199,1661894789933236280),(1200,135255836942539),(1201,1794190),(1202,120410080493651),(1203,1053962173599539338),(1204,623994626362167563072124059817),(1205,8634062630277010899082),(1206,1228947),(1207,1761427),(1209,1135037413930401964),(1210,135797337276502),(1211,102816753819802),(1212,14698602643),(1214,139104060407995),(1215,14429667475),(1216,1261591),(1217,12282183827),(1218,10335936647),(1219,135797337145398),(1220,8781587041617827709063),(1221,1053944579265749130),(1222,120960977617083),(1224,14765482132),(1225,8892357580805304344780),(1226,14429569159),(1227,626470506330030856276081762504),(1228,1089988771796639898),(1229,14161232019),(1230,1107986675685277843),(1231,13208332681418425950255),(1232,16242229475),(1233,13892763783),(1234,1071985919098314891),(1235,1112518315744649355),(1236,8781708645408595034254),(1237,596759038729692485308101558416),(1238,611615225895481759578772078736),(1239,1071985919098216587),(1240,9335137999664885547178),(1241,454634856505781752285016908601761049657410),(1242,1139544862318485724),(1243,11476877451),(1244,1400971),(1245,135804988711095),(1246,119858445246510),(1247,5010349451028598507975138146910350),(1248,9335079442422691348680),(1249,1108004270019068039),(1250,1139506372967604270),(1251,1094498968359362743),(1252,8154447284909110681770),(1253,990912328639144083),(1254,76472970801338835457925319),(1255,9335165011363018154126),(1256,1071952929991499918),(1257,9113677978941969875086),(1258,139100838338669),(1259,851280397144907922),(1260,16309379303),(1261,11208343687),(1262,1103514963975757970),(1263,103366375375017),(1264,14765744338),(1265,8892402614052262035598),(1266,119858445393966),(1267,8892402629997193986249),(1268,139100771664026),(1269,120409074057386),(1270,11437445227251558137903),(1271,1139545411738575036),(1272,128654538416174),(1273,139104597278907),(1274,9076770979995601518727),(1275,1094495120404332698),(1276,13577366650333239574576),(1277,3449191),(1278,8412728729038447345864),(1279,1108003719927357575),(1280,1026942225639637192),(1281,8781618567368733704393),(1282,614091106047893552814687387848),(1283,1103507267595632840),(1284,1026944424662982860),(1285,74357350635025433552846998),(1286,9076766473647597731975),(1287,1121521666642092236),(1288,74357350635025433150144662),(1289,1026942225236984008),(1290,1026944424931451080),(1291,13872496542762007986201),(1292,616568497505117774933978185928),(1293,9187586552975295127721),(1294,1794198),(1295,113813011087535),(1296,16712098030),(1298,9076793498544434225350),(1299,1482928),(1300,131953543463056),(1301,421992176868252089023012265939004212043822),(1302,16510673103),(1303,1040449725517127830),(1304,1094477526070509718),(1305,1163403),(1306,15101239507),(1308,10335953035),(1309,120957890101388),(1311,1117016417008984216),(1312,76473561182727483963441356),(1313,1026944424931369167),(1314,1121531563521540201),(1315,10403078286),(1316,1026944424864284875),(1317,1094477526070542490),(1318,102815948423322),(1319,1507501),(1320,125359426855066),(1321,15101296841),(1322,139104060383445),(1323,125359426863323),(1324,977398780709625990),(1325,12987016787981636993041),(1326,3023201),(1327,1139539913039519898),(1328,136901815623856),(1329,9076892583234062950554),(1330,12617998514),(1331,1058466322915647686),(1332,1139544861244612796),(1333,14765162635),(1334,1121531563521802409),(1335,74357424381469331744735432),(1336,1261583),(1337,120410617782426),(1338,981902380739747991),(1339,15101173905),(1340,1441965),(1341,1139544860908822701),(1342,8634067138824709456076),(1343,120409141239986),(1344,8670992152169519997106),(1345,1085498367919587497),(1346,1508759207657799760),(1347,1544788004408262688),(1348,29319698144468883111936022),(1349,1121530463204991160),(1350,1026944424662892697),(1351,134702725243050),(1352,564565645462391544464620978314),(1353,990908476590063756),(1354,932341341543014542),(1356,9335124487216131956941),(1357,9076897096180008706231),(1358,1589814654229102662),(1359,29319698112943136233275424),(1360,1544765462205054998),(1361,10335993871),(1362,13577312604388730871887),(1363,1035925232752582790),(1364,9187586567820446982325),(1365,2072760),(1366,1504286943306440778),(1367,1532088),(1368,138550142787630),(1369,1532080),(1370,614091105974102072920221810888),(1371,74357866968201516813566098),(1372,16510705871),(1373,138553096257582),(1374,74357867170865150453497991),(1375,12617998506),(1376,3514711),(1377,1163287),(1378,13097485548602093813766),(1379,8670902071378463137838),(1380,15101239504),(1381,1071971074416656519),(1382,837765199746654363),(1383,1139514621250977838),(1384,589330491430595040619483480219),(1385,74357719524868162489761927),(1386,29319845722928921377816598),(1387,12550815914),(1388,1121523315305275561),(1389,16510755051),(1390,34156139369260889183813712),(1391,1053937981860438159),(1392,1532046),(1393,1908905),(1394,135805860970665),(1395,128654538137646),(1396,74357424237336549335089320),(1397,12987070831177098764368),(1398,1121521666105114777),(1399,100949475365906288218857546),(1400,9187586567821520724149),(1402,1058469622188753101),(1403,16309428455),(1404,1228939),(1405,810743601982406702),(1406,12550815898),(1407,1532082),(1408,16175145129),(1409,132507124990121),(1410,9335151509363786260680),(1411,1085470875967496238),(1412,1108019111345447059),(1413,102266259202094),(1414,986383986308505646),(1415,16711549081),(1416,596759038692835038053738905805),(1417,119858445312046),(1421,1139531666299707580),(1423,623994324130726197704858894538),(1424,623994324130717185557332091084),(1429,626470506440742849764356899020),(1430,15772475575),(1431,16175128759),(1433,10067517575),(1435,1139539913106481325),(1436,1657421977235554384),(1437,1080965077316993168),(1438,8080457615841359347758),(1439,16174768301),(1440,5132066198221045603560571645837358),(1441,9335151511563212128460),(1443,72542375296441073282678928),(1444,1139545411738632373),(1445,9335169527061367455956),(1446,12617965721),(1447,8117522258919379107980),(1448,9076766473643772469383),(1449,8781713157805590683853),(1450,1504286943239290950),(1452,76473229078274415552733371),(1453,626468993401625645455355109422),(1454,1139543212648169617),(1455,8929070911221921120426),(1456,133056947904739),(1457,139103523545288),(1458,16309403863),(1459,9335169527061367455961),(1460,2072752),(1461,2072625),(1462,76473450204948487867736089),(1463,1108004270018969753),(1464,139104060407981),(1465,139103322202328),(1466,1085498367919333575),(1467,1085498367919333552),(1468,8966189606292300816586),(1469,1094504467595583690),(1470,9335160520411197120690),(1471,1139544311555875029),(1472,9335160520411197137077),(1473,139103993299117),(1475,134704940146901),(1476,14765744330),(1477,1058466873409495179),(1478,129207382007947),(1479,6641625099338538688558),(1481,2072633),(1482,8892402629447102718157),(1483,16174743697),(1484,827043686533867342118183862342),(1489,626468389012561405766419038346),(1491,6775144348107096136484854834585618),(1492,9335151500564068892718),(1493,1117027414004367539),(1494,120960977551547),(1495,139103992914013),(1498,16711606448),(1499,9076892583234062663827),(1500,139104597401773),(1502,76473745663678469782593736),(1508,14765744203),(1509,990895283994206356),(1511,1026942225304133832),(1512,1094478076094898330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404417,get4 s2404417 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404417 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce42358a4107a5 0x28ac159489f8b9a 0x1ad434086290ef2 0x227c1bd82f1080e) (w 0x28c02a86270f02 0x131c2dc85bb077e 0xe0c1c9870f0d1a 0x1afc3bf86f5095a)) (q (w 0x18c42e680130f16 0x1e0c008877d0f22 0x1712159c78d0102 0x2ac43c089f10682) (w 0x2043c980110efa 0x11e40828b3c8b8b 0xf542ba834115a6 0x18743c089f1020b))) (q (q (w 0x2043c980110efa 0xde417882e08d7f 0x171c56e8383071e 0x23dc43088710c5e) (w 0x15d428086b90d76 0x152170c7810682 0x11e41be870f07b6 0x12b408383830726)) (q (w 0xd0430f877905c2 0x1674008877d0aea 0x27c43c087890f1a 0x1afc3bf82e18c3a) (w 0x2043c187930b8a 0x15d4573438f8566 0x443be864b0b8b 0xb4c10185ca8b8f)))) (q (q (q (w 0x1de22e5c2b105a2 0x218431486050b4a 0x1de22d2c5010d76 0x1cb438786290b96) (w 0x12bc25685130726 0x192c2ba878b0b4a 0x1a343c485c70f02 0x1df4159838f0c5a)) (q (w 0xace3c687830022 0xdf21c7c31d06f1 0x15d402a894b068a 0x1afe2e785b88b8f) (w 0x1df43bf810513c9 0x4163c980810022 0xe7c1bf82fd0b8d 0x11e21cfc57500aa))) (q (q (w 0x19022e3c3db0226 0x1e043bc83ed1392 0x2bec45086270c52 0x131c2dc85bb047a) (w 0x29b4009878b0d1a 0x1e4431885cd0c26 0xfb615984270102 0xacc1f6842d0209)) (q (w 0x4163c989f10f06 0x154177833b0731 0xcee2ba8787073e 0x1e1c42789cd0a99) (w 0x414009878b137a 0x109c1f685fb12ae 0x1e0c008877d0566 0x2ec39640138102))))) (q (q (q (q (w 0x264a082c13d0e9a 0xe7450142b3872e 0xe7e1ec84208733 0x154411b8a5505dd) (w 0xfb60228136846f 0x4c00888890ef9 0x18c611f822a8027 0xa9237ac50d1505)) (q (w 0x1a9c4f2484f8452 0x27c406c85b50bae 0x1e4c17080110efa 0x1dfc2f289570f22) (w 0x3ca2ebc5ed0bde 0x9b43968b070492 0xcac57d860504ce 0x82c10284ff064e))) (q (q (w 0xde2353cb770b26 0x175c1ce8649158e 0x1e4c17080110efa 0x255c2f6877f0f22) (w 0x20400985e50bde 0x91419b489f8f06 0x2dc39680f101d6 0xc7c18d840b0162)) (q (w 0x23dc44f82f1063a 0xe743bb84af0d72 0xb84008877d0bae 0x17944ab87910f26) (w 0x17c42f685ef0efe 0xcde3c180810026 0x83c38781050269 0x3dc3a6410596ee)))) (q (q (q (w 0xaf45834105820a 0x174387813d0e5a 0x2b94082855515f6 0x252a44fc39d0c92) (w 0xdf417e83451116 0x192419b889f06fe 0x443be85d7073a 0x255c3c8879305c2)) (q (w 0x17b42f7877f0bca 0x27c43c180810026 0xd6450942e18f26 0x16ac2da863d0a7a) (w 0x19243c380d900de 0x2b0c178840a80df 0x1be447b805d06fe 0xe4c38789c50c0a))) (q (q (w 0x1924008877d0706 0x14042f789570efe 0x1e442f687890f1a 0x18a456743378bca) (w 0x2b740bf85470d1e 0x1e143c68501066e 0x17b43c4859d0e96 0x17943c885ef12ae)) (q (w 0x2184353417f8c5a 0xdfc08284af0d76 0x15440378b75073a 0x255c2f887770c92) (w 0x4162f287910bde 0x19042df829708e9 0x21da19bc5d3079e 0x242419b82ef072e)))))) (q (q (q (q (q (w 0x16b445081ac872f 0xac408882a10546 0xe5c1ce818d0686 0x18a447b87810ef2) (w 0x1e1c25786b90c4e 0x17bc4ab877f0c92 0x4143c584c70bca 0x17b4008877d02fe)) (q (w 0x1cb41628b06820b 0x5fc082818d96da 0x1e0c040801305c2 0x160c52e84b28027) (w 0x41603a80308103 0x21fa0bfc6fd0701 0x1e0c25986b911ee 0x4c23d88670706))) (q (q (w 0x11d2170c0110efa 0xf6c44943d187a2 0x1a3e3a6837e8baf 0x1e4c23b834113e1) (w 0x1e0407e80110efa 0x11ec3c187930902 0xd6c32146a78026 0x28404c8a2e8f27)) (q (w 0x14fc1a281a890cf 0x15445d78b5b0a7a 0xc9c185487f8ade 0x153c259430b89e6) (w 0xba42ae8b4a8a9f 0x227e589878e9127 0x4c23d834102fd 0x443be83050af2)))) (q (q (q (w 0x27fc068817882ff 0x162470c5f3145e 0xf2c1eb82ef0672 0xc142bc878711c2) (w 0x13f429481850646 0xc140bf83c9090e 0x1df42bc889f0be6 0x179c5a040598022)) (q (w 0xb84198842712ae 0x4c23d87830682 0x1a9c44f80110efa 0x5e202cc0590efe) (w 0x1642a5417f8302 0x1bf44df40598f1e 0x190434a89dd0676 0x2842a881a90532))) (q (q (w 0x11dc2a2853d134e 0xd0454c89590c96 0x443be847b10fa 0x1644d086a7113e) (w 0x158c3c7854b0026 0x166008877d0f1e 0x36428c839d1145 0x26d432185af058e)) (q (w 0x36623d887f0aa2 0x58c4e2858f10e9 0xe0c1c9865d0e1e 0x1e4418981b51232) (w 0x17b42f2806f0f12 0x148c06c878d0c96 0x1df43a5877b0f0a 0x1642ce862d0022))))) (q (q (q (q (w 0x1e0423e847f0d4e 0x1e0457387830026 0x17bc2f2895680df 0x1643c1806f0c96) (w 0x366174856480df 0x443be85c500dd 0x8e4300406f8f02 0x28bc433859e836b)) (q (w 0xbe4367894a8473 0x2dfc2e08461013e 0xce421e8239098e 0x11cc4a4847510fa) (w 0x17bc2a683d508ce 0x164009847b0f0e 0x443be806f0d4e 0x23a438384728473))) (q (q (w 0x17b434642c78672 0xd84163433180b2 0x16fc04f89d6858f 0xbf4347433b88ea) (w 0xbbc23b83431296 0xcec1e783db0e0e 0xb1c3c3864b0be2 0x18f432080110efa)) (q (w 0xe741cb8b0a8677 0x71c16385650676 0x11ec3c3863d0c82 0x131c008877d0026) (w 0x1a9c02c82e10f16 0xcc403782390efe 0x16ac5868474858f 0x1e2c009847b0c96)))) (q (q (q (w 0x1bc11c877f05c2 0x1622163c059058e 0xcee1c98a5b14ba 0x17942e68a6d1751) (w 0x2c2a1cbc42712ae 0x71c2b288e9052e 0x1df431e86410b76 0x24aa233c78b0022)) (q (w 0x154178837b08e2 0xefc1ed85b30dd2 0x296c1c1870f131a 0x18a42d287790966) (w 0x119c2e185cd0f22 0x131c324856f0f1a 0xe5c17082c70f16 0x8e43bf83310f12))) (q (q (w 0x1df4353805900de 0x4c23d87830022 0x258c215813480ab 0x166289872d01fa) (w 0xb4416982810421 0x4f439688e7058a 0x10f45b7406f8e1e 0x102402e8ac28473)) (q (w 0x181437c88f708ca 0x1dfc3c88501138a 0x12ac32585ef0bca 0x1e0c00980550d4e) (w 0x1bec3c480110efa 0x11ec44f806f0f1a 0x4c3c086a700aa 0x1e0c02a818d0f06))))))) (q (q (q (q (q (q (w 0x443be80590d4e 0x2e3a02cc0550f06 0xb441698641048e 0x15bc03782c511ce) (w 0x11ec02a86a700b2 0x443be87830026 0x245447684bc8027 0x1e1c008877d0026)) (q (w 0x16615e812280ab 0x4c02a848d1575 0xf5417c841c80ab 0x63618d86ec80df) (w 0x9b43bb85f11571 0x1144396844f0f22 0x42449542c785e6 0x1ddc05b86f70e9a))) (q (q (w 0x1a0431587790cce 0x140416386050e06 0xdfc37685270f12 0x443be891511da) (w 0xb8c02a87810f0e 0xc6c19384270f1a 0x113c21f877f0f22 0x227c17984510e5a)) (q (w 0x443be85c50026 0x245447684bf0f02 0x4c3c380110efa 0xb8c11b818c858f) (w 0xbcc16384bf0ade 0x1df448a88ed113e 0x4c02a87870022 0xb1e24584bc831b)))) (q (q (q (w 0x24544768055031a 0x1e1c008877d0026 0x4e25084ba8023 0x18fa02ac5d50c81) (w 0x28c1f0418d8baa 0xbce12382d085c3 0x18fa17cc1c30c7d 0xfec2f04331848e)) (q (w 0x8ba20ec611072f 0x10ae12f8263018e 0x2cea232c4c50b75 0x3c409c818900ea) (w 0x11f62f5861488cf 0x11fe00f809d028d 0x120624082bb0f5d 0x1e72243c0f70ea1))) (q (q (w 0x187c30e87950222 0x144e07d81348957 0x42409a809b15fd 0x152e08b80e88a53) (w 0x1e722a6c1a30549 0x13142a2456381fa 0x167e0fe81e68b1f 0x121a2d2c3f11105)) (q (w 0x187c3ca448781f2 0x197624f88fa8b8b 0x1d42346c11108f1 0x1a3e3d1800d0016) (w 0x5fa34ac38b0e21 0x1a3a0bfc01b03b2 0xfc42dc41d9800e 0x1a9e262868f87f6))))) (q (q (q (q (w 0x7a2367c3f107bd 0x1902374ca9502fa 0x17b435346ed847e 0x1bde08087508d4f) (w 0x7a237ec3f913f9 0x11ca383c1e71316 0x1c42387c4770142 0x29d2396c13700b6)) (q (w 0x16fc2fc474b87e2 0x4243a8474d898e 0xb9422f4779821a 0x1e8c0ec445b88b6) (w 0x117e14082d483b3 0x9ec16847818412 0x29e23c3c2bd0f0b 0x8a415047898406))) (q (q (w 0x1e3615e82d08f17 0x1e3e324805f03cd 0x1e4616082bd03b1 0x106e010841b01a9) (w 0x2c7a43ac86110e1 0xbba43ecb79098a 0x15cc3538023064e 0x17442dd4023898a)) (q (w 0x27c14f46a78442 0x16c34a487f8546 0x13234ac7771182 0x7160928127038a) (w 0x1dde13d828103b1 0xbee47482fb05dd 0x220e2d583f50bbd 0x1bcc0a1861f09a1)))) (q (q (q (w 0x11d20a1c2350cea 0x90411642359212 0x26c00c814a8ceb 0x55c0fb894e8de7) (w 0x19ce33981d2913f 0x65e4fc819703a1 0x4ea0e8c3570769 0x236209dc0c90216)) (q (w 0x26c0a548c1819e 0x11dc1f98bce91c3 0x43c09b48e988f2 0x16e4120822a91f7) (w 0x259c1bf49158b82 0x229c2114919943e 0xc1c5068a1f06fe 0xc3618d830c860f))) (q (q (w 0x1702453c4250842 0x9042e0492b87aa 0x17024a7c3d50b72 0x255e1ea894f0456) (w 0x98a4acc1a10c89 0x51c0f4496782ea 0x33c18349718292 0x5e2183c57d00d6)) (q (w 0x5e627984fd030a 0x14f23b2c76511dd 0x1caa2ffc5450bfe 0x1842477c7370192) (w 0xc64474497b8a3a 0x4a24c5c38106fa 0xbfc177498f892e 0x5e618281789327)))))) (q (q (q (q (q (w 0x982182c3410a89 0x5ec0ac8183045e 0x7c438949a7956e 0x26fe2a38540937b) (w 0xef24e2c9531055 0xc7421149cd86be 0x1440e949d7864e 0x108400e830c93bb)) (q (w 0xd942a1430d884a 0x2ada4f2c33d08ee 0x221a4d3c9a70036 0x31c45f488781fa) (w 0x2e8c15049f1819a 0xf841f9847693f3 0x2406a49fd8d82 0x33447049ff8006))) (q (q (w 0xf82501c26304be 0xbf44f14a1387e6 0x2c6c11a42fd8ade 0x9824f1c2e5091e) (w 0x8ba34dc0c70d36 0x18c5194a23847e 0x28be2e68a9a9457 0x28de2b785150b25)) (q (w 0x8aa51ec5eb0c95 0xd6411f8543052a 0x29062ab863d0c7e 0x18fc23582950a85) (w 0x18ec4e4463d8c7a 0x190414b84769393 0x14bc32549c99392 0x1c2c31e89611392)))) (q (q (q (w 0x250c19387050c22 0x16e40518a4105de 0x179434785cd0b76 0x135c01a822a8a5f) (w 0x16e4051852f02c2 0x14be2e685e50b76 0x1c342ac82b90c7d 0x183c385823d09aa)) (q (w 0x28c297861314da 0x17942e685bb0b72 0x14fc1ad85448a5f 0x18f61c6858886b7) (w 0x62c3068295059d 0xc9c28e81590456 0x17942dd85b90146 0x2061c4808092c3))) (q (q (w 0x27261b283690249 0x150c1ac835d0249 0x1c1422380af1392 0x28c28e815913ca) (w 0x1a3c19382ef0b76 0x49626a85e50b72 0x8ac0928297059d 0x62c2dd80a302b2)) (q (w 0xc9c4b0860d0a3a 0x11da092c5e50b72 0x95a14bc33d0912 0x59c17a80b711fa) (w 0x20843f1873d0fea 0x1bf425e435d8f46 0x192c2bb83a106ba 0x84c2278ab908a6))))) (q (q (q (q (w 0x16e41ea85bb084e 0x67c2a144898bca 0x1164143870d0ab6 0x8f417182eb067a) (w 0x1bf614284588c1b 0x101c35888c716a9 0x2ab247ec42705ea 0xe24128867d118e)) (q (w 0x1dfc3fd87f102ce 0x23f613388fd0f36 0x258605b8aa10dc5 0x1fdc40a87a50e7e) (w 0x94432c86e29393 0x1e643ee873502ce 0x272447e87e10efa 0x11c41a0864b0aee))) (q (q (w 0x99c1df8213065e 0x1f844b087348efb 0x23f63cc87dd1572 0x26ca4b0c9ed0021) (w 0xe240008aeb090a 0x1e843d4879f0f5e 0x1ae44b0874f0f2e 0x1ac447b8681118e)) (q (w 0x109c17a84070d6a 0x12b423d8bac890b 0x25841c4867f118a 0x12143cd87fb0fe2) (w 0x15dc2ba89c911fa 0xc4c22a877d0d3e 0xf54244860d0dfa 0x14bc2ce852308c6)))) (q (q (q (w 0x1a3c21383bf0426 0x494308870b04ce 0x17942dd85b90146 0x1b6c141870c8627) (w 0x144c3854485847a 0x184418987050826 0x16ec2dc80a3024a 0x8aa092c5e50d1e)) (q (w 0x23a42a181590536 0x254c19e83610a3a 0x28c37e83b30c22 0x5740d443138642) (w 0x150c021829b0456 0x283c440836108ee 0x114c25b83a106ba 0x28c10983d50626))) (q (q (w 0x1a3c21385bb0b72 0x192c2bb8ab90642 0xc4e2f289d9024a 0xa5414d80af0255) (w 0x111c2dd80a30d4e 0x150c1b1835f0b72 0x11041d9836106ae 0x2ae434783130e0a)) (q (w 0x276409283210bca 0x1c2c0ac897a8257 0x494190812b0456 0x16ec2dc80a313b2) (w 0x4962f28adb0bca 0x4ae2b585550a7d 0xa8c08680cf0295 0x72a14dc70b038e)))))))) (q (q (q (q (q (q (q (w 0x28644eb829b056e 0x1c2c0cf812b0ae6 0x29b4309823d0e1a 0x13542dd85b90146) (w 0x28842f281250c1e 0x150c35682a28537 0xade0cf81c3037e 0x7242a1803b0691)) (q (w 0x15d41ea82b70536 0x28842b98a1905c6 0x1c34385819f0256 0x28c5368613047a) (w 0x183c26a85bb0b72 0x121214dc1250bca 0x28c38584d508e2 0x150c0e38698856f))) (q (q (w 0xb9414d8705056e 0x4ac51085731432 0x8f426a870d033e 0x184c536860f0e16) (w 0x16ec2dc80a3024a 0x1c34b41258bca 0x1a095c8290016 0x1c3214dc1f903e6)) (q (w 0x6ba15bc1f903e6 0x1c3a943138376 0x4e21aec7bd0016 0xece05f83a180ca) (w 0x78a229c10b1241 0x2c0038149028e 0xd76006835c890b 0x1212244c0bb12d9)))) (q (q (q (w 0xfcc1f14485801a 0xffc2ef455588da 0x1a7e321860d8c7e 0x1a9e2dd85490dcd) (w 0x25ca356c57103c5 0x1b6e2ca859906c2 0x5ea37ec86b0c05 0x1df609c89a300d6)) (q (w 0x13d23d0c4c509f9 0x90c14f486b898a 0x61c0c181e2918b 0x15643068b3691d3) (w 0xae45af460d8572 0x24861f983de91fb 0x15924b0c9ef0bbd 0x18fc0d683650ae2))) (q (q (w 0x992450c8a10c82 0x15c444f496d813e 0x8f4462489f8abe 0x17764b085dc918b) (w 0x25861c583930fcd 0x21b228fc9d70a3d 0x16524b9c13d0726 0xd8c096497b8aa2)) (q (w 0x229a4d9c49f097a 0x4244bf49c987b2 0x9f4141800692ff 0x14c02b892e93db) (w 0x8b415049ef81a2 0xfc1514a4192ee 0x131a52ac10d026e 0xa7252dc56b0ada))))) (q (q (q (q (w 0x3ec4bb429d847a 0x4dc37982a094bb 0x29d62e6863e8de7 0x26bc2a1856b0ad1) (w 0x2796020803f13ca 0xb42379ca550de5 0xd942b24a958556 0x190431f81a3152f)) (q (w 0x231612388c51537 0x132550c18901d1 0xd9e091812706ce 0x151236cc5770db1) (w 0x17b43a64aad8346 0x2ac62178ad48e9b 0x266e004899b12d5 0x190255dc28305a9))) (q (q (w 0x1b6a54bc63f152e 0x2b1e35685710346 0x231615588c505a1 0x16fc2f7846d1241) (w 0xebc177446d8b76 0x7c0f343a98752 0xc9c24e43af8032 0x140a567c6110c26)) (q (w 0x2b3c2f083fb05ca 0xee417183ba8a07 0xeee1c484b08773 0x23a40f3803f035d) (w 0x6be0c3818302ae 0xdb22f0c5b11341 0xb3a481c4071206 0x2d244da4ae78562)))) (q (q (q (w 0x15b44f34aeb8aa2 0x2bce5b1864293cf 0x18fa583c27908f9 0xec41774b0b8aa2) (w 0xc9c18d8526961b 0x13d628884f49627 0x1dc2467c8cf03a5 0xd041be47718862)) (q (w 0x2c5e13b8350962b 0x2c663e384310e61 0x1e3258dc5710c95 0x9dc23e4b1d84de) (w 0x2c8e07b8982963f 0x1cea592c1471405 0x2072593c42d0862 0x1d1e5938747085e))) (q (q (w 0x2ca63f884370e6d 0x7e4598c27305a9 0x31c4b68982966b 0x16cc051822e92db) (w 0xba41db49838482 0x43c0a34b3785ca 0x2ca43ff4b3d8216 0x90412f47478e8e)) (q (w 0x2d1649788be9683 0x2d260f982c3059d 0x192a5aac03f03c5 0x69444e4b578aee) (w 0x2d565aa81e6913b 0x190c01c83690099 0x23325adc127025a 0x1702466c2e3151a)))))) (q (q (q (q (q (w 0x17bc4954b6d8bca 0x2c00686c49257 0xa0c13e882513da 0x2de648d84e296df) (w 0xa8415181a111c1 0x2e3e2bd86fa970b 0x7625c8c1a3151d 0x1e625cdc20b040a)) (q (w 0x7625cec7a90712 0x23b25cfc2030412 0x12fa5d0c4bd0872 0xea41084ba39412) (w 0x3f44c74ba5875a 0x2ec05f8750931f 0x26ee26989ba9753 0x1d2a261c1c30985))) (q (q (w 0x2842aa474b8826 0x159e26b85668aab 0x2e5224ec4d50939 0x3444f84b958ad6) (w 0x1dde13a877693e3 0x24da593cb271651 0x15b437a49378bca 0x2ca60608ba88deb)) (q (w 0xe1a554c5eb1551 0x17bc4a743878ba6 0x28be2f88a2e929f 0x50a386c00d0e19) (w 0xe7451b41438b46 0x1b462f586d08b47 0x227a51bc0bf1665 0x15ac4bd489f82be)))) (q (q (q (w 0xe462f8839092f7 0x18324abc5ef12ad 0x15dc44e460d82ba 0x17264a685c8913b) (w 0x1ba24a6c0051579 0x17dc3b246e98afa 0x5e62bc81788ecb 0x23124f1c2ed13c5)) (q (w 0x254c56748c582ba 0x266e085899a957b 0x2c4243bc2e310ed 0x123c19b4acf8ad6) (w 0x279601e89e4866f 0x2c22011c5ed0045 0x15bc1cc4b098be2 0x1be2f7806e8733))) (q (q (w 0x2532588c5751641 0x124c5ac494d8bea 0x21f62b9887c9643 0x5e24acc00912b1) (w 0x1ac48c41798be6 0xe2c02883709233 0xaac2f14b5985ea 0x16b45d54ba98562)) (q (w 0xd763de835c9757 0x178e2a485e30b75 0x192a5a8c01916a1 0x9f43c64baf8af6) (w 0x78618981e09763 0xaf405480f706cd 0xcc416840a98012 0xcc61a0898a8627))))) (q (q (q (q (w 0xd9e3f6838b0e51 0x12145d9c26f059d 0x2efe17a84e09777 0x19ea10ec0c70439) (w 0x140bd4bc189ae 0x135c2ca4bc3845e 0xbd441c4bc589aa 0x17c45114bc78fda)) (q (w 0x1400c826304ba 0x17ac0ba8abc9447 0x2f3e0058146979b 0x2f4e2f58bcd04c5) (w 0x32059c0b30dfd 0x1404426421d843a 0x18451946ff9072 0x2f5e160875a97ab))) (q (q (w 0x3f45ecc0c10269 0x14f402381a897b7 0xb2c31f4bdd8a7e 0x2f86162863e97bf) (w 0x51a5f1c0cd1649 0x25c20b9ca0302e6 0x1c1a063c0c7019a 0x92c30847078682)) (q (w 0x1c741c687e097cb 0x259e2fa896697cf 0x15a629f835b0ad1 0x2fa641a85011091) (w 0x2c5f5c00d12e1 0x2fb60f981f90536 0x1c005800d0d6d 0x18447d482b9056)))) (q (q (q (w 0x2fc615f82d097df 0x1ab25f9c10f0e09 0x81458b4bf58336 0x2fde04c82a0962f) (w 0x25443aac7550541 0x277a5fcc2ab02ba 0x89435349df8416 0x178c0b884c697f7)) (q (w 0x157c2ee838497fb 0xe440c08864870b 0x2c006814c97ff 0x1c32600c4d3000e) (w 0x340a34c038436 0x25440eb82ce980b 0x7e416741d78556 0xc8c1c74c078506))) (q (q (w 0x15f4325438f8a3a 0x17bc1ea85b89813 0x17bc1ea89c29817 0x303e2f885bc981b) (w 0x792608c3470d81 0x2d842a14c138402 0x89414f4b618a82 0x219400f8260982b)) (q (w 0xc6c5004c17844a 0x183260cc421084a 0x1836156819f182a 0x2a5c34f80d90bbd) (w 0x6c00c826281b3 0x3640e1869e9837 0x107620e8b1e983b 0xbd43554c1f8a2e))))))) (q (q (q (q (q (q (w 0x12ec0c486cc8d57 0x2dc43d4c2185aa 0x2a2a43dc26d0862 0x9f46004c238506) (w 0x3002611ca8b1846 0xa82612c27104f2 0x11c4fb4c27856a 0x33c4774c298086)) (q (w 0x3439548ef880a 0x1cf4003873d0016 0x29ee53d86408e7b 0x3400580070d89) (w 0x1c0a44c2b904a 0x30042f14c2d801a 0x1d5a617c27704e6 0x1f8c006800b000e))) (q (q (w 0x1f940b387988eaf 0x1884257881a8fc7 0x30ce312835c9863 0x30d62f285cd0c21) (w 0x2aea61bc3ab05dd 0x18cc1ae4c398416 0x1c61581490c52 0x157c005870d001a)) (q (w 0xa0c13e84d70aa2 0x15ac4d84c3b9556 0x4ac3108b6f1363 0x52c0a48c3d926e) (w 0x2aac13e82831802 0x1c2c0d48c3c987f 0xa0c60082770516 0x30f60e68aab04fa)))) (q (q (q (w 0x136461e80350f79 0xa0c13e8c3f000e 0x25ea61ecc3b1556 0x4ac3108b6f17be) (w 0x135401a870b126e 0x30ec61e800b09b2 0x9f41418c0104ee 0x13645f0470b9556)) (q (w 0x9f461d870b001a 0x1212385caab0506 0x7fc2b88b6f978a 0xa0c13e870b15f6) (w 0xb0c4a2470b9556 0x1f02385c70b128b 0x236257dc6250c42 0x2f7e005800d000e))) (q (q (w 0x4b409380390099 0x2f86005800e8073 0x1a4a409c81317bd 0x2084005800d000e) (w 0x4ae006812a9043 0xf545398c1908e9 0xc74193886897bf 0xc6419088689877)) (q (w 0x218e2f88862987b 0x95a0cfc19f1829 0x97a046c08d042e 0x1dc018421784ee) (w 0x13543074031864a 0x7f4169407789b2 0x2c842bb8acc987f 0x303a566c53d0a86))))) (q (q (q (q (w 0x16c6094b21844a 0x304e10182d2981f 0x28b2620c2f506e1 0x15d458a4a2d8bda) (w 0x310e0b581e6962b 0x311609b80f9117d 0x194a379c6f30269 0x10a2623c26b04d2)) (q (w 0x3fc45f442981f6 0x3126024812281ff 0x28e2625c05b026d 0xd045654c4d81f2) (w 0x313e07d86f29597 0x14ec23c4c51855e 0x2a2a629c3db0b7e 0x5b427a4a8b8a12))) (q (q (w 0x12ec24d83a882db 0x2ec07b81308753 0x17042a483de8263 0x31561ca887689eb) (w 0x2f5a46eca8d11b9 0x9f43094bd7857a 0x187c3da4c578ba2 0x1436286897a98b3)) (q (w 0x190c2a886290ff1 0x1fdc4ba846498b7 0x155c1aa44658a02 0x24221aac6290ff2) (w 0x1fd41aa4c5d96ee 0x317e1b08a8c86ab 0x1902630c3fd0259 0x27341be4c638b9a)))) (q (q (q (w 0xda4096437d90b6 0x91c12286470072 0x1fba1b4c2bf1556 0x1d6c1b484970c56) (w 0x1ed40fe81f303f2 0x6ba1b4cc591002 0x6be0c7857112f6 0xb4c62c82c51001)) (q (w 0x18943fe436986d2 0x2736161875a8c8f 0x1fe43fe855914e9 0x262a62cc6290c4a) (w 0x17fc4c5c10f135e 0x2fc39b45ff8682 0x43c12a88bf04da 0x4e409b80b10132))) (q (q (w 0x74e02781d298cb 0x283a633c04f18c9 0x31a625e84bf093e 0x20020e9c1eb03a5) (w 0x14ba635c7b50c3e 0xafc4e64c6d898a 0x16162c287fa939b 0x165c5bb8387186d)) (q (w 0x1fec38c85510ad6 0x7ac3fa81ef03da 0x1ffc63381d483db 0x82c4bd41ef82ce) (w 0x30de27f85010ff6 0x13840b180151589 0x15440c64ac589be 0x30dc3fd89cd0eb6)))))) (q (q (q (q (q (w 0x1bc42684c378a02 0x18140b184330cc2 0x25ea268c4df0c02 0x140461b87fb040a) (w 0x27ec268466189fe 0x1be426846f190c2 0x7bc33e867710f2 0x1ffc31686f10cda)) (q (w 0x17fa0f7c21502ce 0xbdc3ee82158aea 0x1fbc31487f90fea 0x7ba17bc7b50c56) (w 0x1ff4330828f1726 0x189431587ef0ff2 0x1dfc63587f10c52 0x1e6c3ff87b506d2))) (q (q (w 0x17fe5b581ce83df 0x192409a84710a89 0x21c11585bf0b76 0x1d643e680b1158a) (w 0x137c26087fd0ff2 0xda43bf879b02ce 0xbdc048864e810f 0x6440ca8291010e)) (q (w 0x1b2434583c70bfe 0x170c21982310476 0x181426884c102c6 0x1be426f84e10c02) (w 0x19e433b866f10f2 0x1d643e682510cfa 0x18ac3f787f10c5a 0xda43bf879b02ce)))) (q (q (q (w 0x1fe431287fd0cc2 0x31ac3ff87b50c52 0x3d4149408783de 0x1b54340865b04ae) (w 0x311c365816309be 0x1fcc0ea81cf03da 0x59c3fe87f90eb2 0x1b2432f80b88123)) (q (w 0x1384046801502c6 0x27ec149825709be 0x19ac33686830caa 0x5613681670122) (w 0x1a0463281d305a9 0x58c26f86d51202 0x540c98c470d96 0x19840f7808704ce))) (q (q (w 0x1e6c3ac87f302ce 0x1ffc63583690efe 0x18ac3f786290ff2 0x563da86250ffa) (w 0x21e3fb897512b5 0x18a43fc8625002a 0x144461140158f6a 0x273462c875a811b)) (q (w 0x1f72048c27d0506 0x1b8455282ef0a72 0x2ef442e85470aae 0x30d427f832709be) (w 0x1fdc0b38091124a 0x1ff42978c6d0982 0x18ac31287f90fde 0x5438587fb0c52))))) (q (q (q (q (w 0x1dfc3cd87b50fea 0x563f88c6b06d2 0x2e60d98193039d 0xaa207ac5d30c81) (w 0x16120a7c14f0d0e 0x19a424b86e118b6 0xa9c0d981b70172 0x1be40da84d08173)) (q (w 0x94433e867710f2 0x9a4135814e8327 0x59c33080b90326 0x18b43cd87590fe6) (w 0x1dfc04387fd0ff2 0xa343f88c6b06d2 0x1fbc31487f9002a 0x21e3da86250c56))) (q (q (w 0x249461a83271211 0x21c3ff809118c6 0x18ac31287ef0ffa 0x1ed43fa8015054e) (w 0x15ac2cb401598d6 0x1b5c1d640878aa2 0x1d6a05cc551010e 0x81410589cd031a)) (q (w 0x2e63fa85510172 0x53e2df80a108d9 0x2d9a0c9c20b0b31 0x122c25e84bb18be) (w 0x16e41ed822a832b 0x18142e184648367 0x8aa0dac7fd0c06 0x170c04f8a69057e)))) (q (q (q (w 0x18ac3f78603036a 0x18943fe80b90ff6 0x543da86290ff2 0x16bc56641b598d6) (w 0x2a3444088f30586 0x12f436b8b050c86 0xd5445484bb14a6 0x1ff431487f90fea)) (q (w 0x18ac3f7848b0c4a 0x6d405986d6836f 0x109c22e83830cc2 0x12ec52984bd0fee) (w 0x1ffc13689d91152 0x1fbc245879b0fea 0x1ff405c87fb0c56 0x1cdc31487f90c4a))) (q (q (w 0x1ed46358015036e 0x24942ab8a0e8167 0x122c059809107a6 0x18943fc87ef0ffa) (w 0x31ac00a86290c56 0x2bc200ac7b50fea 0x158438040918bd6 0x2c32059c5970b32)) (q (w 0x2ce05980b98756 0x97c5aa83af11c1 0x140a0dac17512ce 0x18fa0dbcabd0482) (w 0x7ec0d741d38486 0x74e12381d2835f 0x249461a83270905 0x318c1938b6283db))))))))) (q (q (q (q (q (q (q (q (w 0x2e020f7c925186a 0x279a118c5f5098a 0x17c45c0423b8762 0x8fc121825e84d3) (w 0xa360b4842a84d7 0x9cc5eb8c130eb5 0x2f5a148c01504de 0xa4416882d50412)) (q (w 0x14240ff8ae88523 0x304a149c5eb04ee 0x9bc139875b139a 0x8244e642a7802a) (w 0xa9e15382d105aa 0xaa630d861d1011 0x103217bc6191019 0x15021aac2d705b6))) (q (q (w 0x187417b43698ab6 0x186c30c883c85ef 0xf1e17a899e8757 0x1c8a219c06903d1) (w 0x11964b087170712 0xd461a881b91499 0xbdc40886231095 0xfe4193845885ef)) (q (w 0x1662236c6130c22 0x7d40f24483841a 0x13460058c2c83eb 0x137e2ec827f0c25) (w 0x150631186271079 0x156e103820d0e19 0x4aa2b0c755053d 0x1884412412b9052)))) (q (q (q (w 0x59c4678c408b0b 0x195630f88108bff 0x185232dc1710855 0x188440645098a12) (w 0x2ba22a0c5411012 0x40c07f465f9806 0x2c6018c2681ff 0x1c0068be08cc3)) (q (w 0x211c30f87c28cd3 0x195631586548cd7 0x54a336cb59106d 0x5dc0a6466f82ee) (w 0x23dc3554677898e 0x59c5df4679927a 0x204431388408cfb 0x100407542a98552))) (q (q (w 0xbd427143f987f2 0x1c00686a88d07 0xfa420346878016 0x162437088f70cf2) (w 0x10b41c485010002 0x71c36d400185ea 0x174430846ab8b2a 0x16c62d886108daf)) (q (w 0x62c36dc1b909a1 0xd743148c2a8de3 0x1f14314883c8e03 0x82c386475595f6) (w 0x1d66158891d01b2 0xd723bfc6211081 0xafc600479b8412 0x1fce10587dd8586))))) (q (q (q (q (w 0x1fde16182bf0e01 0x1fe63e38629107d 0x1fee0ae82bf152d 0x1ff641f8627101d) (w 0x1f02408c20514f1 0x186c3e4483f8c3e 0x18a43d348a98c52 0xafc3c248cf8f2a)) (q (w 0x2f9c02881968f0b 0x8420cbc7e10e3a 0x1f0a479c15902ba 0x19544694961937a) (w 0xd7430f877491a7 0x189430f884a92cf 0x1f2430c87c492eb 0x187438d47c992ea))) (q (q (w 0x26f630e880692eb 0x207a4bac9750e51 0x304a4e6c7b90c3e 0x18ac3e249e7855a) (w 0x18944064a4d8c46 0x1cc23dbca4d0f6e 0x1e52406c7390c56 0x1d7a526c79d0c56)) (q (w 0x29e6006800b000e 0x1a1a37ac5510de9 0xbd44194687904e 0x29e64028a78904f) (w 0x18ca552c26f17e1 0x24746018ac589a2 0x2bc613982d0959b 0x1c6257dc2731555)))) (q (q (q (w 0x19a238cc737027a 0xb0c60946698e3e 0x163c0de8b7a8e3f 0x2c161048aba8e6f) (w 0x6040c588650839 0x232a586c27302b2 0x14438d48cb84e6 0x9ac2154b558fbe)) (q (w 0x1f9c4b987e496cf 0x25ce39a87eb0e2e 0x19b6393866d0ffd 0x48c0948401015d) (w 0x1ffe4e2870c8803 0x20fa5bdc2030599 0x1c3449b483f9152 0x29ec15f87dd1703))) (q (q (w 0x11625c9c5cd18c6 0x30d4492868f0a36 0x11643ee868e977b 0x2494236832718c6) (w 0x1f0a347c5cd186a 0x2f7241dc83b0c52 0x2fea5dfc56b0aa2 0x2cbc333839114b6)) (q (w 0xab40cf4bdd8be2 0xeac3bf884a97c3 0x22a441f88408757 0x1efc31488308eff) (w 0xa844f182e0907f 0xb860838497131a 0x17c410b84ef16d9 0x16c627285b096db)))))) (q (q (q (q (q (w 0x13a658f84e910d1 0x13e2278c4f10849 0x13a4304825b082a 0x17c45b685b11816) (w 0xffc239441587aa 0x1a9c2de85350dce 0x17c43868c2e89d3 0xb045bd45b184de)) (q (w 0xb4415e8bce8c13 0x2ff443146e78c12 0x30ba5b6c1590be2 0x5325bdc5f104de) (w 0x1c92065c0cb01a6 0x21325e7c7e90716 0x2d125f8c7c70c3e 0x196a55bcab702ee))) (q (q (w 0x197a32dc1590bea 0x197e13b8953162e 0x13ca58bc21b17f1 0x56460f4bf989aa) (w 0x22645794bfd84e6 0x166e2af82050b36 0x1d9638680070ec9 0x9a43b282c30b35)) (q (w 0x15b4385851f14b6 0x1c602451f8cce 0x10543a5459b8016 0x139434782630b72) (w 0x30d4492851109d6 0x118220ac5f10b9a 0x109418d84ed16fe 0xbe454b44ed8842)))) (q (q (q (w 0x24943a585b885f3 0x18ac3ef468f8b9a 0xc6c23048998f66 0x2ee2230c421084a) (w 0x177616185590bba 0x1d9c1398c170291 0x14dc13489c709a2 0x17c448e857f17c2)) (q (w 0x305411282a10086 0x60460142698562 0x2474573826104c6 0x9cc3b245378562) (w 0x1d9e0e182108ecb 0x29825bfc24b0991 0x10aa5f0c8f30496 0x30162f589530a06))) (q (q (w 0x14041c981f10b11 0x2ba45e1842a8727 0x9d40f68b0e9787 0x1c144848b92961f) (w 0x143c272844d088e 0x24942e68b0f0a22 0x111e2f88275186a 0x178a226c1f10675)) (q (w 0x21943338b1709de 0x139659685f5044a 0xeac5c58a131821 0x2b6c3bf44ef85ee) (w 0x1f24587c5f11427 0x307e4ec877e9717 0x29ac09b89e5094d 0x2bc1718a0301f2))))) (q (q (q (q (w 0x2c7c2e785e108b2 0xb043c68b090c22 0x17c413180d105a2 0x10437788d28b9f) (w 0xcb450180f9026e 0xee418885cf08b6 0x56c0c48c1f1572 0x98c06880cd10c6)) (q (w 0xb540c584a90302 0x17c40e68b8b1676 0x26e40d443118efe 0xc4618887c88353) (w 0x3e4196cc1b1649 0x75222dc1350272 0x2f8c22d45cf94e2 0x31342f0cb090be2))) (q (q (w 0x23ee02988fa9373 0x279659281771405 0xc42538c0cd1665 0xcb2188c7c91372) (w 0x4e401e85f11612 0x116a196c0c1026a 0x2a9a22dcb230182 0xb54117825d0036)) (q (w 0x2c8c22d85f50f0e 0xc4419680c10272 0x964353422f839a 0x1d7a12ec14d0be2) (w 0x97409a80fd0c3a 0x2c8c117827711ae 0x10041608b7a84bb 0x4d409b8259006e)))) (q (q (q (w 0x2c8c13a826f01f2 0xcb607e88d28623 0xc4412e80cd026a 0x2f2c169422f845e) (w 0x219c497425d8582 0x25b2188c03d00da 0x4e20bdc00502f6 0x17dc068817b134e)) (q (w 0x8be11787c888b7 0x85a018c0170061 0x30c47742178bd6 0x163e2b9858e8d4f) (w 0x303a39bc5730e6d 0x17a445548678ae2 0x10ce2be84329157 0x17723fbc2b10fed))) (q (q (w 0xbac56745dd82ba 0x23be2be891885d7 0x2fda48cc01b1445 0x5740544a238136) (w 0x2b3e1408c208153 0x6d25c5c5ef17bd 0x145c14941b58af6 0x2f2e3858bfc8527)) (q (w 0xe12277c00909dd 0x1794347438582ba 0x2ce0af80b28d1f 0xb8220ec2770839) (w 0x254c28142e18576 0x6de4a981b68a07 0x305a4d4c5751351 0xb9c4664bdf8be2))))))) (q (q (q (q (q (q (w 0x6d62fa81b4919b 0x1f225e5c5eb1795 0x17c45fd44ef89de 0x75e13781d697c7) (w 0x2c32059c2070165 0x19b43f54b0d8bd6 0xa7c26b870c8cdb 0x1db229fc9510a7e)) (q (w 0x25ac1f083f305d2 0x1db60dc8ade87e7 0x8ba4a8c00b13c9 0x964150422f98a2) (w 0x279607d82af026a 0x70c0d68759053d 0x1d661588b170d3e 0x2b125fbc1bd09a1))) (q (q (w 0x9bc3068ac58e1a 0xb4c264875904e6 0xac448e8a5505a2 0xcea306c22f039a) (w 0x119a19dc1f10a02 0xb5421387470182 0x119e555822e8183 0x1d66389813d0e61)) (q (w 0x4aa5fdc60d0ea9 0x9bc5fec35d0c4a 0x2fec2ee846704e6 0x2542233c60d045e) (w 0x10ac0c08bc3043a 0x132416a82bf0586 0x119c13b85eb12a6 0x87611781cd0c1a)))) (q (q (q (w 0x6b2233c52b098d 0xb4c52a860d8372 0x3024a8c2b1182a 0x2cc2060c74704ea) (w 0x263c4484a558412 0xb1416982110382 0x8744a88aab04e6 0xb4a598c1cd045e)) (q (w 0x232c380458d8b1a 0x25445528b31128a 0x2cc60e6822f043a 0x2cc438f8a550e01) (w 0x2a9410e81cd12a2 0x180c3364951845e 0x1ae435d893d10c2 0x2ee423d85c3095a))) (q (q (w 0xb1416982111706 0x1194555826704e6 0x2b6c06089d91572 0x8bc10e85f112a2) (w 0x2060c1cd0952 0x1a4c09f868916d6 0x1d5c3158a7911f6 0x20ac343835d02f6)) (q (w 0x29c4153871f14aa 0x2ae456d82690182 0x7344a8852313b2 0x87433385f10b3a) (w 0x7b2000c22f154a 0x254c16a8447082a 0x199c00082770e16 0x8bc254821d0be2))))) (q (q (q (q (w 0x17dc3b285368003 0xe12060c2b1123a 0x2cbc06081570a3e 0x2b6c158891d162e) (w 0x27bc5a340c18bee 0x25fc16882d30386 0x87655282b10d3e 0x116c4d382730d35)) (q (w 0xa9e06881390bee 0x9d423082ed0019 0x1a6c050871f14aa 0xa9c4a68ab70622) (w 0x2a942fb8405043a 0x34409a8139007a 0x1a6c60d892e843b 0x4d409c803d0bee))) (q (q (w 0x1d9c169431181a2 0x9942d982c50c7e 0x27bc4978b510036 0x4d409c803d0bee) (w 0x1056188827301a2 0x10541ec84ed02f5 0x3442fb821d16ca 0x876188827504e6)) (q (w 0xc441398b2f08b5 0x23c408e863e888f 0x111c28f84d909ae 0x4d42fb821d0182) (w 0x9dc188827301a2 0x12a411780010622 0x22146204001839a 0x217c02885890183)))) (q (q (q (w 0x256c3f08be7102a 0x214431488171572 0x1eca08ec71d039a 0x1c1210ec7bf05ea) (w 0x30431e422f8916 0x111e31287128183 0x1cc222dc6250e61 0x1c6a230c7410c52)) (q (w 0xb42276c7130c56 0x2a5228fc2af13ca 0x2b2422e453784de 0xede51f83b7097e) (w 0x1b22c4cc510f91 0x318425d45b3807a 0x2a3425f466d8936 0x12ec22583c08d0f))) (q (q (w 0x340a382168d27 0x2c343ff80070016 0x17ac4a985fb0556 0x107234dc1bf04ee) (w 0x10762f581590316 0x8fc12582930c21 0x4d2149c2770bd6 0x16222d9c1390b66)) (q (w 0x300c319471b9556 0x1a7c60e855917ee 0x18943dc469f923a 0x19023b2c81b0e83) (w 0x1eda442c4bb112e 0x1a7c3b288850916 0x438d827305a6 0x16241628589154a)))))) (q (q (q (q (q (w 0x204c25088848e37 0x2a9446589450002 0x1c6e2c4871b058a 0xb0c21581810b35) (w 0x254c26482d50562 0x2a9438d85eb04ee 0x6e45bd45898b12 0x1ee238dc225182a)) (q (w 0x9bc4b348978c3e 0x18f64af863c925f 0x1c4c3df87b30a02 0x1ed43e387c31632) (w 0x1fb4218863c929b 0x21343a487290dfe 0x211a31ec61f1002 0x253431e88478c3e))) (q (q (w 0x80c3bf89d91572 0x9d438d81eb125e 0x2bc416982d104ce 0x1dfa31ec5890be2) (w 0x2bc431e8adb17ba 0x18f62c485f1039a 0x1ee2272c4e517fd 0x1dfa426c8170c52)) (q (w 0x7342c482cb09ca 0xe3406049518c7a 0x1ecc28080c180a2 0x1f1c3e187130f7e) (w 0xd543e6495f8f6a 0x269e49e8c4092ff 0x1bfc41c80c10fd9 0x257c30f88010e52)))) (q (q (q (w 0x27642f88ab914aa 0x18f416584e512a2 0x211c0f581cd0b12 0x13940f58a5512be) (w 0x2ae40e6863d0596 0x16244a889d90be2 0x3044dc8b3a8183 0x18f42c481cd0596)) (q (w 0x8941568b7a8183 0x9cc160892e855b 0x18f406082d5055a 0x2f7458740c18b12) (w 0x7342c480c11196 0x2b3231ecafb0183 0xac460a82d30372 0x80c08e46ff954a))) (q (q (w 0x1fc440c87b91026 0x239c2458890823b 0x17c4000811d0e02 0xb4c31e86ff154a) (w 0x30416280c10b12 0xd74101894c9003 0x269c37c484783d6 0x2d543ef8a17071a)) (q (w 0x1fbc407880b100e 0x170c276880d0c56 0x8444738bb90916 0x126438247ef839a) (w 0x13d224cc64114d2 0x1c340068ba5058e 0x300424c84d90ba6 0x47442387ef0406))))) (q (q (q (q (w 0xb44169826704ea 0x2ae41348aa50002 0x20044ec86670be2 0x18f40e680c10b12) (w 0xbb411788f0823b 0x29242a1422f89b2 0x15242dd8637099a 0x204c11784d10e1a)) (q (w 0x18f408e82c30fba 0x16242f880011002 0xf0208ec0c1154a 0x342a484f50916) (w 0x296c409822f0e1a 0x2a9408e89451196 0x17c400080c10cce 0x15dc49840c18b12))) (q (q (w 0x88c0a5411d82d2 0x15dc0d1853e845f 0x1ed421687b88933 0x152621688748a7f) (w 0x1f222c4c5f5175d 0x289c5b7463d8a3e 0x232c00881ff0ae2 0xb4438d82d28f6b)) (q (w 0xab427282d48e37 0x75c43242ad8e36 0xab42658be30bc6 0x75e2f88667044a) (w 0x199a156cb570efd 0xab400844e58aee 0x18f42f880c103ae 0x178e160890483af)))) (q (q (q (w 0x282a38dc51f0efd 0xf542748af504b2 0x17dc3de87b911a6 0x2bd45048a6e89d3) (w 0x56414647ef87aa 0xb040f982ce851b 0x744d98a10859f 0x2c8c09c85b3015e)) (q (w 0x70433685f701a2 0x16ce160878905a6 0x4333861f09d1 0xc440eb84e50022) (w 0x147c38d863d03ae 0x9cc2d985b089d3 0x207c188826f04ea 0x4400084e9105e))) (q (q (w 0x17dc31e84e51572 0x196a0ebc71b03ae 0xf54239427584e6 0x1ee40cb881689d3) (w 0x9cc0fc81b4832f 0xa36139828c836b 0x14dc16882730d3d 0x16c60eb82b105a6)) (q (w 0x2ae40d681570dfd 0x305413482a10086 0x16c42f88667044a 0x2b32134c1d70562) (w 0xac44ef8385154a 0xac413489df0dfe 0x7e408e426983ae 0x47615885dd0932)))))))) (q (q (q (q (q (q (q (w 0xac416985371839 0x75c13489a1023a 0x15c444f8bba823b 0x2b3224cc9df03fe) (w 0x2df40ef819910c6 0x199c1128c15098e 0x126408e85f109ca 0x75c158891d04d2)) (q (w 0x4415380c0823b 0x18ac40341df823a 0x1c342dd42698f7e 0x2ee431f8c0109ae) (w 0x4418880c0854f 0x17dc0bd84148623 0x44060831104e6 0x2eca0bdc1d703be))) (q (q (w 0x7e45fe41df857e 0x2d2408e8aa505aa 0x5ca188c17b03ae 0x4dc26c82ed17e6) (w 0xb4416a81dd0d8e 0x13943338b09098e 0x5ce0bd83110be2 0x189438084e50255)) (q (w 0x9bc139890706ba 0x5ec08e81d702e6 0x20ac216881282e7 0x18943df42ed8eb6) (w 0x126631287c28623 0x2124272c6250f8d 0x10b4323853e8a6f 0xb5229bc7650a6e)))) (q (q (q (w 0x2cd4380453f83f2 0x2d5c08e8aa5120e 0x75c0bd81730bee 0x2a944a2870082e7) (w 0x3042fb8adb1196 0x5cc08e81d70022 0x73444f87b4823b 0x4760eb8173023a)) (q (w 0xb4460e82730dfd 0x5ce55282b105a6 0x4742fa895b0ea9 0x1284162888482f7) (w 0x256c0b9817a8b63 0x5ce0eb811d0bea 0x10541ec84f112d9 0x190a0bdc5f501a2))) (q (q (w 0xb1425e82d30986 0x5ec33344158942 0x47400880c102e6 0x4742fa8baf03ae) (w 0x15a2060c11d165e 0x226c387411d8292 0xae433041738682 0x674330417b8546)) (q (w 0x1614414417b82f6 0xefc23d86ae83af 0x1d7a278c47908ee 0xe022b4c7530c56) (w 0xf342de45858afa 0x17d631287b28b67 0x202a2fbc49708e9 0x191e3e1863d8c56))))) (q (q (q (q (w 0x89e2f88227176d 0xe0230bc0470c2d 0x6ec1c2465b8ade 0x78a330cbbf1362) (w 0x199e2b881fb02d2 0x19b64d881bb177d 0x1bb234fc63b18b9 0x188441846af8482)) (q (w 0xacc1bc46c7906a 0x2f1c30f821c8ddb 0x1b143148752843b 0x27c05085c08dff) (w 0x1c3e30f87ec813f 0x244238dc0cd0269 0x1ac4b8475f821e 0x174c2d947658afa))) (q (q (w 0x1ed611189f88b67 0x1fb6004811513f9 0x164a1e8c10b07a1 0xc2a26ac4d509ae) (w 0xd0c3f6430b97f2 0x1bce08886f29003 0x2a4a40bc0cf1665 0x197425e482b81ee)) (q (w 0xe7e064839e9063 0x4760a681530239 0xb5241acc53109d 0x264c43448478306) (w 0x21d632e84ba90c7 0x2ba3a6c74d0b79 0x26bc09b489b812e 0x46608c80ea913f)))) (q (q (q (w 0x241624588f114ad 0x108e00e80190845 0x2f021cfc5ef073d 0xb9425344d389a6) (w 0x145c58344a785c6 0x24be1ec822a8a2f 0x6a2498cc4d1451 0x1dc50c494d8376)) (q (w 0x16ec13e892e92a3 0x17bc36886130b72 0xa0c50d8aba925f 0x257e0fc8aba92b7) (w 0x170229fc2810a7d 0x17bc21089150136 0x15442b58b7692db 0x269e06989f49327))) (q (q (w 0x18fc162858d16c9 0xb4a2c6c655058a 0x19542c682c505f2 0x4d418f81188b1b) (w 0x17bc14480c30472 0x13344d7cb63094a 0x163426c86550baa 0x1994177458d8182)) (q (w 0x15442b584d3004e 0x136415340278bde 0x532269c16102b6 0xb141cf89af1262) (w 0x9c14589c312da 0x129425182c509a6 0x16342f7865516ae 0x74c2958b7c804f)))))) (q (q (q (q (q (w 0x2aac4d78b651162 0xf642f782c509a6 0xa2c32a858d004e 0x289417740278182) (w 0x131c1b2850f09ce 0x30043ee8bb914ea 0x183c536892f04fa 0x9c2e6892500ee)) (q (w 0x9e32a828b0bde 0x8da03bc43f11c5 0x14ac2dd439f894a 0xa242ea81d3047a) (w 0xb142f78aab16ca 0x1366145889089a7 0x140443889d515b9 0xb145b18b13100e))) (q (q (w 0xe2425686bb10c2 0x200c26c839f1016 0x20143ef880f00ee 0x109c32a847b0c56) (w 0xb1448e439f804e 0x110c32a8b6309b3 0xd72013c027073e 0x28c2103c207041a)) (q (w 0x5b2069c17701a6 0x5c412f416d8af6 0x234a106c225184a 0x11144d7439f98a2) (w 0x2d8c55584d304f6 0x9c3de8891058a 0x9f41534445873e 0x2d8c162859103de)))) (q (q (q (w 0x1ef444884450b9a 0xa9e1cf80270bde 0xc36061830d0271 0xa9a222c9730fc1) (w 0x61c0f642a798a2 0x134e6008b8083db 0x139e5e880431829 0xa9a0cfc2b9033d)) (q (w 0x834600458d8182 0x53427382b50572 0xf6451785ef01a6 0x982069c5cd1642) (w 0x67c61289250e96 0x89459080d3098e 0x34e2e685ef145e 0x1a3c065889d098d))) (q (q (w 0xd745e981b503f2 0x415f82c30022 0x250c3dc836514ea 0x9dc38586d100ee) (w 0x16342e680d30f7a 0x9e013839f054e 0x1de25e88290cb9 0x30e44088bb10255)) (q (w 0x34e478840e8197 0x1ffa0cfc6df080d 0x22dc06941b5843e 0x315a069c5e50b9a) (w 0x6c0be420d8bca 0x33c06486968037 0x184a153ca330272 0x13e21ecc2711682))))) (q (q (q (q (w 0x103e2888ad914b2 0x1a5a27cc93f0961 0x19022c6c05700a6 0xd1c4434591848e) (w 0x16ee3db87c90eaa 0x2ec34b465598a2 0x3ec3db40bb817e 0x1634332c963026e)) (q (w 0x2ec3a2813d0e4a 0x1cc169468f8caa 0xb143e446d18246 0x4dc36886df855e) (w 0x1c9434780930132 0x195405d8745027a 0x1a3e104812a8cab 0x1b46140827b0255))) (q (q (w 0x1eda32ac6550269 0x1d2e07d872581fa 0x163409c46558caa 0xb523efc13501ee) (w 0x1a3e3c4878d0d1e 0xb2e03982cb0245 0x24c16586df05a5 0x1994347812f0b1a)) (q (w 0x1e409642cb8fbe 0x1f244c682f68ccb 0x128424682f68d1f 0x195440d84bd0dbf) (w 0xebc15e8bec8fbf 0x31c1fe80d50072 0x23b444581391466 0x21642be806b072a)))) (q (q (q (w 0x257c09540c78bc6 0xeda403c5e31762 0x1a5a063c321018e 0x18403283631056) (w 0x31c1538a090872 0xb2c32a881b100e 0x20a43ef88590b02 0xd8c3a58a92818f)) (q (w 0x195440d8a090872 0xa9e41487df10b2 0x29ac4c887250389 0x206c51f845d07fa) (w 0xc8441488590caa 0xa9e15382cb0fbe 0x6a41dbcb611079 0x1f144d982c10c52))) (q (q (w 0x2a4c07b80fb015e 0x11241ab836106c6 0x195440d8bb1141e 0x31c41487df10b2) (w 0x3f417b40c7854e 0x29ac01c81c5058a 0x1b741e08a3f07fa 0x210c06588111052)) (q (w 0xb2c32a881b018e 0xe632a881b0dbe 0x12ec32a86df1035 0xe632a881b0072) (w 0x195440d88cd00ed 0x112c43a40778072 0x20a44668077075a 0x1de01c86551036))))))) (q (q (q (q (q (q (w 0xeda063c1190975 0x2204442884b0c36 0xc4063844b10b2 0xa140ab815d1052) (w 0xe40dc81c3026a 0x31e32a881b0272 0x12f450a88e305ed 0xb0416980c71166)) (q (w 0xe432a881b1052 0x6542ee8540818f 0x195440d882909de 0x31c06180bb0072) (w 0x31e5278039050a 0x2a34071849f14d5 0x28e448f8211159e 0x1b4416a882901f2))) (q (q (w 0x1dc32a881b018e 0x1b3203bc0390176 0x12ec25f8acf0062 0x3a400b81048063) (w 0x152a05dc12b0492 0xc422880bb0312 0xb4403b8139026a 0x206c06386d105aa)) (q (w 0x1632018c0390caa 0x3f42fb4039813a 0x20203bc3f10d1e 0xaec62740bb97d2) (w 0x1a3c03b87b7018f 0xe409b407787e2 0x2ea01cc0fb0a26 0x250c208881b09e6)))) (q (q (q (w 0x49c04b83e11412 0x190c2a385310a5a 0xc9c18d84270062 0x20a411b884305de) (w 0xcf42fb87e9058a 0x1d5444380fd0682 0x1dc62887b70f92 0xf8405182a080ef)) (q (w 0x2ee15d898d020e 0xa8a065c5570c85 0x40c17b82bb034e 0x206a07bcb8d0f6e) (w 0x40e1c183890972 0x416190831b14cd 0x46611180990549 0x4ae089809d12d5))) (q (q (w 0x6562f58171081d 0xd2211bc2430c81 0x1c5f5424986b2 0x17942dc42a78016) (w 0x6b402387ec8597 0x16f44dd874c8693 0x269c0a543598b7e 0x2904150851702f6)) (q (w 0x185429085250c72 0x19242b585710c1e 0xd240d543b79282 0xd262af8b708357) (w 0x1baa1fec10d02f5 0x1544579440f8b46 0x14f41ab867a8823 0x11464de88388897))))) (q (q (q (q (w 0x11e20fac19b03e9 0x2974168445d8682 0x2aca279c2910556 0x279c279875b0412) (w 0x4c462242918522 0x4c614887f10e32 0xfc5ec80a70029 0x122409888bf007a)) (q (w 0x4c614887f10e32 0x5447f81171699 0x4d409c80fb002e 0x1fc438c8131017e) (w 0x261457041318522 0x132406044f381f6 0x14b627980150a2f 0x14b45eb82731231))) (q (q (w 0x13cc00a89f10272 0x2cdc549452d8006 0x304634847d096e 0x28cc01e803700c6) (w 0x1fd44a38b23117e 0x232c29681310522 0x9cc16a818b0312 0x2afa098c51717ae)) (q (w 0x543fa827d0db6 0xb4c16881870262 0x248c21a88be88fb 0xa2436d80150a5a) (w 0xb440c381310fea 0x35221ac47d05a6 0x9ec07f81350152 0x14b414882d1086a)))) (q (q (q (w 0x541578131002a 0x197434940a98262 0x90c5f240ff919a 0xa4613e86d68263) (w 0x2aba00acc510029 0xac4169443584ce 0x79400d81e288fb 0x884155829e8037)) (q (w 0xa7e576892483c7 0x134225bc3890965 0x2a5c12080d9180e 0x176454b40d98332) (w 0x68c4d8451782ba 0x6c47482d48a5b 0x14222a5c1ff0ae2 0xdfa284ca8b072e))) (q (q (w 0x2bf20bfc4f702fe 0x7c47044f7820e 0x1b6a2afc6d90a9a 0x160616982d1030e) (w 0x1ac32481110e0d 0x23bc0d18a4c8b47 0x8421983810b46 0xc0358649003e)) (q (w 0x121c0358139117a 0x274a219c06b026e 0x27440be45a3808e 0x19240fd8c428b73) (w 0x19ee1ed896a8cab 0x1a3e3d18a511499 0x314434780fd1499 0x1a4e2a88b4a8d1f)))))) (q (q (w 0x25642af812b07e5 0x258a095c111125a 0x1cbc22983b31186 0x1a3c3cf81cd027a) (w 0x4d4032848687e7 0x1e722afc0b10272 0x266c3ce46d18c46 0x230c47086230a9a)) (w 0x1de409b891f026a 0x18943ca8433039a 0xa9b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12281716783),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1425454),(9,16980386008),(10,14362787926),(13,71939572589096243238879400),(17,601709892008019875145216278732),(19,1094496220117393614),(24,16241279009),(26,139104597409979),(28,1089987120850935922),(42,1139544311153000629),(44,99516138291340),(55,8966104026902922125513),(59,133055672688754),(64,34156139369260888915304480),(67,1139543212648169648),(70,9187577554025263235241),(72,1121529913046130869),(79,1108019114163789971),(83,12550750362),(84,14362001441),(89,9187564047073665196177),(92,1085492868750647441),(93,76473487305669299630932155),(96,2031799),(99,2072763),(101,1139539913106628796),(105,76473745663681218024767700),(108,42041744304103997614817558432329359531),(122,1139544311153205436),(123,133056679346315),(127,132506453811353),(129,73148129626917696531210319),(130,1058466323519627465),(140,842273747041968275),(142,76171182144862932320731270),(146,9187577560622870315190),(149,599229175598882261885970145422),(152,1121531562716274869),(157,120410952851598),(159,80273610948643),(161,1819518576525467666),(163,91819019944070),(164,94018043199622),(165,98416089710726),(166,124804368777350),(167,9003105606939358675099),(168,92918531571846),(169,95117554827398),(170,99515601338502),(177,194621209395299),(182,9187586561224450891945),(185,623994324130717185557332091027),(188,69823804979453883109982342),(189,76472970648196653763477643),(190,1035927981128999046),(191,4827787959671130925275685791908017),(198,1139544312226742453),(201,1085498367650955433),(202,616563963369094326633557729414),(203,38884462646547523806025379523173154863),(207,31435871780660690543067206),(212,102266259734699),(213,73148646149317538956542123),(214,1053937981860438154),(215,9335137971074227364009),(217,4990076950688064646165798860521651),(218,609139948361174760247491100792),(219,5111783788617652277633343510962343),(226,8117486211428514922634),(232,8265082710607321956496),(233,139104060121269),(235,16242262245),(236,819754099772031030),(239,139100503318704),(240,579413066993516285054074077322),(241,133603213615274),(246,76473745663680668939722921),(247,9335174031210213507256),(250,8781708621217057087630),(259,8892168412026620747834),(262,136905506881717),(266,71032804635591001771557038),(267,136901480038566),(268,12470512453668838203410),(270,9298194954326089850951),(275,1094498968963309715),(277,837769598330101906),(278,1089971177462849682),(279,842273747645841542),(280,9335147005214604058805),(282,9335079442422691332250),(283,1139544860908789941),(284,9076825023191331684505),(285,1085497268072161425),(292,995415378242396298),(302,14765367444),(308,126458468450406),(309,1107989424464371878),(314,1089998115900416169),(324,1116996073896181912),(326,9076888057641786794153),(328,1121531563454824629),(329,9187564020133684224177),(331,1058469622188712090),(333,1026919682966675591),(334,6936818046562083356826),(335,76473745663674070125183129),(339,71939498793112199188775054),(340,16913350874),(342,138554975404207),(345,1085492868750647503),(347,8412526043962652614802),(355,139103322202320),(357,1121530463943147730),(359,12349464749),(368,1139543761330290875),(373,8892389116998885998797),(374,74961665921321318558793817),(377,16443211957),(379,16913416410),(380,9335151511563211866289),(381,626467483757186866425871523994),(382,1085481323139809415),(386,8781708649257691111594),(387,9076825023191532822663),(389,614092617278964055144870387910),(390,9076834030390989144217),(392,126456320385126),(393,139104060145845),(406,16912957595),(408,71939757263726204840788110),(409,100949254004974105169363023),(410,15772475607),(411,9335147000265996673211),(413,299615645461932316529462083601),(420,139104395952301),(424,102816686645402),(426,188022327369750),(428,74962403921718345767469234),(429,1071985919098724522),(430,837768498281513018),(435,9298086833846011830353),(436,8781708637711677890730),(446,594283158208386356740013293710),(450,9335169527061702738093),(451,1139544312226996437),(455,72544330876522007136649384),(456,73450729886136926427529384),(457,111225640025575111036100625),(459,1135041812513890484),(460,1085485721589465289),(463,2064602),(464,11745280135),(465,135255836942563),(467,1108019114164330709),(468,1026944424595824785),(469,16913416426),(470,1085492869623087313),(471,1071953480082710663),(473,11745304711),(475,23112771411144036560919236260870446557821056540826),(476,1080987069898670224),(477,12987016787981905813536),(480,1085492869623152852),(482,16980476124),(483,108202661326189092844003375),(484,16242262243),(488,120960977641619),(489,1139547611231781084),(492,9187586552975228051622),(499,74357424237336549335113902),(502,13624262795),(505,8080493655627856617489),(508,995412625906122888),(510,9335079424828693086347),(512,6936786504320315179148),(519,626472924403067048164169736396),(520,9335137998015148130492),(522,16980459745),(525,9113587888804125139090),(526,9298280542510018601129),(529,1108004270018519175),(532,13893066897),(533,74357866968202067710476454),(537,1112502919629234230),(538,1531961),(542,1026940026482163865),(546,5030631862445970944682165109637176),(547,102264246001680),(549,71939794188743398680830158),(550,34155991763778151293124625),(552,138553901924454),(553,14698094739),(557,102264782872600),(558,1058466323049865370),(559,11812544665),(560,128655343943704),(562,1080977169931051089),(563,131407546204387),(566,616568497505045712391198146712),(574,16980074672),(575,116009685147786),(576,57128644878783260614418486),(577,8892402627796626907281),(578,71939498793112749145948328),(579,100065961099318),(580,1253523),(584,125359158419656),(588,131953878524016),(590,1080992019110232231),(595,1135030266232520905),(597,100065961025590),(602,2454451367624149555046293497446417),(603,12987016787981637378080),(609,130307833077937),(611,15705358563),(612,16711647415),(613,16040878255),(614,136355885326525),(615,129205234262155),(616,1026919682631098536),(617,76473745663674068514472104),(618,132507124932816),(620,2072805),(623,9335174032858675585177),(626,136351925076083),(627,1094478076094898315),(628,1094495670428688586),(630,119859250855952),(631,138554707198091),(632,542278793642921171429886263318),(633,1532039),(634,74357904041852894002430098),(635,14698373298),(636,1508759207657734176),(637,9076870067984033980582),(641,5111783788617652277633343510970535),(643,2312442310028077872559061452996626),(644,623997044508990757096861925556),(646,9335137998015349260457),(649,1532054),(651,9335174029561348718773),(654,1080992019110232232),(655,1532087),(656,1053958323832209555),(658,73148646126798443791212718),(659,1094503917638443206),(660,1532051),(662,9335137998015013806255),(663,9335174031210683580598),(667,9150675054829426393177),(668,1058466323519676623),(671,11745435801),(672,16242262234),(676,127243907148985244444270679),(677,1085493966248730794),(678,9113511323760960888886),(679,36574286156395326617550880),(682,133055739748507),(685,8892357563211104788625),(687,100067302621207),(688,8633923006042299809964),(689,100065960738870),(690,1080994218401956012),(691,1135037413930541228),(692,981886983147176070),(704,125356943507627),(706,932356186829086862),(708,15503646895),(710,1089951383904444530),(711,1094503917571096746),(712,1139531664621772981),(717,1026919682631073959),(719,1071952929722867854),(721,74659250003475574786474123),(722,71939498959765178959839374),(728,1139547061408768180),(729,9335160520410459185330),(731,127008090284167),(732,589328978649871918264292065414),(733,16241868939),(738,102266796220470),(739,1094495119531794579),(740,76171477328801312108347602),(741,1139513520330776700),(743,1360171753015689254),(747,133605428519059),(750,1139547061408850093),(751,1117027414004367540),(752,133603012305034),(753,1433773),(762,113262180851790),(763,139102919475354),(766,15200662114420969373776),(767,255041945181199821217651351566),(771,9113795057687733911704),(772,12349448337),(774,1053939631262097546),(779,1071971074416402571),(792,851282596369686674),(793,139100771729578),(798,131956025983035),(802,8929066404872709161106),(803,131956026589296),(806,15101296721),(807,14942159955973048975366),(808,3547417),(809,15089887040847405711394),(810,9113777036141324779655),(811,3481969),(812,2810167),(813,1085481323207377038),(814,125359426871496),(815,616568497394392250852926931112),(816,626472622208528154501192302766),(817,3318091),(818,8117508748120295637137),(819,1085468127255675049),(820,810742502202146832),(821,138554572750960),(822,76473450479738993235148974),(823,8523220015904585826442),(825,34155991687194967395319822),(826,1103514961828012178),(827,8634098644228005576842),(828,562165413741641321675455296180960576946210),(829,73450877604216796861325450),(830,108202698242195238399959087),(832,3547447),(833,13208332681419566997542),(834,13872496542762075086873),(835,1026944424058912921),(836,80273610948675),(837,3318099),(838,120410617757883),(839,15100985398),(840,14942313105852063088706),(841,76473708765689471984959700),(842,6715258910908740976686),(843,1089951383434608754),(844,120409141239978),(845,9298280513373228949681),(847,626470506440711321818253205680),(848,3514703),(850,15237519564973598654534),(851,118207634554904),(852,1080944184179867760),(853,76171219038350535755800752),(854,1085464278964977830),(855,139102986346675),(857,13208413754460270772294),(859,1116972981198831736),(863,9187586567821520969938),(864,986403780672577675),(866,1053922586415644778),(867,133056612319334),(870,995414277253963912),(871,981904030141407378),(872,119858982182966),(876,1058448728514674830),(877,1026919682966642856),(881,12618009843415447429145),(883,68915560876549544491491462),(884,69520872399639044158505094),(886,72846562308897770688823494),(887,1026941125121343642),(888,1049464069583937707),(889,14698381499),(890,1139543212648358057),(891,8080493644638378311734),(893,16309403879),(894,36574286124867380446691360),(895,1053944577185104006),(896,1053944579467083944),(898,74357941011906633402073300),(900,1013428677374484683),(901,16980582641),(902,1026919683100868776),(903,138552290164795),(909,12282183815),(911,16979959953),(917,684627416971264024),(918,819751349784068112),(923,1094503917571096749),(926,810742502202212376),(928,123157785501792),(931,1117015867252736089),(936,819735405792378934),(937,837749804301860922),(938,16242262202),(939,927840490828922958),(940,6862873421734660751393),(943,14698537099),(944,8264952085322104832046),(946,932341339932147846),(947,8855504605810728960144),(949,8633918497494601515146),(950,1053939631262097551),(952,4464634531228745654297),(954,1135006073687965820),(955,101716369547318),(958,1035941725024346262),(959,16913350842),(960,11342651537),(962,16980025497),(963,1482905),(964,1417361),(965,1094478076094660755),(966,1507509),(967,9113623914304152846481),(968,103916064014390),(969,1139531665762771132),(973,6862999540671202861114),(976,74357904095905436520726694),(986,626468388938756412872705859722),(987,16242131130),(996,16913416378),(1006,139103456174248),(1009,8486430115490425069607),(1015,40878690077821190559190384604484321480),(1017,1139543212111143089),(1019,139103925936296),(1020,136355146842232),(1021,1139544862251368629),(1022,136355147104376),(1023,74355727118865170120900728),(1024,8929210537655454359691),(1030,119859250921496),(1032,1974445),(1033,1008905284121591904),(1035,14429593735),(1040,1035926881885814886),(1043,8855473044873370263623),(1048,125359426765000),(1050,604188190085763268651303256211),(1053,131957100331120),(1055,128658297012326),(1059,11812544679),(1062,128657894359136),(1063,1094477525197996179),(1064,8264925050529462878257),(1065,12322934001327489499206),(1066,196819561537603),(1067,196819561537571),(1068,125359158403281),(1069,1071970524325290126),(1070,3383655),(1071,9150621011627119288416),(1072,3449209),(1073,601708682971479263127449272524),(1074,1094477526137757862),(1075,132502896590993),(1076,1094495120471548102),(1077,74357904095905436588105894),(1078,299615645461932312132019552281),(1079,36574286124865180886564896),(1080,13872496542763753201752),(1081,16712032487),(1083,71939572755750322387411149),(1084,3481959),(1085,4464580488031405129753),(1086,76171292834334579537576138),(1087,103366643761299),(1089,1117028513717313716),(1091,16980336842),(1092,16510755023),(1094,13892788359),(1095,74357350589983389159465095),(1096,15705260218),(1097,9335169527061703000269),(1098,1094477525801844870),(1099,123157785583712),(1100,119860593377358),(1101,954879131560116373),(1103,1071985919098306699),(1104,76473561178222231981219978),(1105,1139543212648366288),(1106,139102986125452),(1107,74357424376962983069401222),(1108,16912957547),(1109,1121523864993988761),(1110,9335174032860487762098),(1111,12684591162),(1112,102266796662930),(1113,123709018415257),(1114,16174743727),(1116,14429667481),(1117,14429659278),(1118,13892968602),(1120,8265109701964690702432),(1122,1139542659670909103),(1123,3481935),(1124,136904298651801),(1125,16174735529),(1127,128655344189494),(1128,139102986076300),(1129,16913219770),(1130,102814740168794),(1131,1134987379708313724),(1132,1008886590141939808),(1133,10402971706),(1134,8412728727938130346137),(1135,1139536065151492249),(1136,98416425255046),(1138,15906341037),(1139,16980345005),(1141,82469412519982),(1142,1026944424327389391),(1144,16980418780),(1145,1080963428250927248),(1146,3449175),(1147,3383639),(1148,3088727),(1149,14698029195),(1150,76473487157030168680571050),(1152,3547439),(1153,26599578134329822517215302),(1154,16980386011),(1155,16979976365),(1156,1139536064883155144),(1157,9150593984536427307062),(1158,2892119),(1159,113811198787734),(1160,13892796555),(1161,13893066891),(1162,74357904041848494076903570),(1163,8080606243977126174863),(1165,2941271),(1166,16980418748),(1167,11745312907),(1168,995415378779332754),(1170,1139547611231617208),(1171,1108019114365698226),(1172,135256239546546),(1173,1094498968963571890),(1174,120409073827982),(1177,102816082477195),(1178,132503769120943),(1179,1139547611231699122),(1180,1108004270018969735),(1181,14698070163),(1182,3383631),(1184,1139547611231748312),(1185,1121521666105204940),(1186,16980517037),(1188,990912328639307915),(1189,783706608773414958),(1190,103916332499115),(1191,1094498968963571893),(1192,75264709168105197135397064),(1193,136905708314808),(1194,1085498366644265136),(1195,73450582456316567458594962),(1197,136905708208297),(1198,1080987070167130256),(1200,8855274904080005603375),(1201,1794190),(1202,120410080493651),(1203,1135009372759752872),(1204,623994626362167563072124059817),(1205,8634062630277010899082),(1207,1761427),(1208,8781438389294415822982),(1210,138553096011792),(1211,102816753819802),(1212,14698602643),(1213,1139543212648366256),(1214,139104060407995),(1215,188030850195478),(1216,1261591),(1217,134704335896755),(1218,10335936647),(1219,135797337145398),(1220,8781587041617827709063),(1221,589330491504476601853754818699),(1222,120960977617083),(1223,139102919295116),(1225,1139543212648112304),(1226,14429569159),(1227,626470506330030856276081762504),(1228,1089988771796639898),(1229,128657558978707),(1230,1107986675685277843),(1231,13208332681418425950255),(1232,16242229475),(1233,13892763783),(1234,1071985919098314891),(1235,9076770979995601789063),(1236,1058466322848465038),(1237,596759038729692485308101558416),(1238,611615225895481759578772078736),(1240,1139543212648317098),(1241,123708816982164),(1242,1139544862318485724),(1243,11476877451),(1247,1071985917487825005),(1248,9335079442422691348680),(1249,1108004270019068039),(1250,135255299653752),(1251,1094498968359362743),(1252,609139950058419345058776113286),(1253,990912328639144083),(1254,138553499009120),(1255,9335165011363018154126),(1257,9113677978941969875086),(1259,1108013615867830422),(1260,16309379303),(1261,11208343687),(1262,11142189231282564939793),(1264,14765744338),(1265,1139531116543705242),(1268,139100771664026),(1269,120409074057386),(1270,1121521663957368967),(1273,139104597278907),(1275,1094495120404332698),(1276,76473192009122789901680778),(1277,3449191),(1279,963870386017198219),(1280,1026942225639637192),(1281,1107986675685179530),(1282,614091106047893552814687387848),(1283,1103507267595632840),(1284,1026944424662982860),(1286,9076766473647597731975),(1287,1121521666642092236),(1289,138554975854778),(1290,1026944424931451080),(1294,1794198),(1295,113813011087535),(1296,16712098030),(1297,103366643605651),(1299,1482928),(1301,1695883),(1302,16309346511),(1304,1094477526070509718),(1305,1163403),(1306,15101239507),(1307,10268844167),(1309,120957890101388),(1310,16712057015),(1313,1026944424931369167),(1314,1121531563521540201),(1315,10403078286),(1316,1026944424864284875),(1317,1094477526070542490),(1318,119859251167286),(1320,125359426855066),(1321,15101296841),(1322,12282306705),(1325,16175194339),(1327,1139539913039519898),(1328,136901815623856),(1329,9076892583234062950554),(1330,12617998514),(1331,1058466322915647686),(1333,14765162635),(1334,1121531563521802409),(1337,120410617782426),(1338,1139547611231781052),(1339,15101173905),(1340,981883686357368922),(1341,139104597278893),(1342,8634067138824709456076),(1343,120409141239986),(1344,8670992152169519997106),(1345,1085498367919587497),(1346,1508759207657799760),(1347,1544788004408262688),(1348,29319698144468883111936022),(1350,1026944424662892697),(1351,134702725243050),(1352,564565645462391544464620978314),(1353,990908476590063756),(1355,9335151511563211866284),(1356,9335124487216131956941),(1357,626471413208682846405227020459),(1358,1589814654229102662),(1359,29319698112943136233275424),(1360,6789199049178161004692),(1361,10335993871),(1362,16980041909),(1363,1035925232752582790),(1364,1121529911972389045),(1365,2072760),(1366,8781708649256550097071),(1368,29319845718421472788291606),(1370,614091105974102072920221810888),(1372,16510705871),(1373,16711549097),(1374,75264709168105197135134887),(1376,3514711),(1377,1163287),(1378,9335079424828491792552),(1379,623994626140594960057253593254),(1381,8781708645408662216839),(1384,589330491430595040619483480219),(1385,74357719524868162489761927),(1386,29319845722928921377816598),(1387,12550815914),(1389,16510755051),(1391,1053937981860438159),(1392,1532046),(1393,1908905),(1394,135805860970665),(1395,139100771778736),(1396,74357424237336549335089320),(1397,1139543212648267957),(1398,1121521666105114777),(1399,100949475365906288218857546),(1402,1058469622188753101),(1403,16309428455),(1404,1228939),(1407,1532082),(1408,16175145129),(1409,132507124990121),(1410,16711491729),(1411,1121523865061089449),(1413,1139544862318485692),(1416,76171182131347190535807180),(1417,1094503917571219657),(1418,1058466322915647630),(1419,1053945129424298158),(1421,16510754991),(1422,1499317),(1423,136904768684215),(1426,9076626847211648532614),(1427,1008923974476701785),(1428,84122774093878),(1429,626470506440742849764356899020),(1430,15772475575),(1436,1657421977235554384),(1437,1080965077316993168),(1438,120407731691654),(1439,16174768301),(1441,9335151511563212128460),(1442,6752183951195412414550),(1444,139100570378413),(1445,9335169527061367455956),(1447,8117522258919379107980),(1448,1108003719927160967),(1449,8781713157805590683853),(1451,16510705839),(1452,100949106403997718168330257),(1453,9335043396580691574928),(1454,1139543212648169617),(1455,8929070911221921120426),(1456,1090000867967975594),(1457,139103523545288),(1458,16309403863),(1459,74357866981713966171349158),(1460,2072752),(1462,76171477315285562537951401),(1465,139103322202328),(1466,1085498367919333575),(1468,1544791303614152742),(1471,136905640829109),(1473,139103993299117),(1474,6936818041062713122950),(1475,134704940146901),(1476,14765744330),(1477,8966144560948835467414),(1479,16309346479),(1480,1103511113872875695),(1481,9335174031210213769384),(1482,1085496717980950733),(1483,16174743697),(1484,827043686533867342118183862342),(1485,1085467577835462710),(1486,8855364996965891448886),(1487,819754100107386934),(1488,8412728728488557338831),(1489,1026944424528707788),(1491,6775144348107096136484854834585618),(1492,1117027411990913211),(1493,1117028513717321907),(1494,120960977551547),(1495,16510673071),(1496,2039989),(1498,16711606448),(1500,139104597401773),(1502,42041886295829223657404390413010542744),(1503,76473450479738993033724076),(1506,132507124932784),(1508,14765744203),(1509,1121529364296949929),(1510,75264635363083714307678375),(1511,8929151952371149709393),(1512,1094478076094898330),(1513,75264635363083714307678358),(1514,1433739),(1516,12282183833),(1517,14698340505),(1519,1094477526137757831),(1520,75264672256571311836741776),(1523,8265069165717538734161),(1524,9150675058121249792105),(1526,8781677098768713244814),(1527,14698274955),(1528,138555109621880),(1530,8892389086209204658342),(1531,1067478468093370536),(1534,1089973376486047912),(1536,124806650757288),(1538,5111783787408652625982233968566452),(1540,16510476463),(1541,1099011914909573335),(1542,1094495120471548039),(1544,1058466323049701515),(1545,12617883793),(1546,1094478076094898346),(1548,74357350617011035043365014),(1549,1107986675684991111),(1554,1121521114201645228),(1556,1094495120404078731),(1557,1053941280395296874),(1560,106394401359084189374939168),(1561,837768498281513075),(1562,1139547611231748280),(1565,1094502817254269129),(1566,1094495120404390089),(1567,12617900177),(1568,12322888959833724805134),(1572,846761402274291851),(1573,11745312913),(1574,1187979),(1575,1540283),(1576,187),(1578,71939572782774669333356749),(1585,1139547611231649980),(1590,9335174031210683621558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404417 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1534032812b0da1 0x1e54202859d0866 0x1944ca412b8c4a 0x4ac00a854d0da3) (w 0xcce54283328257 0x12041998695026d 0x68c3d3867b0f3a 0x24084884f0f16)) (q (w 0x1794485879f039a 0x17b43d2868f0bde 0x261c21987990f56 0x7c28943338256) (w 0x8040d081e70ea2 0xe2438887a910ce 0x73432486950716 0x1a3c3cf84330f32))) (q (q (w 0xe843a845138666 0x120462743338666 0x24cc199448195aa 0x1e7424080b10667) (w 0x17bc2f2890b0f3e 0x17b43d282f50d1e 0x261c21987990f56 0x1cb2240c5130256)) (q (w 0xccc0588a8907e6 0x1e7c28984810222 0x1a3c2f785e51216 0x1eac2f687a505ea) (w 0x4ac4c384330f32 0x310402789628667 0x1ac44638333149a 0x17bc2f2890b0816)))) (q (q (q (w 0x17b43d282f50d1e 0x261c21987990f56 0x804043412b8256 0xe2c1c487110f52) (w 0x187c3d7812b0706 0x1e7c2198799119e 0x4ae19987950d1e 0xb7c1e18ba71731)) (q (w 0x24f447b8679080e 0x12cc35c862b0c52 0x157c09542df85ea 0xcce2f580c08257) (w 0x5d423f84c7138d 0xf0e0d081a310ca 0xfce469845d0efd 0x16ac15084cd08e9))) (q (q (w 0x159a219c5e50b5a 0xb52240c1c70c76 0x144e13b84c90d36 0x14722a6c5ed10d5) (w 0x125c349455f864e 0xe744cb82b28acf 0x19ee1a0898a8b5b 0x24089852112d5)) (q (w 0x297c05d87548d27 0x2ee414849105de 0xfdc27780390389 0xeac377833d05de) (w 0xbdc24887c9131a 0x2ec1ee40399052 0x100c09340398072 0xbba05dc2bb13e6))))) (q (q (q (q (w 0xaec05d80cb8196 0x2d8c23a87b70a82 0xb1409340bb9052 0x2d8c05d803907ee) (w 0x221c3db40399052 0x24f4551836e8177 0x40c5f485830dc2 0x2d2c2b385471086)) (q (w 0x1dc2f984190bd2 0xd043f4832f092e 0x1edc2fb83cb0eaa 0x17dc54883011272) (w 0x125c03b882901fa 0x1d5405d8341067a 0xf5c2fb40778f6e 0x1edc03b86970202))) (q (q (w 0xe4172899880ef 0x3f43db85f700ee 0x7a400840398f6e 0x1ef424b80ca80ef) (w 0x1edc24b8b868177 0x125c3aa80bb0c82 0x22bc01c86250f6e 0x2ee01c86250c5a)) (q (w 0xf8404e809701dd 0xbc57682871156 0xbe28d82e505c6 0xf1204bc0fd024d) (w 0x216a065c7b7092e 0x25a077c3410aea 0x2ec17285df049a 0x32c31b87b7092e)))) (q (q (q (w 0x25c44d85f68203 0x125c05d82e501fa 0x176406586370f6e 0xbc4f040978202) (w 0x4042ec8bfd012e 0x125c05d8b830f7a 0xe431287550f6e 0xbc24b8640805f)) (q (w 0x1602017c2c50f6e 0xaec1518aab12ee 0x433a403981f6 0x60436c4035806a) (w 0x25e0d1857703ca 0x2ee17b80390f6d 0x8f42c040cb9052 0xca4500410185a2))) (q (q (w 0x2992076c0e901da 0xe2443641038576 0x188c40280ba838b 0x7dc38640bb8196) (w 0x32e10d86670d5a 0x2ea0f2c5771559 0x2f2c32f424d8d1a 0x18643a242bb8bd6)) (q (w 0x33411742f78e92 0x32e0d080ca845f 0x86c11285090575 0x9642f589530196) (w 0x32e385822f04b6 0x1c320d0c913045d 0x43412c821b06a2 0x2e142bf425b845e)))))) (q (q (q (q (q (w 0x17ac289864b0562 0x96c0ca810d0196 0x8941e4822f0006 0x17ac0d0895301a2) (w 0x27a428940cb84b2 0x8bc08680cb034e 0x11945f388188197 0x1efc30f8838832b)) (q (w 0x6040f6842a8343 0x8be3158802834f 0x9660c1897709a1 0x102a12dc1fd05a9) (w 0xca621782bb816e 0xd460358a471179 0xf1626482b10a25 0xab21e5ca3d0181))) (q (q (w 0x5a412087ff1692 0xccc131826117a6 0xab606082770bf6 0xf5e0608277059d) (w 0x5a45e68b7f0ead 0xf5e1eb80c104ee 0x254c15b826b0991 0x85c04d82770666)) (q (w 0x9dc1eb82d50182 0x3022135c2ad0182 0xdfa135c26b0666 0xb52156c38106ae) (w 0x30413b8579154e 0xdfe199864b003e 0x80c26481b516cd 0x9dc2fd82d50412)))) (q (q (q (w 0x30419983d7842e 0xbe62e682f887bb 0x62c55c8c350efd 0x132416a8b3b16ce) (w 0x9dc199837f07ba 0x6fc3ff437f8182 0x8fc2fd82d50302 0xccc13082630992)) (q (w 0x8fe1bf80c104ee 0x2cea1bfc2c50991 0x1c3a1eec2d50302 0xf745b3818b186a) (w 0x9dc19984c91676 0x304135823f0f66 0x1d5a1eec0c1176a 0xb5452a81bf163a))) (q (q (w 0x9ac11f83dd0992 0x127211fc0c104ee 0x8341488217064e 0x8fa106c5eb043e) (w 0x1d5a10fc3331112 0x132416a8293040a 0x8fc06082771196 0x9dc060421f843e)) (q (w 0xccc1f3423f85aa 0x86c1378b17165a 0x147c10f41df83be 0x85c06582628437) (w 0x9ae13b821f8bd6 0xf7608c81bb1445 0x9641f0cc01124d 0x8942f88a4b0376))))) (q (q (q (q (w 0x52212cc2430306 0x2f421fbcc151446 0x17c4130826504b2 0x5ec5a24225844a) (w 0x250c4eb89a7160e 0x5ee202864905de 0x966249879308ed 0xb8411180cb02f5)) (q (w 0x75c4f182590182 0x2f4415085410756 0x1a5c03482fc8197 0xbbc12582a10226) (w 0x29fa0bdc5df1756 0x15041ff84cd1756 0x91c49a42598eaa 0x224c53e88830496))) (q (q (w 0xeac58d854104b2 0x5ec30b8a8e8497 0x5ee2b885df0566 0x1a44e78655054d) (w 0xfd44e589490d2e 0x2c6c449817b0bb6 0x124c0bd40698ae2 0x1504125806907fe)) (q (w 0x1d541d58b1b03ae 0xeac4f983ab0e16 0x15041d584970eaa 0x27e4357822c80d3) (w 0x2eb42908645008e 0x23f20bdc98d0222 0x5ec2a0424b82ba 0xf2c03483ab0eaa)))) (q (q (q (w 0x6b456f85a284b3 0x44434c864b0356 0x150412c869f070a 0x1a43aa81d70756) (w 0x19120d5c3ab0e16 0x996349834b008e 0x9941ce82fb02fd 0x17e4292850b08f2)) (q (w 0x27a20bfc64b0792 0x5fc1cc83430c1a 0x123c06081110926 0x1d540eb82591212) (w 0x1a40d583ab0a82 0x19143b689d285c3 0x5fc170869304ca 0x1d5432581110182))) (q (q (w 0x242424980690356 0x150412c848f03ae 0x183434c417f8756 0x99420788010902) (w 0x17ac2f4852508f2 0x964249848f02fe 0x15040d581110c96 0x1a43aa81d70756)) (q (w 0x14544a183b682ff 0x1d142c688ba8357 0x30c42588437179e 0x173a018c81b0062) (w 0x212401886c31202 0x99412685250356 0x2424247848b0322 0x19140b3847b0926))))))) (q (q (q (q (q (q (w 0x20f40eb87ab02f6 0x15b436380110756 0x5fc034856f0d26 0xc62a087550222) (w 0x44401882b10195 0x5fc1d587550a82 0x1a608a86968063 0x1c6a0bdc42d10e1)) (q (w 0x574116417f8222 0x1400189f9035a 0x6ac03281368357 0x1504088817f0c8a) (w 0x5fe00287550756 0x1a20d5c1130f69 0x183416940698226 0xeac15889e9039a))) (q (q (w 0x15043aa817f00d2 0x18d401a881a849b 0x67423b8a970916 0xa841268009008e) (w 0xc41d582b113d2 0x15043aa817f00d2 0x27a406c82a0806b 0x1a401a80110562)) (q (w 0x75c1d5854102fe 0x6aa018c0310eaa 0x179c0b640358012 0x1d5415883aa808f) (w 0x30ac08a866e80d3 0x60406580350afe 0x2984325851703b6 0xccc135836b0e16)))) (q (q (q (w 0xeac2a0821b0182 0x1a401886210eaa 0xd62b786ec8063 0x27cc179858116bd) (w 0xc403481d70756 0xeac2a084970eaa 0x17c41e182608063 0x30542b0826f00d3)) (q (w 0x32e155815d0062 0x30ac158851316d9 0x36606580310376 0xc406c81071495) (w 0x36415882a881b3 0x1a41398c2a81b3 0x36460a80cb0332 0x29d406040698062))) (q (q (w 0x6f45e881110552 0x36460a80690ac2 0x139c1fb40698062 0x4641ee81ac8197) (w 0x271c263814d02ea 0x26da06cc03108fe 0x98406c80cb0532 0xc45ef88650be2)) (q (w 0x36446a8a4a81b3 0x1a4313803117be 0x292c06688d481b3 0x1a603486270062) (w 0x134208ac4d717ed 0x90c0dd827307c2 0x17c403480cd0196 0xaa2034c0d90062))))) (q (q (q (q (w 0xc40348225020e 0x19dc49b80c08197 0x894065810d0212 0x1a601880691462) (w 0x1c2c0c284eb0abd 0x9dc10b8925186a 0xc42f8864b0182 0x16f2034c0690efe)) (q (w 0x1c82065c5d3079e 0x2242066c7130c52 0x34a06cc77f120a 0x15941778a5b12aa) (w 0x23c453d83610986 0x24dc2e683d30196 0x22443bf80310bca 0x32c2f7835881a7))) (q (q (w 0x1dfc01885d3079e 0x117c3fb40cb9122 0x2e4066813d08c2 0x1dfc47886411686) (w 0x192a086c4c306c2 0xe742c58a7d0b56 0xd8417788910062 0x22444c7877e8233)) (q (w 0x18dc08c85650392 0x23c44268361021a 0xb143bf410d8efe 0x436086877f0c86) (w 0x46651b88fb0dfd 0x36406980cb0219 0x224422981188197 0x1dfc24b80ca81a7)))) (q (q (q (w 0xa0416640cb9122 0x394096410d8412 0x80c0e48609010a 0x19042ea810d0e02) (w 0x125c01882c50c86 0x4d2042c8910efe 0x239c07e8b5b01c2 0x125c04282c51556)) (q (w 0xa22042c8910efe 0x2aac3208c63048e 0xc424b8085058a 0x1a406588910efe) (w 0x16040ff88c4810b 0x247415080430c1a 0x214158863305a6 0x29fc15780848197))) (q (q (w 0x21604280cb0552 0x32e362861b11ad 0xb2a072c2e905d5 0x15cc2a641198b9a) (w 0x5b62f583d8825b 0x28120bfc3c507ad 0x15d40b9418589aa 0x6762f881b482e7)) (q (w 0x2ef20d5c5750cf5 0x17bc2d941ad8bca 0x6f62f28290836b 0x2caa0bfc5eb02fd) (w 0x17bc3f741c98ad6 0xa0413d800683af 0x170421985be8407 0x644cd80ca844b)))))) (q (q (q (q (q (w 0x44409b813500d6 0x4443b5877f0552 0xa944db82a90efe 0x32e3bf82a90222) (w 0x1a440a141038206 0x208c31487ba849b 0x99631487b084b3 0x29ec046426f8faa)) (q (w 0x24dc2e68b93098e 0x23606588f10062 0xfbc18b80890499 0x1dc430280db04a6) (w 0xd4c04687f904da 0x1be425784b308f6 0x23dc32886810d72 0x96404286e30d6a))) (q (q (w 0x40c46780b704de 0x141a126c42f00d2 0x94c19483150112 0x1a0447b80dd01b6) (w 0xfa438186f90ca2 0x21bc37e860306a6 0x1fe41ac826d0b86 0x101404280310b3a)) (q (w 0x9bc12c889108c6 0x10bc03488cf016e 0x17944564089877e 0x9341df808901bb) (w 0x22608180cb0062 0x2344948493053d 0x32c01885e5050a 0x2c4204408d9122)))) (q (q (q (w 0x4841ac80ed077e 0x24a420282d10c72 0x32c44884930062 0x11ec25786b911ee) (w 0x118404687f9085a 0x3b604281030112 0x1c042e188e50c7d 0xa0413d86fd0fee)) (q (w 0x21423d80ed04ce 0x2343fc842d0196 0x3b6081808908c2 0x486140827b0e01) (w 0x32c07688e71556 0x3b6081808908c2 0x82c008833b1075 0xb4416a87f70a7e))) (q (q (w 0x11ec25a883a849b 0x99c09088e7128a 0x3b42f6883f049a 0x33404687f9085a) (w 0xc4044846101a6 0x22608180cb010a 0x40c04480d91099 0xae415a8c008113)) (q (w 0x19041b28a74811b 0x1444287808d05de 0x15e453e408d8b9a 0xcfc04c814c819b) (w 0xbfc43182351382 0x30344348421098e 0x32c0da83d51256 0x22400a85ef1252))))) (q (q (q (q (w 0xc2a069c03100d2 0x160206cc5b70612 0x17bc32588a10baa 0x10c44882b10062) (w 0x22400a85ef1252 0xa8431980690062 0x10e44880cb0562 0x6d45d485810c65)) (q (w 0xf542de85d51252 0x1a404480150bde 0x17ec076c0cb0062 0x1e4c06641038086) (w 0x1bf2066c3d509d2 0x10f4426846104da 0x33423d84930916 0x40c467864b058a))) (q (q (w 0x16f426384270b86 0x10c1ea892b01a6 0x17bc49480cb010a 0xc40348089002a) (w 0x37407687f88087 0x22400a80cb07aa 0x2242042c03100d2 0x129463140cd8562)) (q (w 0x2344a08943019a 0x22443fe8937098e 0x32c0da8043010a 0x22400a85ef1252) (w 0x152021c03100d2 0x24745624055857e 0xdc20040698562 0x9dc2f581a6810b)))) (q (q (q (w 0x9d2046c1590182 0x30413b8511186a 0x1ffc2cd825e8197 0x17ac13b85fb138a) (w 0x32c04640cd8182 0x6fc58e80cc811b 0x30413b82d50992 0x9dc53585e08197)) (q (w 0x17ec4e2865d0182 0x56404d80af089e 0x107410b88c90892 0x9dc16a818104c6) (w 0x3042f580cb12b6 0x2772065c0c106fe 0x1322069c71d10a2 0x23455280cd0586))) (q (q (w 0xff2046c23f0182 0x6042f585fb138a 0x30411f8277043e 0x44a540ed811a) (w 0x21fc0bb80ed11b2 0x192c0ed81df0db6 0x17ac2fd89c50196 0x30413b821f0302)) (q (w 0x3b604682b1047e 0x2d84267846f0491 0x70c4be80ed0afe 0x1b6c06689e9182a) (w 0x60432581db03be 0x8fc046821f0562 0x17ec4e2821b06d6 0x23606085eb04ee)))))))) (q (q (q (q (q (q (q (w 0x55c2818391112d 0x44000881f02ba 0x9dc2f580cb011a 0x6740db40ed8182) (w 0x9dc2f585fb15d2 0xb52081c08d0182 0x9dc07681030302 0x9dc2f58a030182)) (q (w 0x17ac50140ed8182 0x225a081c0c104ee 0x44000881f0446 0x23644ce808d0196) (w 0x4076810302ee 0x30413b85eb0022 0x17ac5ab80ed8196 0x157c30841038182))) (q (q (w 0x3014146824102da 0x162404682770bd6 0x304135821701da 0xa6c0f08a608243) (w 0x17ec4e28c1b0206 0x83413585eb04ee 0x30407685890242 0x85c131809b164a)) (q (w 0x40e06082770bd6 0x9dc10682cf0199 0x162408181690182 0x2dfc281412181da) (w 0x17ac55e808d0242 0x40c060858904ee 0x260c55e40ed81da 0x3441308263114e)))) (q (q (q (w 0x9dc2f5821b06d6 0x34607680030182 0x11b2081c08d11a5 0xf9c23b84791306) (w 0x2f6416a891f0082 0x40c08780d112c6 0x32c06082770bd6 0x302068c51f01da)) (q (w 0x2764215410382fe 0xdac0f588f3032e 0x34413b85eb0436 0x40c40c80c104d6) (w 0x2340088001103e 0x27645b341218196 0x484428819714c2 0x440c881f0206))) (q (q (w 0x17ac10d836b0022 0x34404680cb04ee 0x17ac5d780c104d6 0xe5a081c0d10182) (w 0x2c7c1788be10a4e 0x1a8427f83710c22 0x34c02886710ce6 0x214438e8be7032e)) (q (w 0x30413b85eb06d6 0x207c40c821b02ca 0x40c0ba80110002 0x1b9c065808d01a2) (w 0x17ac13b85fb138a 0x3b400480030182 0x147c068810302e2 0x33414984c88003))))) (q (q (q (q (w 0x30411f82050416 0x87426e40018002 0x1bc42c9408d90ba 0xd6c2a9844b0b2e) (w 0x6e0cd801a8183 0xf4a060c0c10391 0x164a065cc63038e 0x712066c5970316)) (q (w 0x8a441a40d184da 0xbd420340d38226 0x2014313882481db 0x40c01c88908207) (w 0x4542a241038552 0x209c3f341138a7a 0x5940b38076822b 0x18943d541218c92))) (q (q (w 0x3dc01741698f2a 0x1f2401880bb092e 0x3de05b8ab0805f 0x420b6c5c50f5d) (w 0x1dfc028817196ae 0xec4241896682eb 0x15ac28a82e50166 0x1c2c50940b38efe)) (q (w 0x67a0bbc02f0bca 0x520bfc1a1043a 0x18ac3de41818002 0x8c4636418b900a) (w 0x17940ac81310a3a 0x125c0c58b6282b3 0x37411e8c008317 0x246c20640dd8232)))) (q (q (q (w 0x60417a80b709ba 0x14c41c780271132 0x293440684c10a56 0x5dc138827f0a5e) (w 0x62c287826909fe 0x22442ac80dd077e 0x37653684d3005e 0x10243d280b70e7d)) (q (w 0xa1c269419781da 0xb9c2f2845509be 0x7bc06e8940833b 0x17942e6818b05ce) (w 0x29d424b88910ab2 0xf1c0b840dd805e 0xbd420586b110f2 0xde45268899016e))) (q (q (w 0x13042958531184a 0xc6c22181810e0a 0x203406e84270642 0x21cc2ac8269033a) (w 0x29d424b81ef1122 0xb9401785e50b9a 0x134a06ec18b05ce 0x18ec0e9802f0506)) (q (w 0x3740c582e70592 0x10c26381b281bb 0x24920cec02f0bca 0x37461a819f864e) (w 0x1cc206ec02f0316 0x184a0c5c7490c3e 0x69e01783270bca 0x12a425686090329)))))) (q (q (q (q (q (w 0x214c3cc41b3885e 0x11e4501832f0f52 0x1b2432780fd0066 0x23c05a83bf02ca) (w 0x215442b84e102c6 0x234194840b080e 0x1ae449e88f710ba 0x17942ce842f0366)) (q (w 0x13fc454817708f6 0xc8c533821d0342 0x30ec0c0831d0efe 0x17444b3850f11a6) (w 0x62c28d802f034e 0x12344e6403381ba 0xce06e88d30066 0xcc06e8bdb11a5))) (q (q (w 0xd1c4b2840c811b 0x2fc36981531582 0x3c427080930162 0x4407e816701e6) (w 0x187c3dd408f96ae 0x23c0b64093905a 0x17444b38033011a 0x299c0c0821d034e)) (q (w 0xcac28d8c3b0342 0xc9c2878323063a 0x234c01785e509fe 0x682019c0dd0efe) (w 0x1dfc26084c509ba 0x6042218868811b 0xbc1788527043a 0x1eca047c77f11a6)))) (q (q (q (w 0x179430a40b58e1e 0x19aa078c033005e 0x60407b81a78712 0x113c221818b139a) (w 0x5dc23d80f108aa 0x37405a8033011e 0x3c4000816c81e3 0x41430a40f181ba)) (q (w 0xbc2f2803301e2 0xce06e877f11a6 0x234c30f882f0921 0x3de06e803301e3) (w 0x234c07b87bd0921 0x3c207bc03301ba 0x304c39440f181ba 0x62c3ba813d0582))) (q (q (w 0x273413e82850506 0x9540588a1c8367 0x2d5c0b6801102ce 0xeec36186810002) (w 0x234c01785e50366 0x99c30f866b0efe 0x9440b641b3939a 0x1a8c11382130d02)) (q (w 0x59442981470b82 0xcbc1a3846b0606 0x21f40478527025a 0x6cc0d0850f098a) (w 0x11ec01785e5139a 0x5dc335877f11a6 0x3c4019826705c6 0x602019c0dd016a))))) (q (q (q (q (w 0x234c178821d10d2 0x234c2468032825b 0xf6c46b403381ba 0x3f4033806307e6) (w 0xcc1a0857510b6 0x234c017861f01e2 0x472019c0dd0efe 0x18c1f9806707b6)) (q (w 0x3c63bf88d30aea 0xdc40c084430259 0xeec35c893d1882 0x13c07880b50712) (w 0x4b626d866b005e 0x1ae4047832f0d49 0x6841dd850f10fa 0x258c078812d016a))) (q (q (w 0xbc24a849101fa 0x19ac3bf88d308f6 0x273401987bd02ee 0x1e244b340f181ba) (w 0x9f414282830eb2 0x3744e6803301e2 0x374469848d01ee 0x2cc2e8860e8067)) (q (w 0x37601785e50a2a 0x259a078c3890f85 0x3de0b0815b02be 0x4b61b3861f0e25) (w 0x1dfc19e832d08ed 0x5fa0a3c8d30066 0x51c5764177948a 0x13fc0de414781ee)))) (q (q (q (w 0x2e520bfc17f0367 0x234c27f851d011a 0x245c2c741b58efe 0x11641ca8877162a) (w 0x41429c847705de 0x4920dbc3410aea 0x5fa048c5d10122 0xefc04884c1098a)) (q (w 0xb8c174845915ea 0x10140ae81b7084e 0x234c3bf80f7028e 0x232092c02f0066) (w 0xca435888790366 0x6dc011821d0316 0x234c0a3840502ba 0x49450789cd0066))) (q (q (w 0xbc3bf809101ee 0x30941df8176811b 0x1304046816d1552 0x174421385e50122) (w 0x5740db81250046 0xcc469877f028e 0x8e20280f7005e 0x1164177873718a9)) (q (w 0x15d40828539036e 0x28f40b6408d8682 0x66c2608011078e 0xcf405a83690226) (w 0x2463bf815711a6 0x141436582330ca5 0x5140b1825704aa 0x2dc1e381670cfa))))))) (q (q (q (q (q (q (w 0x15dc008800102da 0x6d4072866b0122 0x22a42ce81570362 0x874011818b0126) (w 0x1ac443c86b50d02 0x2bd41df81a101da 0x23405a8427141e 0x1dfc07b8147080a)) (q (w 0x246017803311a6 0x1b24331864d1731 0xbc2ce83c702c6 0x2d423188a90066) (w 0x17940b8834f11a6 0x3b43588879118e 0x109c5078af5077e 0x51c202808d016a))) (q (q (w 0xcc469877f01ee 0x5bc5924093805e 0x5b413c810f1406 0x87404889670126) (w 0x23401185e50342 0xbc0198147080a 0x1dfc57a82970142 0x24646980f7141e)) (q (w 0x131456880470225 0xa5c19e80910ae6 0x1dfc469802f141e 0x28f2023c02301ee) (w 0xf44239822b0a6a 0xf3c35f83fb0b7a 0x8c2f2804708b2 0x234c3bf8147080a)))) (q (q (q (w 0x2de2023c02f0066 0x245419481670982 0x11d4085800102da 0x684193808f0bca) (w 0x11c22789cd1626 0x1dfc07b8405011a 0x51c0c5802f0066 0x2cc096409191a6)) (q (w 0x231c4818aef0cd6 0x24e05a80ed0d62 0x286389861f0e51 0x231c5ac8bc90125) (w 0x2441df80ed0d62 0x273405a8023084e 0x234193808f089e 0x234c07b8147080a))) (q (q (w 0x11c58981a10066 0x2d5a011c02f0efe 0x44017877f0bca 0xcf44a140238046) (w 0xbc011818109d2 0x3dc3bf88d30066 0x2640a685c08047 0xd1c210847511c2)) (q (w 0x11e27483d51386 0x1dfc29a8a21005d 0x273406e81a6811b 0xe0c0ba84b90142) (w 0xbc2f2836d06e6 0x2d419780230066 0x246469877f0682 0x60410e850f011d))))) (q (q (q (q (w 0x234c3bf8023008e 0x23e01785e50066 0x179404680011229 0xbc01985d7005e) (w 0x2604206408d91a6 0x23c048869d11ea 0xefc1e7847105de 0x11c0c080f7011a)) (q (w 0xbc2f280330046 0x234c3bf8341067a 0x8e01988d31712 0x2360a9815512cd) (w 0x30d428880010339 0x32c02186af0e1a 0x173401988f11122 0x1c34141802f0046))) (q (q (w 0xbc06580430d5e 0x23e011803311e2 0x283c14183a30359 0x23c45368aed1286) (w 0x23c2ab85e50b9a 0xcc017802307a6 0x4c40cf81588123 0x154404884d30486)) (q (w 0xf4c63188f1011e 0x179401980230196 0x24340764023805e 0x18ac4074033896e) (w 0x15a2047c0230f8e 0x2e0058007001a 0xea2048c10714a1 0x24e53b8ba31412)))) (q (q (q (w 0x17fa059c5e512a1 0x18fa065c05103e2 0xa2206ec5ef0bbe 0x8da072c001058a) (w 0x27dc01340f7848e 0x44e00289c8820b 0xa8415182210b01 0xc41108042824b)) (q (w 0x4c62ba8330825b 0x1e8207ac4a301e9 0x2d420a3c5730bda 0x7220acc3d50bde) (w 0x58e2b5855116a6 0x5be07e898512c5 0x26220bac42d080d 0xd9409441778032))) (q (q (w 0x332094c04b0396 0x56c2b783870566 0x5fe11787b8819b 0x1d220cdc5751595) (w 0xc120cec7390c3a 0x1d4c31486c50aea 0x11720cfc569029a 0x16f204cc09d0132)) (q (w 0x3a0d3c631099a 0x32406786a7027a 0x12e0258a3a835b 0x4dc48f80650ea5) (w 0x6ce2dc81e88363 0x5f2089c5ef0225 0x7f402d81e7108e 0x12120bec0050002)))))) (q (q (q (q (q (w 0xb545138b3f031e 0x8620dac571178a 0x29a0a1c1430d16 0x426000822d0212) (w 0x426084823d0f19 0x20a408482950201 0x914091410195fe 0x406080802e8213)) (q (w 0x4d20dbc0fd14a1 0xdba04cc10b0132 0x11d4197847b09f2 0x9b412a41bd88f2) (w 0x71621882ba8387 0x10420e3c69f1369 0x21409b41c99326 0x51e0a38100810b))) (q (q (w 0x313440b896f0e55 0x74e24b88a48397 0xbda0edc92b0201 0xdc02081d313ee) (w 0x25e44b180fd0e56 0x175454d41d382de 0x7e40f9806903c6 0x77e158847d03fe)) (q (w 0x7fc0fc88c500d1 0x92a034c2b105a6 0x40ef80690332 0x206406587e080d3) (w 0x1e0c40a879f0e3a 0x23cc1444199832a 0x2a220efc00105a6 0x4020f0c2f50716)))) (q (q (q (w 0x1bec08041e395ee 0x7be17c810083d3 0x4020f8c5d50ff5 0x82c22f41f993b2) (w 0x8362d48100840b 0x6d616981b50d55 0x402065c38d0195 0x44c08042179442)) (q (w 0x86609e872a8227 0x6fe0e081bf169d 0x1c4a0fbc1f717e9 0x1ecc1ae80510412) (w 0x1e6a104c2b10586 0x1ecc02887131826 0x402104c0c70412 0x17bc080421b87aa))) (q (q (w 0x8862f28100843f 0x402111c5d50201 0x16fc08042278b7a 0x8c62628100845f) (w 0xf22119c8950201 0x16d408042358b3a 0x8f62d78100846f 0xf8a116c59d0459)) (q (w 0xf34080423f8b3a 0x90e1e781008483 0x402124c59d07c9 0x17b4080424b87b6) (w 0x95e2ce85f8849b 0x402114c2290201 0x16744d0425993ee 0x986531810084bf))))) (q (q (q (q (w 0x402131c5c90201 0xe1c080426b874e 0x9ce434810084e3 0x40213ac5c70201) (w 0xcdc080406f80de 0x9e64ab810084ef 0x155213dc94f0201 0x53c080427d8b3a)) (q (w 0x9fe49b8100829f 0x402141cc0d0201 0x2e3c08042879816 0xa4653a8100851b) (w 0x402149cb650201 0x30a40804295945a 0xa6661e8100852f 0x40214fcb8b0201))) (q (q (w 0x16742ee42a189ea 0xad62ce87c88557 0x19820ebc1d70201 0x16742d842b98b3a) (w 0xb262ce85368577 0x40204fc09f0201 0x13a40804027804e 0xb3e43181008597)) (q (w 0x4020f6c1ed0201 0x16742dd41198232 0x2ee2ce80ba85c3 0x402018c59d0061) (w 0x134c0804225844a 0x11e023810085cf 0x402082c1050201 0x494080405580aa)))) (q (q (q (w 0x5a62ce8168824b 0x402017c59d005d 0x2cc08040d381a6 0x3d607a81008167) (w 0x402066c0cd0201 0x56408041a7834e 0x6360c6810082b3 0x6d2080c1f10201)) (q (w 0x25a20dac57103fe 0xabc09241f182ae 0x1840d281b2824b 0x2a7a030c5770006) (w 0x188c2b141a58712 0xbbc1b18a9285d7 0x2c143c882d285ef 0x125c01c8a4c85f3))) (q (q (w 0x16445cf40398f46 0xe41628aab05a6 0x91c07380e485f7 0x12ec32089b30c16) (w 0x239c3bb4247858a 0x91c3cf42fd8e5e 0x1c4401c82fd027a 0x1902123caab05f6)) (q (w 0xb1452984bb140e 0x1e7c09e82fc85ff 0x1e8c555824705fe 0xe617d87110072) (w 0x5b430e8bad0f39 0x2ca407442478f5e 0xbf60558b9e85f7 0x1f4041804905f6))))))))) (q (q (q (q (q (q (q (q (w 0xbec08f82cc80fb 0x2e7a024c0790092 0x3cc42c8665057a 0x12403d82fd0f46) (w 0x15c3a8404980fa 0xbea03cc0a500a6 0x12403c804900a6 0x1243c487768093)) (q (w 0x1d4401f81288093 0x48c05680a505de 0x162029c7910f46 0x121c02981d90156) (w 0x1d40158025005a 0x1e42016c04900e2 0x2ca2015c0490056 0x121c09980df1892))) (q (q (w 0xac0168049004a 0x29ac0c482fa804b 0xae168879108be 0xae015825d0eed) (w 0xee4246861d0f39 0xac01280390f5e 0x3cc4088776805b 0xb407f83b5064a)) (q (w 0xd7c3d18859004a 0x2e6c22f402d8056 0x1263c3881103b2 0x3ac4b180631651) (w 0xe41de8325094e 0x1e8c42c804906be 0x943d1802d1486 0x127c34340258056)))) (q (q (q (w 0x121c4888750805b 0x5b2024c489111a 0xdc0918053855e 0x16601c80f91466) (w 0xa14175802708ad 0x129c07480eb07f2 0x4d409c8a1d002e 0x12402c8b290ea2)) (q (w 0xac012802d0912 0x4d200bc0390f46 0x2ca401c87af0956 0x1043668246804b) (w 0x4dc06f80e301c2 0xe401280f9026a 0x2443ce4017802e 0x1ebc3d1816d0c3a))) (q (q (w 0x14c14440258072 0x4f43888b9f05f2 0x5c39780250f3e 0xb6513802b8072) (w 0xe601c861d0f5d 0x3f44b180730245 0x12401c879c8093 0x1c4415e878d048a)) (q (w 0x1cbc3cf813d005a 0x5e012802b002e 0x2e8a012cba10975 0x9432e849f0736) (w 0xae0958b56804b 0x9a016c5c30c05 0x155c5464039891a 0x12ec20a82890c86))))) (q (q (q (q (w 0xd22024c4a1058a 0x170c3004053892e 0x1c60ff81c880b3 0x25ec58587f3177d) (w 0x1d624b80ba80e7 0x172a03cc0c91181 0xfac076407b8c5a 0x1f647b83890cf2)) (q (w 0x76c04f809b053d 0x1832041c21f04f2 0x2b9c15182b7052e 0x98c3cf86fd04ce) (w 0x250c50487ad099a 0x170c13d8017084e 0x20c0ed8229050e 0x87c26382610f46))) (q (q (w 0x86c23a847b14e6 0x1c442ad807e8123 0x1e8c1c4838b0f52 0x1fc54e84b080ff) (w 0x1a3c3cf407f802e 0x1e64020803b00fe 0x1bc3a882f1063e 0xa64048828304e6)) (q (w 0x29cc177847b065e 0x87c130847504b2 0x76c114827b0436 0xee3d184c70106) (w 0x1e8c041821b1319 0x1d44608803a80df 0x29cc4a18283059e 0x20c0ed82290436)))) (q (q (q (w 0x444041403b8f46 0x125c131407f8f46 0x87c135821b0076 0x1ea201dc06f00fe) (w 0x2a7c1c18389156a 0xcf4298879f1286 0xc243cc84c703ae 0x109450682f10602)) (q (w 0x86c10f87a3002e 0x109c165832f0076 0x11437b80cf0506 0x11610d82cb08ea) (w 0x186c3d3853b014d 0x125c08387af04b2 0x5b201dc0450076 0xee01d8045092e))) (q (q (w 0x6c2014c02901d1 0x43c3a9404588a6 0x31444b3406f8216 0x13640b0815f02b6) (w 0x24615786f280ff 0x23840a482a5033d 0x26e04e801900c6 0x102404fc8f90c09)) (q (w 0x13ec12182ee814b 0x26a40bb82ad046a 0x1fc00c857909fa 0x15d45a182a88033) (w 0x1c241a640ab85d2 0x28d447640ad86f6 0x285436740df80fe 0x35445984bf097a)))))) (q (q (q (q (q (w 0x12fa071c07f013a 0x3ae06f80e98826 0xdec25c846b0159 0xfc42358a48815b) (w 0x841bd80ad0d9e 0x3ac071800300ce 0xe03f80df013a 0x15d40bb80e901c5)) (q (w 0xe00080df0006 0x2a1a056c46b1241 0x1d1c0bb84090706 0xefc058801501aa) (w 0x37e0008003013a 0xf7a071c07f0b49 0x292074c2e90672 0x206440e885f04da))) (q (q (w 0x37c3a3879f0e76 0xc1df80b10166 0x19c01080e3002a 0x296000809d01aa) (w 0x37c401861d103d 0x29456d89b50442 0xf7c0a382e507ea 0xc2ba83410492)) (q (w 0x354010801f015a 0xd32052c09d0002 0x3a403380a512c6 0x404e80d513fe) (w 0x40c018821a814b 0x37e03183ec81ab 0xd3206ac0d50149 0x2ae406a40df81be)))) (q (q (q (w 0x15a2052c0a50832 0x2741a0834518a2 0x37a06ac0a5017e 0x27405280c301d2) (w 0x238402140df81aa 0x2fc06a80df0686 0x26c09b40a5814a 0xa54187409b81fa)) (q (w 0x8412483df05ca 0x35604d809d082e 0x53447085450085 0x37e052809d0292) (w 0x238406f85750085 0xf7c1fa80aa81bf 0x33c1c0865b1242 0x27451580df00ce))) (q (q (w 0x29606a809b014a 0x5244708ad7033d 0x11c412440ab813a 0xd3206ac24d026e) (w 0x6427e82490462 0x33c23f809d01aa 0x19c01082ad0702 0x31c0ce40198156)) (q (w 0x8dc32540d5901a 0x7f43c740df84be 0x84c0b382a10022 0x23a074c25304aa) (w 0x1a04074826d01f6 0x1142074c4090d6a 0x1d1c0748269018e 0x2ce06a83a50166))))) (q (q (q (q (w 0x25744da80fb11a5 0xfd417281370166 0x2c412483df069a 0x29400b8003077e) (w 0x5405f806708fe 0x27406780ad0002 0xc23881368007 0x38c156801901be)) (q (w 0x19c01081770702 0x40a001ca2b0156 0xe00185750136 0x24a00ac23f004d) (w 0x154c541401980fe 0x24e0c7820b03e2 0xbba04dc12d0efd 0x1fc48440a580fe))) (q (q (w 0x2b603f888e8157 0xeb2059c07f1411 0x1fc00640d580fe 0x1e03f8006801b) (w 0xf0206fc07f1285 0x1fc11c40e380fe 0x3ae03f830681d3 0x2702076c07f0e19)) (q (w 0x1fc46f40f380fe 0x47e03f829a81ff 0x27b2094c07f0565 0x1fc242412b80fe) (w 0x51e03f8bec8267 0x23720adc07f1831 0x1fc268415f80fe 0xd603f803482c3)))) (q (q (q (w 0x2e20bbc07f0cb9 0x1fc15340b980fe 0x63e03f85808313 0x6aa0d8c07f0b59) (w 0x1fc10141ab80fe 0x7c603f82e683af 0x4c2005c07f0015 0x1fc060413180fe)) (q (w 0x80e03f88308183 0x71a10ac07f0429 0x1fc0e441c780fe 0x8a603f82f68393) (w 0x1220dbc07f036d 0x1fc092404980fe 0x1c603f8070824b 0x20a012c07f0049))) (q (q (w 0x5dc071407f80fe 0x70a041c2e905c6 0xac40da40e3816e 0x1f6a0dac1ff05a6) (w 0x148c13780c70c36 0x70c0fc87d48387 0x1ec211ac6250387 0x1f6a11ac235018e)) (q (w 0x70c11a82398c32 0x1a240ff83ae8387 0x18403583510272 0x8d62b581c3049e) (w 0x1ec411fc61f0fb5 0xe0c27f86d91146 0xdb426e8165009e 0x231c43c825506e6))))))) (q (q (q (q (q (q (w 0x25fc35a86b10d02 0x1f4c16e82d905ae 0x2e4406942438386 0x187400687b10f9e) (w 0x16643ed81fb0c3e 0x59427f81f71146 0x1a744fd84e309ba 0x13c03283730d12)) (q (w 0x15ac16e82d90272 0x187c3d840d385ae 0x7fc4bd87db158e 0x13740b284ff03ee) (w 0xdb434e89fb09c6 0x90c05880d30706 0xb5c11a87cb00c2 0x1f4c12782dd05b2))) (q (q (w 0x87c58d40d38386 0x14b411c40d381a6 0x18943d841f784be 0x70c06981f703f7) (w 0x71c27f805881a7 0x15440f585950392 0x1f643ed87cf039e 0x8c30f862b051e)) (q (w 0x24b202cc56b0f62 0x6444f541f7809e 0x2c410981f703aa 0x1a04128805904aa) (w 0x1b54480885d0df2 0x59c16b82dd09c6 0x70c3e980d30ef6 0x187431987da83ab)))) (q (q (q (w 0x1be402c81d50f9e 0x944109890110ba 0xb7427186d50d02 0x34c3bd816705ae) (w 0x7220fbc1c30fa6 0x6440e781eb0562 0x1f3c30e87db03ee 0x1be4128805903aa)) (q (w 0x1b5442e89010d02 0x34c3bd816709c6 0x70c3e982dd05ae 0x22ec561897e80b3) (w 0x1445cb871481a7 0x1a8413382d906e6 0x1dec0b384e30da6 0x70c3e982d705ba))) (q (q (w 0x73e21a80588323 0x16602c82671169 0xe0c0288b5d0e29 0xb6416b836d06e6) (w 0xd45ba818480a3 0x1443e581b10682 0x1f6c3e7855104e2 0x1894011861f0c56)) (q (w 0x59c27186d30d42 0x73c3d880590ef6 0x70c3e982dd05ae 0x9940da80358ad6) (w 0x64a028c0350faa 0x157409480a50a32 0x1f2c2b780cd04ee 0x251412880ed0322))))) (q (q (q (q (w 0x4b43ed82130f9e 0x1a0430d80430c4e 0x59c31084e30daa 0x131c028877b04ca) (w 0x70c3e980350faa 0x1f6201ac2dd05ae 0x8843e980518d66 0x16616e82d7049a)) (q (w 0x29616e82d7133d 0x3361c182c70fa1 0x1f542b980a50fa5 0x3b634e89fb0c36) (w 0x4a62ba861b0fa9 0x4dc088861d0f9d 0x4a43e58373009e 0x3b616c82d701da))) (q (q (w 0x3b607680c70fb5 0x9d43608ad30d11 0x87c3e783410436 0x186c30c861d0faa) (w 0x4a607680c70fb6 0x14f434483610335 0xd040b981ab1622 0x2943ea87d30462)) (q (w 0x1f3c35888790c36 0xb5c216861d080e 0x4b63ed803505b6 0x38c62a815f0e65) (w 0x18740b386810f9e 0xa5402c87d30daa 0x1f6409687d10c96 0x3b401a87d7042e)))) (q (q (q (w 0x4a43e680c70fb6 0x1dec06387db0c32 0x13c06987328253 0x1a845608373038a) (w 0x85c02c87d90da6 0x3b432582d905ae 0x1f5c09487cb0f9a 0x1f6c30c877b006a)) (q (w 0x18641494059818e 0x16407680c70fb6 0x18ac3e740598ef6 0xdb406687da81a7) (w 0x1b4c350861f10a6 0x1fc11887d3014a 0x93c16c82d701a6 0x1ec401a87d70ef6))) (q (q (w 0x189402c82650faa 0x7ea076c0590f62 0x2dcc3e8412980b2 0xb5c2038427085a) (w 0xdb2096c7cd05b6 0x1ac44638853019a 0x1f643ed87cf025a 0x3b4011861f0c56)) (q (w 0xd43eb82d905ae 0x852066c0590f62 0x18ac3e987cf0462 0x99409480a50faa) (w 0x1f2c02c87b10ef6 0x3b63588879019a 0x1f3c24583410595 0x1ec430f862b0fb6)))))) (q (q (q (q (q (w 0x1f5409480cd0f96 0x8fa0afc05904ca 0x25fc05b873301fe 0x1ec4076815f0f9a) (w 0x3fe06687cb00b2 0x5d20afc0590045 0x5e20b9c2db05ae 0x15d4126823101b2)) (q (w 0xd0407780f281b3 0x1c543e7805d0436 0x187c1c9862b0fb6 0x1f4c052885d0dc2) (w 0x1f640b987cd01b2 0x4a407687d502be 0x1f5c3bd824f04ca 0x1f2c02c87b1006a))) (q (q (w 0x16607f87d1019a 0x34c09d82970d11 0x314407586e90f62 0x164127821f00d6) (w 0x6cc00f877c814b 0x1f540d186d9012e 0x1f3c31587b10c4e 0x164035857d049e)) (q (w 0x21e408c8050812f 0xd5430d86b10fb6 0x2c400187d5098e 0xb7416b890f0262) (w 0x1f3401a87d70fa6 0x25c02c806b014a 0x1acc48d812c80a3 0x8c30f87d90fb6)))) (q (q (q (w 0xd43eb82dd05ae 0x3f402840a58f62 0xd040f24051812e 0x7ec02c80310176) (w 0x11a028c05104be 0x1f4457a848b0166 0x87c10d86a110a6 0x1f6c35980a50da6)) (q (w 0x18ac30f87d90f9e 0x1ec4312826f0046 0x1f4c16e82d905ae 0x1443e580350fae) (w 0x1a402c403598a2 0x18943d886190fb6 0x16401a857b03d2 0xd40008796806b))) (q (q (w 0x11e05c8596806b 0x235a028cc510569 0x58202cc0cf0192 0x55c00d40698376) (w 0xcc23481a48037 0x1141d9806e8067 0x25e0b18aea808b 0x1d8a052c0b109e1)) (q (w 0x2e60a081450d06 0x302064c42d0965 0x17dc3354097812e 0x892060c24b0216) (w 0x30400282331502 0x336004810b0496 0x894263828d0ed5 0x140608233019a))))) (q (q (q (q (w 0x306125810b0012 0x1400488e11275 0x30424c84f7000b 0x38a066c63d0183) (w 0x14a43e140cf82ce 0x181c11740cd819a 0x36625288d081a7 0x1f2071c03505bd)) (q (w 0x44584035806a 0x3ae2bb81f480fb 0xa2200ac0151241 0x5740df40ed8002) (w 0x6e2bb801a81df 0x21206ec5e901b9 0x15640f840098012 0x2ec4385829103de))) (q (q (w 0x2165558187058a 0x534032853106f9 0x134091814f0996 0x864007404d9456) (w 0x1fac136873481e7 0x48e02d859e81ff 0x4a616082bd0cd1 0x4b63a181150389)) (q (w 0x532083c1070249 0x314423c807f0082 0x407e896302de 0xe7c092c9790436) (w 0x89c09280148263 0x1f407a822301ee 0x2aac06382c501ca 0x31e10f813112de)))) (q (q (q (w 0x2aac07ac0f701c9 0x31c028807501ef 0x205c4b1856880eb 0x28ac4b7805d0852) (w 0x3c0d689a2818f 0x25bc51580c7001f 0x4203ac075027a 0xa2c01140c784b6)) (q (w 0x25bc515800e8263 0x4c446d8136801f 0x4f4007805d102e 0x3ec053400f80ea) (w 0x2ec43c4816106ba 0x1d40988075160a 0x4e451981ac8263 0x10ec09784208277))) (q (q (w 0x70407784010482 0x17a4094866905a6 0x25d2077c96f1762 0x9c0778abb010a) (w 0x4c4007813b0176 0x8a007c13d00ea 0x3c092822d09ee 0x1d40008bb112de)) (q (w 0x3c0e980ba801f 0xb0401e800880eb 0x256c211873d01e6 0x87c0e5813b12de) (w 0x2160078bb100ea 0x3be515806701e5 0xb4408d80d90339 0x3cc0d6812b026a)))))))) (q (q (q (q (q (q (w 0x37c0578a6b0096 0x9c5d880850876 0x4ec07781d300ea 0x21600781cb12de) (w 0x9c04280f70339 0x72c09d807501de 0x3e00781d312de 0x1e401b81090011)) (q (w 0xb145558135026e 0x3ec07e817e806f 0xdc4e64075801e 0xfc053800f00ea) (w 0x1d409a813700f2 0x6600c800f801e 0x294c25e84390451 0x18c02081050976))) (q (q (w 0xb8400780f9026e 0x77c16288d2806f 0x110405981b70106 0x186402c4041839a) (w 0x123400a8319083e 0x4c24d81770072 0x9402084bb097e 0x64007803712de)) (q (w 0xfc14e8008802b 0x13cc01282d100da 0x3c57080fb055e 0x2600a8019039a) (w 0x3943ba861b1855 0x5240aa81510a86 0xd841ab86d1029a 0x10fc22080b30406)))) (q (q (q (w 0x562f18bd512de 0x12ec00980510071 0x440078025002a 0x1bd412f40098012) (w 0xa4003400f977e 0x9a003c0c503ae 0x3a2009c06d02b2 0xa4c45d8377094a)) (q (w 0x1fa00ac009043e 0x9c00981110996 0x22ec01e8001002a 0x5614980091172) (w 0x2aaa00cc1dd16d1 0xb2c081402583ae 0x940368ab906ea 0xa4c00a88e70032))) (q (q (w 0x22e445d803d043e 0x18cc0cf40158012 0x660008149045a 0x3422f82811541) (w 0x223400c400d812a 0x6645c88bb007a 0x3400c802500d9 0x22e445d803d0186)) (q (w 0x372014c8e70033 0x128c169815b0ece 0x55c1618945094a 0x22e4014801904fa) (w 0x5400487850186 0x241c29f8c328053 0x1e1400a802918a2 0x76c2b440158012))))) (q (q (q (q (w 0x5343a9822b0c4a 0x205c03d871f001a 0x30c0008785002a 0x2445c88bb007a) (w 0x76c30e8a78802b 0x53446b814b02a2 0x22e4006c03d001a 0x1e2406188bb102e)) (q (w 0x2cec073804a8053 0x74056881102ae 0x22e401e80290026 0x108c03280c31346) (w 0xb42009c21f1176 0x4c00381d7022e 0x3445d40079172 0x5400380c31172))) (q (q (w 0x12240a9400d8012 0x22ec01e8007001a 0x1e00480151172 0x1e00387870011) (w 0x1a004c94d031d 0x44a003c01500a2 0x1403e400d817a 0x2244229807c800b)) (q (w 0xd4400840138086 0x1ac0018138802b 0x4e14580128007 0x4e0098c510f81) (w 0x41a00ec2670059 0xa601181030062 0xa4072861d1081 0x2443bf402d8026)))) (q (q (q (w 0xa4016880901ca 0x125c02a40138026 0x4c01881030136 0xa60718a888027) (w 0x6e00081f30035 0xd72016c201008d 0x2ac57582070a1a 0xde2a880530476)) (q (w 0x26d4321823d0cd9 0x3540e884730aa2 0x264c04380470156 0xe62a882710ad6) (w 0x1b8437280350a91 0x3c43d9403d885a 0x2efc0dc81c8807f 0x26aa020c66d1362))) (q (q (w 0x111a023c5511532 0xad401f838b006e 0x14fc41040378062 0x12e29f8756807f) (w 0x11a028c2c500e1 0x1c401681c7041a 0x9c42b581ff1636 0x1e1c005402d8aa2)) (q (w 0x11e162810d0f12 0x27c0e2405391a6 0x154024405984da 0x1c4a024c0010942) (w 0x1563df87b30196 0x31c51381830311 0x17c0fe81e701d6 0x1d9202fc575039a)))))) (q (q (q (q (w 0xd4450f841b017e 0x18e1b5801111d6 0x268c033841b1351 0x85404c814d111a) (w 0xd0455c8063039a 0x18e3af84630002 0x63412282ad0099 0xb14028860701ee)) (q (w 0xebc08f80211556 0x4e403e89710766 0x1ac1a8801b00c2 0x8840fc85750002) (w 0x28c03e404d9572 0x1d92028c27f0232 0x10a032c35100c2 0x2032002c063000a))) (q (q (w 0x6a4090887b00a6 0x23c38f805f00ba 0x9a414981810c96 0x2ec448857503d2) (w 0x134226801080a7 0x9a4280805309da 0xa4c0c0842d03d2 0x5fc05d88910aea)) (q (w 0x2d7202ec005011e 0x2b8c3ee405f874a 0x1041068b0b00e6 0x191c4a2805f009a) (w 0x22442ba864b00ba 0x234a026c0050176 0x4ca026c04d000a 0x7fc16a8a27035e)))) (q (q (q (w 0x4e202ec70b0572 0x1ac03281ff075e 0x4526405f8002 0x1d0a026c04d000a) (w 0x19e06086a90766 0x4402a80190301 0x1e14619853f0f02 0x139415580d108b6)) (q (w 0x17d431283110932 0xad43a0804d0046 0x15ac4a2805c8033 0x97c00c82b500ab) (w 0x240ae81a88033 0x1764d2889e8013 0x1ba036c3b30d6d 0x116a038c1350742))) (q (q (w 0x10242d08685008a 0x11631280710162 0x258419789bf0b0d 0x1bc027805706de) (w 0x6f2027c1350272 0x1e1405f820900de 0x1a14133845b05aa 0xefc2d385a104a6)) (q (w 0x2402780b10812 0x195c43080450022 0x1aec340893d11ee 0x12dc36186b90d7a) (w 0x126427282c9006e 0x15cc43985f50c4a 0x13400c83350302 0x9856a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,14161666223),(2,14698537146),(3,1761313),(4,4868360204402791440532820583702560),(5,981886985429156008),(6,8486470661086244921458),(7,626470506329841680349968801907),(8,1425454),(9,1917034),(10,13892739118),(11,12214255649),(12,71032878413541949238075424),(13,129208052736173),(14,1693488162481840216),(17,2039994),(18,139099764891783),(19,995415378846400626),(20,155185875094005305429377127048888541528096),(21,129204831510582),(22,626470506330012841877102256242),(23,1523827),(24,1917043),(25,2292167330180540375683442506514464),(26,562165912425303196434723922727003249827874),(28,5132046387855280674658694383124594),(29,986406528108871734),(30,61313095759425771401746392055907213346),(31,8486313018058131841126),(32,9335137998015013798062),(33,1917106),(35,1139530564975665297),(36,139104865755250),(37,7600869302520073363534),(38,123159195369504),(40,1139547610090520690),(41,76472601803388819843383351),(42,9335137998015013798003),(44,36573843362474464784080921),(46,130857656139915),(47,8892402629447371055279),(48,1058472368484507787),(49,129207314800826),(50,8671005656369453195398),(51,8855423539915508285464),(52,103915929821352),(54,9150373274617165987960),(57,626471413245788028474882375852),(59,1071950180943773742),(62,12483715218),(63,8338914727845095194738),(64,34156139369260888915304480),(68,15704932439),(70,9297996775049080684678),(71,14631256184),(73,9298244511515452842153),(75,76473450493254742402875598),(80,138550948528144),(82,542278793643164370757634154528),(84,14362001441),(90,138552291049550),(92,1612415116274950179),(93,1785971),(100,12987052816778589241376),(101,34155954825249060334985233),(102,16107331696),(103,93696215596118192817561625),(104,299615645461932311582196629529),(105,5010314784475261925404970503569522),(118,136352059785368),(122,1139547059932045464),(123,139104865714328),(127,9150512885651294593079),(128,1139542662825025650),(138,8855473096552094556231),(142,76171182144862932320731270),(145,130853629116561),(150,6937178365188563638535128731017271),(153,8781460923787441963176),(159,80273610948643),(161,35365286486746860660088850),(163,1071955679240380558),(164,94018043199622),(168,92918531571846),(169,95117554827398),(173,9076793497994342793366),(180,102266796138550),(182,138550948839478),(183,1794183),(184,16510705710),(189,113643491678320666228826199),(190,1071983166896627857),(191,123159933567072),(192,1753174),(197,138550948593688),(202,1080987069696835665),(203,846820506821127387566534443087),(204,4868347825001918953402195382108247),(208,138553901662310),(211,5030646715005842689735984971661426),(219,1843419),(226,12618117929805699014681),(236,819754099772031030),(240,255044967790932804960025493521),(241,16175128690),(246,76473745650164368942637170),(252,15772475506),(258,16174620825),(262,135806129561714),(267,16712056946),(269,120410953375858),(270,9298194954326089850951),(271,16577650802),(273,139104664068210),(275,1108019662846050418),(277,837769598330101906),(283,135804921471090),(293,120410684416114),(299,9150697576126098096243),(308,126458468450406),(328,1139547610761625714),(329,15973671026),(330,15503843442),(346,16912957555),(348,626472622171607639805522198643),(349,1139547060267548787),(357,990912328974811250),(374,74961665921321318558793817),(377,16443211957),(390,9076834030390989144217),(393,139104060145845),(464,11745280135),(471,1071953480082710663),(473,11745304711),(546,5030631862445970944682165109637176),(550,34155991763778151293124625),(553,14698094739),(563,131407546204387),(580,1253523),(603,12987016787981637378080),(630,119859250855952),(671,11745435801),(677,1085493966248730794),(679,36574286156395326617550880),(706,932356186829086862),(766,15200662114420969373776),(803,131956026589296),(808,3547417),(812,2810167),(821,138554572750960),(832,3547447),(834,13872496542762075086873),(852,1080944184179867760),(890,1139543212648358057),(901,16980582641),(911,16979959953),(928,123157785501792),(931,1117015867252736089),(937,837749804301860922),(939,927840490828922958),(944,8264952085322104832046),(960,11342651537),(962,16980025497),(966,1507509),(1006,139103456174248),(1009,8486430115490425069607),(1030,119859250921496),(1033,1008905284121591904),(1040,1035926881885814886),(1070,3383655),(1071,9150621011627119288416),(1072,3449209),(1085,4464580488031405129753),(1094,13892788359),(1096,15705260218),(1100,119860593377358),(1108,16912957547),(1127,128655344189494),(1129,16913219770),(1131,1134987379708313724),(1139,16980345005),(1147,3383639),(1149,14698029195),(1157,9150593984536427307062),(1186,16980517037),(1212,14698602643),(1229,128657558978707),(1238,611615225895481759578772078736),(1254,138553499009120),(1261,11208343687),(1294,1794198),(1299,1482928),(1301,1695883),(1307,10268844167),(1318,119859251167286),(1348,29319698144468883111936022),(1365,2072760),(1373,16711549097),(1376,3514711),(1386,29319845722928921377816598),(1389,16510755051),(1394,135805860970665),(1404,1228939),(1408,16175145129),(1409,132507124990121),(1413,1139544862318485692),(1427,1008923974476701785),(1436,1657421977235554384),(1437,1080965077316993168),(1438,120407731691654),(1486,8855364996965891448886),(1500,139104597401773),(1527,14698274955),(1528,138555109621880),(1536,124806650757288),(1567,12617900177),(1573,11745312913),(1576,187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404417 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1d0201bc2811555 0xbcc58540098012 0x1bd402a87dd1802 0x6400482b5128a) (w 0x152a004c0310176 0x1a416940198002 0x1160ff8019144e 0x83410587dd1615)) (q (w 0x15629f8760809f 0x69c11180c301d9 0xb2c113849302b6 0x25e4149853500fa) (w 0x410f807f0436 0x12e3c2804a80af 0x21ec22281650245 0x15dc025873501fe))) (q (q (w 0x1fac3f285010036 0x1e143ab404b8fce 0x1c5c39a871f0f02 0x443f1844d10f6) (w 0x15c0c0842d0096 0x1f9c3f580b50a02 0x1a600088990fca 0x1be216803502f5)) (q (w 0x50a01fc785007d 0xfac06d82530116 0x65c05b868504da 0x1bc01f80718e7e) (w 0x23dc42e88610172 0x1ae435d86510d02 0x10b400084b70d86 0x784091872280eb)))) (q (q (q (w 0x1aa405b83a1003e 0x1d4066883300ce 0x4030801b0aee 0x29203ac42d08c6) (w 0x2cea03ccaf9021e 0x208438f8bb9003a 0x1c42168785006e 0x217443080b900de)) (q (w 0x1aec328868111ee 0x425b86c30d72 0x7603a842d08c6 0x1d0c35a8681019d) (w 0x23ec3548a37025a 0x20cc08a8029032a 0x7406687c30ed2 0x60421680750022))) (q (q (w 0x134004806900ae 0x2c0128150803b 0x3406188e715f2 0xd2006c785004e) (w 0x17f42a780330eba 0x340c0842d05ea 0xe2428080d1101a 0x1a400e864704d2)) (q (w 0x1b2006c04d0012 0x1e04176401d80c2 0x4406587270e3e 0x1d1c3c28453003a) (w 0x15c0c082f50052 0x1dbc422808f0712 0x400687c7106e 0x36026800900d2))))) (q (q (q (q (w 0x9610f821b0619 0x1ae431787730069 0x10b406480810a9e 0x3440c580250302) (w 0x68423183890a02 0x344698bf10cd6 0x36004804d00d2 0x204a012c1cd00a9)) (q (w 0x940cc871f0f02 0x162012c0010f0a 0xbd4012873b164e 0x217c30f80570302) (w 0x273440a87e1103a 0x343dc881902fe 0x2aea006c009009a 0x119c14887dd03da))) (q (q (w 0x8c006402780a2 0x102006c00903f2 0xb60168039009e 0x8345858b030fb9) (w 0x15ac2a8802d012e 0x2dc544402d95b6 0x814572818b0706 0xd61a380788067)) (q (w 0x114c01bc16f0119 0x33c32c81c48073 0x4401a80390316 0x8742168033008a) (w 0x85c0f181a117e2 0x2b6c10f81810ad6 0x134004800d005a 0x24006802d139a)))) (q (q (q (w 0x3401688d3009a 0x10a004c009009a 0x24026899b00fa 0xaa004c0091122) (w 0x40b4400d8002 0x9c10b402b8012 0x60417a80291216 0x1e7c3a787950076)) (q (w 0x452680010f4a 0x2e7401581f902da 0x2402687990f3e 0xc4c0ec40278002) (w 0x3415c800f0fba 0x1c2c4a28551005a 0x134013816d0002 0x2446780010012))) (q (q (w 0x1e1415d40098002 0x2aac25080f4801b 0x140443d400d801a 0x360068048801f) (w 0x15dc5f783b30239 0x42013c4530022 0x18c469402983fa 0xce2bb80108057)) (q (w 0x4201ac16b0021 0x16c008403983fe 0x10e03580108077 0x42024c1cd0421) (w 0x4cc008404d8766 0x1460a38010809f 0x4202ac3af0021 0x73402040578b0a)))))) (q (q (q (q (q (w 0x16661f80108083 0x4202dcc4b0021 0x5f400840698a7e 0x1b60e6807280d7) (w 0x42030c0610021 0xc008401b8036 0x12e02580108007 0x4200cc0190021)) (q (w 0x48c008401d803a 0x196032801080df 0x42033c0670021 0x114008405f80be) (w 0x4601f8010808b 0x34a01fc0070151 0x192c03e878d04ae 0x14ec15e80070002))) (q (q (w 0x8403b805100ae 0x4e4446801f00aa 0x10c00a800300ca 0xe2ba80090002) (w 0x5440a9804905a5 0x22342448a2b058a 0x14c0b3887b101a 0x191c46982690a02)) (q (w 0x2401f8063011e 0xafc02740038006 0x1640148b3d006a 0x16200ac05b00de) (w 0xf459c401f858a 0x19c09f8501009e 0x1a40268785004a 0x18b406b8453003a)))) (q (q (q (w 0x654231800100c2 0x56019801b002a 0x4200ec49701ed 0x6c01f801d002a) (w 0x1c000817104ae 0x1a43c2800a8023 0x5fc276813d101a 0x6c0258011003e)) (q (w 0x2e0018009007e 0x11d4058847b15a9 0x46125810b026a 0x125c16280e1024d) (w 0x7407e8aab143a 0x191c007880c802b 0x13b200dc167011e 0x11c44c86470196))) (q (q (w 0x9a4004803f0036 0x2e001800b002a 0x1bc01d89db0239 0x1d4a00ac03300d6) (w 0x114c51b88d70c3e 0x3c0c5401b91f6 0x59c00d8bf10cd6 0x2401f88fb002a)) (q (w 0x4f4050400f8016 0x5601389cd0316 0x19ac05a80cb0141 0x2401f800f002a) (w 0x2c0d0800b0006 0x1f72001c00b11a6 0x834585806d1602 0x95c016805f0082))))) (q (q (q (q (w 0x1c000894515b6 0x2e001856b0012 0x2740a4400f8056 0x5bc299813508f2) (w 0x24c03789ad01fa 0x6402282d50306 0x15ac000803900c2 0x10b44e6401595b6)) (q (w 0x2b0410e8bf10816 0x287405882550cfe 0xfc10782d504ce 0x81401b40198012) (w 0x4f41c580110316 0x2fc405a80a1085a 0x11e2008c03f043a 0xd1c087805d046e))) (q (q (w 0x59c00c89cd0022 0x456d8257002a 0xc2b58009000e 0x2c469800f0016) (w 0xe011800b0342 0x144cd807d0111 0x22440018009007e 0xbc0fc40038006)) (q (w 0x1e01880058006 0xfc4cd822b0111 0x40400082950012 0x1c002800303c6) (w 0x4c45480051122 0x5c0044003800a 0x34000c0010006 0xc0db88d28007)))) (w 0x62880230002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h55 h59 h61 h78 h79 h96 h97 h111 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s2404417 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4123,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1218,(R u98 Z2161 98),(R (R Z3093 u59 59) u64 64)⟩,⟨(R Z403 u80 80),(R u96 Z1437 96),Z2332,Z3579⟩,⟨(R u78 Z651 78),Z1781,Z2652,Z3863⟩,⟨(R u82 Z997 82),(R Z2010 u111 111),Z2859,Z4024⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1268,(R Z2219 u111 111),(R u63 (R u61 Z3135 61) 63)⟩,⟨(R u65 Z450 65),(R (R Z1496 u95 95) u125 125),(R u78 Z2371 78),Z3686⟩,⟨(R u78 Z716 78),(R u98 Z1836 98),Z2699,Z3913⟩,⟨Z1063,Z2045,(R u61 Z2918 61),Z4042⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4161,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1323 82),Z2255,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u79 Z544 79),(R u96 (R u78 Z1540 78) 96),Z2488,Z3763⟩,⟨(R u18 (R u1 Z833 1) 18),Z1892,(R Z2750 u125 125),Z3935⟩,⟨(R u82 Z1114 82),Z2065,(R Z2964 u125 125),Z4060⟩⟩,⟨⟨(R u79 Z340 79),(R Z1390 u95 95),Z2275,Z3439⟩,⟨Z594,(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨(R u82 Z914 82),(R u98 Z1943 98),Z2795,Z4000⟩,⟨(R Z1176 u95 95),(R Z2114 u97 97),Z3016,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4128,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1225 96),(R (R Z2193 u47 47) u59 59),Z3111⟩,⟨(R u1 Z414 1),Z1444,Z2357,Z3613⟩,⟨(R u79 Z656 79),Z1792,Z2678,Z3875⟩,⟨(R u82 Z1008 82),Z2019,(R (R Z2884 u55 55) u64 64),Z4028⟩⟩,⟨⟨⟨Z175,Z4148,Z175,Z175⟩,Z1280,Z2224,(R u63 (R u61 Z3139 61) 63)⟩,⟨(R u78 Z491 78),(R (R Z1526 u14 14) u32 32),Z2435,Z3704⟩,⟨(R (R u78 Z721 78) u80 80),(R u98 Z1840 98),(R u61 Z2717 61),Z3917⟩,⟨Z1070,Z2052,Z2940,Z4046⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4165,(R u78 Z275 78),(R u78 Z275 78)⟩,(R u82 Z1331 82),Z2261,(R u127 Z3257 127)⟩,⟨(R u79 Z551 79),(R u78 Z1546 78),(R Z2538 u97 97),Z3773⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1900 u97 97),Z2755,Z3939⟩,⟨(R u82 Z1121 82),Z2089,Z2978,Z4064⟩⟩,⟨⟨Z345,Z1398,(R u61 Z2293 61),Z3536⟩,⟨(R Z612 u80 80),(R u98 Z1739 98),Z2626,Z3830⟩,⟨Z948,(R u98 Z1950 98),Z2805,Z4009⟩,⟨(R Z1181 u95 95),(R u34 Z2122 34),(R u127 Z3050 127),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4132,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1231,Z2199,(R Z3119 u128 128)⟩,⟨Z429,(R u61 Z1467 61),(R u78 Z2362 78),Z3637⟩,⟨(R u79 Z660 79),(R Z1798 u97 97),Z2682,Z3901⟩,⟨Z1023,Z2028,Z2901,Z4032⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4153,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1288,Z2233,(R u61 Z3185 61)⟩,⟨Z512,(R u96 Z1530 96),(R (R Z2459 u47 47) u64 64),Z3721⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1854,Z2732,Z3924⟩,⟨Z1076,Z2056,Z2947,Z4051⟩⟩,⟨⟨Z310,(R (R Z1363 u31 31) u59 59),Z2267,Z3327⟩,⟨(R u79 Z557 79),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u34 (R u18 Z2561 18) 34),Z3789⟩,⟨(R u82 Z901 82),(R u34 Z1910 34),Z2781,Z3984⟩,⟨(R (R Z1153 u31 31) u55 55),Z2097,Z2995,Z4085⟩⟩,⟨⟨Z380,Z1424,Z2320,Z3542⟩,⟨(R Z616 u80 80),Z1746,Z2639,Z3847⟩,⟨Z952,(R (R Z1983 u47 47) u55 55),(R u127 Z2841 127),Z4014⟩,⟨Z1192,(R u98 Z2145 98),(R u127 Z3057 127),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4137,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1260,Z2212,(R u63 (R u61 Z3125 61) 63)⟩,⟨(R u65 Z443 65),Z1481,Z2367,Z3670⟩,⟨(R u78 Z704 78),(R u98 Z1826 98),Z2692,Z3907⟩,⟨Z1051,Z2041,(R Z2910 u128 128),Z4038⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4157,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1306 18),Z2250,Z3222⟩,⟨(R Z534 u15 15),Z1535,(R (R Z2482 u111 111) u128 128),Z3758⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1880,Z2742,Z3930⟩,⟨(R u82 Z1103 82),Z2061,(R Z2959 u125 125),Z4056⟩⟩,⟨⟨Z333,Z1370,Z2271,Z3337⟩,⟨Z571,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98),Z3813⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),Z2788,Z3995⟩,⟨Z1161,Z2106,Z3004,Z4099⟩⟩,⟨⟨Z395,Z1429,(R (R Z2328 u111 111) u125 125),Z3574⟩,⟨(R u79 (R u78 Z646 78) 79),Z1777,Z2644,Z3858⟩,⟨Z964,(R Z2005 u111 111),(R u127 Z2849 127),Z4018⟩,⟨(R u96 Z1213 96),(R u98 Z2154 98),Z3068,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 Z1222 96),(R u98 Z2163 98),(R (R Z3094 u59 59) u64 64)⟩,⟨(R Z404 u80 80),(R u96 Z1438 96),Z2341,Z3591⟩,⟨(R u78 Z652 78),Z1782,Z2653,Z3864⟩,⟨(R u82 Z998 82),Z2011,(R (R Z2880 u55 55) u64 64),Z4025⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1273,(R Z2221 u111 111),(R u63 (R u61 Z3136 61) 63)⟩,⟨(R u65 Z452 65),(R (R Z1497 u95 95) u125 125),(R u78 Z2374 78),Z3688⟩,⟨(R (R u78 Z718 78) u80 80),(R u98 Z1837 98),Z2700,Z3914⟩,⟨Z1064,Z2046,(R u61 Z2919 61),Z4043⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4162,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1325 82),Z2257,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u79 Z545 79),(R u96 Z1541 96),Z2513,Z3764⟩,⟨(R u18 (R u1 Z838 1) 18),Z1893,(R Z2751 u125 125),Z3936⟩,⟨(R u82 Z1115 82),Z2068,Z2965,Z4061⟩⟩,⟨⟨(R u79 Z341 79),(R Z1392 u95 95),Z2276,Z3493⟩,⟨Z595,(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3827⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1944 98),Z2799,Z4005⟩,⟨(R Z1177 u95 95),(R Z2115 u97 97),Z3017,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4129,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1226 96),(R (R Z2195 u47 47) u59 59),Z3113⟩,⟨(R u1 Z415 1),Z1447,Z2358,Z3620⟩,⟨(R u79 Z657 79),(R Z1794 u97 97),Z2679,Z3881⟩,⟨(R u82 Z1009 82),Z2020,Z2888,Z4029⟩⟩,⟨⟨⟨Z184,Z4150,Z184,Z184⟩,Z1282,Z2228,(R u63 (R u61 Z3140 61) 63)⟩,⟨(R u78 Z497 78),(R u96 Z1527 96),Z2448,Z3706⟩,⟨(R u78 Z722 78),(R u98 Z1841 98),Z2727,Z3921⟩,⟨Z1071,Z2053,Z2941,Z4047⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4166,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u82 Z1332 82),Z2262,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128)⟩,⟨Z554,(R u96 Z1643 96),(R Z2539 u97 97),Z3774⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1901 u97 97),Z2767,Z3981⟩,⟨Z1126,Z2091,Z2990,Z4079⟩⟩,⟨⟨(R u79 Z346 79),Z1403,Z2307,Z3538⟩,⟨(R Z613 u80 80),(R u98 Z1740 98),Z2627,Z3831⟩,⟨Z949,Z1958,(R u127 Z2834 127),Z4010⟩,⟨Z1182,(R u34 Z2125 34),(R u127 Z3051 127),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4134,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,Z2200,(R Z3120 u128 128)⟩,⟨(R u65 Z434 65),(R Z1468 u31 31),Z2363,Z3639⟩,⟨Z663,Z1799,Z2683,Z3902⟩,⟨Z1025,Z2031,(R Z2906 u128 128),Z4033⟩⟩,⟨⟨⟨Z194,Z4154,Z194,Z194⟩,(R u18 Z1290 18),Z2235,(R Z3203 u64 64)⟩,⟨Z516,(R u78 Z1532 78),(R (R Z2460 u47 47) u64 64),Z3722⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1866,Z2736,Z3926⟩,⟨(R u18 Z1087 18),Z2058,Z2948,Z4053⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1364 u31 31) u59 59),Z2268,Z3328⟩,⟨Z558,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u98 (R u82 Z2577 82) 98),Z3791⟩,⟨(R u82 Z902 82),(R u34 Z1916 34),Z2782,Z3986⟩,⟨(R (R Z1154 u31 31) u55 55),Z2100,Z2997,Z4091⟩⟩,⟨⟨Z382,(R u96 Z1425 96),(R (R Z2323 u111 111) u125 125),Z3543⟩,⟨(R Z617 u80 80),Z1752,Z2641,Z3848⟩,⟨Z960,(R (R Z1984 u47 47) u55 55),(R u127 Z2843 127),Z4015⟩,⟨(R u96 Z1210 96),(R u98 Z2148 98),(R u127 Z3061 127),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4138,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1262,Z2216,(R u63 (R u61 Z3126 61) 63)⟩,⟨(R u65 Z446 65),Z1490,(R u78 Z2368 78),Z3680⟩,⟨(R u78 Z705 78),(R u98 Z1827 98),Z2693,Z3908⟩,⟨Z1053,Z2042,(R Z2911 u128 128),Z4039⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4158,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1308 18),Z2252,Z3223⟩,⟨(R u79 Z539 79),(R u78 Z1536 78),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3760⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1881,Z2745,Z3931⟩,⟨(R u82 Z1107 82),Z2062,(R Z2960 u125 125),Z4057⟩⟩,⟨⟨(R u79 Z334 79),Z1381,Z2272,Z3339⟩,⟨Z588,(R u34 (R u1 Z1668 1) 34),Z2594,Z3816⟩,⟨(R u82 Z909 82),(R u98 Z1937 98),Z2789,Z3996⟩,⟨Z1162,Z2109,Z3010,Z4101⟩⟩,⟨⟨(R Z400 u80 80),(R u96 Z1432 96),Z2329,Z3575⟩,⟨(R u79 (R u78 Z647 78) 79),Z1778,Z2645,Z3860⟩,⟨Z966,(R Z2006 u111 111),(R u127 Z2850 127),Z4020⟩,⟨Z1215,(R u98 Z2157 98),Z3071,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1223 96),Z2170,(R (R Z3096 u59 59) u64 64)⟩,⟨(R Z405 u80 80),(R u96 Z1439 96),Z2343,Z3596⟩,⟨(R u78 Z653 78),Z1789,Z2654,Z3866⟩,⟨(R u82 Z1000 82),Z2014,(R (R Z2881 u55 55) u64 64),Z4026⟩⟩,⟨⟨⟨Z172,Z4144,Z172,Z172⟩,Z1274,(R Z2222 u111 111),(R u63 (R u61 Z3137 61) 63)⟩,⟨(R u78 Z486 78),(R (R Z1499 u95 95) u125 125),(R u78 Z2375 78),Z3697⟩,⟨(R (R u78 Z719 78) u80 80),(R u98 Z1838 98),(R u61 Z2705 61),Z3915⟩,⟨Z1065,Z2047,Z2922,Z4044⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4163,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1328 82),Z2258,(R Z3228 u125 125)⟩,⟨Z547,(R u96 (R u78 Z1542 78) 96),Z2525,Z3765⟩,⟨(R u18 (R u1 Z840 1) 18),Z1894,(R Z2752 u125 125),Z3937⟩,⟨(R u82 Z1119 82),Z2077,Z2966,Z4062⟩⟩,⟨⟨(R u79 Z343 79),(R Z1393 u95 95),(R u61 Z2282 61),Z3495⟩,⟨Z605,(R u98 Z1736 98),Z2621,Z3828⟩,⟨Z917,(R u98 Z1948 98),Z2802,Z4006⟩,⟨(R Z1179 u95 95),(R Z2116 u97 97),(R u127 Z3045 127),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1227,(R (R Z2196 u47 47) u59 59),Z3117⟩,⟨(R u1 Z417 1),(R u61 Z1454 61),(R u78 Z2359 78),Z3632⟩,⟨(R u79 Z658 79),(R Z1795 u97 97),Z2680,Z3899⟩,⟨(R u82 Z1010 82),Z2021,Z2889,Z4030⟩⟩,⟨⟨⟨Z185,Z4151,Z185,Z185⟩,Z1285,Z2229,Z3177⟩,⟨(R u78 Z498 78),(R u96 Z1528 96),(R (R Z2456 u47 47) u64 64),Z3716⟩,⟨(R (R u78 Z723 78) u80 80),Z1850,Z2729,Z3922⟩,⟨Z1072,Z2054,Z2942,Z4048⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4167,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1334 82),Z2265,Z3317⟩,⟨(R u79 Z555 79),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1903 u97 97),Z2768,Z3982⟩,⟨Z1129,Z2093,Z2992,Z4081⟩⟩,⟨⟨Z349,Z1404,Z2309,Z3539⟩,⟨(R Z614 u80 80),(R u98 Z1742 98),Z2632,Z3832⟩,⟨Z950,(R (R Z1979 u47 47) u55 55),(R u127 Z2837 127),Z4012⟩,⟨Z1185,(R u34 Z2128 34),(R u127 Z3055 127),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4135,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1236,Z2205,(R Z3122 u128 128)⟩,⟨(R u65 Z437 65),Z1478,(R u78 Z2364 78),Z3661⟩,⟨Z664,(R u34 Z1803 34),Z2690,Z3904⟩,⟨Z1037,Z2039,(R Z2907 u128 128),Z4034⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1297 18),Z2240,Z3220⟩,⟨Z521,Z1533,(R Z2461 u64 64),Z3724⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1867,Z2738,Z3928⟩,⟨(R u18 Z1089 18),Z2059,Z2952,Z4054⟩⟩,⟨⟨Z330,(R (R Z1366 u31 31) u59 59),Z2269,Z3333⟩,⟨Z562,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u98 (R u82 Z2583 82) 98),Z3792⟩,⟨(R u82 Z903 82),(R u34 Z1922 34),Z2783,Z3991⟩,⟨(R (R Z1155 u31 31) u55 55),Z2102,Z2998,Z4093⟩⟩,⟨⟨Z385,(R u96 Z1426 96),(R (R Z2325 u111 111) u125 125),Z3560⟩,⟨Z618,Z1763,Z2642,Z3849⟩,⟨Z961,Z2000,(R u127 Z2846 127),Z4016⟩,⟨Z1211,(R u98 Z2151 98),(R u127 Z3062 127),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4139,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1264,(R Z2217 u111 111),(R u63 (R u61 Z3127 61) 63)⟩,⟨(R u65 Z447 65),(R Z1494 u95 95),Z2369,Z3683⟩,⟨(R u78 Z707 78),(R u98 Z1828 98),Z2696,Z3909⟩,⟨Z1057,Z2043,Z2912,Z4040⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4159,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1316 82),Z2253,(R (R Z3224 u125 125) u128 128)⟩,⟨Z542,(R u96 (R u78 Z1538 78) 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3761⟩,⟨Z795,Z1886,(R Z2747 u125 125),Z3933⟩,⟨(R u82 Z1109 82),Z2063,(R Z2961 u125 125),Z4058⟩⟩,⟨⟨(R u79 Z335 79),(R Z1388 u95 95),Z2273,Z3403⟩,⟨Z590,(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3817⟩,⟨(R u82 Z910 82),(R u98 Z1938 98),Z2793,Z3997⟩,⟨Z1165,(R Z2111 u97 97),Z3013,Z4103⟩⟩,⟨⟨(R Z401 u80 80),(R u96 Z1433 96),Z2330,Z3577⟩,⟨(R u79 (R u78 Z648 78) 79),Z1779,Z2646,Z3861⟩,⟨Z967,(R Z2008 u111 111),(R u127 Z2852 127),Z4022⟩,⟨(R u96 Z1216 96),(R u98 Z2158 98),Z3086,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4127,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1224,(R (R Z2191 u47 47) u59 59),Z3101⟩,⟨Z406,Z1440,Z2356,Z3602⟩,⟨(R u78 Z654 78),Z1790,Z2655,Z3874⟩,⟨(R u82 Z1007 82),Z2017,(R (R Z2883 u55 55) u64 64),Z4027⟩⟩,⟨⟨⟨Z174,Z4146,Z174,Z174⟩,Z1277,Z2223,(R u63 (R u61 Z3138 61) 63)⟩,⟨Z489,Z1500,Z2376,Z3703⟩,⟨(R (R u78 Z720 78) u80 80),(R u98 Z1839 98),(R u61 Z2708 61),Z3916⟩,⟨Z1069,Z2051,(R u61 Z2931 61),Z4045⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4164,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1329 82),Z2259,(R Z3229 u128 128)⟩,⟨(R u79 Z550 79),(R u78 Z1545 78),(R Z2537 u97 97),Z3771⟩,⟨(R u82 (R u65 Z859 65) 82),Z1898,Z2753,Z3938⟩,⟨(R u82 Z1120 82),Z2085,Z2977,Z4063⟩⟩,⟨⟨(R u79 Z344 79),Z1394,(R u61 Z2284 61),Z3496⟩,⟨Z607,(R u98 Z1737 98),Z2623,Z3829⟩,⟨Z935,(R u98 Z1949 98),Z2804,Z4008⟩,⟨(R Z1180 u95 95),Z2117,(R u127 Z3049 127),Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4131,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u96 Z1228 96),Z2198,(R Z3118 u128 128)⟩,⟨(R u1 Z421 1),(R u61 Z1465 61),Z2361,Z3635⟩,⟨(R u79 Z659 79),(R Z1796 u97 97),Z2681,Z3900⟩,⟨(R u82 Z1011 82),Z2025,Z2897,Z4031⟩⟩,⟨⟨⟨Z187,Z4152,Z187,Z187⟩,Z1286,Z2230,(R u61 Z3182 61)⟩,⟨(R Z509 u66 66),(R u96 (R u78 Z1529 78) 96),(R (R Z2458 u47 47) u64 64),Z3719⟩,⟨(R u79 Z761 79),Z1852,Z2730,Z3923⟩,⟨Z1074,Z2055,Z2946,Z4049⟩⟩,⟨⟨Z300,Z1341,Z2266,Z3325⟩,⟨(R u79 Z556 79),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u34 (R u18 Z2560 18) 34),Z3787⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,Z2778,Z3983⟩,⟨(R (R Z1151 u31 31) u55 55),Z2096,Z2994,Z4083⟩⟩,⟨⟨Z361,(R u96 Z1421 96),Z2311,Z3540⟩,⟨Z615,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2633,Z3842⟩,⟨Z951,(R (R Z1982 u47 47) u55 55),(R u127 Z2840 127),Z4013⟩,⟨Z1186,(R u34 Z2134 34),(R u127 Z3056 127),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4136,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1247,Z2211,(R Z3123 u128 128)⟩,⟨(R u65 Z441 65),Z1479,(R u78 Z2365 78),Z3668⟩,⟨(R u78 Z703 78),(R u34 Z1811 34),Z2691,Z3906⟩,⟨Z1038,Z2040,(R Z2909 u128 128),Z4036⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4156,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1303 18),Z2242,Z3221⟩,⟨Z522,(R u78 Z1534 78),Z2472,Z3756⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1877,Z2739,Z3929⟩,⟨(R u18 Z1094 18),Z2060,Z2954,Z4055⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1367 u31 31) u59 59),Z2270,Z3335⟩,⟨Z565,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98),Z3810⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),Z2787,Z3994⟩,⟨Z1156,Z2103,Z3003,Z4095⟩⟩,⟨⟨Z386,(R u96 Z1427 96),(R (R Z2326 u111 111) u125 125),Z3572⟩,⟨(R u79 (R u78 Z645 78) 79),Z1765,Z2643,Z3854⟩,⟨Z963,Z2003,(R u127 Z2847 127),Z4017⟩,⟨Z1212,(R u98 Z2152 98),(R u127 Z3063 127),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4140,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1265,(R Z2218 u111 111),(R u63 (R u61 Z3128 61) 63)⟩,⟨(R u65 Z449 65),(R (R Z1495 u95 95) u125 125),(R u78 Z2370 78),Z3684⟩,⟨(R u78 Z714 78),(R u98 Z1829 98),Z2697,Z3911⟩,⟨Z1058,Z2044,(R u61 Z2917 61),Z4041⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4160,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1319 82),Z2254,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u79 Z543 79),(R u96 Z1539 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3762⟩,⟨Z830,Z1887,(R Z2748 u125 125),Z3934⟩,⟨(R u82 Z1113 82),Z2064,(R Z2963 u125 125),Z4059⟩⟩,⟨⟨Z336,(R Z1389 u95 95),Z2274,Z3428⟩,⟨Z593,(R u34 Z1723 34),(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨(R u82 Z912 82),(R u98 Z1942 98),Z2794,Z3998⟩,⟨Z1168,(R Z2112 u97 97),Z3015,Z4104⟩⟩,⟨⟨Z402,Z1436,Z2331,Z3578⟩,⟨(R u78 Z650 78),Z1780,Z2647,Z3862⟩,⟨(R u18 Z981 18),(R Z2009 u111 111),Z2855,Z4023⟩,⟨(R u96 Z1217 96),(R u98 Z2160 98),(R (R Z3092 u59 59) u64 64),Z4122⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
