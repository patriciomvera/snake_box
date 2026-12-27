import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s1640157 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1908841) (lf 138555109113976) (lf 9518817198302440800262)) (node (lf 88521156264080) (lf 925761) (lf 88521156264080) (lf 88521156264080)) (node (lf 133603213598867) (lf 9663922192) (lf 133603213598867) (lf 133603213598867)) (node (lf 811075) (lf 105565599039546) (lf 811075) (lf 811075))) (node (node (lf 11476885643) (lf 132507057873069) (lf 11476885643) (lf 11476885643)) (node (lf 1384615) (lf 3490079) (lf 1384615) (lf 1384615)) (node (lf 12953510069) (lf 102265050841116) (lf 12953510069) (lf 12953510069)) (node (lf 1728595) (lf 131954281152576) (lf 1728595) (lf 1728595))) (node (node (lf 1253401) (lf 1666395641519685682) (lf 1253401) (lf 1253401)) (node (lf 8633913990596238000266) (lf 3547567) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1414163272303001626) (lf 12215148598) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 66526963769369) (lf 16107044950) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 18144022470681) (lf 16712114409) (lf 18144022470681) (lf 18144022470681)) (node (lf 26941189333009) (lf 3309929) (lf 26941189333009) (lf 26941189333009)) (node (lf 139101174472885) (lf 13087653934) (lf 139101174472885) (lf 139101174472885)) (node (lf 8929278099347788546210) (lf 15705350250) (lf 8929278099347788546210) (lf 8929278099347788546210)))) (node (node (node (lf 1335435) (lf 132506789404841) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 3350935) (lf 1466531) (lf 1466531)) (node (lf 3557187605) (lf 10200793112) (lf 3557187605) (lf 3557187605)) (node (lf 1876169) (lf 15369453626) (lf 1876169) (lf 1876169))) (node (node (lf 1433739) (lf 139104127393965) (lf 1433739) (lf 1433739)) (node (lf 1908905) (lf 3326245) (lf 1908905) (lf 1908905)) (node (lf 16711688375) (lf 128653330300956) (lf 16711688375) (lf 16711688375)) (node (lf 116562394103954) (lf 786499) (lf 116562394103954) (lf 116562394103954))) (node (node (lf 32437673631771) (lf 134156727763122) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685025453) (lf 3424599) (lf 12685025453) (lf 12685025453)) (node (lf 103366643826858) (lf 1335363) (lf 103366643826858) (lf 103366643826858)) (node (lf 1810525) (lf 16107044954) (lf 1810525) (lf 1810525))) (node (node (lf 53328528793625) (lf 139104597410012) (lf 53328528793625) (lf 53328528793625)) (node (lf 106114751783081) (lf 3482023) (lf 106114751783081) (lf 106114751783081)) (node (lf 139100905906333) (lf 136351119769646) (lf 139100905906333) (lf 139100905906333)) (node (lf 958565) (lf 16913309820) (lf 958565) (lf 958565)))) (node (node (node (lf 873787397950750854) (lf 1630361895557480490) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1482925) (lf 3547567) (lf 1482925) (lf 1482925)) (node (lf 1548469) (lf 13087473688) (lf 1548469) (lf 1548469)) (node (lf 12027736542807803314182) (lf 13087801408) (lf 12027736542807803314182) (lf 12027736542807803314182))) (node (node (lf 12013756563) (lf 132507057856689) (lf 12013756563) (lf 12013756563)) (node (lf 58827831894059) (lf 3522863) (lf 58827831894059) (lf 58827831894059)) (node (lf 16711590041) (lf 1597470) (lf 16711590041) (lf 16711590041)) (node (lf 14832804051) (lf 1876163) (lf 14832804051) (lf 14832804051))) (node (node (lf 1286173) (lf 139104664576181) (lf 1286173) (lf 1286173)) (node (lf 1360113478899417126) (lf 3539291) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 35738222026805) (lf 1335397) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510288929) (lf 1876064) (lf 6510288929) (lf 6510288929))) (node (node (lf 53328528777241) (lf 1024121) (lf 53328528777241) (lf 53328528777241)) (node (lf 132503030833297) (lf 3342709) (lf 132503030833297) (lf 132503030833297)) (node (lf 1441187618913386528) (lf 12214517814) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 2007269) (lf 131957099724906) (lf 2007269) (lf 2007269)))) (node (node (node (lf 40133852274697) (lf 15839617194) (lf 40133852274697) (lf 40133852274697)) (node (lf 30239724199943) (lf 3359007) (lf 30239724199943) (lf 30239724199943)) (node (lf 170427993702438) (lf 131951596797976) (lf 170427993702438) (lf 170427993702438)) (node (lf 58829979623499) (lf 12885729344) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 30238650343447) (lf 16175136944) (lf 30238650343447) (lf 30238650343447)) (node (lf 102816082649227) (lf 3506487) (lf 102816082649227) (lf 102816082649227)) (node (lf 16711491737) (lf 16107044894) (lf 16711491737) (lf 16711491737)) (node (lf 1540279456911376406) (lf 16241942642) (lf 1540279456911376406) (lf 1540279456911376406))) (node (node (lf 157232310509594) (lf 9298276040563618513076) (lf 157232310509594) (lf 157232310509594)) (node (lf 11879702699) (lf 3162467) (lf 11879702699) (lf 11879702699)) (node (lf 139101174472891) (lf 16241680498) (lf 139101174472891) (lf 139101174472891)) (node (lf 106993846205060452603936802) (lf 16241279072) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 53330676293649) (lf 991345) (lf 53330676293649) (lf 53330676293649)) (node (lf 32439284441139) (lf 3416479) (lf 32439284441139) (lf 32439284441139)) (node (lf 1597507) (lf 126456051843126) (lf 1597507) (lf 1597507)) (node (lf 15571149026) (lf 136355548954736) (lf 15571149026) (lf 15571149026))))) (node (node (node (node (lf 1335431) (lf 108807751488355205353373736) (lf 1335431) (lf 1335431)) (node (lf 811043) (lf 794689) (lf 811043) (lf 811043)) (node (lf 6863008549520194945170) (lf 9664462864) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728707) (lf 13087752250) (lf 1728707) (lf 1728707))) (node (node (lf 15944059559947) (lf 139104127639725) (lf 15944059559947) (lf 15944059559947)) (node (lf 15637749927) (lf 3522847) (lf 15637749927) (lf 15637749927)) (node (lf 16711606453) (lf 105563585773596) (lf 16711606453) (lf 16711606453)) (node (lf 50033618231379) (lf 133053792796736) (lf 50033618231379) (lf 50033618231379))) (node (node (lf 10330573015638421454868) (lf 1666395090623021106) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11879686315) (lf 3178821) (lf 11879686315) (lf 11879686315)) (node (lf 1414163272302936090) (lf 12483584058) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 119311240331416) (lf 16643981398) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 53328528793629) (lf 136905574121688) (lf 53328528793629) (lf 53328528793629)) (node (lf 35737416622097) (lf 3391851) (lf 35737416622097) (lf 35737416622097)) (node (lf 106115557073053) (lf 11677728814) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876069) (lf 16108003440) (lf 1876069) (lf 1876069)))) (node (node (node (lf 1597579) (lf 136905372803273) (lf 1597579) (lf 1597579)) (node (lf 1859747) (lf 3449251) (lf 1859747) (lf 1859747)) (node (lf 1482931) (lf 10939990040) (lf 1482931) (lf 1482931)) (node (lf 1745101) (lf 131953878499386) (lf 1745101) (lf 1745101))) (node (node (lf 1433735) (lf 8855504637150434525356) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 3408175) (lf 1400875) (lf 1400875)) (node (lf 16711606425) (lf 136349911810076) (lf 16711606425) (lf 16711606425)) (node (lf 7852433491) (lf 1597536) (lf 7852433491) (lf 7852433491))) (node (node (lf 50029859676187) (lf 2007157) (lf 50029859676187) (lf 50029859676187)) (node (lf 15906250925) (lf 3490135) (lf 15906250925) (lf 15906250925)) (node (lf 103366643826842) (lf 1597603) (lf 103366643826842) (lf 103366643826842)) (node (lf 53332555816989) (lf 16643981402) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 35736342749201) (lf 139104597409980) (lf 35736342749201) (lf 35736342749201)) (node (lf 132503030849705) (lf 3391859) (lf 132503030849705) (lf 132503030849705)) (node (lf 9298010295745849426076) (lf 138550143057966) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876195) (lf 131956831289446) (lf 1876195) (lf 1876195)))) (node (node (node (lf 4764803079) (lf 130307900334251) (lf 4764803079) (lf 4764803079)) (node (lf 1026919682631073954) (lf 3457291) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 2007221) (lf 10201251864) (lf 2007221) (lf 2007221)) (node (lf 7047028807) (lf 12885606464) (lf 7047028807) (lf 7047028807))) (node (node (lf 14161240211) (lf 16175169768) (lf 14161240211) (lf 14161240211)) (node (lf 102816082665643) (lf 3408183) (lf 102816082665643) (lf 102816082665643)) (node (lf 12953395353) (lf 704542) (lf 12953395353) (lf 12953395353)) (node (lf 16443449557) (lf 15436636262) (lf 16443449557) (lf 16443449557))) (node (node (lf 121506840682651) (lf 139104933028053) (lf 121506840682651) (lf 121506840682651)) (node (lf 166029477404714) (lf 3318163) (lf 166029477404714) (lf 166029477404714)) (node (lf 33539064504349) (lf 15436374118) (lf 33539064504349) (lf 33539064504349)) (node (lf 12986944727638820388896) (lf 15435874400) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 53328528777233) (lf 1024113) (lf 53328528777233) (lf 53328528777233)) (node (lf 132504104607913) (lf 3424633) (lf 132504104607913) (lf 132504104607913)) (node (lf 12953559217) (lf 12214550582) (lf 12953559217) (lf 12953559217)) (node (lf 57731273252903) (lf 136355146301546) (lf 57731273252903) (lf 57731273252903)))) (node (node (node (lf 9814001136677395988491) (lf 15772434602) (lf 9814001136677395988491) (lf 9814001136677395988491)) (node (lf 56628540203047) (lf 3408159) (lf 56628540203047) (lf 56628540203047)) (node (lf 170427993702422) (lf 136349643374616) (lf 170427993702422) (lf 170427993702422)) (node (lf 58829979607051) (lf 15369502784) (lf 58829979607051) (lf 58829979607051))) (node (node (lf 47830836387863) (lf 1990771) (lf 47830836387863) (lf 47830836387863)) (node (lf 129205167055019) (lf 3522871) (lf 129205167055019) (lf 129205167055019)) (node (lf 1116992775226982552) (lf 16643981342) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 66526963769431) (lf 16644595832) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 157232310509590) (lf 9150688575524852891828) (lf 157232310509590) (lf 157232310509590)) (node (lf 96768768688294) (lf 3408231) (lf 96768768688294) (lf 96768768688294)) (node (lf 139100906021045) (lf 16644333688) (lf 139100906021045) (lf 139100906021045)) (node (lf 133606435250403) (lf 16643981408) (lf 133606435250403) (lf 133606435250403))) (node (node (lf 106113677893785) (lf 991329) (lf 106113677893785) (lf 106113677893785)) (node (lf 32439284424723) (lf 3383707) (lf 32439284424723) (lf 32439284424723)) (node (lf 581699) (lf 131953610063926) (lf 581699) (lf 581699)) (node (lf 127558852821158) (lf 138554572243056) (lf 127558852821158) (lf 127558852821158))))) (node (node (node (node (lf 1597575) (lf 136905372803303) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 3162371) (lf 1368227) (lf 1368227)) (node (lf 8929061901273753084066) (lf 136349106503696) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1859779) (lf 12482986042) (lf 1859779) (lf 1859779))) (node (node (lf 24740957921293) (lf 139104396091597) (lf 24740957921293) (lf 24740957921293)) (node (lf 1450153) (lf 3178789) (lf 1450153) (lf 1450153)) (node (lf 12953510057) (lf 10469720092) (lf 12953510057) (lf 12953510057)) (node (lf 63228026216531) (lf 136352327729216) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 10330573015638421454856) (lf 134156727894226) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12684992683) (lf 3293509) (lf 12684992683) (lf 12684992683)) (node (lf 1414162721943142426) (lf 12885426211) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558296054712647706) (lf 16912449622) (lf 1558296054712647706) (lf 1558296054712647706))) (node (node (lf 18144022437905) (lf 2072701) (lf 18144022437905) (lf 18144022437905)) (node (lf 106114751783085) (lf 3457387) (lf 106114751783085) (lf 106114751783085)) (node (lf 139101174472877) (lf 15369355310) (lf 139101174472877) (lf 139101174472877)) (node (lf 827491) (lf 16242221170) (lf 827491) (lf 827491)))) (node (node (node (lf 1335443) (lf 136905372803241) (lf 1335443) (lf 1335443)) (node (lf 10773348927599370633250) (lf 3482023) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 12685058227) (lf 100065759117336) (lf 12685058227) (lf 12685058227)) (node (lf 1876181) (lf 136351925076026) (lf 1876181) (lf 1876181))) (node (node (lf 1187857) (lf 1974385) (lf 1187857) (lf 1187857)) (node (lf 32438747504683) (lf 3440943) (lf 32438747504683) (lf 32438747504683)) (node (lf 12953493657) (lf 12214255646) (lf 12953493657) (lf 12953493657)) (node (lf 5704933397) (lf 1876035) (lf 5704933397) (lf 5704933397))) (node (node (lf 50031738740763) (lf 112434676557187076642734132) (lf 50031738740763) (lf 50031738740763)) (node (lf 15906349229) (lf 3391835) (lf 15906349229) (lf 15906349229)) (node (lf 103366643761306) (lf 786467) (lf 103366643761306) (lf 103366643761306)) (node (lf 139103053717661) (lf 16912449626) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 53328528793617) (lf 139104597278908) (lf 53328528793617) (lf 53328528793617)) (node (lf 132504104607919) (lf 3506547) (lf 132504104607919) (lf 132504104607919)) (node (lf 4362575921) (lf 105565330604086) (lf 4362575921) (lf 4362575921)) (node (lf 1908965) (lf 136354877866086) (lf 1908965) (lf 1908965)))) (node (node (node (lf 4765048839) (lf 15839617250) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 3178773) (lf 1368103) (lf 1368103)) (node (lf 16443220149) (lf 10201333784) (lf 16443220149) (lf 16443220149)) (node (lf 5436416009) (lf 12885639232) (lf 5436416009) (lf 5436416009))) (node (node (lf 14161436819) (lf 132506990739632) (lf 14161436819) (lf 14161436819)) (node (lf 129204361732267) (lf 3424567) (lf 129204361732267) (lf 129204361732267)) (node (lf 16711688361) (lf 786462) (lf 16711688361) (lf 16711688361)) (node (lf 16443482325) (lf 15705071722) (lf 16443482325) (lf 16443482325))) (node (node (lf 1288047087694594070) (lf 139104933028021) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 166029477404710) (lf 3375457) (lf 166029477404710) (lf 166029477404710)) (node (lf 106115557187765) (lf 15704809578) (lf 106115557187765) (lf 106115557187765)) (node (lf 1859683) (lf 15704342624) (lf 1859683) (lf 1859683))) (node (node (lf 53328528744465) (lf 1024097) (lf 53328528744465) (lf 53328528744465)) (node (lf 132504104607889) (lf 3449251) (lf 132504104607889) (lf 132504104607889)) (node (lf 12953559201) (lf 12214599734) (lf 12953559201) (lf 12953559201)) (node (lf 1612345848116297766) (lf 138554169589866) (lf 1612345848116297766) (lf 1612345848116297766)))) (node (node (node (lf 1269899) (lf 1941613) (lf 1269899) (lf 1269899)) (node (lf 8486322021408760414342) (lf 3440927) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 170427993604118) (lf 138548666662936) (lf 170427993604118) (lf 170427993604118)) (node (lf 7315497035) (lf 126456722931776) (lf 7315497035) (lf 7315497035))) (node (node (lf 47832447000599) (lf 1666395641519816786) (lf 47832447000599) (lf 47832447000599)) (node (lf 6862972516324592599178) (lf 3391803) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1531963) (lf 16912449566) (lf 1531963) (lf 1531963)) (node (lf 53332287348761) (lf 786518) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 157232243359766) (lf 2039929) (lf 157232243359766) (lf 157232243359766)) (node (lf 1450033) (lf 3424615) (lf 1450033) (lf 1450033)) (node (lf 139100906021037) (lf 16912769148) (lf 139100906021037) (lf 139100906021037)) (node (lf 8634112179769926238370) (lf 16912449632) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 106113677893777) (lf 991297) (lf 106113677893777) (lf 106113677893777)) (node (lf 63225878470707) (lf 83572547584016) (lf 63225878470707) (lf 63225878470707)) (node (lf 614467) (lf 136351656640566) (lf 614467) (lf 614467)) (node (lf 15571148966) (lf 136355683172466) (lf 15571148966) (lf 15571148966))))) (node (node (node (node (lf 1204363) (lf 132506789404873) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 3293443) (lf 1400995) (lf 1400995)) (node (lf 8929043885775664726162) (lf 85772107743256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 11953940565911115726914) (lf 12483035194) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 1433745) (lf 139104396091565) (lf 1433745) (lf 1433745)) (node (lf 15637815465) (lf 3309861) (lf 15637815465) (lf 15637815465)) (node (lf 12953510041) (lf 10469769244) (lf 12953510041) (lf 12953510041)) (node (lf 50033618214931) (lf 138551351017536) (lf 50033618214931) (lf 50033618214931))) (node (node (lf 1269787) (lf 134156727894194) (lf 1269787) (lf 1269787)) (node (lf 15906218155) (lf 3162439) (lf 15906218155) (lf 15906218155)) (node (lf 102816351084699) (lf 12886237248) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558296054712582170) (lf 786522) (lf 1558296054712582170) (lf 1558296054712582170))) (node (node (lf 35736342749209) (lf 139104664527069) (lf 35736342749209) (lf 35736342749209)) (node (lf 132503030849709) (lf 3539307) (lf 132503030849709) (lf 132503030849709)) (node (lf 139101174472861) (lf 131953073193006) (lf 139101174472861) (lf 139101174472861)) (node (lf 860261) (lf 16644874360) (lf 860261) (lf 860261)))) (node (node (node (lf 1597587) (lf 1630362445917470762) (lf 1597587) (lf 1597587)) (node (lf 1417385) (lf 3514795) (lf 1417385) (lf 1417385)) (node (lf 16443154611) (lf 105563317338136) (lf 16443154611) (lf 16443154611)) (node (lf 1026937276964864194) (lf 138550948364346) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 5570453523) (lf 7584194665) (lf 5570453523) (lf 5570453523)) (node (lf 32438747488267) (lf 3457327) (lf 32438747488267) (lf 32438747488267)) (node (lf 16711688373) (lf 12885426206) (lf 16711688373) (lf 16711688373)) (node (lf 14564368595) (lf 1597541) (lf 14564368595) (lf 14564368595))) (node (node (lf 85772310036618) (lf 139104933028083) (lf 85772310036618) (lf 85772310036618)) (node (lf 1433647) (lf 3490139) (lf 1433647) (lf 1433647)) (node (lf 1548349) (lf 1335392) (lf 1548349) (lf 1548349)) (node (lf 139103053652125) (lf 827488) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 53330676293663) (lf 139104060407996) (lf 53330676293663) (lf 53330676293663)) (node (lf 132504104607917) (lf 3539315) (lf 132504104607917) (lf 132504104607917)) (node (lf 4362575905) (lf 13087719478) (lf 4362575905) (lf 4362575905)) (node (lf 1941733) (lf 138553901154406) (lf 1941733) (lf 1941733)))) (node (node (node (lf 1368199) (lf 129758144512170) (lf 1368199) (lf 1368199)) (node (lf 30239724216359) (lf 3424537) (lf 30239724216359) (lf 30239724216359)) (node (lf 1499191) (lf 126454038577176) (lf 1499191) (lf 1499191)) (node (lf 15638143177) (lf 12885688384) (lf 15638143177) (lf 15638143177))) (node (node (lf 10182981059645553156114) (lf 16175169712) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 129205167038635) (lf 3473719) (lf 129205167038635) (lf 129205167038635)) (node (lf 16711688345) (lf 15435874334) (lf 16711688345) (lf 16711688345)) (node (lf 1540279456911474710) (lf 16107724912) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 1288047087694594070) (lf 139104664330421) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 166029410254886) (lf 3514795) (lf 166029410254886) (lf 166029410254886)) (node (lf 106115557187757) (lf 16107462768) (lf 106115557187757) (lf 106115557187757)) (node (lf 63229100089443) (lf 16107044960) (lf 63229100089443) (lf 63229100089443))) (node (node (lf 53330676293657) (lf 1024065) (lf 53330676293657) (lf 53330676293657)) (node (lf 1466419) (lf 3187075) (lf 1466419) (lf 1466419)) (node (lf 106115489988768) (lf 15369420854) (lf 106115489988768) (lf 106115489988768)) (node (lf 1612345298024710182) (lf 133057014022256) (lf 1612345298024710182) (lf 1612345298024710182)))) (node (node (node (lf 1400971) (lf 139104396091627) (lf 1400971) (lf 1400971)) (node (lf 7046832169) (lf 3473695) (lf 7046832169) (lf 7046832169)) (node (lf 1396146124410372118) (lf 10469228572) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15906611405) (lf 128655746220096) (lf 15906611405) (lf 15906611405))) (node (node (lf 47832447049751) (lf 1666395641519816754) (lf 47832447049751) (lf 47832447049751)) (node (lf 8633859947400709554314) (lf 3375425) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1414163272303001642) (lf 11678277678) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 66526426882073) (lf 15435874390) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 1318945) (lf 1693419988130267224) (lf 1318945) (lf 1318945)) (node (lf 26941189365777) (lf 3457383) (lf 26941189365777) (lf 26941189365777)) (node (lf 139100906021021) (lf 105564793733166) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929260084949279064226) (lf 15436914790) (lf 8929260084949279064226) (lf 8929260084949279064226))) (node (node (lf 106113677861009) (lf 925793) (lf 106113677861009) (lf 106113677861009)) (node (lf 133603213615283) (lf 85771570872336) (lf 133603213615283) (lf 133603213615283)) (node (lf 680003) (lf 138550679928886) (lf 680003) (lf 680003)) (node (lf 15503999142) (lf 138554706460786) (lf 15503999142) (lf 15503999142))))))
set_option maxRecDepth 65536 in
private def p1640157 : Prog := (q (q (q (q (q (q (q (q (w 0xab214cc2fb0531 0xb7616e82ad85ea 0xbca17dc04d00ad 0xa3416f42f385ea) (w 0xa8e14882a285bf 0xa7a201c09b01a1 0x162202c2af05d2 0x1ac1814407809a)) (q (w 0x404008406b80de 0x42c08144098112 0x314063826a8817 0x103e14e805a881b) (w 0x852208c24f0491 0x4b40494413843e 0xa2e14582b4882b 0xa6c20bc2f90579))) (q (q (w 0x106e13b83dc8833 0xd1e1c883470021 0xd3e1a783ab0021 0xd0e1c183430021) (w 0xaba1c1c1330829 0xa3c15c428d851a 0x1056150811d055f 0x10760f781f104d1)) (q (w 0xb2614e82f50591 0xa2c14e41b98372 0xdbc1a08010883f 0xa4614882b08683) (w 0xe0a147c28f0541 0x55c0ac83e906ba 0x21c04481488543 0x7bc0f8826a8563)))) (q (q (q (w 0xac615883830843 0xd761f4835d0125 0xe0e09681330562 0xa2604682890551) (w 0x91a154c1590295 0xbe416643e9849e 0x9d413883da8847 0xcd413d833a84e3)) (q (w 0x9e413f83da8677 0xe5c13d83a484f3 0xa0c13e83da874b 0x9ec1be43a5874a) (w 0xbd4207437d86ea 0xab415a4425856a 0xad60778176855b 0x7fa213c1b900b5))) (q (q (w 0xd840084429830a 0x12c1e3433f867e 0x9ec1f64361864e 0x9ec1fc442b87a6) (w 0x8e213cc27907ae 0x24409d4197832e 0x2a411c43f9811e 0x10be07b8148885b)) (q (w 0x10c608581110295 0xa12156c2ad01ad 0x4152828585ee 0xbe41754433811a) (w 0xaf417c82aa85d7 0xe340588368857b 0x22c0f581de886b 0x10de10f821683bf))))) (q (q (q (q (w 0x9a2172c2e905c9 0xb8a21cc26f022a 0x10ee15982e385f2 0x9b221ec1b504dd) (w 0x52c1c0443f82b2 0xc4418580108703 0x110608881768617 0x61c00082850585)) (q (w 0x3e407d8432850b 0x5dc052813a81f3 0x7760f581dc8587 0xe9e13a8283074d) (w 0x15a221c0a904c5 0xbe414d44458076 0x1096212811a85f3 0x8e2223c0f30469))) (q (q (w 0xbe41664449840a 0x69c0d18284859b 0x43c08a81488347 0xec0de81b8822b) (w 0xabc16541a7888a 0x107c08d42858236 0x6dc164805a855f 0xfc0dc80568593)) (q (w 0xb2e16b82ca8373 0xd8a15dc2c10575 0x9d41b142c184fe 0xfc02b42f986d6) (w 0x9a6127826886d7 0x61a0a2c04d0289 0xb5c1674187858a 0xda413d8362858b)))) (q (q (q (w 0xb5e1028232859f 0x7720efc18503bd 0x60c0d441dd8116 0x96e0f8825a8353) (w 0x41a0f0c08b03c1 0x21c05e41078112 0x30604380c0817b 0x27205fc087017d)) (q (w 0x7c412c409d810a 0x416044810484b3 0x8aa081c0890205 0x224205422b83de) (w 0x80e0f3820286d3 0x6420f4c1e90499 0x20c0ec417b82f6 0x64615083828107))) (q (q (w 0x20bfc17f0345 0xa4c00d4001850e 0x68e152808c8037 0xa5a046c2a70119) (w 0xba400d41d985ea 0x93617b82d88037 0x2143c2f7058d 0xb4c0c3400185a6)) (q (w 0x2160428010830f 0x42045c08b0021 0x2240084087810e 0xa4e1a480108113) (w 0x4214bc3510021 0xd6400842a186a6 0xa9e1ab8010854b 0x42163c35b0021)))))) (q (q (q (q (q (w 0xc049401186aa 0x2600480928007 0x24a006c00d0125 0x60404140938696) (w 0x6140ee408383ca 0x7760f581e08303 0xa4a045c1850115 0xebc14b417982f2)) (q (w 0x24e1d8809283c3 0xa920f2c3b30541 0xedc15342938772 0xa861dd82c6852f) (w 0xac2008c3b50021 0x1a40d342a582b2 0x240018088834f 0x8601080be854f))) (q (q (w 0x6a2158c04b06d5 0xc19f42c7806a 0x1112169c009001a 0x4d416942d98096) (w 0x712174c365025e 0x88411b42f5859a 0xbde00b80848443 0xb220c3c18705c1)) (q (w 0xb860df803b00ca 0xcfe077815702ed 0x63a169c36505a5 0x7120e6c1cd039e) (w 0x3d40bb43498342 0xd4607a82388697 0x46a1a9c251048d 0x30c010435581ee)))) (q (q (q (w 0xc408343578296 0xb4a1acc149029a 0x89c135435b84aa 0x914163824686cb) (w 0xe0e111826a858f 0xb4a1d7c0f1046d 0x16a1d8c16502c2 0x29411c43b5807e)) (q (w 0xee60868102876f 0x7e2205c209088d 0x62c115441f840a 0x111e0d281b68317) (w 0xb2601d81a50591 0x8cc225c22705d1 0x9ac077835a889b 0x83422583b1046e))) (q (q (w 0x3bc174435b889a 0xec601c842485d3 0xd8a225c0cb04d5 0xbe41ad835f0506) (w 0xb0616782c106ce 0xd02167c0ab01a5 0xc1bb800d0012 0x6cc0d7824485f3)) (q (w 0x6ce01d8426835f 0xbe21a0c0ff0291 0x4040a542f986ee 0x28e051809c86c7) (w 0xd9e0a680310291 0xc7a1bbc0c9046d 0x43c083407380e6 0xe1c05883d4820f))))) (q (q (q (q (w 0xaf615e813e884f 0xb6a120c0fd0481 0xaf406b42db85c6 0x113604d83d2857b) (w 0x10ca227c24907b1 0x8ca011c023004a 0x93c16340258416 0x574135420b835e)) (q (w 0x42c0f682a70446 0x82c221826306d2 0x91c1228183006a 0x11341ba420b849e) (w 0x10ce01f8424858f 0xf9400480030525 0x24001834287cb 0x21406d43438712))) (q (q (w 0x24c0048003010e 0x36c00e82f6889b 0xd0e006834285ef 0x113217bc36705ed) (w 0xbdc0a6444d801a 0x9ac0da825a85ef 0x341a341b584de 0xd1e1cd80030012)) (q (w 0x36a228c1110291 0xd62229c0a50142 0x6c40d4445582ba 0x10f621e825a8353) (w 0x962228c10b08a1 0x87c11a4259887a 0x4bc09a8002887b 0x1166127826a88af)))) (q (q (q (w 0x2ec0cfc19f0455 0x922115c26d04d6 0x9b2019c3630066 0x3020cfc26b033e) (w 0xd8e0478453003e 0x9aa22dc2050469 0xeda22ec25502b6 0xa0c19a43b7841a)) (q (w 0x1186088826c88bf 0x1002231c0b1041d 0x9c613883dd04f6 0xe9e1d3841b072d) (w 0xa82200c1570299 0xc52185c30b037e 0xf6a0ddc1bb037e 0x6ee0dd831b037a))) (q (q (w 0xf0c1de81c10625 0x7c06d41bb8376 0x240068010803f 0x4d409783e108ae) (w 0x7b40e182628383 0x1e419a418d831a 0x772035c06b0602 0x341534079830a)) (q (w 0x77603082d88387 0xca0e1c0930385 0x3b417440338202 0x98e1c483428203) (w 0xb4a153c1d703e9 0x8dc0f680cd089a 0x31c06042d98472 0x8d200fc0db003e))))))) (q (q (q (q (q (q (w 0x9aa060c1ed03de 0x34150417382e6 0xf9c150c0030012 0xd0e216813a85d3) (w 0x2021f3c227046d 0x840a54027804e 0x115e10f82368837 0x966113825906c9)) (q (w 0xc004800d0115 0x62c12d408b83d6 0x44c0c5c19f036a 0x96e104823883d7) (w 0x3f408d446581e6 0x4d4097808a88cf 0x11ae0ad814a88d3 0x3400480030021))) (q (q (w 0xc043401187c2 0xb6c23143e1801a 0xc9216dc09b03ea 0x16420383258092) (w 0x2c4024832880b3 0xa6c20b813f0282 0x134192404980b2 0xd6c16d826280b3)) (q (w 0x8740ba844d0292 0x4a417c8093010e 0x7940eb82310402 0x340018293040a) (w 0x7bc0e183e90012 0x87c11380110116 0x46209fc135025e 0x80604d84630876)))) (q (q (q (w 0x56413182d901fa 0x8c409482f9043a 0xa4c10281e503ae 0xfa4004800d0006) (w 0x4404581ef0386 0x4d4097821f044e 0x8c409f817685b3 0x40406d413f85b2)) (q (w 0xc043808505a6 0x89c00680930012 0x21609a812f03de 0x40607e81d70401) (w 0x98c100c1590291 0x2140fc81e50202 0xfa41498087027e 0x70c00680030022))) (q (q (w 0xbe404580930012 0x7bc10e821f044e 0x4609a8129025e 0x80c0ce81ab030d) (w 0x90c11f8193013e 0x3440fa81f70422 0xa340eb80b10202 0xbac15b82e505be)) (q (w 0x26c07e81190566 0x21421b81c0810b 0xf941008263013f 0x7840bc81e507d2) (w 0x9741168089010e 0x24c045812905f2 0xf92043c12f026a 0xda405e83e9013e))))) (q (q (q (q (w 0xbe412e822d027a 0x4bc09a808b0252 0x564135409f819e 0xf7c04f8389017b) (w 0xc0f881e3075a 0x4409a812f010e 0x7040b9843c810f 0xda41f483e5010a)) (q (w 0xeb41ef80bd04c6 0x240f881e303da 0x4412e822d010e 0x4d4045812905f2) (w 0x6240c64087825e 0x21c00681f1026e 0x22c20f812f026a 0x1132043c12f026a))) (q (q (w 0x21c16980ed0182 0x8da043c135025e 0x46008808701de 0xdd418681bd0591) (w 0xc4a043c43306e6 0xd3a04fc03f0072 0x2f6004800d0006 0xdc204ec0170139)) (q (w 0x27e04f830d0076 0x34603280690605 0x4060698405080d 0x47205ec3d10179) (w 0x3fc1a94119807e 0xe9c12a83a4823b 0x5ce0d28240827f 0xef20bcc0b10201)))) (q (q (q (w 0x106402e418784ea 0xa0c1de405d8286 0xd2412441438726 0x63610382388313) (w 0x62614d84230311 0xbea00bc0170145 0x7a2051c04d0312 0x93c13641898356)) (q (w 0x676089826c8327 0x6ae054843d06c5 0xef20cec1610339 0xef20e0c3c304f6) (w 0x70400883c104fe 0x50e0a18187078a 0x3e20c3c09503fd 0x2b40578099012e))) (q (q (w 0x3e60778220815f 0x90a0e0c21f05ad 0xbc4041823f0312 0x20e0d18289049a) (w 0xf0a0c4c1db0415 0xa4406b41a384f6 0xd408141db85ce 0x78604f83328207)) (q (w 0x862069c40501a5 0x44413541e3816a 0x3ae07581aa83cb 0x78a0d5c11303c9) (w 0x9540cf41e38446 0x16c20280d683cb 0xfc157836a83d3 0x74018804e83db)))))) (q (q (q (q (q (w 0x334064845a803b 0x13e09b82708063 0xc22066c02b0811 0xf820fac09f007a) (w 0x862049c0930012 0xf9a0fbc0b70446 0x3dc0f640f181e2 0x7b41ba42038096)) (q (w 0xe8a105c36101ee 0x8860d081a50822 0xa8c158812b06d9 0x12c11081c505a2) (w 0xa0c19783230396 0x5740ad80bc8443 0x8b6167814882b7 0x85a118c41b0291))) (q (q (w 0x2f210bc08b0126 0xd1a11fc139044e 0x9061b281390262 0xcbc19182030441) (w 0x8fc1d780bc8407 0x8fe09583a48443 0x6240a8808307b1 0x25c05783d30282)) (q (w 0xd341e783750136 0xf7405683d50752 0x3fc118408384ba 0x2b613a837e812f) (w 0x5a40e7822904dd 0x50613a838e815f 0x2f20a8c43507e5 0x4e411041698262)))) (q (q (q (w 0xa3411641898262 0xed4212829f01ee 0x87c11841cf807e 0x5b40e7422988ba) (w 0xef40a782c106ea 0xa0c1ed812b0506 0x38c0e7416d82de 0xef40af81890606)) (q (w 0x5be071817082bf 0x82c0ad82290441 0x5bc181813901e2 0xc9c1588299057e) (w 0xe9c14083d702be 0x5b41ed82c1078e 0x3c614183bd06ea 0x3c4141812b07b5))) (q (q (w 0xa040c483d681e3 0x1ac1ed83a70257 0x3c613e828301e2 0x3520adc2ad023d) (w 0x38c0bc81010106 0xf1c02681890606 0xa041eb83a507ba 0x105c175828d04ee)) (q (w 0xb041b5829b053e 0x3c41c383c7009a 0x20e14183bd06ea 0x9dc1ee812b0749) (w 0x8fc141808300d6 0xc006829680d7 0xd41b440038012 0x91a004c245048e))))) (q (q (q (q (w 0x117a006c2450206 0x434006406b80d6 0x3612783e90482 0x4e41208031068d) (w 0x70a041c24f0262 0xfa4120811d02ba 0xe8c1cd824f001a 0xed40e88139088e)) (q (w 0xe941d3828f0596 0xfc1cb827f0742 0x462006c36d065e 0xe4c1ca800d0572) (w 0xe7404d832f0302 0x18c101400d86da 0x77c13481cd0646 0x941c983950826))) (q (q (w 0x9fc1d0800d043e 0xe5c1cd83a7074a 0xcbc1b6839106be 0x3dc08f400d80d6) (w 0x70403c40d58292 0x9fc1d08083083e 0xe5c00683a7074a 0x2c40a2400d80d6)) (q (w 0x3611f800c80d7 0xa9a041c0c30125 0x59412c40e38136 0xfc400883f281e3) (w 0x4cc05e410187ea 0x46607782e88207 0x1ec0b381770266 0x3bc045411d825a)))) (q (q (q (w 0x5940b0808a823f 0x18c03682fe8117 0x5940b082e88257 0x5dc0968118828b) (w 0x8c208cc011028a 0x51607980ef0386 0xfea04bc0ef012e 0xfc20aec27f04ea)) (q (w 0x40a0afc38b0162 0x40e0bb844102ca 0x3cc077812d0179 0x4b400641038206) (w 0x4ac039830082db 0x4ae05882bc80e7 0x5be1eb827307b9 0x9ec06083e70541))) (q (q (w 0x4720b8c011025a 0xf2a08ec01104f6 0xcec1c683f302f2 0x3d408e807304f6) (w 0x44160817101ba 0x66c00d4073801a 0x3ec04c80010046 0x1ac06b8153011a)) (q (w 0xa3402e80df01c2 0xa6c14f8179082e 0x1fc17d83270606 0xfc026805f00f6) (w 0xcd408183c70162 0xea41ea8375070e 0xb0403983cf069a 0x340278143001a)))))))) (q (q (q (q (q (q (q (w 0x3409b82788003 0x5ba000c0010037 0x22c10a402382ba 0x3bc096821680bb) (w 0x17413581f108ae 0x34000804f043e 0x13e027800c8003 0xa92000c0010035)) (q (w 0x5c202ec07b067e 0x340ac8421012e 0x94410b406b8002 0x1ac10f81f704d6) (w 0x108c0e281a507fa 0x12c0e582b10536 0x46419583cb00be 0x108413d833b06fa))) (q (q (w 0x402e801102b2 0x3400881a3001a 0x5141f380bc80bb 0x56402e842102da) (w 0x2f2035c00d0002 0x87c0fb826b0226 0x40ac805d00d6 0x4cc027801b001a)) (q (w 0x60068127001a 0x360378069061d 0x6e03780770611 0x13e0348063060d) (w 0x13c1848071063d 0xe1f18002809f 0xc2202ec0930401 0xbf2031c06d00ea)))) (q (q (q (w 0x18e031830100d2 0xfd2035c09101e1 0x67a036c38f0162 0x5941c1406f8896) (w 0xc84025838480e3 0x1ce0b182b48097 0x1aa03ac11703e9 0x70c02e406b8022)) (q (w 0x1de06180be80bb 0x24a030c061064d 0x6c197407b8166 0x1d40f0401b801a) (w 0x1fe02681c480eb 0xcd2045c2fb059a 0x18e031831501a2 0x2f2046c0f50881))) (q (q (w 0x1ce09a8073025e 0xe8204bc41500ad 0xba204cc27f0506 0xf5205fc0bd04f6) (w 0xb04058815104f6 0x9ec1e340d1827a 0x2cc0e140d78796 0x37e0a6814b01fe)) (q (w 0x3861f5809b06f5 0x9d41fb801107fd 0x1d419640f184fe 0xa140db4075813e) (w 0x3ee04d815a813f 0xefc19b843306f1 0x4d4097844c8207 0x5e00b80da822f))))) (q (q (q (q (w 0x36e0ac812f06b1 0x36c097842100f5 0x16a03dc159026a 0x89c1bb40d381a6) (w 0x9ec07883fc81b7 0xac014808881e3 0x26413082328053 0xe941d3826b072e)) (q (w 0x83408883468057 0x264015823301b6 0xae1d383a5072e 0x2260d081a5089d) (w 0x9ac06d81110179 0xf5c119820d074e 0xe9401582830502 0xa8c0ee833481b7))) (q (q (w 0xef40d2823d05de 0xf5418a81d7078e 0x2bc10d8001064e 0x77c1ec80c301ce) (w 0x94c12780bd031e 0x83406d824b04aa 0xb5c119802507a6 0xf441d383a5046e)) (q (w 0xa0c14083d70756 0x4e40b440258056 0x11c17a84448057 0x724045838708d6) (w 0x444085826d0112 0x19c1db80bd027e 0xef419a83c70076 0xf5c113802b062a)))) (q (q (q (w 0xe9c1d283970502 0x6540bf402b804a 0x1140e981990336 0x76416a81c7038a) (w 0xa7414c80150846 0x111404b81a70536 0xe0200ac1bd0072 0xe6400a8047009a)) (q (w 0x26410f839f068a 0xac14183a7004a 0x7240158283072a 0x341c983a704da) (w 0xdb4098830f0216 0xac14183a50246 0xa0c197813f0222 0x7f40c0400d8056))) (q (q (w 0x110c0cb818f035e 0x7bc12780a50142 0x8341c8821f044a 0xe9c113800d068e) (w 0xe9404c8283004a 0x6c16440158056 0xe5400a83a3065e 0xa0c1c98041037a)) (q (w 0xd1c09c830f0056 0x2641418227001a 0xe941d380250056 0x562288358801b) (w 0xbda00dc0fd013d 0x96059815701ca 0x52015c0a903f9 0xee06180cb08b2)))))) (q (q (q (q (q (w 0x8e2020c09103c9 0x87c0104017802e 0x860d584510862 0x10fc12480330351) (w 0x5dc05280828067 0x20e008837e80cf 0xcd200ec0530039 0x2fa044c33904fe)) (q (w 0x9e204cc1250242 0xf9c138409f8252 0x30e0768236815f 0x2ba04cc1290131) (w 0x4a404c80af81de 0x2340314099813e 0x9ec1c3408d80be 0xcf204fc15101a2))) (q (q (w 0x10c404940cb84ea 0x93c03740938142 0xc0c13d830481a3 0x39e048845481b7) (w 0x912078c0f10019 0x2440104111849e 0xee064803a8043 0xca057c0af0019)) (q (w 0x284015403382b2 0x564210805c8057 0x13c030831480bb 0x1860658334809f) (w 0x29e11b80a70465 0x12a064c12d00c5 0xa2c233404b80b2 0xa1c14a4059853a)))) (q (q (q (w 0x42400c803702f6 0x7640218045035a 0x16c170829d005e 0x7640224019837e) (w 0x16c00c829d0026 0x4e0df80390762 0x86a00cc11308c1 0x47a017c0bb030a)) (q (w 0x5541a0403788ca 0x9ec13a81008087 0x69400d4045801a 0x32e01c82fa8037) (w 0xf62069c03901a5 0x95c13640f181e2 0xc6c00883188203 0x9d418e827b04fe))) (q (q (w 0x4660f5819e8213 0x26401981130685 0x51c2108025022e 0x45c13c815905ee) (w 0x4760ac8421004a 0x2e408e80cd0551 0xca05cc15905ee 0x2840a3805d04a2)) (q (w 0x24e0ac84210126 0x99401281910171 0x7cc179825e804b 0x1540dc8097053a) (w 0xcc1d9824b0662 0x17c049814703fe 0x2c18583bb02ee 0x6140c18111000a))))) (q (q (q (q (w 0x644188803d001e 0xdbc0a1815904ca 0x160238099004a 0x52422980430385) (w 0x3dc1d883308017 0xc4400580050552 0x17c21082650322 0x2641b7815902ee)) (q (w 0x7b41984005804a 0x37c0a4804701ee 0xdbc02f808f0166 0x5dc01280050132) (w 0x160ac84210286 0x17402182510455 0x1407680e901ca 0xbc014400582b2))) (q (q (w 0x67c05d814906ce 0x452005c0ed02b2 0x3a402e800b01b2 0x6402980268017) (w 0x5dc216805d0862 0x46413281590322 0x26403d80150176 0x2e0ac80050016)) (q (w 0x1400580b301cd 0x3ec19640058132 0x50c07880870206 0xb0403a805f0156) (w 0x9fc1ba400b8132 0x7e4005400f86f6 0x108403380b700f2 0x6d409b840d04c2)))) (q (q (q (w 0xaa407b8091018e 0x1404c815901ce 0x5608483148017 0x25c04a81fd01c1) (w 0x6604c827f0672 0x25c04a81fb058d 0x1d40078019066a 0x2c02382c10132)) (q (w 0x2dc03c800500d6 0x984210806700be 0x31c0da8137081a 0x56404c80e70122) (w 0x103412783f88017 0xec16140198132 0x2440ac809902ee 0x9e0028000804b))) (q (q (w 0x24409d801d0325 0x5240128401011e 0x56400580270032 0x4d402e400b8132) (w 0xf1a00cc00b025e 0x35200ec3c904fe 0x7a414e80ab0516 0x9e2012c09b00b6)) (q (w 0x26416180278042 0xa600c800502b2 0xbe12880ff0065 0x1d2019c01904f1) (w 0x9419a403b8132 0x17c0ac83d306ea 0x1404c80290582 0x172021c27b0076))))))) (q (q (q (q (q (q (w 0x14e1a880a90042 0x1402980430609 0xce01980190016 0x6ca021c0250675) (w 0x10c19b83ed0026 0xcc016808100a2 0xa4160805f02b2 0x140a180190376)) (q (w 0x9418440138076 0x17c0ac8013062e 0xec00280290582 0x26400c837c8027) (w 0x67a009c013004b 0xa6118818b021e 0x84c0c380970675 0x10c422881ab008e))) (q (q (w 0x564014805d00be 0x1d4015805d005e 0x1400c8013004a 0x174010800b0132) (w 0x4c00580050056 0xb0c00280268017 0x56400580190132 0x109a005c0050002)) (q (w 0x27c008815f04fe 0x9fc02240138582 0x9d4036401987aa 0x33c0068013070e) (w 0xd72009c0190162 0x4bc010c0bd04ea 0x44013c135004b 0xae006833f0053)))) (q (q (q (w 0x5dc22880a500b9 0xcfc015827102b2 0x3441ac402b801a 0x9e40ac804102ee) (w 0x264009802b0046 0x8a015c0ab001a 0x4c016c00d0016 0xf4c13a83ee805f)) (q (w 0x5d4217811a8067 0x2ac009800d0516 0x55401040138056 0x17c009840e8077) (w 0x9d404140138056 0x3404c837506fa 0xfe01f81428057 0x4e017802b0026))) (q (q (w 0x4c030402b8676 0x34017802b0022 0x340ab803a8027 0x5600a800c8057) (w 0xbe20182dd01c5 0x3404c80ad06e9 0x3cc01282708077 0x2fa012c00d01de)) (q (w 0x3bc01280110216 0x8c012c00d01e6 0x41c00380768087 0x264037804106b2) (w 0x412003c0d1001a 0x9e406880070082 0x94067800d0132 0x10cc19d40078086))))) (q (q (q (q (w 0x264008837d0286 0x340bb805f01ee 0xf40a14025800e 0x83c17382bb0236) (w 0xda401a811103aa 0x3dc22c821d005a 0x5404c800f0032 0x10e0068279026e)) (q (w 0x94021800b0209 0x3408580130132 0x1841d8803a804b 0x17c1388137002a) (w 0x1c07b800d02ee 0x12c0f64007804a 0xe1c13d838c804b 0x1c0a780488087))) (q (q (w 0x4cc027404581ee 0x2fc19d8043008a 0x5640b381650022 0x116003810d001a) (w 0x5ac04d80310065 0x9c40a7813d0256 0x5041c340318076 0xcc01f80fa808f)) (q (w 0x4c006802b08ca 0xae01d800701ee 0x58c01984650041 0x11c09580310136) (w 0x11401d80610056 0x4340a780f7001a 0x442010c019000e 0xee4082803508d2)))) (q (q (q (w 0x9e4011815902ca 0x84086800d0132 0xdc11c4007800e 0x34102841f025e) (w 0x13c03480728043 0x26c00681e900be 0x4c13880210066 0x18401d80150072)) (q (w 0x860068271026e 0x2fc0c781610201 0x340088227044a 0x10e405f402b883a) (w 0xac00680110816 0x10a41048207015e 0x25404d842b03fa 0x4031807503d2))) (q (q (w 0x2641be8013019e 0x3401080110676 0x340ce80208057 0xc405480be8063) (w 0x3d41a88237044e 0x3401080110056 0xeac13d83ba8057 0x5940b080be8063)) (q (w 0x1f40124033801a 0x2641be834b00be 0x9600680110676 0x50c01280c90761) (w 0x33c118804301fa 0x2641be8033000e 0x8ec03580bf0676 0x5400680210022)))))) (q (q (q (q (q (w 0x32012c0cf0002 0x23405140338016 0x1d406b80bf04a2 0xcec04c8001015e) (w 0x3400880330086 0x1c067802501e2 0x9601581c90042 0xd61238267046d)) (q (w 0x3cc01a825b0301 0x11940064035801a 0x75c0ed820e806f 0x87401b842b0136) (w 0x264008837d0032 0x9401a80f1001a 0x4c00380210056 0x802010c025014e))) (q (q (w 0x9fc1c3402586ae 0x9fc05e402b8716 0x8bc04240038006 0xb8c108820f02fa) (w 0x75c01782ab03ce 0xfaa017c25d0806 0x1ba01ac3d304fe 0xd40fc802104c2)) (q (w 0x374009802b005e 0x84068807901e2 0x340678007004a 0xe402c80ca8027) (w 0x724045801c804b 0xbe20881930342 0xbc07880fd0849 0xac0a1803d0112)))) (q (q (q (w 0x17c09b80150066 0x1c006801302ee 0x26400780190042 0xa003c021001a) (w 0x5840b28021026a 0x8413c800d000e 0x4e03280d2800f 0x1e01080070045)) (q (w 0xf1a00cc12f0005 0x32010c3cd04ea 0xa40064027804e 0xa6003800d01f2) (w 0x6600681350031 0xbb4162807f0111 0x72400e81a502e6 0x92c127826f01e2))) (q (q (w 0x3c0b280710446 0xac04c8143000e 0xa400680230016 0x52014c0290032) (w 0x33c19d80130002 0x36c06e809906fa 0x864055845701ea 0x9c413c821f001a)) (q (w 0x9e2000c0070052 0x3400082c10186 0x10c00d80f0800f 0x2c0dd8249007a) (w 0x3404c837d0286 0x63c0d880d7002a 0x89407680c10062 0x2fc09681130216))))) (q (q (q (q (w 0x4160800d044e 0x3b40c6800704f2 0x9e400082c1001a 0x89c05f811304da) (w 0x7a005c279000e 0x41608099013a 0x115c0058005001a 0x4160800d01da)) (q (w 0x3b42168279000e 0x3400082c104f2 0x4d40208002800b 0x4400082c101ca) (w 0xaa001c00d000a 0xb0411d802500f6 0x264008800f0002 0xd542084007801a))) (q (q (w 0x22c14e81a10516 0x724016802b0196 0xe400380f10326 0x4404c800f002a) (w 0x5dc02f8005026e 0x4400e800d0006 0x44044800d000a 0x62001c00d000a)) (q (w 0x3400280078022 0x4160800303c6 0xc0b280068007 0x3ac13c4005801a) (w 0x41608005017e 0xc0ac816102ca 0x161388003801a 0x5a003c0030045)))) (q (q (q (w 0x416080ed0132 0x3b40028449001a 0x8c00680010582 0x31408b400b8006) (w 0x304005800502ee 0x4160800d01da 0x16400480f0801f 0x11c02f809900ae)) (q (w 0x60411a82610166 0x2d407680c708b6 0x2c09b80150072 0xec00680010582) (w 0xc0028007001e 0x1c0268020800f 0x416080b3008e 0x9a000c00b0006))) (w 0x18400080050006 0x6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640157 : (runProg 5 (evenMask 217) (s1640157,get4 s1640157 0) p1640157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h31 h59 h61 h64 h92 h99 h101 h103 h104 h119
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u111 := (R (R (R u103 (R (R Z2005 u99 99) u101 101) 103) u104 104) u119 119)
  have u71 := (R (R (R u103 (R (R Z2007 u99 99) u101 101) 103) u104 104) u119 119)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u55 := (R u64 (R u63 Z3234 63) 64)
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u95 := (R u127 (R u111 Z3262 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u7 := (R u71 Z300 71)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s1640157 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2647,Z4167,(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z825 u79 79) u112 112),(R u64 (R u63 Z3273 63) 64),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1280,(R Z3897 u79 79),Z1280,Z1280⟩,⟨(R u34 (R u1 Z1669 1) 34),Z4050,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z237 65),Z2783,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 (R u82 Z998 82) 92),Z3465,(R u92 (R u82 Z998 82) 92),(R u92 (R u82 Z998 82) 92)⟩,⟨(R u92 Z1421 92),Z3945,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2064,Z4075,Z2064,Z2064⟩⟩,⟨⟨Z565,(R (R Z2935 u59 59) u61 61),Z565,Z565⟩,⟨Z1074,Z3620,Z1074,Z1074⟩,⟨(R (R Z1470 u31 31) u61 61),Z3984,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2242,(R Z4120 u107 107),Z2242,Z2242⟩⟩,⟨⟨Z778,(R u92 Z3112 92),Z778,Z778⟩,⟨Z1188,Z3799,Z1188,Z1188⟩,⟨Z1539,Z4021,Z1539,Z1539⟩,⟨Z2539,Z4144,Z2539,Z2539⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2680,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z3328,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1296 18),(R Z3919 u79 79),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u98 Z1737 98),Z4058,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u103 (R u71 Z342 71) 103),Z2799,(R u103 (R u71 Z342 71) 103),(R u103 (R u71 Z342 71) 103)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z3496,(R u92 (R u82 Z1011 82) 92),(R u92 (R u82 Z1011 82) 92)⟩,⟨(R u92 Z1427 92),Z3956,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R (R Z2112 u107 107) u109 109),(R Z4085 u112 112),(R (R Z2112 u107 107) u109 109),(R (R Z2112 u107 107) u109 109)⟩⟩,⟨⟨Z621,(R (R Z2961 u123 123) u125 125),Z621,Z621⟩,⟨(R u82 Z1113 82),Z3719,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3991,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2329,(R Z4129 u109 109),Z2329,Z2329⟩⟩,⟨⟨Z784,(R (R Z3224 u125 125) u128 128),Z784,Z784⟩,⟨Z1213,Z3830,Z1213,Z1213⟩,⟨Z1546,Z4032,Z1546,Z1546⟩,⟨(R u34 (R u18 Z2561 18) 34),Z4152,(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z2726 u55 55) u61 61),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u82 Z910 82),Z3339,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u92 (R u82 Z1325 82) 92),Z3927,(R u92 (R u82 Z1325 82) 92),(R u92 (R u82 Z1325 82) 92)⟩,⟨(R Z1769 u39 39),Z4066,(R Z1769 u39 39),(R Z1769 u39 39)⟩⟩,⟨⟨(R u65 Z449 65),Z2898,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1038,Z3543,Z1038,Z1038⟩,⟨(R u92 Z1436 92),(R Z3968 u79 79),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u98 Z2148 98),Z4090,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨Z671,Z2998,Z671,Z671⟩,⟨(R (R Z1151 u31 31) u55 55),Z3741,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1501,Z4003,Z1501,Z1501⟩,⟨(R u64 Z2454 64),(R Z4134 u112 112),(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z790,(R u64 (R u63 Z3265 63) 64),Z790,Z790⟩,⟨Z1224,Z3849,Z1224,Z1224⟩,⟨(R (R Z1627 u28 28) u31 31),(R Z4039 u107 107),(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨(R u98 (R u82 Z2587 82) 98),Z4158,(R u98 (R u82 Z2587 82) 98),(R u98 (R u82 Z2587 82) 98)⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z2750 u101 101) u119 119) u125 125),Z159,Z159⟩,⟨Z934,Z3460,Z934,Z934⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),Z3936,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z1363 u28 28) u31 31) u59 59)⟩,⟨Z1860,Z4071,Z1860,Z1860⟩⟩,⟨⟨Z518,(R (R (R Z2910 u104 104) u119 119) u128 128),Z518,Z518⟩,⟨Z1063,Z3578,Z1063,Z1063⟩,⟨(R u92 Z1440 92),(R Z3977 u79 79),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R (R Z2195 u47 47) u59 59),Z4098,(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩,⟨⟨(R (R (R Z748 u7 7) u31 31) u47 47),Z3013,(R (R (R Z748 u7 7) u31 31) u47 47),(R (R (R Z748 u7 7) u31 31) u47 47)⟩,⟨(R u71 Z1158 71),Z3765,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1530,Z4012,Z1530,Z1530⟩,⟨Z2511,(R Z4138 u112 112),Z2511,Z2511⟩⟩,⟨⟨Z797,(R u64 (R u63 Z3269 63) 64),Z797,Z797⟩,⟨Z1236,Z3875,Z1236,Z1236⟩,⟨Z1659,Z4044,Z1659,Z1659⟩,⟨(R (R (R Z2641 u99 99) u119 119) u123 123),Z4163,(R (R (R Z2641 u99 99) u119 119) u123 123),(R (R (R Z2641 u99 99) u119 119) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2673,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u64 (R u63 Z3274 63) 64),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1282,(R Z3909 u112 112),Z1282,Z1282⟩,⟨(R u98 (R u65 Z1694 65) 98),Z4052,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨Z249,Z2788,Z249,Z249⟩,⟨(R u82 Z1000 82),Z3467,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u92 Z1424 92),Z3946,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2065,Z4076,Z2065,Z2065⟩⟩,⟨⟨(R Z588 u28 28),(R (R Z2938 u59 59) u61 61),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u82 Z1103 82),Z3632,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3986,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R Z2271 u107 107) u112 112),(R Z4122 u107 107),(R (R Z2271 u107 107) u112 112),(R (R Z2271 u107 107) u112 112)⟩⟩,⟨⟨Z781,(R (R Z3118 u123 123) u128 128),Z781,Z781⟩,⟨Z1190,Z3803,Z1190,Z1190⟩,⟨Z1540,(R Z4025 u112 112),Z1540,Z1540⟩,⟨Z2541,Z4146,Z2541,Z2541⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2690,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z3333,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u92 (R u82 Z1316 82) 92),Z3921,(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩,⟨(R u98 Z1739 98),Z4061,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u103 (R u71 Z345 71) 103),Z2802,(R u103 (R u71 Z345 71) 103),(R u103 (R u71 Z345 71) 103)⟩,⟨Z1023,Z3538,Z1023,Z1023⟩,⟨(R u92 Z1430 92),Z3959,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u34 Z2125 34),(R Z4086 u112 112),(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩,⟨⟨Z622,Z2965,Z622,Z622⟩,⟨(R u82 Z1115 82),Z3722,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3992,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2333,(R Z4131 u109 109),Z2333,Z2333⟩⟩,⟨⟨Z785,(R (R Z3225 u125 125) u128 128),Z785,Z785⟩,⟨Z1215,Z3835,Z1215,Z1215⟩,⟨Z1551,Z4033,Z1551,Z1551⟩,⟨(R u98 (R u82 Z2577 82) 98),Z4154,(R u98 (R u82 Z2577 82) 98),(R u98 (R u82 Z2577 82) 98)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2733,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 (R Z916 u66 66) 82),Z3366,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u92 (R u82 Z1329 82) 92),(R Z3929 u107 107),(R u92 (R u82 Z1329 82) 92),(R u92 (R u82 Z1329 82) 92)⟩,⟨(R u34 Z1802 34),(R Z4068 u107 107),(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z2906 u104 104) u119 119) u128 128),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1051,Z3574,Z1051,Z1051⟩,⟨(R u92 Z1437 92),(R (R Z3970 u79 79) u107 107),(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R u98 Z2157 98),Z4092,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨Z701,Z3003,Z701,Z701⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z3756,(R (R (R Z1153 u7 7) u31 31) u55 55),(R (R (R Z1153 u7 7) u31 31) u55 55)⟩,⟨Z1506,Z4006,Z1506,Z1506⟩,⟨(R Z2457 u47 47),(R Z4135 u112 112),(R Z2457 u47 47),(R Z2457 u47 47)⟩⟩,⟨⟨Z792,(R u64 (R u63 Z3266 63) 64),Z792,Z792⟩,⟨Z1226,Z3860,Z1226,Z1226⟩,⟨(R u92 Z1643 92),(R Z4040 u109 109),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2604,Z4160,Z2604,Z2604⟩⟩⟩,⟨⟨⟨(R Z218 u7 7),(R (R (R Z2752 u101 101) u119 119) u125 125),(R Z218 u7 7),(R Z218 u7 7)⟩,⟨Z935,Z3462,Z935,Z935⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),Z3938,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z1364 u28 28) u31 31) u59 59)⟩,⟨Z1872,Z4072,Z1872,Z1872⟩⟩,⟨⟨Z519,Z2912,Z519,Z519⟩,⟨Z1064,Z3579,Z1064,Z1064⟩,⟨(R u92 Z1444 92),(R Z3979 u79 79),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2229,Z4100,Z2229,Z2229⟩⟩,⟨⟨(R (R (R Z749 u7 7) u31 31) u47 47),Z3015,(R (R (R Z749 u7 7) u31 31) u47 47),(R (R (R Z749 u7 7) u31 31) u47 47)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3786,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1533,Z4014,Z1533,Z1533⟩,⟨Z2525,(R Z4139 u112 112),Z2525,Z2525⟩⟩,⟨⟨Z815,(R u64 (R u63 Z3270 63) 64),Z815,Z815⟩,⟨Z1247,Z3881,Z1247,Z1247⟩,⟨(R u34 (R u1 Z1663 1) 34),Z4046,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨(R (R Z2642 u119 119) u123 123),Z4164,(R (R Z2642 u119 119) u123 123),(R (R Z2642 u119 119) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2678,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z3317,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1283,Z3916,Z1283,Z1283⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z4055 u109 109),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z261,Z2793,Z261,Z261⟩,⟨(R u92 (R u82 Z1007 82) 92),Z3488,(R u92 (R u82 Z1007 82) 92),(R u92 (R u82 Z1007 82) 92)⟩,⟨(R u92 Z1425 92),(R Z3951 u109 109),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2076,Z4077,Z2076,Z2076⟩⟩,⟨⟨(R Z590 u28 28),(R (R Z2959 u123 123) u125 125),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u82 Z1107 82),Z3639,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3987,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R (R Z2299 u47 47) u61 61),(R Z4123 u107 107),(R (R Z2299 u47 47) u61 61),(R (R Z2299 u47 47) u61 61)⟩⟩,⟨⟨Z782,Z3177,Z782,Z782⟩,⟨Z1210,Z3806,Z1210,Z1210⟩,⟨Z1541,Z4027,Z1541,Z1541⟩,⟨(R u34 (R u18 Z2551 18) 34),Z4148,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z3335,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1319 82),Z3923,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1742 98),Z4063,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨Z353,Z2859,Z353,Z353⟩,⟨Z1025,Z3539,Z1025,Z1025⟩,⟨(R u92 Z1432 92),(R Z3964 u79 79),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u34 Z2126 34),Z4088,(R u34 Z2126 34),(R u34 Z2126 34)⟩⟩,⟨⟨Z634,Z2991,Z634,Z634⟩,⟨(R u82 Z1120 82),Z3735,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z3999 u112 112),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2374,(R Z4132 u109 109),Z2374,Z2374⟩⟩,⟨⟨Z786,(R (R Z3226 u125 125) u128 128),Z786,Z786⟩,⟨Z1217,Z3840,Z1217,Z1217⟩,⟨(R u64 Z1621 64),Z4035,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u98 (R u82 Z2583 82) 98),Z4156,(R u98 (R u82 Z2583 82) 98),(R u98 (R u82 Z2583 82) 98)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z2747 u101 101) u119 119) u125 125),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z917,Z3412,Z917,Z917⟩,⟨(R u82 Z1332 82),(R Z3931 u112 112),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u34 Z1812 34),(R Z4069 u109 109),(R u34 Z1812 34),(R u34 Z1812 34)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2907 u119 119) u128 128),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1053,Z3575,Z1053,Z1053⟩,⟨(R u92 Z1438 92),(R (R Z3972 u79 79) u112 112),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u98 Z2160 98),Z4094,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨(R (R Z746 u7 7) u47 47),Z3004,(R (R Z746 u7 7) u47 47),(R (R Z746 u7 7) u47 47)⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z3758,(R (R (R Z1154 u7 7) u31 31) u55 55),(R (R (R Z1154 u7 7) u31 31) u55 55)⟩,⟨Z1527,Z4008,Z1527,Z1527⟩,⟨Z2488,(R Z4136 u112 112),Z2488,Z2488⟩⟩,⟨⟨Z795,(R u64 (R u63 Z3267 63) 64),Z795,Z795⟩,⟨Z1228,Z3861,Z1228,Z1228⟩,⟨(R u92 Z1644 92),(R Z4041 u112 112),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R (R Z2616 u55 55) u59 59),Z4161,(R (R Z2616 u55 55) u59 59),(R (R Z2616 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z2753,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z967,Z3463,Z967,Z967⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),Z3939,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z1366 u28 28) u31 31) u59 59)⟩,⟨(R u34 Z1911 34),Z4073,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨Z522,(R (R Z2933 u59 59) u61 61),Z522,Z522⟩,⟨Z1070,Z3591,Z1070,Z1070⟩,⟨Z1447,(R Z3980 u79 79),Z1447,Z1447⟩,⟨Z2230,(R (R Z4115 u107 107) u112 112),Z2230,Z2230⟩⟩,⟨⟨(R (R (R Z750 u7 7) u31 31) u47 47),Z3071,(R (R (R Z750 u7 7) u31 31) u47 47),(R (R (R Z750 u7 7) u31 31) u47 47)⟩,⟨Z1182,Z3787,Z1182,Z1182⟩,⟨Z1535,Z4016,Z1535,Z1535⟩,⟨Z2537,(R Z4140 u112 112),Z2537,Z2537⟩⟩,⟨⟨Z817,(R u64 (R u63 Z3271 63) 64),Z817,Z817⟩,⟨Z1248,Z3895,Z1248,Z1248⟩,⟨(R u34 (R u1 Z1666 1) 34),Z4048,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨(R (R (R Z2645 u99 99) u119 119) u123 123),Z4165,(R (R (R Z2645 u99 99) u119 119) u123 123),(R (R (R Z2645 u99 99) u119 119) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2679,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z3325,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1285,Z3918,Z1285,Z1285⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z4056 u112 112),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u103 (R u71 Z336 71) 103),Z2794,(R u103 (R u71 Z336 71) 103),(R u103 (R u71 Z336 71) 103)⟩,⟨(R u82 Z1009 82),Z3495,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u92 Z1426 92),(R Z3952 u112 112),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2077,Z4078,Z2077,Z2077⟩⟩,⟨⟨Z618,(R (R Z2960 u123 123) u125 125),Z618,Z618⟩,⟨(R u82 Z1109 82),Z3642,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1490,Z3988,Z1490,Z1490⟩,⟨(R (R Z2300 u47 47) u61 61),(R (R Z4124 u109 109) u112 112),(R (R Z2300 u47 47) u61 61),(R (R Z2300 u47 47) u61 61)⟩⟩,⟨⟨Z783,Z3220,Z783,Z783⟩,⟨Z1212,Z3809,Z1212,Z1212⟩,⟨Z1542,Z4030,Z1542,Z1542⟩,⟨(R u34 (R u18 Z2557 18) 34),Z4150,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2722 u55 55) u61 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z906 82),Z3337,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1323 82),Z3925,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z4064,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨(R u1 Z426 1),(R u64 Z2870 64),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1037,Z3540,Z1037,Z1037⟩,⟨(R u92 Z1433 92),(R Z3966 u79 79),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u98 Z2145 98),Z4089,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨(R (R Z666 u79 79) u109 109),Z2992,(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨Z1129,Z3739,Z1129,Z1129⟩,⟨Z1500,(R Z4000 u112 112),Z1500,Z1500⟩,⟨Z2375,(R Z4133 u112 112),Z2375,Z2375⟩⟩,⟨⟨Z787,(R (R Z3227 u125 125) u128 128),Z787,Z787⟩,⟨Z1223,Z3841,Z1223,Z1223⟩,⟨(R u64 Z1622 64),Z4037,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u98 (R u82 Z2586 82) 98),Z4157,(R u98 (R u82 Z2586 82) 98),(R u98 (R u82 Z2586 82) 98)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2748 u119 119) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z922,Z3434,Z922,Z922⟩,⟨Z1341,Z3934,Z1341,Z1341⟩,⟨(R u98 Z1839 98),(R Z4070 u112 112),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R Z484 u2 2),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨Z1058,Z3577,Z1058,Z1058⟩,⟨(R u92 Z1439 92),(R Z3975 u79 79),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R (R Z2193 u47 47) u59 59),Z4096,(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z3010,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z3763,(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨Z1528,Z4010,Z1528,Z1528⟩,⟨Z2499,(R Z4137 u112 112),Z2499,Z2499⟩⟩,⟨⟨Z796,(R u64 (R u63 Z3268 63) 64),Z796,Z796⟩,⟨Z1235,Z3866,Z1235,Z1235⟩,⟨(R (R Z1656 u95 95) u128 128),Z4043,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨(R (R Z2620 u55 55) u59 59),Z4162,(R (R Z2620 u55 55) u59 59),(R (R Z2620 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z2781,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u18 Z983 18),Z3464,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z3940 u79 79),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1948 98),Z4074,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z531,(R (R Z2934 u59 59) u61 61),Z531,Z531⟩,⟨Z1072,Z3614,Z1072,Z1072⟩,⟨(R (R Z1469 u31 31) u61 61),Z3982,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2233,(R Z4118 u107 107),Z2233,Z2233⟩⟩,⟨⟨Z777,(R (R Z3095 u28 28) u59 59),Z777,Z777⟩,⟨Z1185,Z3789,Z1185,Z1185⟩,⟨Z1536,Z4019,Z1536,Z1536⟩,⟨Z2538,Z4142,Z2538,Z2538⟩⟩,⟨⟨Z820,(R u64 (R u63 Z3272 63) 64),Z820,Z820⟩,⟨Z1268,Z3896,Z1268,Z1268⟩,⟨(R u34 (R u1 Z1668 1) 34),Z4049,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨(R (R (R Z2646 u99 99) u119 119) u123 123),Z4166,(R (R (R Z2646 u99 99) u119 119) u123 123),(R (R (R Z2646 u99 99) u119 119) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640157 ok1640157)
