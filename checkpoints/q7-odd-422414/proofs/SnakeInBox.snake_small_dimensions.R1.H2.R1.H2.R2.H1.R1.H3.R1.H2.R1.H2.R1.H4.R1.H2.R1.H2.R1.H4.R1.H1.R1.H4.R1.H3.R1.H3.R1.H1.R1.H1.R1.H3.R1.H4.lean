import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133055537627226) (lf 155655) (lf 155655)) (lf 97318457376912) (lf 119311441666201) (lf 3342661)) (node (lf 5570453523) (lf 101716906541208) (lf 108203214782563297027211302) (lf 3539321)) (node (lf 1302559) (lf 56630151028807) (lf 65428660183123) (lf 119857237147676)) (node (lf 12416589993) (lf 100949364644900102929432590) (lf 974911) (lf 12214730806))) (node (node (node (lf 1663117) (lf 15436021862) (lf 1663117) (lf 1663117)) (lf 133053122248883) (lf 120960977617050) (lf 3178841)) (node (lf 117659959279767) (lf 35738222026781) (lf 1049465172316979368) (lf 83572547584016)) (node (lf 2080579601) (lf 14027399367) (lf 68727597867123) (lf 14362591262)) (node (lf 129204361732267) (lf 14027448521) (lf 3473695) (lf 12483264570))) (node (node (lf 25840603766799) (lf 16443220149) (lf 6376087631) (lf 3359079)) (node (lf 50029859676187) (lf 4362592315) (lf 129758144512170) (lf 9664593936)) (node (lf 1482925) (lf 120410416455883) (lf 66528440295481) (lf 1753123)) (node (lf 12685025453) (lf 133055538430163) (lf 3359023) (lf 827459))) (node (node (lf 1187857) (lf 101167352135830) (lf 133056343867619) (lf 3441009)) (node (lf 120409073901723) (lf 4362543153) (lf 7584211023) (lf 15369175064)) (node (lf 127005338443943) (lf 14027432139) (lf 8255266875) (lf 126455514972206)) (node (lf 96768768688294) (lf 119311441748167) (lf 3440955) (lf 13825409102)))) (node (node (node (node (lf 4764852231) (lf 15436914790) (lf 4764852231) (lf 4764852231)) (lf 63225610018867) (lf 52233044189267) (lf 3162443)) (node (lf 116560313417877) (lf 94905178124558541550665754) (lf 127558852821158) (lf 3391869)) (node (lf 6375596047) (lf 118211393167559) (lf 111830139851395719213236274) (lf 128653330300956)) (node (lf 15637881001) (lf 114363102478534) (lf 14093861976347205419070) (lf 12482773050))) (node (node (node (lf 1400987) (lf 15704457322) (lf 1400987) (lf 1400987)) (lf 4094074931) (lf 68725718605909) (lf 3440987)) (node (lf 101715094462613) (lf 68723570860061) (lf 59930564976683) (lf 95667175669776)) (node (lf 4362313753) (lf 14564335817) (lf 68727597867093) (lf 126454441230366)) (node (lf 129205167055019) (lf 941365585509941392) (lf 3195173) (lf 14630469696))) (node (node (lf 43433863536647) (lf 65424767508531) (lf 14832836817) (lf 3506535)) (node (lf 32437673615379) (lf 4228341815) (lf 1941613) (lf 85772107743256)) (node (lf 1368103) (lf 14698520779) (lf 13872496543863466164312) (lf 15704342563)) (node (lf 8707709976289488486540) (lf 6241853525) (lf 3506479) (lf 917571))) (node (node (lf 97316511015049) (lf 66524279136309) (lf 893029) (lf 3359091)) (node (lf 6241361947) (lf 680003) (lf 7449960495) (lf 133051108442136)) (node (lf 126455515512999) (lf 15906513101) (lf 68727732019261) (lf 11677925422)) (node (lf 1450033) (lf 118761685926086) (lf 3350935) (lf 1876182)))) (node (node (node (node (lf 110511187435657) (lf 16241279077) (lf 110511187435657) (lf 110511187435657)) (lf 92484965266054652776169490) (lf 50033349713947) (lf 3440975)) (node (lf 30238650327047) (lf 103916399583387) (lf 1908841) (lf 3539325)) (node (lf 87421510402190) (lf 117661570236615) (lf 134706483585203) (lf 10469998620)) (node (lf 58827026571307) (lf 113813011087502) (lf 3293443) (lf 119859250413626))) (node (node (node (lf 10537279629) (lf 1015920) (lf 10537279629) (lf 10537279629)) (lf 12416622771) (lf 68725718491165) (lf 3244381)) (node (lf 119309428007061) (lf 68723570810909) (lf 109412288176133265261609002) (lf 9664225296)) (node (lf 352291) (lf 15638012041) (lf 8121147507) (lf 10604183582)) (node (lf 4094009387) (lf 63228026183699) (lf 3326245) (lf 15704342592))) (node (node (lf 13892722831) (lf 93696104730989123407855638) (lf 14765719760) (lf 3441003)) (node (lf 10671595675) (lf 4228309023) (lf 68727060930637) (lf 100065759117336)) (node (lf 30239724199943) (lf 15772377291) (lf 8389615731) (lf 102266258800686)) (node (lf 25841409253391) (lf 14832804051) (lf 3309875) (lf 14362984526))) (node (node (lf 792713258540826760) (lf 66524279136281) (lf 1941733) (lf 3506547)) (node (lf 121506572181645) (lf 1679561) (lf 62129856946281) (lf 10469269532)) (node (lf 3288670247) (lf 15906480269) (lf 14020088513050675216444) (lf 12214362166)) (node (lf 62126769446959) (lf 118211594469526) (lf 3473729) (lf 16242098290)))) (node (node (node (node (lf 109962438312073) (lf 1876092) (lf 109962438312073) (lf 109962438312073)) (lf 133602945179827) (lf 104576584825607806998102042) (lf 3293521)) (node (lf 118209782210711) (lf 103366643826842) (lf 66527500754985) (lf 3441023)) (node (lf 87421510402190) (lf 5436416071) (lf 134156727763122) (lf 102265185058846)) (node (lf 10994736874783114616866) (lf 62127843434513) (lf 3514795) (lf 128655343566906))) (node (node (lf 95118293082253) (lf 12685090997) (lf 14832853149) (lf 3514795)) (node (lf 972878684850667656) (lf 103916332548268) (lf 130307900334251) (lf 9664503824)) (node (lf 10773348927599370633250) (lf 58829979623499) (lf 7986896951) (lf 12482723875)) (node (lf 7315365933) (lf 133605361361107) (lf 3326247) (lf 1015872))) (node (node (lf 11745353871) (lf 101717107957911) (lf 106994141352965631956762658) (lf 3309933)) (node (lf 14698127515) (lf 4362592305) (lf 130307833233612) (lf 113259898847256)) (node (lf 88858040197222780681601030) (lf 7315497035) (lf 8255332459) (lf 14362722350)) (node (lf 91277957943849737030778894) (lf 16443449557) (lf 3473719) (lf 126457662455886))) (node (node (lf 936845489248256136) (lf 66524279021593) (lf 65427854876711) (lf 3408249)) (node (lf 990895282651873428) (lf 1876173) (lf 13577312605488510992432) (lf 10469507100)) (node (lf 11879653543) (lf 52232238784527) (lf 1007711) (lf 12214640694)) (node (lf 62126769446929) (lf 14564384981) (lf 3195205) (lf 15369715802))))) (node (node (node (node (node (lf 548883) (lf 14630715482) (lf 548883) (lf 548883)) (lf 97318323159184) (lf 14564368537) (lf 3211591)) (node (lf 99516339658901) (lf 1531963) (lf 128108608413863) (lf 3187075)) (node (lf 6375596059) (lf 56630151012359) (lf 65428660183091) (lf 10469810204)) (node (lf 11879653513) (lf 100949364644899552838074382) (lf 909407) (lf 133053121708086))) (node (node (node (lf 1269903) (lf 15436054630) (lf 1269903) (lf 1269903)) (lf 133053390684339) (lf 120960977551514) (lf 3342681)) (node (lf 1253401) (lf 68723839311931) (lf 128108407095464) (lf 85771570872336)) (node (lf 4362330137) (lf 14564270279) (lf 66528306159701) (lf 119857371365406)) (node (lf 12550774955) (lf 14027448465) (lf 3490079) (lf 548928))) (node (node (lf 43432789811215) (lf 9002857885867424759956) (lf 6376087583) (lf 3408231)) (node (lf 32437539397651) (lf 4362592311) (lf 129758144315562) (lf 133050571571216)) (node (lf 1876141) (lf 129206509478091) (lf 66528306077753) (lf 14630469667)) (node (lf 15906250925) (lf 1744981) (lf 3408175) (lf 1876035))) (node (node (lf 5435957263) (lf 101167352037526) (lf 133056612303075) (lf 3457393)) (node (lf 14698373275) (lf 11806208975238779568176) (lf 7584210991) (lf 126454038577176)) (node (lf 127005875314855) (lf 14832738507) (lf 8255135803) (lf 128654538260526)) (node (lf 96768768688270) (lf 119311441748119) (lf 3473723) (lf 13825441870)))) (node (node (node (node (lf 2617434119) (lf 15704342629) (lf 2617434119) (lf 2617434119)) (lf 63225878454323) (lf 52233044189259) (lf 3293515)) (node (lf 1237015) (lf 94905178124558541550600218) (lf 1044962122311188646) (lf 3416479)) (node (lf 17044242358287) (lf 127007486189767) (lf 111830139851395168316571698) (lf 10469900316)) (node (lf 15637749897) (lf 936862535504150670) (lf 3162371) (lf 12482797626))) (node (node (node (lf 1663131) (lf 15704490090) (lf 1663131) (lf 1663131)) (lf 4094107701) (lf 68725718605901) (lf 3473755)) (node (lf 119307280507029) (lf 68723839311925) (lf 61030076801099) (lf 100065222246416)) (node (lf 4362313745) (lf 15638077641) (lf 68727597867061) (lf 128653464518686)) (node (lf 15772016811) (lf 1728595) (lf 3227941) (lf 827456))) (node (node (lf 43433863667727) (lf 65424767508519) (lf 1810649) (lf 3539303)) (node (lf 50029859659795) (lf 4228341807) (lf 68727060930667) (lf 86871619387416)) (node (lf 30239724216359) (lf 129207314800843) (lf 13872496543863466164280) (lf 16241279011)) (node (lf 1433647) (lf 7852466261) (lf 3522863) (lf 16241279043))) (node (node (lf 114908697059465) (lf 35737953558553) (lf 958565) (lf 3391859)) (node (lf 6241624093) (lf 811075) (lf 7449927759) (lf 10201530392)) (node (lf 126456052383911) (lf 14027432077) (lf 68727329366077) (lf 11677958190)) (node (lf 62125695688749) (lf 972895731106496662) (lf 3375425) (lf 15436791910)))) (node (node (node (node (lf 110512261177481) (lf 16242221170) (lf 110512261177481) (lf 110512261177481)) (lf 92487031301390908245950482) (lf 104576584825608357357961290) (lf 3457359)) (node (lf 100615985504407) (lf 102816351084699) (lf 66528037642343) (lf 3359103)) (node (lf 10671571094) (lf 126457663258823) (lf 133605898215603) (lf 10603487262)) (node (lf 58827831877675) (lf 1712209) (lf 3350935) (lf 12483076154))) (node (node (node (lf 11611021453) (lf 16241328242) (lf 11611021453) (lf 11611021453)) (lf 12685058227) (lf 12839352759550854397980) (lf 3162463)) (node (lf 828746454143238280) (lf 68723570745373) (lf 109412288176133265261412394) (lf 113259361976336)) (node (lf 417827) (lf 8560262142083443769480) (lf 8121147495) (lf 10604216350)) (node (lf 7315234859) (lf 12470404363979179180050) (lf 3162407) (lf 917568))) (node (node (lf 96217938927759) (lf 93696104730989123407757334) (lf 1859683) (lf 3457387)) (node (lf 102815008792731) (lf 4228243487) (lf 68727060930605) (lf 102264782405656)) (node (lf 56628540203047) (lf 1679437) (lf 8389615723) (lf 11677466670)) (node (lf 91277957943850287122169894) (lf 16443416787) (lf 3359031) (lf 119860592590926))) (node (node (lf 936828446616682632) (lf 66524816023605) (lf 2007269) (lf 3539315)) (node (lf 121508719730837) (lf 1745097) (lf 62129722695761) (lf 95667980976156)) (node (lf 3825541159) (lf 1695823) (lf 14020088513050138345532) (lf 113261912113206)) (node (lf 62125695688721) (lf 1777753) (lf 3522881) (lf 1753208)))) (node (node (node (node (lf 1171597) (lf 128658296356966) (lf 1171597) (lf 1171597)) (lf 133603213615283) (lf 121510733439179) (lf 3162451)) (node (lf 100066162573463) (lf 103366643761306) (lf 66528037642313) (lf 3473791)) (node (lf 2080612377) (lf 5973286983) (lf 1099011914909499570) (lf 10603724830)) (node (lf 10994736881380184383522) (lf 12396576851988690042896) (lf 3547567) (lf 12483166266))) (node (node (lf 112710479126669) (lf 12416622741) (lf 14832803997) (lf 3162467)) (node (lf 972878684850651272) (lf 103916332548252) (lf 130307900137643) (lf 15369109520)) (node (lf 1417385) (lf 58829979639883) (lf 7986798647) (lf 524323)) (node (lf 11879686315) (lf 133605361377491) (lf 3162411) (lf 13825065027))) (node (node (lf 13892837519) (lf 101717107859607) (lf 106994141370980030466244642) (lf 3285391)) (node (lf 120409073885339) (lf 35738222010417) (lf 130307430383788) (lf 14362542104)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 8255332443) (lf 119858445107246)) (node (lf 97318524510375) (lf 16443482325) (lf 3522871) (lf 128656685744206))) (node (node (lf 936845489248239752) (lf 101717107974297) (lf 108203214782563847118798918) (lf 3424633)) (node (lf 990895282651873420) (lf 1876181) (lf 13577312605488510795824) (lf 10469531676)) (node (lf 12416524455) (lf 52232104534031) (lf 1007679) (lf 15369420854)) (node (lf 97318524526737) (lf 119311441764505) (lf 3227973) (lf 126458467762266))))) (node (node (node (node (node (lf 1161964990027153414) (lf 14630748250) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 1466419) (lf 14564270233) (lf 3293511)) (node (lf 117108525703317) (lf 33539064422427) (lf 127008828350631) (lf 3219847)) (node (lf 2080563215) (lf 12027628456416746422278) (lf 111830139851395719213367378) (lf 15369207836)) (node (lf 15637815465) (lf 114912858300615) (lf 909375) (lf 12214796342))) (node (node (node (lf 1400975) (lf 15704391786) (lf 1400975) (lf 1400975)) (lf 1482805) (lf 120410617757850) (lf 3359067)) (node (lf 5972893719) (lf 68723570860085) (lf 1925227) (lf 86871082516496)) (node (lf 4362330129) (lf 15638012103) (lf 66528306159669) (lf 10604027934)) (node (lf 15772000427) (lf 14027432081) (lf 3522847) (lf 13825065024))) (node (node (lf 43433863553039) (lf 1499191) (lf 6375989279) (lf 3424615)) (node (lf 50029725442067) (lf 4362592303) (lf 1062978719843958954) (lf 9664659472)) (node (lf 1876149) (lf 13893214411) (lf 66528305946681) (lf 1876003)) (node (lf 15906349229) (lf 5973385299) (lf 3440943) (lf 15435874371))) (node (node (lf 79724190736521) (lf 100617260679318) (lf 827491) (lf 3482023)) (node (lf 981886983952629915) (lf 581699) (lf 7449960551) (lf 128653061865496)) (node (lf 127005875364007) (lf 15906480331) (lf 68727732084845) (lf 11677859886)) (node (lf 96768768655502) (lf 119311441649815) (lf 3506491) (lf 14631485530)))) (node (node (node (node (lf 4765048839) (lf 15705350250) (lf 4765048839) (lf 4765048839)) (lf 32439284424723) (lf 51133398278219) (lf 3359055)) (node (lf 30238650343447) (lf 94905178124557991190806554) (lf 127558852591782) (lf 3441021)) (node (lf 86441664369572064459407374) (lf 127008023060679) (lf 134706483716307) (lf 133051376877596)) (node (lf 1400875) (lf 114363102478478) (lf 3187075) (lf 113262180548666))) (node (node (node (lf 1663147) (lf 16241279088) (lf 1663147) (lf 1663147)) (lf 7852204085) (lf 68725718605853) (lf 3490139)) (node (lf 101715094462601) (lf 68723839311917) (lf 58830516477995) (lf 102264245534736)) (node (lf 4362280977) (lf 14027399305) (lf 134706483601589) (lf 10604118046)) (node (lf 15772115115) (lf 63228026200147) (lf 3260709) (lf 1876032))) (node (node (lf 10671497359) (lf 65424633258023) (lf 1810641) (lf 3359083)) (node (lf 50031738740763) (lf 4228341791) (lf 62129722712141) (lf 10200834072)) (node (lf 56628003282983) (lf 14698537163) (lf 13872496543863466033208) (lf 983075)) (node (lf 26941189349415) (lf 7852499029) (lf 3162419) (lf 983107))) (node (node (lf 114908697043081) (lf 66524816023607) (lf 1876195) (lf 3424627)) (node (lf 103914386186389) (lf 630857) (lf 7449927727) (lf 10201563160)) (node (lf 126456052433063) (lf 15906611405) (lf 14020088513050675347548) (lf 102266795671606)) (node (lf 62125695688745) (lf 118761685926038) (lf 3408193) (lf 15705227370)))) (node (node (node (node (lf 110512261243017) (lf 983141) (lf 110512261243017) (lf 110512261243017)) (lf 92487031319405306755432466) (lf 104576584825608357357961242) (lf 3490127)) (node (lf 118208171548823) (lf 846779546229620890) (lf 62129454243913) (lf 3383707)) (node (lf 10671571086) (lf 126458200129735) (lf 134156727894226) (lf 95668115193886)) (node (lf 58827831894059) (lf 62127843434573) (lf 3449251) (lf 15369453626))) (node (node (node (lf 13758505101) (lf 16241361010) (lf 13758505101) (lf 13758505101)) (lf 12148170901) (lf 14832853205) (lf 3211615)) (node (lf 972861642219094152) (lf 103916399665309) (lf 109412288176132714901618730) (lf 14362476560)) (node (lf 811043) (lf 1663051) (lf 8121147447) (lf 11677319203)) (node (lf 4094042157) (lf 120410953392339) (lf 3211559) (lf 16241279040))) (node (node (lf 113810124972175) (lf 93696104730988573316399126) (lf 63229100089443) (lf 3506539)) (node (lf 120407194837147) (lf 35738356260913) (lf 110016382146554406048989228) (lf 10201071640)) (node (lf 56628003266567) (lf 5436448843) (lf 8389615707) (lf 11677491246)) (node (lf 91277957943850287122169870) (lf 14295916693) (lf 3408183) (lf 13825253454))) (node (node (lf 7674638247921714299016) (lf 66524816023593) (lf 1892455) (lf 3252619)) (node (lf 846763051944411276) (lf 1876169) (lf 62129722695729) (lf 100066027552796)) (node (lf 3825606697) (lf 52232238784587) (lf 1007735) (lf 14362787894)) (node (lf 62126769446957) (lf 66526426865689) (lf 3547567) (lf 1753212)))) (node (node (node (node (lf 1269901) (lf 15435956326) (lf 1269901) (lf 1269901)) (lf 133603213631667) (lf 121510733439131) (lf 3195219)) (node (lf 117658348617879) (lf 102816283967642) (lf 66528037642281) (lf 3506559)) (node (lf 2080612369) (lf 5973352521) (lf 133605831098546) (lf 10603749406)) (node (lf 102816082665643) (lf 14027448525) (lf 3383707) (lf 133053390143546))) (node (node (lf 1171471) (lf 16443187381) (lf 14832738461) (lf 3309923)) (node (lf 1269787) (lf 103916332482716) (lf 129207851638955) (lf 126453501706256)) (node (lf 1482921) (lf 12175256455500821782594) (lf 66528440393833) (lf 548899)) (node (lf 12684992683) (lf 119861130461395) (lf 3244331) (lf 1753155))) (node (node (lf 13892968591) (lf 100617327796375) (lf 133606435250403) (lf 3375473)) (node (lf 12550660251) (lf 4362575929) (lf 7584211051) (lf 119856968712216)) (node (lf 88859811120682653817520134) (lf 7315529805) (lf 8255332411) (lf 11677769774)) (node (lf 97318524510351) (lf 14832803989) (lf 3359035) (lf 13825343566))) (node (node (lf 3422740499) (lf 101717107875993) (lf 108203214782563847118798886) (lf 3449251)) (node (lf 8117414155484147122316) (lf 125358554317000) (lf 13577312605488242360368) (lf 113260167282716)) (node (lf 11342766217) (lf 100949364644900102929465414) (lf 974959) (lf 126456051843126)) (node (lf 97318524493969) (lf 14564384969) (lf 3260741) (lf 128657491050586))))) (node (node (node (node (node (lf 2617368583) (lf 15435874405) (lf 2617368583) (lf 2617368583)) (lf 32439284441139) (lf 1794139) (lf 3342663)) (node (lf 116560313385109) (lf 94905178124558541550665770) (lf 127558852821190) (lf 3375485)) (node (lf 6375596055) (lf 12027736542807803314182) (lf 111830139851395719213367346) (lf 126454307012636)) (node (lf 12416524425) (lf 114912858267791) (lf 778303) (lf 12214829110))) (node (node (node (lf 1663119) (lf 133056611369066) (lf 1663119) (lf 1663119)) (lf 3825639475) (lf 1810525) (lf 3391835)) (node (lf 5973155865) (lf 68723570860077) (lf 59930565173291) (lf 9663963152)) (node (lf 1946361873) (lf 13490512009) (lf 68727329415221) (lf 15369224222)) (node (lf 12550791339) (lf 14027399313) (lf 3178789) (lf 1753152))) (node (node (lf 25840603750407) (lf 31339772796967) (lf 1576312102422429726) (lf 3457383)) (node (lf 50031738724379) (lf 4362592287) (lf 129207784521898) (lf 9664692240)) (node (lf 125356406571176) (lf 129207314784459) (lf 66527500640313) (lf 15435874339)) (node (lf 15906218125) (lf 6241820755) (lf 3457327) (lf 15704342595))) (node (node (lf 114908697059469) (lf 1515577) (lf 860261) (lf 3539313)) (node (lf 4093878299) (lf 614467) (lf 7449960527) (lf 10201464856)) (node (lf 100067236446375) (lf 14832771277) (lf 68727732084797) (lf 133052584837166)) (node (lf 96218677297294) (lf 118211661586583) (lf 3522875) (lf 1753189)))) (node (node (node (node (lf 92919001391241) (lf 1876080) (lf 92919001391241) (lf 92919001391241)) (lf 63225878470707) (lf 52232909905995) (lf 3408207)) (node (lf 30238650327059) (lf 103916399648939) (lf 127008761233574) (lf 3473789)) (node (lf 87421577519247) (lf 127008023109831) (lf 134706483716275) (lf 10469965852)) (node (lf 32438747504683) (lf 114363102445710) (lf 3285391) (lf 14362820666))) (node (node (node (lf 909820593553129612) (lf 983152) (lf 909820593553129612) (lf 909820593553129612)) (lf 7852236853) (lf 68725718556701) (lf 3539291)) (node (lf 119307280490633) (lf 68723839311901) (lf 109412288176133265261609034) (lf 9664200720)) (node (lf 319523) (lf 15638143177) (lf 134705476960436) (lf 133051511095326)) (node (lf 1417261) (lf 50033483997203) (lf 3309861) (lf 15435874368))) (node (node (lf 11745239183) (lf 93696104730989123407855654) (lf 1777873) (lf 3391851)) (node (lf 50031738707987) (lf 4228309039) (lf 62129722712109) (lf 95667712540696)) (node (lf 56628540153895) (lf 15772278987) (lf 13872496543862660726840) (lf 100067235512366)) (node (lf 26941189316623) (lf 14564368595) (lf 3277107) (lf 1015875))) (node (node (lf 114910844559497) (lf 66524279136297) (lf 1908965) (lf 3473779)) (node (lf 121508719730843) (lf 11953940565911115726914) (lf 7449731119) (lf 86871887822876)) (node (lf 1384489) (lf 14832738445) (lf 14020088513050675347516) (lf 12214337590)) (node (lf 35737416622097) (lf 118761685827734) (lf 3440961) (lf 1753200)))) (node (node (node (node (lf 109962438246537) (lf 1876088) (lf 109962438246537) (lf 109962438246537)) (lf 102816619602099) (lf 104576584825608357357895706) (lf 3244369)) (node (lf 118209782161559) (lf 103366643826858) (lf 62129454243881) (lf 3408255)) (node (lf 10671538318) (lf 1646665) (lf 134156727894194) (lf 100066161770526)) (node (lf 10994520702001000833058) (lf 62127843434569) (lf 3482023) (lf 126456320278586))) (node (node (node (lf 13758603405) (lf 1015928) (lf 13758603405) (lf 13758603405)) (lf 16443154611) (lf 14832853197) (lf 3318163)) (node (lf 972878684850667668) (lf 103916399599773) (lf 130307900334283) (lf 119856431841296)) (node (lf 434217) (lf 50033081294923) (lf 7986896999) (lf 12214255651)) (node (lf 7315267629) (lf 133605092925651) (lf 3309863) (lf 983104))) (node (node (lf 113811198713999) (lf 101717107957927) (lf 106993846205060452603936802) (lf 3539307)) (node (lf 12550643867) (lf 35738356228145) (lf 130307900154029) (lf 10201096216)) (node (lf 56628540137479) (lf 6241755211) (lf 8389615675) (lf 113261375242286)) (node (lf 91277957943850287122137102) (lf 14832836821) (lf 3424567) (lf 15369617486))) (node (node (lf 936845489248256140) (lf 66524816023577) (lf 65427989127207) (lf 3375481)) (node (lf 990878240020267148) (lf 1745101) (lf 13577312605488510992464) (lf 102265050841116)) (node (lf 7046897705) (lf 52232238784583) (lf 1007727) (lf 119858981978166)) (node (lf 62126769446953) (lf 1549287205720621080) (lf 3178821) (lf 14630559834)))) (node (node (node (node (lf 1400973) (lf 133056342933606) (lf 1400973) (lf 1400973)) (lf 102266796671155) (lf 120960977617098) (lf 3277139)) (node (lf 117659959230615) (lf 1548349) (lf 128108608430249) (lf 3539327)) (node (lf 4362330141) (lf 7047094345) (lf 2007157) (lf 113260301500446)) (node (lf 11745468587) (lf 114912858316945) (lf 3408159) (lf 12483231802))) (node (node (lf 43431850270727) (lf 12685058197) (lf 995415378645057692) (lf 3342691)) (node (lf 32437673631771) (lf 103915929829532) (lf 129758144512202) (lf 128652524994576)) (node (lf 1876137) (lf 12175328519691929477186) (lf 66528440393785) (lf 13825064995)) (node (lf 15906218155) (lf 133055269994707) (lf 3326251) (lf 14630469699))) (node (node (lf 113811198828687) (lf 101167352135846) (lf 128658297356515) (lf 3408241)) (node (lf 14698143899) (lf 4362575921) (lf 7584211047) (lf 10201374744)) (node (lf 100617059377319) (lf 7315628109) (lf 8255266907) (lf 15369355310)) (node (lf 792729753094504590) (lf 16443416725) (lf 3391803) (lf 133054732320846))) (node (node (lf 3422773267) (lf 101717040857256) (lf 108203214782563847118569510) (lf 3473785)) (node (lf 990895282651824268) (lf 1630279) (lf 1990771) (lf 14362574876)) (node (lf 15637749927) (lf 100949364644900102929465358) (lf 974943) (lf 128655075131446)) (node (lf 97318457409704) (lf 14564384921) (lf 3293509) (lf 14630649946))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4a41cc3bb07d1 0x1aba41dc1f303f2 0x20ee41d86a903e2 0x20f626f84e10fb1) (w 0x20fe17282eb08f5 0x1446130851107d9 0x2106097813508f9 0xe32421c32905f9)) (q (w 0x11ea422c3910642 0x20ec27e48478a66 0x207427187609093 0x137c27687649097) (w 0x1a54320484b9096 0x213e33e85c4909b 0xe32428c6950bd5 0xe7c1c64853804a))) (q (q (w 0x17ca42ac057073f 0x2f414c45f38b36 0x216633e867a90af 0x19f4330485b8bde) (w 0x1174243485d8cf6 0x218620082fc90bf 0x1d3a431c6950b81 0x1522432c2c50586)) (q (w 0x1622433c4930a66 0x1a4a434c59d0d26 0x213433b486b8d2a 0x124c433847b10db) (w 0x1772437c53309be 0x25408b45dd8d2a 0x21ce2cb864690e3 0x1624435c86b0ced)))) (q (q (q (w 0x14cc43384df10eb 0x21e633b854a90ef 0x21442e0487b8b3a 0x21461a5841e8b83) (w 0xa6243ec17f0945 0x107a43fc2970052 0xd8442148818776 0x1972442c38f1107)) (q (w 0x222634988878d2a 0x1692445c027071d 0x6a40f345a58b36 0x223e0a981d2911b) (w 0x982448c18d0535 0x218c32e4893843a 0x1a7634e8588912b 0x225e38a81a90e31))) (q (q (w 0x1c6a44cc2cb0ea5 0x1db244dc76f05a2 0x1faa44ec2c10586 0x22863f9889f8a66) (w 0x228e3f985350ee9 0x14400d82010391 0xe42100c02500ba 0x8040a34885910a)) (q (w 0x14cc29a877c8403 0x1e1429d8820914b 0x62412f48a5914a 0x21262498848914f) (w 0x1d42454c19503a9 0xe3a455c2c50582 0x11743fd48ad8746 0x22be29885331002))))) (q (q (q (q (w 0x169c2e6c6830b99 0x462458c1390426 0x9b412748b38132 0xfb41ec8514916b) (w 0xa8c17148b7876e 0x8f611e852e9173 0x7c40e985c11171 0xa942b745c18596)) (q (w 0x127427c48bb8a56 0xca41f748bd83da 0x221c32048bf8642 0x13e2461c4f71183) (w 0x124c2a788c590ba 0x231e29984e50996 0x23260f180270985 0x1c2242bc29f10ad))) (q (q (w 0x232e38086fd0696 0x18c42fdc6750bf5 0x1222219c43305de 0x254089463182ca) (w 0x233e04a8774919b 0x452468c1130126 0x25405a48d380be 0x1643a748d587fe)) (q (w 0x236602c876a91af 0x184a46dc59d0d0d 0x18e430a46138cca 0x175a2e4c5c90c2b) (w 0x1a2c2f648dd8b2a 0xb2438c48df8d12 0x238e34a862491c3 0x23963c885550f41)))) (q (q (q (w 0x177a2f2c5990bc9 0x23a62cf88e78d16 0x1e422f2c5e50c59 0x1a1a475c0d701b2) (w 0x164c30048ed91c6 0x23c62d882ef11df 0xe22479c3a105f9 0x10dc47948f5861e)) (q (w 0x23de34c858891e7 0x1f92430c3fb10c1 0x165c2e348f98882 0x23f61ce82fc91f7) (w 0x1c8247fc7ad0f4a 0x1f92480c7d1088a 0x174a481c44101be 0x81414449058d2a))) (q (q (w 0x1f8429a8772920f 0xb04166871a9213 0x2436332869a9217 0x75c2e3c5890b8e) (w 0x172e2cd85ca921f 0x1fca0cfc19f03c5 0x24463d3877504da 0x1a22489c16504c9)) (q (w 0x16642d149158d16 0x168e02d81148b33 0x15442b8491781ba 0x8542c785ce9233) (w 0x1fa40a3458f8b5a 0x173e2fb82ee8b5b 0x1cc248dc819028d 0x1c7a48ec7170a6a)))))) (q (q (q (q (q (w 0x16c248fc72d09c2 0x79a2c9c1390b26 0x8c0f345b180ba 0x67414d829704ae) (w 0x248e1a684229243 0x452492c2c30e2d 0x3743a9892780b2 0x24a63c4876f059e)) (q (w 0x11b4495c4730a2d 0x24be1f38390925b 0x1e92498c0250539 0x6a40f0493380b6) (w 0x24de1678752926b 0x1ed249cc1a90985 0x1eda49dc7b70a62 0x44a49ec76f0a6a))) (q (q (w 0x250608b893f8046 0x117426049438132 0x251e34a860c928b 0x1472313c68b0c4d) (w 0x184c2d0494988ba 0x213e42785d69297 0x2224a6c25303ae 0x253e11f83dd01e6)) (q (w 0xe3c4a8c0270711 0x10dc072802e92a7 0xb343a8495586c6 0xb2c38c49578e2a) (w 0x1c524abc95705a6 0x1f924acc757088a 0x107a4adc7210886 0x1374395495d869a)))) (q (q (q (w 0x594246495f8e5a 0x258e0b281e692c3 0x259615182a10e21 0x259e3db84930f65) (w 0x25a637982af0ed5 0x25ae38d82c50e29 0x25ac16382d30ea5 0x1cc4221880292d7)) (q (w 0x25be249847e92db 0x25c639884450fc1 0x1caa4b9c8c109f9 0x2224bac72f08aa) (w 0x11cc28a4977846a 0x69c0f1497988da 0x198a4bec05d12f7 0x13a43b2497f8b2e))) (q (q (w 0x13743b14981904a 0x118a4c0c98109c6 0x130a4c1c02b0986 0x136a4c2c1bd038a) (w 0x19324c3c47106d2 0x262633b864d8d2a 0x262e15481950515 0x19b24c6c89509f1)) (q (w 0x94038466d8cfa 0x26242a5498f803e 0x264e34a86689323 0x50413f49958bd6) (w 0x9408a49978276 0x266e32686869333 0x17524cec9930cb9 0xa5a2eac66b0d16))))) (q (q (q (q (w 0x26860c6899f840a 0x15c4334c8db0cd1 0x15e410782a90a0e 0x268e33b854e91b7) (w 0xa624d2c0e10229 0x19e24d3c2310472 0x152c2b689a9922a 0x26b6341858a9357)) (q (w 0x26be09c80050b4e 0xa624d8c5210e61 0x1a2c33549b3853e 0x26de4c98676936b) (w 0x175412849b98a0e 0x17562c385790a0e 0x19ae335868b0c85 0x124d8c9b10e65))) (q (q (w 0xc522c5c58d0b16 0x245432f458d8642 0x26f629085089377 0x16361c8858d0719) (w 0x177c4dfc68b0b85 0x9ac13686ea8bbf 0x1d3c13687529383 0x166e2cd85e69387)) (q (w 0x11824e2c1530901 0xa8c3d2446188da 0x27262ee8686938f 0xa44e5c02b098d) (w 0x9401384c6939b 0x2746249854e939f 0x17c2306c8870c19 0x1c6a331c6630b2e)))) (q (q (q (w 0x83c285488784da 0x2756014899893a7 0x7524ebc0df0849 0x199432949d9931a) (w 0x78a4edc5e30ca7 0x78a4eec1bd0382 0x27860b589df82f2 0x193a4f1c1950965)) (q (w 0x276c25849e58d16 0x166c14349db8516 0x27a644a81d493cf 0x44a327c9bf0c9d) (w 0x1a0c30d49bf817a 0x186e17783b30bee 0xcf42fb86830c11 0x10d4479433d85de))) (q (q (w 0x1d940f786c08c13 0x27ae0e581f111e7 0x2742479c83b11e5 0x132c2b949d18afe) (w 0x27be06f842293db 0xbf24f8c2710f6d 0xfc41f6830907f2 0x110c1a687a893e7)) (q (w 0x27de04c89f58e36 0x2644fcc0df0225 0x110438d87a913f7 0x1e9c3d289fd888a) (w 0xff418483ee93ff 0x27d401581129403 0x1e9c4ff89f713eb 0x27fe1dd842493ef))))))) (q (q (q (q (q (q (w 0x1e9a501c4cb09f5 0x19f432249fd93fa 0x26364c681d6940b 0x982503c0990225) (w 0x45a504c16902f6 0x1e9c04c89fd1266 0x283618783909417 0x23fe3d283a111fd)) (q (w 0xbf4507c4370845 0x28461c483b50612 0x2844509c0230719 0x1e943d683b511fe) (w 0xe2c18482fc9423 0x10944ae8023086e 0x285e21b82fc942b 0x107a50cc435083d))) (q (q (w 0x286450a4a1b886e 0x285450c88fe942b 0x1c6c22187a91422 0x27dc4fe87a51416) (w 0x1be24fbc7a70f5a 0xa408a49fd8552 0x5e450ac1e31417 0xfa4187816d02d6)) (q (w 0xdcc47f83f91266 0x110c38d87a713ee 0xdcc47f8a190f52 0x287e1eb82fc943b) (w 0x28861b388bf07da 0x275e3d489d70e35 0xbf2511c05f0719 0x110c3d48a191436)))) (q (q (q (w 0x288c1c4871b0612 0x23d44fb87ad02da 0x275a50ec7a7143a 0x28743d284450882) (w 0x287650087a493af 0x1e9447f83090711 0xe441f38116944b 0x110c3d2871b1266)) (q (w 0x1e9c1da87a90882 0x110c38d4a2793ae 0x28440b687a91446 0x1e9c3d288ff11ea) (w 0x275e51389d713ee 0x2532508c0df124d 0x1abc138883b008a 0xe9c36a87b70f66))) (q (q (w 0x22419988d50116 0x4f40bf817d07de 0x1d4c0b68167061a 0x10e417e83fd1422) (w 0x160c2bf89ef086e 0x1dbc0a487ad0b0e 0x111438d8a2713ee 0x1e9c4eb84410f52)) (q (w 0x235401681e291ab 0xc3c0b6816b02f2 0x4424a6c9f70f4e 0x27840b6411181be) (w 0xbf421a842082db 0xb41a4816d061a 0x1ea406f811107ce 0x1e9422284410e36))))) (q (q (q (q (w 0x27dc3d387ad129a 0x253646a802711aa 0xe3a4ebc02711a9 0x253422287a511fe) (w 0x148443d49e193ae 0x9c412987b90ba6 0x5b424384910f6e 0x1dbc0a485870afe)) (q (w 0x46404a86d50116 0xeec23187b50056 0xbcc4f0871b07d2 0x25344fb89d7005a) (w 0xd443d687a707fa 0x46646a84410f52 0x4643d283a1071d 0x80a08cc9d7129a))) (q (q (w 0x21f4243487b8282 0x5b41f483b708c6 0xe3c1a788ff07f2 0x27dc3d387ad06e6) (w 0x46401689d7129a 0xfe41f4416d91aa 0x1ea41a482fd076a 0x25343d387ad0882)) (q (w 0x1e9208cc8d50232 0x13e208cc11902da 0x5b60e9847d094e 0x23561fc83fd05f9) (w 0x213e129884f03a5 0xa021f5c8d507d5 0x27e438d494d8276 0x1e9422087a9088a)))) (q (q (q (w 0x130c3d849d793ea 0x11144f7871a93c3 0xfbc22783890f4a 0xe424f7c7a713ae) (w 0x11043d289d71266 0x27bc3d484430e36 0x27d61e882fc93df 0x1eb41b383f1117e)) (q (w 0x15441d49f793de 0x1e944fb838893f3 0x107408949f793ae 0x1ea421b83eb1423) (w 0x27dc22284410e36 0xfae3d389ef0f5a 0x1c6c3d384451439 0x27de4eb8a1293df))) (q (q (w 0x1c6a50ec435142d 0x27dc3d2844501be 0x44c4f749f78f52 0x1eb421a843705fa) (w 0x27dc21189f70f52 0xe324f7c9d70f52 0x1e94221871b1266 0x27be4eb89ef0882)) (q (w 0x45a4fbc2990f11 0x1e9438d8a23870e 0x289e3d484410886 0x1e944f78a2307d5) (w 0x160c2bc89da9453 0x37c3d449db8b0e 0x1ea42118a290882 0x275e4eb8a290882)))))) (q (q (q (q (q (w 0x23fc1ce83b513e5 0x110c22287a90f4a 0x1eb44eb871b0f4e 0x10d451349d793de) (w 0xc844eb836705fa 0xfae1f587ad13de 0x28924ebc0df0229 0xdcc18483e90836)) (q (w 0x10dc46a843505fa 0x81414e49ef8f5a 0x236c2ea8789144b 0x236e1f5808b0afe) (w 0x131c3d784550f61 0x148446d8453091e 0x46401287b704e2 0x45438d48db8f6a))) (q (q (w 0xeec46d8a27888a 0x1ee421383e70836 0x2643b784390df2 0x1c6c04a86d501be) (w 0xfac4f787a5088a 0x28a6013811491b7 0x27fa515c0df084a 0x236c5154a299452)) (q (w 0x27bc3d284450e36 0x27be1c283e891b7 0x107a516c8db0841 0x236c5168a2f8056) (w 0x1e9447f838a945b 0x37c011871b088a 0x289c3d248ff8056 0x23fc211834d004e)))) (q (q (q (w 0xed41f583e711b6 0x241432e48db945a 0x454015838c91ff 0x1714323816c944f) (w 0x16742ca85970cba 0x94c2e985d70bb2 0x160c2bf82710926 0x1e920b6c1530b0e)) (q (w 0x1c6c2208933144e 0x165646d87a90886 0xe442cbc02b0229 0x110c38d89330ba7) (w 0x236c3d484410f4a 0x13f4460847e8baf 0x5b2516c5830afe 0x282c0f3416d83e6))) (q (q (w 0x4643db816d0ea6 0x1c6c49983eb0116 0xe8c35786d50886 0x5b622087a50f66) (w 0x28b2505c1ab03cd 0x1d4c41d815312ce 0x1ebc0b687b11416 0x1ecc2eb82ff061e)) (q (w 0x1dbc2ca83930746 0x1c6c04c80951266 0x1ea422084430f4a 0x4661f5811911b6) (w 0x1e9a0b6c6530965 0xe8447e41198232 0x16564f484fa87d7 0x9922ebc17b02d1))))) (q (q (q (q (w 0x11043fc48db9412 0x1a1c2b948fd8fae 0x26b42fb459d8b3a 0x26ba4d6c2ef000a) (w 0x11f2516c207041a 0x25ce249815312e6 0x200a518c2410a5d 0x25ca519c7e10882)) (q (w 0x4524b9c5830afe 0x11043b94a35809a 0x110436e4a378eee 0x114c28b4a398db2) (w 0x28f610e82649477 0xa7247cc8f90fa1 0x23c409c4a3f843a 0x1d3c13586ce91e3))) (q (q (w 0x9ac0a986e29483 0x161c12882551482 0x11b422f4a418afe 0x290e02d811688bf) (w 0x1452522c3bb07d9 0xd2c1c44a4787b6 0x163e2c781389493 0x292e0f481e311e5)) (q (w 0x293621283630841 0x1532527c21d0a39 0x14c4290858910d6 0x104c313869694a3) (w 0xcdc4d64a538b12 0xcac190848c866f 0x28be517842094ab 0x189252bc8650b11)))) (q (q (q (w 0xa722cec4130b3a 0x12f60708425097a 0x154c26e84cb095d 0x296619380188c4b) (w 0xe6c17785fb0c2d 0xbf22fdc31d078a 0x105a201c4050806 0x296e2af833b0182)) (q (w 0x297611b8241052d 0x297e350811d0d91 0x79a530c30f07e1 0xac50949df93be) (w 0x298e0c380169427 0x299636782770a9d 0x13e21cfc341073d 0x87428b4a6783ee))) (q (q (w 0x29ae069811494d3 0x1d6a533c49d14cd 0x15442aa87670776 0x29be102851894db) (w 0x6b451f4a718a3e 0x29d60bc816894e7 0x1a5a53bc6970b11 0x1624344c6890d16)) (q (w 0xbba34bc56d0d17 0x2dc36746018c02 0x29ee343856e94f3 0xa04263850f04bd) (w 0x136c09d81a502d2 0x14b41ec83ed012e 0x45a0d2c2f70ebe 0x29fe02d8a7d8132)))))))) (q (q (q (q (q (q (q (w 0x24362c4890d0c8d 0x1d944258493108e 0x1c544ab84431503 0x27cc1f4809905fe) (w 0x1d84299875f11aa 0x1b3a541c7510ac6 0x8745414a85812e 0x69428a851908a6)) (q (w 0x152a0d2c2f70ed2 0x2a0e34a86771386 0x131c22988470c82 0x212c26d8493037e) (w 0xf641f482ff0eca 0x14ec17b875f0a3e 0x153a543c7610e9e 0x212c249884710da))) (q (q (w 0x15ca436c7610eca 0x15543b54a8991be 0x191c332869b0b12 0x1d944258493108e) (w 0xb443b0874f0a76 0x2a2e3a787150886 0x212c24988c3108d 0x16c1c683930eca)) (q (w 0x23541f482ff1516 0x1da4543851508a6 0xbdc264875f034a 0x6963ac875b0ec2) (w 0xbdc3af88d507d1 0x13dc460847a9187 0x16243448572950f 0x2a362cd869e9517)))) (q (q (q (w 0x1d62547c589051a 0x694461c3131186 0xd3c18941a59432 0xf643ac8a1987d2) (w 0x6960d284b70a2a 0x12de433885d09ed 0x1a7c2edc5f50bb5 0x15ba548c58904a2)) (q (w 0xa22344c5890d12 0xa5c3a84a938552 0x122412e8166952b 0x136a54bc45d0946) (w 0xbdc1f68a970276 0x145428e83d90ebe 0x9520d2c1a508ba 0x6943ac4a978bb6))) (q (q (w 0xe3401284c6834b 0x2a6e18983e89533 0xe2254ec3f307d1 0x29742974a9f862a) (w 0x14ec2c482c90ea2 0x25aa550c75f0e9e 0x1c52551c83b00aa 0x2a8c2c4844313f2)) (q (w 0x199432e869b09f2 0x211c32086470d2a 0x114c3b485330926 0x1d843b28025098e) (w 0xe241c682ff1096 0x1d62320c76b0aaa 0x19dc2a783f307da 0x2a44349808b0d2a))))) (q (q (q (q (w 0x1d4c4e1886514ae 0x191e24985330e9e 0x10b405e80fb0de5 0x1a1c2f385730512) (w 0x1a4c34f86950bea 0xae416082a30b12 0x86410e87510ea6 0x8143b485330c8e)) (q (w 0x212c3b0876506e2 0x1d5c220876b0aaa 0xdb41b484d70c82 0x6943af82fd06ca) (w 0x2a0c34944d78992 0x124c299851f1542 0x17d643a88668bcf 0x4f42f3816904bd))) (q (q (w 0x12e43b4823d0a5e 0x110426b85190a3a 0xd9426486410eae 0x212c3b0876506d2) (w 0x69417e876b0aaa 0x4f40b444d78ebe 0x107c3ad45e784be 0xbf41b6836509ae)) (q (w 0x14ba26bc75f034a 0x190628a851d046e 0x69426b864788ba 0xa8c54a41a58ebe) (w 0xedc3ac44d7853e 0xfba43ac2fd0ccb 0xeec3ac49f98626 0x222644485889507)))) (q (q (q (w 0x1c544b584f90886 0xe34028805b1076 0x2a8606e8112952b 0x1a642c4896b1156) (w 0x9dc2a7867b0cfa 0xf8c1ff86cf0ea6 0x1d5c220845107e6 0xeec536875b152a)) (q (w 0x1d94249884b0a66 0x1a0c2fb4a6d8ec2 0x1d622fbc2ef0c76 0xdb41b4876b14da) (w 0x1da40d284c906ca 0x29b60d2875f10ea 0x98a54ac493108d 0x58c2444aa38302))) (q (q (w 0x2a9e1878758954b 0x2aa626380290845 0x123a555c311090d 0x114243ec48710fa) (w 0xbf41b68aad86d2 0x6943af83b707c2 0x1d7c22e887d0eb2 0x33414641a594da)) (q (w 0x29b61a18a9e851b 0x1d6c50dc3471435 0x12860bf84a0955f 0xbba558c0cd082d) (w 0x9dc36745ff8bfe 0x155422185889567 0xe7442984c2956b 0x21ac2a748538686)))))) (q (q (q (q (q (w 0x21ae1688271156a 0x147c55bc4530a29 0x19dc3228867108e 0x1a4c34c86950cfa) (w 0x250c3a74ab98926 0x21b42c4827112d6 0x1da4299884b1572 0x190422987610eca)) (q (w 0x16e2436c5550ebe 0x9e40ac82ef11de 0x219c2a7847d0a52 0x1a5433e86770c8a) (w 0x21ac55a86930d32 0x1cd43aa871512d6 0x1da424985330eba 0x9e63af864108a6))) (q (q (w 0x19f434c8a570ea5 0x1d3c138854f0cf6 0xc0c1f882790132 0x110443682ff0602) (w 0x124c299884b0aaa 0x2abc3b087650ed2 0x2a6c1f983ff0d9e 0xd4c0d288530eae)) (q (w 0x1dac3ac875f05fa 0x16e631c862c84f3 0x1622316c0e30849 0x286425f4639951a) (w 0x1d9442585f48c8b 0x1d842998a808beb 0x1d8429985f48cf7 0x19f61fc8a9a8beb)))) (q (q (q (w 0x1a4e455821d10c9 0x12fa34ac67b0ea6 0x214e2608699805a 0x1a5231cc6390511) (w 0x1a5628a851908a6 0x2192287c50f0c89 0x19ec322c96b0132 0x1a54287851d08a6)) (q (w 0xfb41f4875305fe 0x1da413c81a507f2 0x1d944258a948a1f 0x9dc54246958ec2) (w 0x143a435c7531386 0x143e3b587590aaa 0x21b64b580e11155 0xfe421a88511535))) (q (q (w 0x143c3ad875911df 0x275438a450f84f2 0x1d6c50c84430986 0x143c3ac83f911de) (w 0x105213cc279034a 0xc3c1f4450f817a 0x1a624eac75911df 0x9e434cc94508ba)) (q (w 0x8c08b4279834a 0xe4c1d188489433 0x2a060be801894af 0x14ba11ec4730479) (w 0x11bc251452f88e6 0x136e23884da8947 0x28c226cc47109b1 0x4c40cc4a3187b6))))) (q (q (q (q (w 0x22ee2ab88ba8333 0xcfa183c2e5060d 0x4c40cd433f85ce 0x85609982148337) (w 0x842109c1330425 0x4bc0ac42118266 0x135623484d482b3 0x65a1d9c2e90765)) (q (w 0x4bc0ae41318262 0x4be097815a82bb 0x11620adc2e50609 0x4d422b4197826a) (w 0x115e09a845a860b 0x22e222cc0591415 0xb0c45a445b8582 0x22c609988b0916b))) (q (q (w 0x262a2eac5390ba9 0x16c51348b98aae 0x17ee17485fa9317 0x226a424c4df1091) (w 0x10f44aa49299252 0xcde173833692ab 0x2a1a2cec5550b39 0x16440024a0b89be)) (q (w 0x16462d38138800b 0x4e22d3c5a90271 0x16bc09c45a98b56 0x16ae2fc82ee8273) (w 0x111a177c5fd05dd 0x18cc22345af8c6a 0x17e634f8588888f 0x18ea2c4c69b0b11)))) (q (q (q (w 0x1a0c2d945fd8d06 0x16ee34185ba8b67 0x1872223c683088d 0x1a142d3461d8d0a) (w 0x16ae34285aa8b4f 0xbba2d4c6750b51 0x18dc30242ef8cb6 0x182e31b860a8c0b)) (q (w 0x1230cc6370c31 0x18dc2ff40058c6e 0x16fe2f485be8bff 0xc120cbc2eb032d) (w 0xbac22b430585d6 0x65e232819688af 0x115a182c4650609 0x11b4231445788ca))) (q (q (w 0x17a62398a3088c7 0x22d2319c4e31179 0xb2c45c46358a6a 0x170627185c08c6f) (w 0x260a1b7c36f12a9 0x1d7c43a463b8052 0x191446d465b84f2 0x1d4c34988650eb2)) (q (w 0xd0c02d838c8ceb 0x110c3ab8715073a 0xe9442446838882 0xd8c22846858726) (w 0xcda34dc513097e 0x104c20a86f3018a 0x1cd43ae8427087a 0x153c2a583cb08a2))))))) (q (q (q (q (q (q (w 0xc0418183ef10d6 0x145c229867b05fe 0x189c24983ab0d36 0x1a1447b885914ee) (w 0x212c299858912fe 0x1d9434186750aaa 0xffc53240c58ec2 0xbfc1c4469f87e6)) (q (w 0x114c1a1867b10eb 0x1a6c06285170eae 0x124c47b88590d3e 0x16244bf86850ea6) (w 0x15543b085330eca 0x31634186751096 0x152c43585111385 0x1a7c062851f047a))) (q (q (w 0x124c29988f710b2 0x1dac3b287690aaa 0x19d417b87610ea6 0x9e434181a51096) (w 0x2a0c3ad87590cb6 0x69434c40c584f2 0x189c30740c5818a 0x14460638a92834b)) (q (w 0x13e42b782db0a95 0x21a44bf89150cee 0x290232dc58914ee 0x152c3a786810bb6) (w 0x22c4358099012a 0x1d6422188b70e2a 0x124c26585330cb6 0x1da4102851f0d26)))) (q (q (q (w 0x14543a9876b0eca 0x1d84272845f0a3a 0x1d6c2af875f05fa 0xbf433280c50ec6) (w 0x27242b746838ebe 0x10d451746938512 0x1d7c17e86830772 0x1a6e18e88f08d07)) (q (w 0xe3a34fc88909f5 0x52413148b580b6 0x11fc13389c310d6 0x180418e83190a9e) (w 0x7d40fb8593077a 0x14ac29484f709f2 0x196c32e867710e6 0x1d543ae88690b12))) (q (q (w 0x14cc24987530e6a 0x16c1a2838c916f 0x110c3ab8715073a 0x132c33a88b70882) (w 0x1dac3b287690c82 0x117c3af875b0abe 0x3143b1876109ca 0x19d6341835305ee)) (q (w 0x21b445bc3490845 0x22e61a08a9e90db 0xbdc33a8a830c81 0x31422f875f0d06) (w 0x1a0e06980f88ceb 0x147245ec3d1148d 0x4524aac51707a6 0x270e01e8983817a))))) (q (q (q (q (w 0x1d62518c8ef0ead 0x194c2c44a4187f2 0x1d8c3b289810c4a 0xedc517875a948f) (w 0x29963ab87590882 0xcec2b9899b0c49 0x22f43ad896908a6 0x154c21384350876)) (q (w 0x1142541c76b0996 0x18541be8a878726 0x26043b286250caa 0x1222546c7630ed6) (w 0x196c3a7849104ba 0x2a4e102808b1522 0x1c5406682a30d25 0x1d3c52780990ea2))) (q (q (w 0x81428f8a930a6a 0x2a3422989550a2a 0xfb417f864510d6 0x1d6c19d875907d2) (w 0x154c3b48981145e 0x1d5c541876b0996 0x1d7c17e87530eca 0x290406287630cea)) (q (w 0x1a4e3af82fd0cca 0xe4c1d1883b09f5 0x2a4e1568592951b 0x19944eaca4113a9) (w 0x1d7c17e86750d26 0x1d5c5418a648d27 0x1a4c33289d50ec6 0x19d406287530eca)))) (q (q (q (w 0x105a332c75f05fa 0x10b4063857311da 0xbfc43e46938552 0x291c30a845306fa) (w 0x1d8c273875f0d3a 0x127424d88f093ab 0x2a0e2168a5a94cb 0x21f2557c3ab156d)) (q (w 0xdf425782ff08a6 0x13ec32e89470c9a 0x2ad61c983a51076 0x19043268453095d) (w 0x16742b983ab0d0e 0x1d7c213843d12d2 0x2ad4228855f05ee 0xcec3a987650996))) (q (q (w 0x199433a875f09ce 0x2ad606287630abe 0xe741b188f50eb1 0x2ad43ab839d08a2) (w 0x21a55ac6650cea 0x3dc55bc0fb047e 0x2aee4dd856e9573 0x4a43674abd89f6)) (q (w 0x2afe3a9875907fe 0x112c17b80371571 0x1c5201bc0d107fe 0x1b3c01b8ac18246) (w 0x2afc379875907fe 0x2ad655a86650ea6 0x1daa55fc3ab0a31 0x81451d4ab5956a)))))) (q (q (q (q (q (w 0x2a2e2658a8a9477 0x21b621b886d0ea5 0x1c5234fc4cb0d3d 0x4a409186f301aa) (w 0xffc04b83ec9587 0x14d43a78ac30d9e 0x190419a8453148e 0x1d641dd8a4d083e)) (q (w 0x1da43a9876b0aa6 0xbdc06287630ebe 0x2ad43ad886d086e 0xf3447840c58cca) (w 0xe7418788b490db 0x110422187570e2a 0x107a45ac75b0eb2 0x2ad61dd8a478692))) (q (q (w 0x31445a84370eb2 0x230a062c6750cca 0x15c4347897f14ae 0x10ec213875312d2) (w 0x10d43ad855b07a2 0x1dac06287670a42 0x1d94425875f05fa 0xc0c1c046658ec2)) (q (w 0xcda33ac4eb007e 0x105420b83378762 0xdf245ac4410ab6 0x19943b44ac585fe) (w 0x1b3c04980b68ccb 0x21942a5826704ee 0x1a34434885912d6 0x1d4c4b485710d0e)))) (q (q (q (w 0xf741eb876b084e 0x10d43ad855b0876 0x1dac3b385210a62 0x212c062875f05fa) (w 0x2b1e3b087650926 0x230c221898b0e29 0x10d43ad83d1158e 0x1052461c75f05fa)) (q (w 0x19944614ac791da 0x138443446658ed2 0x152a461c7570c8a 0x230c1f64ac989e2) (w 0x15c4343875911de 0x156c213875312d2 0x1d9c3b485210a62 0xf5c3b2876b018a))) (q (q (w 0x10d43ad843b07a2 0x230e332875f05fa 0x1d6c3ac84411461 0x2b2e26488529463) (w 0x1a1c282856d08a6 0x105431488e30cda 0x4ac3a94acd8ab6 0x199451888c2959f)) (q (w 0xbf421a83d107ae 0xcec2ce46658ebe 0x2b1c48c48c38996 0x2b1e2ad82a9018e) (w 0x2b460138315071d 0x22ac4b580d31469 0x2f45664ad38ea6 0x19141f681130756))))) (q (q (q (q (w 0x15c4343886912d6 0x2b362ad842d055e 0xeac2068ac507d1 0x6fc26b856e958b) (w 0x114c42984c909b6 0x156c2848505040a 0x29942a544d78ed6 0x21ac15582ad09a2)) (q (w 0x2b141f689190ada 0x26d430a84d70756 0x29dc34e86770d0e 0x2b343798ad310d2) (w 0x1d743ab83a909c2 0xbf41e187350eaa 0x1d942ad85310ebe 0x1d9c3b585210ea6))) (q (q (w 0x19942288393018a 0x191451183ee89af 0x6fc26d4a2392d6 0x12fc566c4c7158b) (w 0x23bc1c2846115a7 0x9dc53c4ad587d2 0x29e63a9826710d6 0xa7c3a886830e29)) (q (w 0x1a0e171845b024a 0x212c229830f10f9 0x17ac4c988690a0a 0xeac1ea8a790d06) (w 0x288c09586f315aa 0x135c1d186a91076 0x19943af82fd08a2 0x1d643b2855b0a62)))) (q (q (q (w 0x1d9c3b585210ea6 0xea226bc769018a 0x19145118117009a 0x2752341c75312d6) (w 0x1d843ab89d58676 0x196c32e8493151a 0xe4c3ac868310d2 0x156c298866508a2)) (q (w 0x1d9c29087531302 0x1dac2658769018a 0x290426b87630eca 0x196226bc75f05fa) (w 0x108a26ac4d50bfe 0x262431246598696 0x1a0e290845510ce 0x1a224c4c3b5145d))) (q (q (w 0x1a263b189810996 0xbf4511c9890eb1 0x135c3ad86650ebe 0xe341a7876289af) (w 0x25fc34a8a5708aa 0x152c33b867f109a 0xbfc435852100b6 0x124c1f483ed0ed6)) (q (w 0x160c2988a310ec2 0x1d9422187150eb2 0x1a563ad84410eae 0x45c1f3802b0721) (w 0x1c5434a805b022a 0x1d6422084430eae 0x29043b38a230eb6 0x1d7c17e80c509ae))))))))) (q (q (q (q (q (q (q (q (w 0x2b1a26bc7690cca 0x13444784665885a 0x222427b469589a6 0x288e26584f690d7) (w 0x1052518c34b15a5 0xa62520c0c1085a 0x19b43144a57840a 0x29e621485fe8c53)) (q (w 0x294a546c75f028d 0xc1a529c4e70676 0x52424440098012 0x2b1e04a83ec860f) (w 0x1a72569c3ab0825 0x251256ac5310ab6 0x5d42a54ad7831a 0x15b256cc49d09fa))) (q (q (w 0xeac1f44adb8996 0xfa256ec41305fe 0x2541f74adf8782 0xdfc004837c95c3) (w 0x2b8e22e84be8013 0x108a572c09707dd 0xeca573c115004e 0x264c28385050102)) (q (w 0xcfe19f837c95d3 0x12ba575c3bb145d 0xfa2576c35f06ae 0x148456d4aef861a) (w 0x2bc606c89fe95b7 0x2bce07183510845 0x2bd624783250911 0x2bde297823d0bcd)))) (q (q (q (w 0x88257cc2410a5d 0xa7414d82218466 0x2bf6102825095f7 0x6b457fc0d70535) (w 0x146405e89069603 0x9d422d49078842 0x13d42a54b0383ee 0x2c1e1d58640960b)) (q (w 0x2c1a569c33515a5 0x2acc5284b0788a6 0x1aa456786f29567 0x217c2658762959f) (w 0x212441d876109f6 0xe4c1d3832b0642 0x7dc1714b09818a 0x14ac294869504ea))) (q (q (w 0x1892585c5730ae2 0x279419d8a53160e 0x1142583c4e114ee 0x28d2586c32f0656) (w 0x2b3c08f871501c2 0x2b3e3a984390de6 0x2c3e1ca84d109ed 0x114c1ff8aad097d)) (q (w 0xeac56185050d9e 0x14841a38a1b0846 0x154429888f70cda 0x121c2298504955b) (w 0x21241f487610756 0x11441c983a70642 0x2ab426b88d5161a 0x23dc2c4866d12fe))))) (q (q (q (q (w 0x1d643af876509c2 0x14842a885310ea6 0x2ab63b4876b0ece 0x15441f983ff1565) (w 0x108c19a80089567 0x1d4409c80db0c0a 0x124c24e849b0726 0xa8c4b482ad0556)) (q (w 0x132c2b7865b08a2 0x245430a8ab30eca 0x1d8c2738a770d3a 0x1d6439a875d155a) (w 0x14842a885310ea6 0x263b4876b0ece 0x1a1c43484e10ec9 0x109c21c89691232))) (q (q (w 0x154429887530012 0x1da43b587670a42 0x104420688b48013 0x126c282803f075a) (w 0x13f4229838106fa 0x1aa441d84bf05fe 0xe941b4836115be 0x14c439a875d05ee)) (q (w 0xe4c270875b0ece 0xbcc1908ade807f 0x1d844ea876286d3 0xda426b8685007e) (w 0x18544bf84510726 0x1624559866d0c4e 0x138447b8a770d3a 0x14c43a987590eca)))) (q (q (q (w 0x1dac3b385210aa2 0xfe004875b0ed2 0xda6179830d15bd 0x135c1b4846110a5) (w 0x1d8c4b484c9087a 0x245456d89190ada 0x1d942708a771566 0x1484004803f084e)) (q (w 0x1da43b385310aa2 0x263a987590ed6 0x14d40968a850e9d 0x22fc32e86a910d2) (w 0x3143a98b09074e 0x1d942aa84e108a2 0x1dac3b48aeb0eb6 0x1d6400480c507fa))) (q (q (w 0x155c5678750807f 0xbfc18684530cf6 0x1d7c1dd88390c82 0xff4179876b0ed2) (w 0x2c043a8440d818a 0x1d8c585829f0546 0x29dc58385f3122a 0x1d543ae875f0bf2)) (q (w 0x109c18b87530e6a 0x155417882f3087e 0x1d94270840d0eb6 0x2401f80c50ed2) (w 0x1b3a01fc76b0eb2 0xfbc04b80991582 0x14d43b0874f061a 0x1d4c3b4803f0a66)))))) (q (q (q (q (q (w 0x1d6400480c507fa 0xfe18285048013 0x97a206c3fd0eb1 0x6341434411843a) (w 0x131c1b68ac48c0b 0x59c244467b897e 0x98c11882228d0b 0xf3c44148b584ca)) (q (w 0xf5c1b388429107 0x27561df841e9087 0x4c62c885bb0261 0x2a1647b866d0a09) (w 0x2e2556c1990515 0xbdc26b4ac1801e 0xeb419b4ac385e6 0x2b161f18260866f))) (q (q (w 0x2b3e1b68365083d 0xbf2583c5f7032d 0x87414c4b0986ce 0x17de2fb8456961b) (w 0x2c4622b85fd0b21 0x45243ac33510e9 0xbdc4ea4b1380aa 0x121a58aca310cf6)) (q (w 0xf3c4284b17861e 0x2c6e44588f49633 0xd2c58a4b1d861e 0x2c7e1208298962b) (w 0x2b7a590cb1d0eb1 0x2a62591c2f30612 0xf5c58c4a99869e 0x2c9650984229633)))) (q (q (q (w 0xd3447a4b278696 0x2cae29089189653 0x164a2d5c5ab0c05 0x11f2301c1f503ee) (w 0x152a0a7c499029e 0x89c4584499848e 0x2cbe1b18a1e965b 0xe32598c0e314e5)) (q (w 0xf841c44b33869e 0x2cde1a18388966b 0x9e2536c2f114d9 0x9e63af82fd076e) (w 0x98259cc30912a5 0xd8c4fa4b3b8126 0x2cf6102851693eb 0x21f259fc0d90845))) (q (q (w 0x25725a0c487065e 0x218457043b98772 0x2a9e55388ac95c3 0x22b41cf832309ad) (w 0x148455385f4873f 0x22b419180c50ece 0xfcc3b480090eae 0xffc3ac4aa78aaa)) (q (w 0x15438a81230d9e 0xfac2288753154e 0x243ab875f1586 0x1d6c028839e954f) (w 0x2b0c1f58451154e 0x1dac3af80090eae 0x15ac2fd85f4873f 0x13e4585841309a2))))) (q (q (q (q (w 0x197434385b909fa 0x21a434e81e90bd6 0x212c44f80790926 0xc2419383350ec2) (w 0x1d74456838d0616 0x2b0c1f587350eaa 0x1843af80090eae 0xc5c3b487650ea6)) (q (w 0x135c3ad80510aaa 0xe7c213843d0872 0x1863b580090eae 0x2acc47a83431301) (w 0x1d5c56183eb11aa 0x1da43a9875f0012 0xfcc2fa839f8eb2 0x17d63b485210aaa))) (q (q (w 0x10f426b8b230eb1 0xfac27f85f508a2 0x1d7c00487571586 0x4b436745f58eb6) (w 0x2ce43ac4405880a 0x1dac2fa8767018a 0x1d5c3af8ac307d6 0xe7c22845f58012)) (q (w 0x148432d84930ec2 0x1d5c56183eb0a62 0x1da43a9875f0012 0x1d8c26585531302) (w 0x1014228439f8eca 0x2c9c1cf8767018a 0x1aa43a985f50872 0x1d5c56183eb00c2)))) (q (q (q (w 0x1863b5875f0012 0x212a1cfc5e50515 0x15c434388691642 0x2b0c1f5875b085a) (w 0x1bcc3af80090eae 0x1843a989690aa2 0x1dac3b485210a62 0x17d63448764880b)) (q (w 0x19ec26b830b08c1 0x2c9c1a584370712 0x14c429084050bea 0x15443a9876912d2) (w 0x1d5c56183eb09fe 0x1843b5875f0012 0x1d9c20680c4880b 0x10fc228440d880a))) (q (q (w 0x243ab8ac307d6 0x1d9c06282f10ebe 0x1862068061080a 0x1d6426bc3091071) (w 0x1d9c062840d00c2 0x260048757080a 0x97a030c30907d1 0x185432a4405840a)) (q (w 0x17d62cd828a881b 0x17ee2c2857b1579 0x1a52344c093022d 0x105239ac52b0a52) (w 0x117443e475d818e 0x14bc0a084da8ec3 0x1d9606881148ec7 0x130a3b4c2a30ed9))))))) (q (q (q (q (q (q (w 0xc3c452476b8356 0x69c14d484b9146 0x2a9e026876492d3 0x1e12559c3ff07dd) (w 0x23443684abd84ee 0x8c51a86ab025a 0x6a414e4b218ede 0x2d0e22e84c6964f)) (q (w 0x1dbc09488cf0da1 0x2c8408b80d10dea 0x126c24e8694919f 0x280e26e8a02968b) (w 0xa725a3c12d0edd 0x154c4f64b49835a 0x2c84467811493db 0x2c8602e838c919f))) (q (q (w 0x2d2e15b82b5028d 0x12558c5631561 0x10ec17e40cb8196 0xd0c42a4b4d887a) (w 0x2d3e3bd814690ab 0x1e025a8c3fd0ee9 0x1c5a5a9c77f09ba 0xf3c28a4b55824a)) (q (w 0x100c3684b5787b2 0x1e025a3c77b168e 0x1aac02b874f09c6 0x1e025a3c38f168e) (w 0x2d6e3b98b5989c2 0x2d6a5a3c2f7168e 0x2d4c5a382fd166e 0xa6a5a3cb510ef6)))) (q (q (q (w 0xfe43ba4b518352 0x1dcc3bd8b4707d6 0x11745ab4b4796b2 0x2d5e02e839096a7) (w 0x1dd25acc3cf0779 0x137c3be8b47061e 0x5ac0f34b478f02 0xf5c50b4b5d93be)) (q (w 0x285e0b0848887af 0x1dba5afc8cf0e2d 0x2d6a5aac6ab16aa 0x48c3b74b47968e) (w 0x17c1c74b5b8e2e 0x1dc0c18a5896c3 0x15c0f24a5980e6 0x2b8c22e8acc96c7))) (q (q (w 0x2abe5578624959b 0x27b25b2c16103c1 0x18de15486371392 0x75a5b3c0510719) (w 0x83c2834b698292 0x2db64ce84f696d7 0x13ea335c66b0a09 0xe4c5114b6f8992)) (q (w 0x2dce0a481e696e3 0x27a6501819513d1 0x2dd60e08233057d 0x109421183d11611) (w 0x145411b821e9613 0xa45ae4b778a3a 0xe3c44183ee96f3 0x2dee19183129107))))) (q (q (q (q (w 0x14725bec3f107da 0x8dc28e4b7f8776 0x147211bc3bb0a2a 0x8de1dd8237043e) (w 0x1e3a5c0c16504c5 0x2e0e14f82a30532 0xe34187802d16b9 0x16c2e94b85871e)) (q (w 0x123c0bf81668ba7 0x6540e94b87890e 0x160c2c3884e9713 0x177c143484f8afe) (w 0x2e36187848e9717 0xe441c683211611 0x2e3e18682fc9613 0x2e1a52ac14914a9))) (q (q (w 0x88c1304b91861e 0x22d40b4813d02f6 0x2e5622a85049727 0x16425cbcabb09f1) (w 0x16ac0ad4b998b76 0x26d428445ab85ca 0x25ce0f989729737 0x93a5cec5cb03a5)) (q (w 0x2c5c4044b9f841e 0x29825d0c46d08de 0x220e1878a0d1106 0x29861e783e11109) (w 0x2e8e1758465135d 0x2e960df81c7005d 0x108a5d3c1c509b5 0x2ea631683bf07a2)))) (q (q (q (w 0x74c14381490809 0x15ba202c5cb0b36 0xf441df49a99352 0x81c15282869757) (w 0x15fc5ca4bad8592 0x11542834b958af2 0x131a5d7c5790afe 0x27621b2c4c106ca)) (q (w 0x12c35249d983e2 0x1043594bb1808a 0x22020cbb10e3e 0xe6427e4bb192b2) (w 0x219449b876e9767 0xd1e1a38a0e90cb 0xd942608ba70535 0x279e4f385f8926f))) (q (q (w 0x283e3d2804b0e35 0x51a5d3c813028d 0x38414e4bb58f2a 0x23864708716976f) (w 0x1db25dcc02303c5 0x238647082d1059a 0x6745ddcbb90535 0x24925dec727028e)) (q (w 0xa7244dc89b058e 0x24960f082571772 0x25ac5de8147037a 0x242c38c827d04f6) (w 0xf025dfc7271136 0x2f0e20e8bc187a2 0x2f1648589210e31 0x51a5e3c96b1136)))))) (q (q (q (q (q (w 0x7045e34bc98e4e 0x9f413d8bbf1792 0x17f422b4bbf9136 0x26e64dc854a978f) (w 0x15ec4d4c9a90a95 0x1eb40a34bcb8b02 0x242c4908788979b 0x9ec13e8bcd12d6)) (q (w 0x24865df82c71136 0x2f2e26584931795 0x8f628b89550479 0x7044924bcf8f6a) (w 0x1e240d38bcd1242 0x9ec13e8bbf058e 0x242e485896b1136 0x21940d3805903cd))) (q (q (w 0x242c3b782c90f12 0x249604982649243 0x105a5dfc0930225 0xcec21685070c52) (w 0x1ea437c852108aa 0x28f407080d30f6a 0x1643a982cb0f12 0x161c2c0857b1266)) (q (w 0x1a244854bd1817a 0x24c3db8bbf17a2 0x248449282051216 0x45a490c7af1216) (w 0x95c11e492580b2 0x8f25e8c5210f6a 0x1ed45e8827f0462 0x5ec252845f0a42)))) (q (q (q (w 0x5ec0b54bd19242 0x18943d94bd39242 0x1414337865317ab 0x2b1a5ebc5810af6) (w 0x2f5c1d583f116f6 0xdcc3d784550f4e 0x242c0498bcf0676 0x2f444908bd304ae)) (q (w 0x5a25bdc4a508be 0x2dec3d2811700be 0x2f4c0bd890b0126 0x24c0884b7b9242) (w 0x44402c81688223 0x242c5e98b7b0f52 0x4463db892102f6 0xb24118823913ed))) (q (q (w 0x9fa490c76f04fe 0x27de0bd823104ae 0x24a63b782c91251 0x1d4c06e82cb0f11) (w 0x3743c44b7b82ca 0x2dee5bd876f0592 0x242c5bd8bbf1251 0x22643c441118222)) (q (w 0x1e24550890a9133 0xb2c02c87529253 0x21925bdc90b1252 0x2dec0498bcf80b2) (w 0x69c3c44b7b9216 0x21943b781e70592 0x4445bd81170126 0xb2c49441119216))))) (q (q (q (q (w 0x44c48549298ea6 0x2f4622e848e96f7 0x1dba5e9c45d0911 0x1e245e682c904f6) (w 0x6a40d0818117af 0x130a5ecc1e703ca 0x9ec5e681c30056 0x2dec0bd81110f62)) (q (w 0x1e225edc92903b6 0x9fc1648239052e 0x24a40ed8bdb0ede 0x2f5a4fbc9f702f6) (w 0x78a5ebc1a90342 0x2f640bd8bd713ee 0x27de49481110f62 0x27da5ebcb7d0f4d))) (q (q (w 0x24a6485892900b2 0x1e240bd80dd1241 0x1dbc02c82c917b2 0x1ec4494809310ca) (w 0xa5a088c90b0222 0x5ec0f049218472 0x4443dc49298302 0x27de1e883bc8223)) (q (w 0x2f660ce89dd0535 0x2dec04988d70229 0x44416182c51216 0x8c6118892091af) (w 0x24860c0817b03bd 0xb0448580dd0ed9 0x1a2446b81110586 0x2dee48580591216)))) (q (q (q (w 0x235c48580dd1155 0x2262088cb7b0222 0xb243b748999156 0x65a455c89d0f12) (w 0x242e2c988d78c7e 0x4525bdc33b06f9 0x2f7602c8bdb81ba 0x2a325efc0991541)) (q (w 0x1422546cbcd058a 0x14843614be19326 0x9414d4be38d8e 0x27fa5f2c0dd022a) (w 0x2f3c5ed4be7804e 0x2fa60bd81e4979f 0x1dd25f5c0d3124d 0x2d3a5f6c7a70586))) (q (q (w 0x1be25f7cbcd0586 0x131a5f8c6f50586 0x147c55f4bf38352 0x1ddc16187a8957f) (w 0xbc4179843e8587 0x2fde265872a97eb 0xfb25e7cbcf1135 0x13c0f14bf98136)) (q (w 0xbf25fec1a717f7 0x2ef25ffc3a5074e 0x7140e1813b0282 0xa740e08bb8977b) (w 0x300e10e8c01852e 0x5d4115835b0d35 0x15bc2b684f7036a 0xd4459f417589f2)))))))) (q (q (q (q (q (q (q (w 0x2cfe27184fc8d37 0x1ccc2aa8a1d0e45 0x124c27c4c058e4e 0x302627681f1180f) (w 0xcec56a861506fd 0x4ac3524c0b8882 0x158c3ae4c0d8dde 0x303e1ad88f08ebb)) (q (w 0x304653b89e50961 0x1082609c33b082d 0x19ac23d4c1581b6 0xc4c56f466b8a6e) (w 0x21ae265886a982f 0x30660c4832f0945 0x17440ae81370425 0x1c03f80050b6e))) (q (q (w 0x74c0ea82870516 0xb8c2f588630bba 0x4de0ca84e90ac2 0x217a109c1950961) (w 0x87a197c32f0646 0x3f437745b782c6 0x136c34981c7038a 0x3f639985550992)) (q (w 0x1c822e8c4a30d09 0xd441de4c1b861e 0x1c9c179830d0c82 0x8743424c1d88ba) (w 0x128c07e8719177a 0x255445e84c11792 0x1174393836505fa 0x3f409d84da81fb)))) (q (q (q (w 0xedc28a852d07be 0x1c8c220802b0622 0xd9460e82fd06a2 0x1c9c19a802d0982) (w 0x3f660d871f08ba 0x982296c2f71599 0x1a1410c8c1d847a 0x98a60fc13d0946)) (q (w 0x87c0b184890312 0x307c2978bc90a2e 0xc44296864107ce 0x306c39381ab035a) (w 0x3f42638ae3037e 0x155c2c440fd88ba 0x3f418687208a5b 0x306e131821e81fb))) (q (q (w 0xb425182f11599 0x217c22e848f02fe 0x17342c84c1f81fa 0x5945de821e9843) (w 0x7cc4c64c238282 0xd3c03a86a50082 0x217c2488957139e 0x131c07e848f0292)) (q (w 0x117460f84c10992 0x2e1a4abc71509c6 0x145c6118957043a 0xbcc19583310a5e) (w 0x217c247817f0946 0x70c0a0872d01fa 0x13041b284db038e 0xe3207ec45d183e))))) (q (q (q (q (w 0x1cca247c3a300ae 0xaf24abc7190aae 0x128a15dc2bb0282 0x233c47042bd8656) (w 0x2492164c2c90506 0xea2470c7a70132 0x15ba4c6c2f305ee 0x307e28286698cd2)) (q (w 0x782611c0591165 0x88c12f4c25804a 0xb04470871a8447 0xa0c44c82c9059a) (w 0xb2602e8b848583 0x792166c1ab1191 0x3f439748c9984a 0x238629985310e52))) (q (q (w 0x2e160c2817f03c9 0x25ea612c0dd1165 0x20c05d497b80b2 0x30a60258772984f) (w 0xf5a454c4e91151 0xf8c5ac43d787fa 0x128623784a09857 0x2ac24c5c44d1315)) (q (w 0x155c5d64ab18886 0x18ee236863a975b 0x290252dc44114b5 0x15542884a418886) (w 0x2a0e2208a828a23 0x53a587c4e1161d 0x4d45d1414f8a6a 0x2ece2708bb29747)))) (q (q (q (w 0x1902109c5610425 0x155c349464192f2 0x2b6e2ac8ada8d27 0x22e24ecc2c513b1) (w 0x157c52948b985e2 0x1a56234869494a7 0x1cd25a2c4671689 0x139c605473588d2)) (q (w 0x21ae26e886a9817 0x10124f4c4e913d1 0x155452042cb8596 0x84e2748212880b) (w 0x29424ecc4e313b1 0x11045294a418aa2 0x21ae2a9886a94a3 0x294e4aa852f0a2d))) (q (q (w 0x11ea616c34b091d 0xc4442f4c2f8926 0x30ce1a58b089863 0x562266c4cd11e1) (w 0xcec3494c35801a 0x90e15d8242986f 0x214a50ac0591429 0x2ee261cc46d08e2)) (q (w 0x2bd42514c3b8052 0xb41c64c3d8912 0x208c2498836987f 0x310e02c87649883) (w 0x2c4a622c51308c1 0x16d40ac4b139426 0x311e02f859682b3 0x2caa624c053022d)))))) (q (q (q (q (q (w 0xd9426d4c4b8552 0x124c4194c4d8982 0x205c0a34c4f903e 0xcd419d89e098a3) (w 0x31561a7858c98a7 0x10625b7c97f16dd 0x14843fa4c578676 0xcec25a4c598fe2)) (q (w 0x146e28f851a98b7 0x98256ecadd06f9 0x87411e4c5d812e 0x294c0b1845e98bf) (w 0x2352630c21d0822 0x148440c4c63887a 0x51c632c8171026 0x31a6236814698cf))) (q (q (w 0x1f7a635c217028d 0x20b2636c6c30732 0x200a637c8310a42 0x13e2638c70f085a) (w 0x11542498507133a 0x26762c285810af6 0x152a639c02b0535 0x12141c54c758926)) (q (w 0xeec28a438b930e 0x31e606d842298ef 0x280a63dc3510c59 0x31aa4ddc9ed1376) (w 0x31f614e829b056e 0x31fe15a82170529 0x258a640c21d052d 0x13046018461004e)))) (q (q (q (w 0x1c640d48bbd1272 0x8c14d49398582 0x300e0d3896a977b 0x1c62641c2c10e32) (w 0x25aa642c2c1179e 0x15ec4dc4c879252 0xc8c50f49b98b02 0x280a1f8c3ed07e2)) (q (w 0xa7c14b4a1f8732 0x322e09486ee9913 0x4a43654c8d856e 0x8e46468bc8991f) (w 0x44436582c10e32 0x2f144b54c8d8e36 0x69c14b4bc5991a 0x31ac4b582c10e32))) (q (q (w 0x1c643938c8d178a 0x320c0f04bc58582 0x2f144b5818102f6 0x2f161608719179e) (w 0x1c6263fc0d718fd 0x323a641c2c101ae 0x1bbc38d872118ba 0xb0438c829d1906)) (q (w 0x1a925e2cbc5190a 0x7a40fc81df009e 0x323604b86ca9907 0x132426584c30e55) (w 0x13c35283990bf6 0x17438f8c83004e 0x26c4399829f0e36 0x2f14396821d0e5e))))) (q (q (q (q (w 0x17ee1608719190a 0x7a439584cb1339 0x258c0ef888d0e52 0x814398872d0bf6) (w 0x87439789b10e66 0xb0438c8c85178a 0x320e249872c8bf7 0x141c337887308fa)) (q (w 0x31ac394893912ea 0x17ec0a4815f02ca 0x16042bd87271362 0x1cbc10287310b0a) (w 0x1c646428bc5043a 0x1cc22fdc96b0582 0x70c26049399906 0x7cc3524c83989a))) (q (q (w 0x1c644e5829a991f 0x5624e5c5fb0582 0x30bc267800d0b4e 0x9d4439899d08fa) (w 0x26e433782d704e6 0x272c39589750a0e 0x2f14102871b058a 0x11d423089390e5a)) (q (w 0x16042bd87250e26 0x1cbc39882450b0a 0x1c6464285fb1902 0x8c4b141598582) (w 0x1ca414d896b190a 0xb0438c85fb02b2 0xb5e0c28c3c82b3 0x320439789b102b1)))) (q (q (q (w 0xb0438c8c850bf6 0x133e0b2825e82b3 0xb0438c8c0302b1 0x17ee0128c3e82b3) (w 0x24e62a8868b1655 0x267620a8abf0ae1 0x1a7443485b90d0e 0x14c449c49b98aaa)) (q (w 0x2afe26f87289397 0x1caa5e2c3bb18f5 0x30fe3978c0381fa 0x25fc617837709ed) (w 0x15bc343868f109a 0x942642c5210926 0x19a42834c91841e 0x24a463446698aa2))) (q (q (w 0x83c3344c938462 0x29a264ac5390546 0xb44ff4b1f963e 0x106c1c44c978052) (w 0xc2446a8c9987d2 0x1b6c21b843505fa 0x262c3654c9b8dc2 0x113464d86dd0886)) (q (w 0x1a8409586d49937 0x10e4364841d146a 0x1b6422286cb1472 0x11143658a2b1936) (w 0x28ae64d86d91472 0x21a448a85eb1615 0x20340a34c9b94ee 0x327e3eb8146993b))))))) (q (q (q (q (q (q (w 0x328627684e91035 0x328e00482c10ea1 0xa2a652c0bf0e01 0x3346524ca78ac2) (w 0x5ae0b588c8994b 0x142a654c18d03c1 0xb045cf4cab8c52 0x31c06686ee973f)) (q (w 0x1104221871e995b 0x2dee2738b7a995f 0x51a52dc62714b5 0x17241bf4cb19012) (w 0xcd42594cb383aa 0x2e765ce85f8996b 0x32de3c281531041 0xeec52683f10841))) (q (q (w 0x32ee1f58a129973 0x18e2296c2c10a59 0x311414e46398582 0x18b407181ad098e) (w 0x11f428f8a3a988b 0x2374502854b0c6a 0x6340e94a3b90b2 0x164c269856e997b)) (q (w 0x115c28b863f0a3e 0x6641434cbf88a6 0xdc426d41998582 0x3306116813886e3) (w 0x562661c4d309f1 0xb4c0ac42c7858e 0x27ac41d87b285a7 0x1dfc0a9881a93d7)))) (q (q (q (w 0x116a662c1d71152 0x6040ff4a899512 0x33262658212998f 0x1dc039818303fd) (w 0x1b8c091872883ff 0xb045e7878c9997 0x333e10e8518999b 0x105a4a6c1411299)) (q (w 0x1da1cfc563073e 0x1ad2668c1c70386 0x334e1c9806300ee 0x33563f78c090f4d) (w 0x21a41bd858d0fa1 0x124c4ec82c5007a 0x227c19a87ef0f4e 0xb143d3437b88ea))) (q (q (w 0x8f42f38a52913f 0xdec32e8cd48bcf 0x12b425587f50aa6 0x12ae2ed863486f7) (w 0x179a256c0dd1469 0x1fc42f3c78f043a 0x27663fa85510aae 0x335e049805f022d)) (q (w 0x2c46290852b1621 0x6a466cc351098d 0x15542ab87e50f1e 0xaac5494cdb8fea) (w 0x3376641897a9527 0xc7422884271935 0x16244bf84fd0726 0x13442fb4c9b87e6))))) (q (q (q (q (w 0x13e42908529063a 0x21644bf854b09fa 0x17de17185ef0be2 0x13f41e4831d0d29) (w 0x24544bf85710ade 0x22e266fc5ed0be2 0x49451886b5074a 0x3386390895b1202)) (q (w 0x335c46889030fa1 0x9dc36d890399c2 0x326c2fb826d1222 0x114c3a087e70f7a) (w 0x335e3f687f31142 0x216e2a7885b05c5 0x219c27c84d31621 0x17bc2f8885912fe))) (q (q (w 0x330a671c49309be 0x21dc2c48b1112fe 0x240c661c49309be 0x9d448882770db6) (w 0x1f9c66b885b04da 0x11d445084530e82 0x1fcc24984df0fda 0x320c5dd49038fde)) (q (w 0xa7c151878f0352 0x335c66d890299af 0x240e3fa87ed08a6 0x2c442fb827319bd) (w 0x6340e9814d19c6 0x13243fa84c109a6 0x17c4431897f1812 0x1d043f387bd0bd6)))) (q (q (q (w 0x1fb423a88a108a6 0x1fcc3f7849309be 0x286266fc9030eb2 0x286667088d10126) (w 0x1d043f387bd1936 0x326e3fa87f31142 0x1d043f38a191985 0x1b6c64d82751142)) (q (w 0xb8c136891104ee 0x137c3f9849319be 0x114c23a87ed0fde 0x2c0437f4a198fea) (w 0x1fd415182af0f1e 0x28663f68a19053e 0x24442fbc5f710b5 0x114c3f387bd13b2))) (q (q (w 0x11d43fa87f31142 0x1fcc3f7849309be 0x152a42dca191206 0x159c2b488c5918a) (w 0x11d445087f50acf 0x1fcc3f7849309be 0x244242dc85b1432 0x240c50c885b13b2)) (q (w 0x338242dc47508a6 0x152c33b8869142a 0x114c3a087e71622 0x1fd43f687f31142) (w 0x256c58a89009207 0x11d4170890293b3 0x7a43f9849309be 0x7c43ac81f703ea)))))) (q (q (q (q (q (w 0x1d6466d87ef10b6 0x1fb4229885b03e2 0x2eea42dc7a70fde 0x13046268c83038a) (w 0x2b2c27c49038352 0x147c5348c589433 0x227e44f8758962b 0x216c160878f1206)) (q (w 0x1c8242dc4530fda 0x814128810717ca 0x147c58a85170eea 0x116c2a5829f0f1e) (w 0x1c8264dc7f505c6 0xa2405e810311a2 0x15bc28f8517040a 0x32ec4804cc38546))) (q (q (w 0x24c1e98a53163e 0x224c5278a69043a 0x9dc36d8cc30f1e 0x326c133826d1222) (w 0x166c434891510b2 0x197c33085f30bb6 0x1fa427c86670cba 0x11421e9c7f50fe6)) (q (w 0x153c65dc42707e6 0x23dc48a88590ae6 0x166c3024cdf94ee 0x27b4028869103c6) (w 0x154c1ca835b0fa2 0x1f44568848e8c0b 0x18142ff8317072e 0x14a428b8139040a)))) (q (q (q (w 0xa8c4d4851f0a56 0x1d043f387bd0f1e 0x132c2a9849308ea 0x14c4d246058726) (w 0x26964be890111f2 0x69c5dd4ad199be 0xe4c3028ad1053e 0x132c2a9849309ca)) (q (w 0x78c02987208c0b 0xa1c144818d0206 0x5244644ad18546 0x2c543ba863519bf) (w 0x145c1028ad10f1e 0x166c42c854b0a3e 0x13dc33386610bb6 0x124c272860510d6))) (q (q (w 0x18163fa84cb0aa6 0x2d641cb88b90fa1 0xd6c22885ff0806 0x14a42b98515084e) (w 0x29dc32d89150a3e 0xe4c3f487e70f7a 0x24041a6848e9173 0x22e650a88b912b6)) (q (w 0xcd40f1818d0965 0x338624780570c9a 0x21ac27b89010cba 0x22e4671c4cb0aa6) (w 0x9cc36d8139142a 0x1ad430282db04ee 0x7a40fc81f503ee 0x22843a087e707a6))))) (q (q (w 0x1fcc24984e508ea 0x18163fa84cb0aa6 0x12cc48881950bcd 0x193443488591936) (w 0x197433085f30bb6 0x7c4604837b0cce 0x228422986050eb2 0x11543f884e508ea)) (w 0x132c2a987f30926 0x1bdc85b0fea 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1823994135250616326),(4,95663820357678),(27,977399330398003357),(31,7505368051775523558423482646446162),(32,927828394320977935),(48,972895731106570441),(98,133604085973038),(101,122407096840658888262115334),(126,1094503917570736158),(136,12416393279),(140,778304),(151,10847144907794660253702),(152,247605539200129040543652315170),(155,10414392394696977833757592181333626404861173424162),(156,14905419600110310195234),(167,108203325463027739284398121),(172,10603716638),(173,1468216364308684806),(174,10847144912192706764806),(181,1035927981665935528),(182,128452869835063674763034666),(186,2329668603827992449123508991316224334333540157312899424290),(203,194621209362531),(204,6369414464686187078001509626396716),(205,1342130966965354539),(207,96768768712846),(210,2842959),(255,7674629255566067875980),(256,71335036004909221902876815),(264,11289668611578937106450),(265,13355929156955920621615),(266,11289920815357093109778),(272,133053592027315),(273,8929061902373466046630),(280,102816753819818),(283,8966135553749580988598),(286,133605830893746),(289,73751338014049648795418772),(316,73450914479689449346547758),(326,777463220266303735857462722591),(349,12685099164),(350,15638077608),(352,516155),(353,119858981978175),(355,10603733055),(356,968388282986971311),(357,71948197688348574202777934867376496682),(358,129758144102575),(361,10603716655),(363,1049465721938387110),(375,14794739153262386675778),(386,194620672491619),(387,127558852821031),(407,1094503917571219657),(411,2332724719933924086383570313297926),(414,247615211787421711076870914114),(415,55501962291568291390370549320192196678),(419,129207314784410),(434,129207784546474),(436,8929264583050610270409),(439,8154384220769223950478),(440,15906209933),(445,7895715426937074098238),(453,586853402463107160786244788366),(463,1906774311216278323433512003518490),(473,1522266157712302098),(476,1094495670428672207),(489,2709848192440490873473711249264454973799252016),(491,1026942225773961431),(501,125358554357967),(504,8412710711340798935190),(513,125358889861273),(514,12765709898993713274909),(518,2974031),(520,1094477526137757862),(537,247616118703174372530829410332),(547,1751952487889879070),(555,194621209395299),(556,129204361674911),(557,11806479192865622130736),(559,15705358563),(560,16242229475),(561,16242262243),(583,113813010899089),(588,930967483902603385387201486887),(592,128108541313191),(593,15638003880),(597,15975425339125202829350),(598,12550660241),(603,2454458798287179503776825562824784),(606,71032767710572707816292511),(614,153825742750172195952898288667683769876514),(615,1040432681274720431),(618,2271899778577775247328590166507564),(619,8966104026902922125513),(620,15906717900),(621,15906472108),(647,104577802436819111333552210),(648,94905288935628472513347613),(653,1094498968359288949),(662,15643401989337689866299),(663,16443408564),(691,20771682470137716657784402711098622000),(708,15643388478538807754814),(709,1751936541212688390),(710,1035945575932575886),(711,2312442300355490579888528234397714),(712,14315123789751604543522),(713,15089887040847405711394),(714,2292184664665230429462866778472462),(715,13624402062),(716,3514655),(717,3547451),(718,309517654286876930768894509116),(721,13892837530),(722,3547423),(723,14499591230488700059682),(724,14647165183078376472610),(725,30226244894692669781499910),(726,117659825176744),(727,1765463286771990558),(728,113811198918822),(729,3186983),(731,8523233530552564129959),(732,3514715),(733,3186987),(735,3350827),(736,309519164374091654748703113254),(739,11179276412701096263742),(740,2744623),(741,3547439),(742,3186995),(743,14315123807345938333762),(744,8523413685532976595112),(745,13893157023),(746,287236849347511855567058911254),(747,126456253759655),(749,3547447),(750,3383611),(751,2580783),(754,2842939),(756,16443482301),(761,3547457),(762,130870721258093759498108954),(763,766338324162215070437743895992874210520896494699381456944),(764,15938536383718160580670),(765,13960339627),(766,3187043),(767,14942313105852063088706),(768,15052993570294320398402),(769,123616834470152191827386402),(770,4929185147269101123677484334194750),(772,1026942225773895887),(773,3318091),(774,3023183),(777,3481935),(778,3514703),(780,3318097),(781,247615211787444229074806390802),(782,3219795),(786,13356005721448725102666),(787,3416411),(788,3039579),(790,120410617757883),(792,1044962122311065775),(793,13577348635934796931113),(794,11437526296992653131814),(795,309519165923766777377276010522),(796,302093036956018486206422990874),(797,133056746512539),(800,133605831114962),(802,968369587530244159),(803,8966176092744169717970),(806,3383659),(807,2973999),(809,3481963),(812,1058466873409659034),(813,1393962652810188412132481321011536066955976766),(817,3023169),(818,309520072913288418322299707421),(820,309520677413186298723403530290),(821,2474741208495294065993138800574534),(822,3449203),(826,100949106390483070995275783),(829,129207784677578),(830,8486470664938361307336),(833,309521584070648513799190675530),(834,8560329705972183711912),(836,100615985504398),(837,14056968488199786315838),(841,37782916783065480691146781),(842,2535581007851665260734022372622370),(843,2535603293493636254492482014511166),(844,133606502392039),(845,129207382007965),(846,15790962431128484167742),(847,20771662180298961502433198090561765424),(922,2535600817311215543840439949131810),(942,104575551798932480008347677),(944,8966176092744169619654),(945,134706080940236),(946,10671595662),(948,6863008519275973943350),(949,129758144315567),(1052,1094495120471548102),(1053,95667176218673),(1054,126457662546031),(1055,13208400242012188368963),(1056,13208400242012188368931),(1057,125359158403281),(1058,113813011112078),(1059,108203325463028289376108614),(1060,111227595520068409375907920),(1061,113812809629815),(1062,3383655),(1063,235225534455054903770786086934),(1064,1058466873409683663),(1065,15839617250),(1066,1058459725644292241),(1067,102816283074587),(1068,3449209),(1069,117654858555491),(1070,3088753),(1071,1094503917638443206),(1072,1026940026482163865),(1073,3383599),(1074,12215238719),(1075,13872496542763753201752),(1076,15237560108917197619262),(1077,309520677302469803284835729470),(1078,19441987909594579362542394847122489378),(1079,36574286196931022469922886),(1080,118208171548814),(1081,3481959),(1082,114363101438023),(1083,302093943871829718097587798078),(1084,15200662117170553880632),(1085,99517681959056),(1086,1040456873416392902),(1087,12617998514),(1088,1094495670428688586),(1089,8523422700980246069390),(1090,8412692695292820635790),(1091,711635265403674654),(1092,13614246630430757077054),(1093,114363102486726),(1094,1058448728514674830),(1095,747749032988717620942231429162),(1096,103366643630123),(1097,1094477526137757846),(1098,3023151),(1099,8670739917045080899614),(1100,12483674175),(1101,12215107647),(1102,102266795728959),(1103,14362722367),(1104,15436791927),(1105,14362787959),(1106,15436529783),(1107,1049439330438029478),(1108,91277847263391892245962766),(1109,12483739711),(1110,113812742217870),(1111,8670992151613790937178),(1112,282280554095039643588122443794),(1113,968374535870169230),(1114,1089973376687325334),(1115,120960977576090),(1117,14020088512500382261301),(1118,133605831188693),(1119,118211527385238),(1120,3023207),(1121,2535581007247571375893920432644156),(1122,2454463750954141699482737642504240),(1123,309521583996834513706558095408),(1124,11812593830),(1125,7490080713748104462364),(1126,118208171557017),(1127,12215115830),(1128,87421510426678),(1129,113811198828698),(1130,125358889951436),(1131,224308023312483),(1132,87420771991598),(1133,1035928531555958934),(1134,3449143),(1135,3121473),(1136,1058432781971808286),(1137,3383643),(1138,119859250683962),(1139,3416379),(1140,2580767),(1141,86322065391674),(1142,3121499),(1143,1040450275608510671),(1144,2028448957264014187371642338213922),(1145,95667175825457),(1146,1040449725382910154),(1147,15495814525949131341886),(1148,119861130412127),(1149,3481903),(1150,125908712800351),(1151,3023159),(1152,117661569892447),(1153,129207784399023),(1154,3383607),(1155,52177148344206597112451215731802472507),(1156,113261912449102),(1157,282281160255261575416230772770),(1158,13245311748956566044734),(1159,2474746158743703448004168880799758),(1160,14362787897),(1161,1040432131183337622),(1162,3416445),(1163,13893066911),(1164,14020088509752073224252),(1165,98967590600828),(1166,100066162303006),(1167,113260301770782),(1168,833262149740863630),(1169,120960977592474),(1170,11745353878),(1171,11745353882),(1172,101716571013289),(1173,133606032556210),(1174,16309330098),(1175,7933050325029493072014),(1176,102816283836559),(1177,87420771614784),(1178,1058448728581857446),(1179,1058470169796755610),(1180,2535600817613520790236088081301564),(1181,16241320000),(1182,12214788160),(1183,10671538319),(1184,1302678),(1185,14429905055),(1186,1094504467595583658),(1187,3383631),(1188,1094503917571162290),(1189,2744607),(1190,12416557208),(1191,14832607381),(1192,114363102445711),(1193,13960339654),(1194,133605831123122),(1195,102265185591326),(1196,927837191353917486),(1197,119861130018911),(1198,120960977617103),(1199,128653464559646),(1200,1044962120432017583),(1201,1040432130981970062),(1202,85766269542459),(1203,7047274560),(1204,103366643802266),(1205,11678236735),(1206,119857371611231),(1207,886401642488316187993707167782),(1208,113260301844575),(1209,2454451367624186462040841685164049),(1210,8929278060856559296542),(1211,116560246309013),(1212,16309330130),(1213,102816149790879),(1214,113812004274351),(1215,3481969),(1216,15704899695),(1217,10671472667),(1218,129206173802669),(1219,15906513068),(1220,120960977658069),(1221,14832754847),(1222,117112015798416),(1223,96768500048008),(1224,13392881197947017822264),(1225,3383667),(1226,3039553),(1227,12416630957),(1228,11476918426),(1229,3121515),(1230,517286691759710440200607293248786412306458),(1231,103366643761203),(1232,103366642786347),(1233,15200662117169748443192),(1234,7896048733446774857823),(1235,102816753819802),(1236,2535603294400404433201347168796728),(1237,2535603294400404433201347169058872),(1238,247613398103517356855681761286),(1239,247607957051759260403119570950),(1240,86869271273502),(1241,102816283836477),(1242,3416435),(1243,3088755),(1244,330784038505651788419230822538409901785114),(1245,37783101309053563100954672),(1246,916113412504594915006008148018),(1247,10671538203),(1248,83567246254135),(1249,10670530575),(1250,886400735498758529246915125295),(1251,927810247950049339),(1252,3121467),(1253,309521584070634995852744572988),(1254,15772434587),(1255,15772434575),(1256,113643491664804369251631160),(1257,916112505662629218849355423799),(1258,8929215044004330766538),(1259,14698143886),(1260,8929282601847031578719),(1261,267427390867306544109615136794),(1262,103915594293390),(1263,96218677321870),(1264,1062960574143217728),(1265,896305464738883709021490470959),(1266,3416427),(1267,2474746158743703448010766755971114),(1268,2535581007247054731934273276076046),(1269,95667175694383),(1270,14020088508102268911676),(1271,7969961829225159319755),(1272,35188197744665),(1273,8412683686994054316182),(1274,1026942225236975816),(1275,121510666354899),(1276,8486475169637231820950),(1277,120410953146527),(1278,702630265642000443),(1279,1094495120404332698),(1280,118211393167510),(1281,13577366650333239574576),(1282,3449191),(1283,118209782210714),(1284,8486326530506415726742),(1285,292188005410719009064314601542),(1286,1040449725315760270),(1287,927828388952268815),(1288,995415928333394070),(1289,13960339611),(1290,11812593823),(1291,1044962122311000233),(1292,111229846392136173137756208),(1293,129207314825421),(1294,125359158419656),(1295,111225787599529898527817745),(1296,8412710711340798976150),(1297,111225787599531549674766416),(1298,102815746965555),(1299,114363102126222),(1300,1094495120403980442),(1301,121506236194840),(1302,2028404386284037923462673126932486),(1303,14765744338),(1304,1058470171944542412),(1305,119860592836703),(1306,10671571089),(1307,981897980679020598),(1308,981897978665754648),(1309,573075883649696088432383189173180679249958),(1310,1094477526070509718),(1311,1094477526070542490),(1312,309521584070634995852476137528),(1313,13892837526),(1314,1094495120471548054),(1315,120960977617101),(1316,1058466322915647686),(1317,765691111020175409),(1318,120410617782426),(1319,1094498968359362743),(1320,35667259696244533498601534),(1321,133605830852786),(1322,127007620407335),(1323,103366643630131),(1324,7674741834561635860620),(1325,126034464712438064106168349),(1326,134702725243050),(1327,702645114417438744),(1328,8412692696942356586638),(1329,109963579097225),(1330,20106865608529699711243525526577840162),(1331,111225640025578960065142825),(1332,1099011914909311159),(1333,102815008792718),(1334,8671005660219488985293),(1335,134156727762995),(1336,133604756594739),(1337,1094503914618151066),(1338,126455716888743),(1339,15348240573359454928958),(1340,1002769214442788679370135896130),(1341,15200680133768086650940),(1342,118209782210702),(1343,118211393020063),(1344,109962371203209),(1345,104576695564619044209549341),(1346,2474746160557867156877481502982206),(1347,14765719633),(1348,2535603290470436059051997159424048),(1349,20771662180298961502433198091367071804),(1350,810743601982406719),(1351,2474746158743703448010216396111898),(1352,2474746158743703448008567464280086),(1353,123617277192009961460531234),(1354,108203325476542386793103430),(1355,130870573684138420438614038),(1356,129207784571087),(1357,8486475169637500305608),(1358,118211594469465),(1359,8486466158589753508040),(1360,12550660246),(1361,824256049930616982),(1362,1044962122311065769),(1363,10671595665),(1364,1058470172011749578),(1365,8560329705974331457736),(1366,52178243294709244616779851701709799450),(1367,896342341883292443312474710090),(1368,12765561280205473407007),(1369,118210788794518),(1370,1094495670428688589),(1371,66498742205441671552999564),(1372,8117522241875204046988),(1373,13614260143429065211964),(1374,819690870134980633),(1375,1035914783298019358),(1376,7969822195092963901585),(1377,14295613486),(1378,8006855317920656318642),(1379,972895731106177177),(1380,930967483902603390338762383416),(1381,15772434541),(1382,1094503917571113162),(1383,130306826453197),(1384,3501508307121957844535015489734369015646085170),(1385,104579868836962329917358171),(1386,129359527328805596001165374),(1387,1094504467595583531),(1388,7627097171416302116710106792591401),(1389,114852565094406983399596124),(1390,3858483572481521083620998521262091103413854282),(1391,8929206035155875692742),(1392,8412683683694915084441),(1393,1094504467595583690),(1394,972895730301067417),(1395,120960977199258),(1396,8377472050651288254484417142800468),(1397,133605428519127),(1398,109412288176132714901774413),(1399,1040450275608510665),(1400,1094495120404332701),(1401,129207382007995),(1402,127008761258150),(1403,9039940540592490430638),(1404,16443408573),(1405,1089973926376063130),(1406,93698355485970993707933718),(1407,103366643761309),(1408,129205234262173),(1409,96718677800186443045756969),(1410,930967483902603390338627731505),(1411,282281160255261593010564563010),(1412,8412701699742960402574),(1413,284378989985809742634159955213967892797199856072884258),(1414,1094478076094898330),(1415,13577366650333038239821),(1416,2535600817310957248905853299654690),(1417,114363102126225),(1418,8338892194453593727093),(1419,1044962122311327951),(1420,1058466323519676623),(1421,1040449725382910150),(1422,127008023118031),(1423,73450582312183786861117594),(1424,114363102478511),(1425,8929206035155875651785),(1426,990912328505090250),(1427,1058448728716075162),(1428,1040451924875935951),(1429,14020088512500852293692),(1430,282280554205729115229634494482),(1431,1026942225639629000),(1432,1094503916765667511),(1433,129206576603278),(1434,8006855317922267128010),(1435,1058460275534569670),(1436,118211460325577),(1437,828762948696793241),(1438,134156727894067),(1439,13577312602188096602159),(1440,1040456873416532166),(1441,1094503917571096746),(1442,2535600816102142132265419658395682),(1443,119309226336310),(1444,129205167079578),(1445,1026924631440031901),(1446,125359158263965),(1447,819754099772031030),(1448,1058449279075868826),(1449,1094503917571219669),(1450,100066162507830),(1451,113813011087535),(1452,119861331804371),(1453,100066161770521),(1454,1035927981598785678),(1455,12214255646),(1456,936862535235526815),(1457,932341891634348177),(1458,1040428282691272873),(1459,114363102478481),(1460,91280061088855168773382158),(1461,916112505662633731795905372215),(1462,13687993069930768302160),(1463,15680799877894595280944),(1464,111228886706580777876676712),(1465,96218677100583),(1466,103915862761628),(1467,1094498968359354550),(1468,1035927981598662798),(1469,100949253964441708053258310),(1470,1035946125889749142),(1471,1094498968963571890),(1472,1040432681274695830),(1473,7896008188952144519229),(1474,128104850071694),(1475,1040455772025569454),(1476,747749033136291575730931097638),(1477,91580632120618311320223786),(1478,1040455773166624934),(1479,8523422700980582056135),(1480,8523413693780991590574),(1481,8929260061856581927062),(1482,111829918476951087208980562),(1483,2535603292889062664220725840674864),(1484,11031603344631304355874),(1485,126035018231867612016033842),(1486,2474746158743703448004168880832550),(1487,93696104969681552993083430),(1488,125908511481958),(1489,3652689537967054798854),(1490,1067464173972308110),(1491,1089970077414260850),(1492,8929210537655118815386),(1493,133055739773139),(1494,11585118260682304167978),(1495,111829918476951087208980530),(1496,927837191353647150),(1497,13577312602188029493265),(1498,837768498281513018),(1499,986391134678106271),(1500,96768768688283),(1501,846779546095444138),(1502,103366643761295),(1503,100615985512601),(1504,133055739805907),(1505,133055739748507),(1506,1094503916765896891),(1507,213862662881379),(1508,810742502202261534),(1509,2535600817008984079946625629782072),(1510,98967590600768),(1511,12550848575),(1512,1094503917571063974),(1513,1094503917638443174),(1514,13356005718149586042944),(1515,1035943376841785408),(1516,842269349196808334),(1517,12550660238),(1518,12550791327),(1519,118210050842783),(1520,124826092412252982841327666),(1521,1089950282781990928),(1522,12617998495),(1523,1094495120403939471),(1524,833262699832221838),(1525,102816082550941),(1526,14362787903),(1527,819754099772031039),(1528,100066027626524),(1529,1058470170803527855),(1530,121510666248348),(1531,8633787863964255625246),(1532,7969961829223346978968),(1533,96768768688273),(1534,102816149790865),(1535,125358554357905),(1536,842270998598623402),(1537,1094501713648107550),(1538,995405479415865374),(1539,111225640025578960065454128),(1540,111225640025577860217970735),(1541,299616250072389050440062844942),(1542,711654512695713822),(1543,16617236419402998021066510551551901730),(1544,2474746158744220159527706924924970),(1545,856691383371008017142481805338),(1546,990912328639144093),(1547,599232500292505206097327014088),(1548,15638143161),(1549,6863017556719449718934),(1550,1094498966547349654),(1551,2535603293493636277010480419717180),(1552,11326751249810657181730),(1553,968374536943952026),(1554,968376736504078478),(1555,7969822201690302128264),(1556,7600878243190485016591),(1557,119861331779735),(1558,1058466322848276625),(1559,886401642488316187993707397190),(1560,73450914556265487358607560),(1561,8670996655768945770638),(1562,10847005300604660940839),(1563,309517654766501283884396142621),(1564,1925349),(1565,11812593819),(1566,127008760987814),(1567,1040418382992457758),(1568,126452159619177),(1569,11745353885),(1570,1058472370967756987),(1571,113813078007967),(1572,96217938968721),(1573,114852565094406981989916701),(1574,129207784276138),(1575,1089997561312190569),(1576,98967590600824),(1577,8707628864760642625600),(1578,1058472370632253582),(1579,856691383371008016592122011674),(1580,133055269249141),(1581,896305464738879200475201789994),(1582,968375087236792473),(1583,1094498966815842487),(1584,73450877460089516103991465),(1585,1026942225639727261),(1586,16242221173),(1587,1089970077414260853),(1588,124806650757288),(1589,8412557571359201657000),(1590,8929151952371149840465),(1591,133049028092016),(1592,981870489063325789),(1593,111613048217770),(1594,113643491687329515422146616),(1595,1099011914909573335),(1596,990912328102273181),(1597,129207314825403),(1598,68915671624569631903293594),(1599,842273747780321437),(1600,1094478076094898346),(1601,129207784317098),(1602,11419342051821063451906877378074828535157519671356),(1603,833259400894595135),(1604,102816283967549),(1605,711654507393826841),(1606,7932924197298468274200),(1607,5829819707764255350814),(1608,767558491911644794567556259862),(1609,8375664084311025746090),(1610,309520072913351472564232740919),(1611,133605361377451),(1612,66801232180508277658476742),(1614,1053941280395296874),(1615,927840490828922958),(1616,128658296397871),(1617,102266259095598),(1618,981870484633411611),(1619,94904624722236330264051738),(1620,96768768655403),(1621,104878816388611050562011186),(1622,711654509138894875),(1623,113260301639771),(1624,1035926881885814886),(1625,18278791686639621810442803507880083470),(1626,109415276602717501316227114),(1627,1035927977906790439),(1628,8966144560948835467414),(1629,13959405657),(1630,91280208662807758449795110),(1631,284371957100153918979504478566359971143860868287365154),(1632,122105824769582096451960866),(1633,284378443238581283176598313873427091650028555385397302),(1634,50183103494235256947628264095243165710),(1635,101716705263788),(1636,109412398870107956040917039),(1637,1035914785915191361),(1638,113261912113215),(1639,1099011913835569335),(1640,1067467472507117710),(1641,7895999175156826775567),(1642,13577767475098189357103),(1643,71032730794547316645175357),(1644,129207784661162),(1645,1058470171608735867),(1646,8670987630975357632671),(1647,11812593703),(1648,8377147726683597109082528609566827),(1649,19549547103102209264643329500435048623474001707070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78c1c6818d1969 0xdec3d345e780ae 0x3841de437b8fde 0x90452948b98532) (w 0x87452789551172 0x1e3c1638bed14d2 0xdec3d388b98582 0x114c42d84550fe2)) (q (w 0x216e0cd81d286f7 0x2cf264dc2750a95 0x6346264b3d8a3e 0x32d60cc8287035e) (w 0x164c0d781ab1899 0x1f9c22d8b0304e6 0x18fc3f684530e82 0x1fcc3f7837b060a))) (q (q (w 0x1484565856e99cb 0x339e2ab87f308a6 0x89465f849d1935 0x1fc428b8a530a3e) (w 0x216465a820519ce 0x17b42f785dd122a 0x1f9c0e58ce50bd6 0x16fc3f684530e82)) (q (w 0x1fbc1bd83050c7e 0x1e3c15185570fe6 0x126c1ad85fe9937 0x15cc27c84fb0a52) (w 0x25fc42984c90ade 0x138c2f685f1122a 0xe344688900997f 0x273c01485f9130e)))) (q (q (q (w 0x3134165802d10a6 0x164c36d81af031e 0x9b4488827704e6 0x32fc22d8b0304ce) (w 0xa8c64d875909c6 0x1f9c3de878f0aae 0x18f43f684530e82 0x1fbc1bd83050c7e)) (q (w 0x114c4294c9b8fe6 0x18cc549856e99cf 0x1d043f38ce70992 0x1fbc1bd83050c7e) (w 0x326c48187590fe6 0x17b448a84530fda 0x17da674c5f112fe 0x2c4424482ad0922))) (q (q (w 0x814127814b0292 0x2c5428b87751222 0x1f9c3de851f18b2 0x1fcc1bd87eb0e82) (w 0x326c481875909c6 0x17de3f784530fda 0x5240e9818d19b1 0x13e43f284910912)) (q (w 0x339c67484c90aaa 0x218c482897f0bee 0xdec3f585eb0be2 0x326c481875909c6) (w 0x33663f784530fda 0x164c0d781ad1899 0x1d043f3827504e6 0xc1431f87ed08a6))))) (q (q (q (q (w 0x152a673c7f306f6 0x171442c88dd0bee 0x127461e814910b6 0xaac156859302de) (w 0x138c66c8ce705c6 0x326c14189030eb2 0x1fac22987410fce 0xc1431f85bf0fda)) (q (w 0x17de3f987ef06f6 0x594102823d04bd 0x1fac2298759196a 0xc1431f85bf0fda) (w 0x17ac2ee8cbf06f6 0x1fb422987e70f7a 0x1fbc1bd83050c7a 0x1a4211ec78f0fe6))) (q (q (w 0x63c42dc56f0596 0x14fc2c9875909a6 0x2c0c672826704e6 0x1e3c151823d08b6) (w 0xc1431f87410fce 0x15d42be87ef06f6 0x17dc29887f11146 0x6b452e418f8fe6)) (q (w 0x8f6534821d14a6 0x228c29887f1031e 0x1fb422987f30bee 0x17de06888d0831f) (w 0x87c0c681411899 0x234628b8205050e 0x18d25c5cb8b03a5 0x145c3ba82050296)))) (q (q (q (w 0x14c411e87f09937 0x22ea66cc7f31146 0x180c5888273160a 0x1fbc3f981f503ee) (w 0xc1431f87410fce 0x17b448a818f06f6 0x1d62582c5ef10b2 0x33963f7890303e2)) (q (w 0x1e3c22987ed031e 0x229c3ba4b05960a 0x32d45d68489040a 0x1a042d6859b02c2) (w 0x13042a5818d0342 0x1fac22984c909ea 0xc1431f85bf0fda 0x1fbc3ac855706f6))) (q (q (w 0x81c3ba41a1844a 0x12442cd8631196a 0x68445d89a90d22 0x7d43018b1104e6) (w 0x1d043f387ef1606 0x16fc3f687eb08a6 0x2c143f982a30aae 0xdec182863f031e)) (q (w 0x7c43f741a18eb2 0x6860c781a10b7f 0x114c0d08ce50f1d 0x23220d0c18f0fda) (w 0xdec3f588a782ca 0x2c142df8758960b 0x63c0f481a11146 0x68631e8196831f)))))) (q (q (q (q (q (w 0xd6c1e68521160d 0x27b42b784f9063e 0x154c26e84cb1406 0x180c29088d6863f) (w 0x132c18f88bb0ade 0x1f9c3de82a30fde 0x17b448a837b0e82 0x154c3f985f112fe)) (q (w 0xc7c3f745bf831e 0x24541bd87e70f7a 0x1fcc2f8897f0bda 0x14ac48548d7831e) (w 0x7dc2b7890b8a42 0x2c162a984cb03ea 0x1d043f388d70fde 0x1fcc2f6891506f6))) (q (q (w 0x295c28448d7831e 0x180421483c711d6 0x65c56d852106b6 0x126c24e85930c7e) (w 0x13742658a0309f2 0x126c30045098aa6 0x15342a583570792 0x63456d85210966)) (q (w 0x1d6431f8bbb032e 0x7a416d81f10c06 0x1fbc26e84cb0a12 0xaac15782ad0dfe) (w 0x16fc3c788d7053e 0x245442c897f0fe6 0x17bc2f8864d1326 0x1f9c3de85eb0bda)))) (q (q (q (w 0x63c2a9837b0e82 0x166c66188688b7f 0xc7c62c86670cba 0x114c3f387bd0ade) (w 0x1374151855306f6 0x9dc36d826d0996 0x16fc22d818f0fe6 0x5245c48758863f)) (q (w 0x13e424884890c62 0x1a4434785cb12fe 0x114c22d8911063e 0x13742df837b0fd6) (w 0x18fa18fc18f0996 0x18d40cb82070c06 0x5943ba8911173e 0x1a442ed88c90292))) (q (q (w 0x7c43ac87f3160a 0x1f9c3f7831f03d2 0x63c1bd87eb0e82 0x1ad218fc78f0546) (w 0x18c3e887211626 0x1d640eb83790212 0x124424486310292 0x25fc50184f90726)) (q (w 0x1a1c34785cb10d2 0x244458a856f0d22 0xdec3f5845305c6 0x16fc18f87f30aa6) (w 0xde60c784cb09ba 0x22c0838c490e41 0x12240a485bf84a6 0x1dd448889a90922))))) (q (q (q (q (w 0x1a1c2ed8869114e 0x1d6435a890b0d22 0x7e40fb81f5160a 0x132c1bc81e903e2) (w 0x1d043f387ef09ba 0x154c1bd87eb08a6 0xf4a1bcc18f0fe6 0x1f9c62c890b093a)) (q (w 0x1fcc2a984530e82 0x13741bd8379055a 0xfda46bc18f0996 0x188c1298a57814a) (w 0x18c42c981490eea 0x124424d849d0912 0xb742a6854b0792 0x1fac22987410fce))) (q (q (w 0x59416b4b0586f6 0x2c1216bc8a70c62 0x14242b6866110b2 0x154c3a087e70f7a) (w 0x235c26587f30506 0xab415786ff0fde 0xc7c1bc829f0556 0x264c482837b031e)) (q (w 0xbf418588f8960b 0x114421d843d0872 0xe4c24883f3090e 0x216450184f90a9a) (w 0x2c14347868d12fe 0x13743f9855310d2 0x24443f788d70996 0x1fa422987eb05ae)))) (q (q (q (w 0x63c1bc82af0dfe 0xe4c65d430b86f6 0x280c2a6856d160b 0xc2c32e86770d0e) (w 0x114c46b82d71222 0xdec3f985530fd6 0xc2e0c787ef0996 0x316458a8c9b1215)) (q (w 0x114c3a087e70a3e 0x42422348d786f6 0x2aac0eb842b06e6 0x164419081490c02) (w 0x114424484870b26 0xf24248849b093a 0xb742a6854b07e6 0x1374434886308a6))) (q (q (w 0x235c2a9856d084e 0x132c1858759120a 0x1fbc284866110b2 0xabc37f87f30506) (w 0xde414f82ab055a 0x1fac0c78993063e 0x1ef43f3874106f6 0x111e071895a8857)) (q (w 0xf40c68a6b0536 0x12240a481d703a6 0x1a3c4bf84f90922 0x114c43188690856) (w 0xabc37f85530fd6 0xdec18f8379053e 0x63c3f784cb09ba 0xa6a215c30b0eb2))))))) (q (q (q (q (q (q (w 0x18040c6842911d6 0x172c0a4835b03a6 0x164c33984890ada 0x1424248849b1216) (w 0x1a1c50184f90c66 0xc2c3ac842b0cba 0x1ef43f784dd0996 0x1fac22987410fce)) (q (w 0x1bfc3f982830aa6 0xa7c15582ad055e 0xdec0c7831f06f2 0x754003815c8617) (w 0x14c535442b83a6 0xcd421c8c788a13 0x193443484b312b6 0xc841d1831091af))) (q (q (w 0x1244213848708a2 0x15342a58adb07e6 0x142446b86770d0e 0x18fc5dd8197031a) (w 0x180c3ac86b51216 0x132c0f881f903ee 0x1d043f387ef09ba 0x1fcc2a987eb08a6)) (q (w 0xaac15682af0dfe 0xdec0c7831f053e 0xde418582db03d2 0xc7e16b88a28617) (w 0xc2c1bd87eb08a6 0x99c29f885a86f3 0x228c29a8531026e 0x1d640f881950fe6)))) (q (q (q (w 0x1ef43c782a306f2 0x15f42a9837b0e82 0x63c3f784cb0616 0xde6120887e831f) (w 0x1fc4534821d14a6 0x63c3f988a30a62 0x4ba0c7c30b08a6 0x18d412885b30016)) (q (w 0x4be0c787f48017 0x63e13782690b25 0x9a624484911431 0x21fa03ec07d0429) (w 0x4bc3d34215840a 0xb1416b8758825f 0x1fac22987a717da 0x3002097c12f06f6))) (q (q (w 0x316455d430b834e 0x214c26483d309f2 0x137c4508cd719b6 0x1fcc16b87eb0926) (w 0x109c20f87e486f7 0x2b6c1d5840f066a 0x264c48a8b950c4a 0x197432f865b0c9a)) (q (w 0x181427c87f118b2 0xdec3f685530996 0x124c26f88a1025e 0x1e9c3f982d70fd6) (w 0x234462c437b8fea 0x2eb21e9c78f0a3e 0xf2434a84c1031a 0x153424d849d0992))))) (q (q (q (q (w 0xf4c2a5856f0ae2 0x17bc2ee891510b2 0x1e3c17185eb0bda 0x1ef44818cd719b6) (w 0x228c3f987750e82 0x64c2948a64881f 0x2bb42b788bb09f2 0x193448a897f0962)) (q (w 0x2a242f585ed0be2 0x13742a982a308b6 0x126c19e45098996 0x102c1ab852906ea) (w 0x27b42b78a0309f2 0x21a448a897f0c4a 0x17ac2f685f10c9a 0x132c26e855305c6))) (q (q (w 0x34c06d895a867b 0x21a4258818d0536 0x4c4258485b8c9a 0x4c626584dd0aa6) (w 0x195c2ed8215049d 0x1fac24481490262 0x13e42488493093a 0xab437f885b0cba)) (q (w 0xcf414f82ab055e 0x137426585090f1e 0x1ef420787ed0aa6 0x72c09787410fce) (w 0x1fd445187f30eea 0xdee3d3837b1222 0x124423b84890fd5 0x32fc09c440f8292)))) (q (q (q (w 0x17b448a85571176 0x11de2f8897f0c66 0x1e3c468c02b126d 0x131c62681af08ee) (w 0x9a40a481d3031a 0x17c44bf8cd50fd6 0x138c3a087e70f7a 0x334a0d7c7f30eb2)) (q (w 0x9a40a481d7007a 0x138c66a84fb0fd6 0x330c62c42698fe6 0xb8c13b86db0ade) (w 0x71c13444778aae 0x63464184c1189a 0x1a4434782cb12fe 0x138c2ab886908ee))) (q (q (w 0x177443187f3048a 0x9a617182671596 0x21a41028b3b13b1 0x8f43f885510a0e) (w 0x1b6c134878f162a 0x6bc171826704ee 0x4bc43189931596 0x9a63f9875909c6)) (q (w 0x155c3f8823d0f1d 0x150c2b742cb8aa2 0x13242a1c4f908ef 0x197434382e310a6) (w 0x1d6427182690bd6 0x13ea134c2cb0fe6 0xf1c24d849d181e 0x1a5c32d8a850cba)))))) (q (q (q (q (q (w 0x13245f289d910d2 0x2c5411e87f110a6 0xaac15182ad0f1e 0x1f9c3de8269053e) (w 0x1d64271812f0e82 0x2e5a134c2cb0fe6 0xb8c46bc5410a7e 0x214c26481af120b)) (q (w 0xb2c3f9875909c6 0x9a466c878f0546 0xb8c2a08a18835f 0x6bc43185eb0cba) (w 0x9a466c878f0546 0x1d6427187a70fe6 0x32f462641af86f6 0x1a14244813b0292))) (q (q (w 0x13f418e873484d3 0x9a4248854b0a9e 0x74c0a9814b0fd6 0x1ef426484c1031a) (w 0x1dd43ac84e30e82 0x17c44bf85ef10b2 0x1fac24882688597 0x25fc1658cd509f2)) (q (w 0xb2e3ac84e30be2 0x240421c80db0cb1 0x9a43f5465992b6 0x21a42b384910926) (w 0x1e3c37f8be50cb2 0xb8c22d829f055e 0x1d6427188630596 0x28662b584f88597)))) (q (q (q (w 0x154403e4a658a96 0x23742c482530c6a 0x17342e288fb0292 0x1fac2c882690912) (w 0x29942488493093a 0x1e3c37f8be50cb2 0xa7c15582af055a 0x197433b82e308b6)) (q (w 0x244445182cb0bd6 0x1fb40d787750fe6 0x138c3d387410fce 0x2da203ec37b0eb2) (w 0x1fac1cd848900c6 0xd541ba84910936 0x186450184f919aa 0x9d4347813912fe))) (q (q (w 0x1ef419e856f04e6 0x138c09787410fce 0x1bfa0d7c4cb0aa6 0x9a614f82af10b6) (w 0x1e3c0c88b15035e 0x21a43128cc90962 0x1fcc09788630c9a 0x64627185530996)) (q (w 0x132c2a984770679 0x305410e83be835f 0x10a43f288eb1706 0x109c1ad85ff0786) (w 0x1e3c37f8b150ada 0xa8c15782ad0272 0x18cc24d81af0556 0x19743438a0309f2))))) (q (q (q (q (w 0x1f9c3de87f30322 0x138c3d3812f0e82 0x132c2a9837b0eb2 0x634640419180fa) (w 0x87452e8a528597 0x12c43c7818d14d2 0x154c271812f1992 0xb2c3c743758996)) (q (w 0x15bc28481d3053e 0x13e429e8541081e 0x19342e5865d0d0e 0x14c43f883750cae) (w 0x1f9c3de81910fe6 0x138c3d3812f0e82 0x132c2a9837b0eb2 0x6c03c419180fa))) (q (q (w 0x1224007817900f6 0x1fac35a86db0d0a 0x49409183930922 0x1c8450184f919aa) (w 0x1bfc42d8be50cba 0xcf43c7829f055e 0x1ef43f989110a12 0x1e9c09787410fce)) (q (w 0x154c1bd875909c6 0x228c0c8807d0996 0x16cc215407d8322 0x54c23e41918b22) (w 0x1fd2165c7eb0926 0x174446407d80fa 0x2164564856e86eb 0xb8c2f685ef122a)))) (q (q (q (w 0x81412f826706f7 0xa8c3f98c590a0e 0x15dc4c9812f0fea 0x1fc426f87eb02ca) (w 0x6ac2d8440f8f1e 0x5941ba840e8857 0x13843f587d108ba 0x2c9a207c7ed09be)) (q (w 0x2d1223bc21d01c6 0x17362b7854b078e 0x17bc48a88591656 0x97c13382e30bda) (w 0x141428382050416 0x11740b287f118b2 0x155c09787410f7a 0x256a30cc7f50546))) (q (q (w 0xddc3e88b611492 0x1c8242dc2ff0726 0x81404982890206 0x9dc12f82630db6) (w 0x17cc52ec2e304ce 0x52442d84fd0cce 0x1fac2498c2f08fa 0x155c15188690c32)) (q (w 0x264c42685dd025e 0x12f230cc7f50fe6 0x240447c83ab040a 0x31641ba85050a0e) (w 0x4bc22e81650fe2 0x22340878900897b 0x2c9c0a48a3d06ea 0x1184249821d08fa)))))))) (q (q (q (q (q (q (q (w 0x4bc43484bd0fd6 0x43e3f98993109a 0x15543f884770fc9 0x18643c7810f0aa2) (w 0x1d643f6840f0fea 0x141c62c87f2821f 0x1fc42bb812f041e 0xa5c14f837a881f)) (q (w 0x244462c8507040a 0x103c3c781a90fe6 0x264c3d3812f0fea 0x11743f885770eea) (w 0x1fb403e84df0fd6 0x1e9c03e810f0eb2 0x1fc462c8b6a86f7 0x13f2207c7f50aae))) (q (q (w 0x1fac2498c2f10b6 0x17c44bf840f08ba 0x21a43f9891108b6 0x1f43d3812f0aae) (w 0x1fd43ba8993109a 0x12f606d86fe88ef 0x245442c85cd0ae1 0xa7c17185ed0bde)) (q (w 0x141c1028209052e 0x1ef43f88c590a0a 0x17363fa812f0e82 0xabc37f8be50cb1) (w 0x17cc1718619853e 0x30bc42d84fd0cce 0x173422e87eb0926 0x264c426812f10d2)))) (q (q (q (w 0x19663fa87f30352 0x25fc2a5856509f1 0xb8c2f785f110b2 0x11743f584930ace) (w 0x244432c85510fe2 0x1fd423b878f0fe6 0xdec3ba807d0f4e 0x1f43d38759021e)) (q (w 0xe5c177410f8fda 0x214430f8b3f0fa2 0xf1c3f283b3168a 0x246426884270812) (w 0x17c448a897f0ade 0x1d043f387bd0bda 0x42439042ef8756 0x1b6c0a4809303ae))) (q (q (w 0x99c13b825f04c2 0x81410582ef05c6 0x316428285070102 0x264c431812f0fe2) (w 0xa8c27188690fe6 0xf242b841098fea 0xddc39a85ab0a92 0x335459f84d10632)) (q (w 0x17c448a885912fe 0x1f9c3de85ed0bde 0x82e3f984930e82 0x340a4814d14ba) (w 0x1fac2498c2f08fa 0x4bc151810908ba 0x1fcc3fa884d0bba 0x186a084c4e310d2))))) (q (q (q (q (w 0x8421bbc409078e 0xddc59582ab1842 0x2b6424d84d109a6 0x2042718b3f09f6) (w 0x17bc42c85ed122a 0x1a52108c5f112fe 0xf1418e827304ea 0xdee2a4854b09f2)) (q (w 0x13cc2b6835b06ed 0x25fc108837b0936 0x17bc2f8891510b2 0x84604084e30bda) (w 0x1b6c0498c7b12b5 0x1fcc133827704c2 0xeac102821105c6 0x1fc462c85050a0e))) (q (q (w 0x4bc3a087e70f7a 0x1e3c30c87f3048a 0x99c17142118fea 0x5240a684110416) (w 0x124c617847d001a 0x1864108845d0fd6 0x21a43f981090f1e 0x138c4c9884d025e)) (q (w 0x12f45c141098fea 0x2cc43c7420b855e 0x15542ab87f10fca 0x4263fa81090aa2) (w 0x82430c82ef05c5 0x1414283878f0102 0x4bc3f88c59081e 0xb2a104c7f30fea)))) (q (q (q (w 0x1fcc488820908ba 0x264c426812f10d2 0x1f4084877509c6 0x124c3f942098f4e) (w 0x11743f5815308fa 0x1dd410485510fe2 0x1e9c09787f50212 0x43c271884d00fa)) (q (w 0x14c43f941098fda 0x1174450410f8fe2 0x4243f68209821e 0x9a43c7410980fa) (w 0x1f9c3de8509067a 0x132c26e812f0e82 0x2402108c5530fe6 0x2e044b1809300ba))) (q (q (w 0xa74049844684d3 0x33243c7821d1126 0x9dc36d82690eb2 0x63410882671222) (w 0x132c43484b10fe6 0x19343d3812f0aa6 0x129422f846309ba 0x8463fa807d0212)) (q (w 0x15d426e88d70a11 0x1fcc134c2a30996 0x4bc3a087e70f7a 0x15ba165c78f0fea) (w 0x245417182ef8a7e 0x15d4333865f0be6 0x15bc46f82e2867b 0xcf427c853d0a82)))))) (q (q (q (q (q (w 0x1fcc4518c81053e 0x132c258818d0aea 0x129423184dd025e 0x84416587f50aea) (w 0x1f43d3864d0212 0x1f440b2842a8213 0x138c27087eb0eb2 0xd2c480421189be)) (q (w 0x1f9454285f713aa 0x10bc21483c70dfe 0x109c3f8812f0786 0x13f418e85488597) (w 0x164c1658b450c02 0x2cac2b7835f09a6 0x1ef422e87f118b2 0x8443fa87410fce))) (q (q (w 0xc5c1a78a9e8597 0x100c22884271616 0x1fa43f387bd14da 0x219a19ec7f30e82) (w 0x2c2c39a86950792 0xe4c19e87d1072e 0x1fac24984fd09f2 0x9cc36d82110596)) (q (w 0x24441368b0304ee 0x1d043f387bd0fe6 0x1a1c33b865d00fa 0x1e9c22d82a30aae) (w 0x8463fa81090bd6 0x9421afc16506e9 0x81431183c914ae 0x176c14b85930ada)))) (q (q (q (w 0xab424e84f10936 0x1534339829f0556 0x24442e682e30a96 0x1fcc62c835f0eea) (w 0x1d643e8845d0352 0x137c27184e10fd6 0x1e9c3a087e70aee 0x1a1c33b85eb00fa)) (q (w 0x8443c787f50212 0x2d141e28a8486bf 0xb8c2a682ab0c32 0x154409787410f7a) (w 0xa7c2148b2a86eb 0x18ec63d829b0fca 0x11743f883bf035a 0xdd41398b450786))) (q (q (w 0x1ef427d84fd0992 0x19742f587a70e82 0x1fd408486870cee 0x1fc41af82110f1e) (w 0x1f422e87f318b2 0x1144213869686eb 0x153430c84f307e6 0xe4c3f982e30a96)) (q (w 0x154416e82ca86ef 0x9cc3fa845d0fe2 0x91413b86db04ea 0x31641ba83771222) (w 0x11743f885510fe6 0x19742f5807d0f4e 0x1fd408486870cee 0x1fb41af82110f1e))))) (q (q (q (q (w 0x2404486847c8597 0x1b6c0498149067a 0x244413b88930822 0xe4c09782e304ce) (w 0x11843f9849309fa 0x1e9c03e85eb0d0e 0xcf6084865d0fd6 0xcf41bac2dd14c9)) (q (w 0x19743f984930cee 0xcf63f587a70212 0x1f941718b311221 0x13e419e85550ad2) (w 0x1fac23087f30926 0x8443c7835f0596 0x17ac03e87a70fea 0x8243f681090cba))) (q (q (w 0x3042108c07d0fda 0x3204105818d12b6 0xa7c2a9812f043a 0x1f92165c2a30f1e) (w 0xa6c1cd80db0676 0x12c4312818d06aa 0x132c2a984dd025e 0x41c57e820a867b)) (q (w 0x27942ed8a7712b6 0xb74092833d0cae 0x1e3c14f855309ba 0x1c8415786ff0546) (w 0x2f9430b82cb0eea 0xa8c156878f0b52 0x6bc24d829f0556 0x132c50184f9093a)))) (q (q (q (w 0x1d043f387bd0fea 0x424343865d025e 0x1f4252846309ba 0x41e3d382110fe6) (w 0xab43f28a790271 0x15bc105835b0556 0x127424d821d0ada 0x9a427c878f0a7a)) (q (w 0x1f9c3de84cb1406 0x15d426e812f0e82 0x41c3f988a30fea 0x1a1c10884a508c6) (w 0x1e9c03e81090cba 0x41e0d581e280fb 0x7a427087d100ae 0x7e435a81f10eb2))) (q (q (w 0x4263f687a700fa 0x32544c984f510f1 0x4bc3ba8911081e 0x31643f887f50f4e) (w 0x2b2c4d441af8fe6 0x82e3fa85570fe6 0xf1c1fb831b185d 0x24e4542887710e6)) (q (w 0x188c50a89d90a5a 0x82c13b82730c06 0x6bc16b87eb0926 0x1d043f387f118b2) (w 0x7c43ac81e9025e 0xa8c2ab87f300fa 0x152a108c7f50f4e 0x23dc2cd885907a6))))))) (q (q (q (q (q (q (w 0x1fd43c785570bf2 0xb2e029811484d3 0x40e05e81030e42 0x145c2c882050015) (w 0x23742a5851f0a56 0x132456b400b90b2 0xf4c081856f0516 0x9a400585e10d1a)) (q (w 0x155c3ac87410fce 0x11d43fa878f0546 0xf4c2b7433d8eea 0x17e453b859b122a) (w 0xd7e3fa878f0aae 0x178410288dd0c69 0x155c28f83d30a2e 0x1dd43fa878f0546))) (q (q (w 0x1a442ed85be86ef 0x5241af83770ade 0xcf424884f50912 0x7d416b87751222) (w 0x1ad40f8875903ee 0x155c3f9807d03f2 0x8443fa87a70546 0x30d423e433d8f1e)) (q (w 0x178c439835f985e 0x8142de85b30332 0x14ac28b85a90b22 0x66624985570a3e) (w 0x28c21afc49306bd 0x16244ad890110aa 0x16cc50a835f10e6 0x66410582730b22)))) (q (q (q (w 0x4bc3a087e7048a 0x1d640fb81f503d2 0x1f40fc86b503e2 0x1fd43d382a30aae) (w 0x124c3f681090422 0x337c1bb41998fe6 0x634081828a8417 0x132434084c10b36)) (q (w 0x9a410589a90a96 0x1fac24981991222 0x1d640f48211067a 0x1f40fc86b503e2) (w 0x155c08487f30fda 0x1fd43d3878f0546 0x16d429585a68333 0x21cc42c835f0a96))) (q (q (w 0x124c2ab852d11ee 0x22c403f8aac8417 0xd7c325859b15a2 0x16a42c885bd0b66) (w 0x7e435a875903d2 0x42410582a30aae 0x7d40f881f70fe6 0x1d0409787a700fa)) (q (w 0x32a414542118fce 0x213423e81030292 0x152c34086770b36 0x1f9c10582110a56) (w 0x7d40f4812f0e82 0x1ad40f8875903ee 0x155c084807d03f2 0x1fcc24987a70546))))) (q (q (q (q (w 0x2404616895a8417 0x28541af88730b12 0x82c13985910b66 0x229c3f5846109fe) (w 0x4bc3a087e7048a 0x1d640fb81f503d2 0x1f40fc86b503e2 0x155c08487f30fda)) (q (w 0x6643fa87a70f1e 0x18041ad84f68417 0xc6c30187351616 0x152c2a7852b0a52) (w 0x17cc48a8859185e 0x29dc47b897f10e6 0x155c0fb852d0bf2 0x1f42108c4930546))) (q (q (w 0x11f4180814916c6 0x9a6249812f185e 0x9a4325859b1559 0x16f42ab81e90e6a) (w 0x40c0fa852b0b52 0x42410882a303ee 0x1f9c3a0812f0fe6 0x1d640fc86b50f7a)) (q (w 0xcf63d3807d03e2 0xdcc1adc0531201 0x5240ab815b03ca 0x4bc617847d04d2) (w 0x2c144e8415b8926 0x197433b857309ee 0x56c321884d122a 0x14ac3018607067a)))) (q (q (q (w 0x1ad40f8875903d2 0x1dd4151855703f2 0x11743f582110926 0x24440cc87ed035e) (w 0x4243fa878f0416 0x4bc3d3807d0fe6 0x9a63de87e70e82 0x56c10386030c0d)) (q (w 0x19dc2cd884d15a2 0x844134854b0d02 0x6bc22e87eb0926 0x66410587751222) (w 0x1f9c3de878f0aae 0x1d640f4812f0e82 0x1f40fc86b503e2 0x4243f987ed0f4e))) (q (q (w 0x6a45fd41098fea 0x7c43ac81e90212 0x1e9c03e81f90d6a 0x273c08341098fda) (w 0x228410482d682b7 0x1d643f681091146 0x4263d3807d03e2 0x32143438ce10fa1)) (q (w 0x1fc462c865b0ade 0x4bc26582a30c0a 0x1ad40f8875903d2 0x13743d3807d03f2) (w 0x4242b087f30926 0xb5c3f581998fea 0x1e9c03e81f10eb2 0x9cc32681308413)))))) (q (q (q (q (q (w 0x154c2b789a90d0e 0x2644098420b8996 0x2c5410582ab05b6 0x7d409787410fce) (w 0x1fd43c781f703e2 0xb5c3f584930412 0x1e9c03e81f10eb2 0x21b2104c7f30212)) (q (w 0x22ec2b7849b06ae 0x245400586250ae6 0x14b453b88f70ca6 0xa8c265856109ba) (w 0x82e02b835a8017 0x78c0c6810313b5 0xa8c0d7800b0416 0x1d043f387bd0996))) (q (q (w 0x7dc0fa81e9025e 0x7e435a81f10eb2 0x1dd43f987a700fa 0x1fd408482091222) (w 0x14ac2b7400b8332 0x194c48a81310556 0x154c26e858914ee 0x1d043f389a50996)) (q (w 0x7dc0fa8103825e 0x2c3c787f30212 0x1d640f481f90d6a 0x1fd43d3807d03e2) (w 0x126c1cb8ce28017 0x78c30087d100a6 0x63430183cd091e 0x15cc2b7833506ae)))) (q (q (q (w 0x245431284b11176 0x1ef42968a770ca6 0x7a409787410fce 0x7e435a81f10eb2) (w 0x15843f984dd00fa 0x1e9c15181090996 0x276c4c1890080a7 0x78c242818d115a)) (q (w 0xa8c029820b03ca 0x1d640f4812f0996 0x1f40fc86b503e2 0x1294005845f0f4e) (w 0x40a005c7f50212 0x1d640fb81f503d2 0x1f40fc86b503e2 0x1e3c08487f30f4e))) (q (q (w 0x1d62005c7f50016 0x1e9c03e81f1063e 0x14e00588a10016 0x228a081c04f033d) (w 0x7a4029845f114e 0x1e9c03e81f10eb2 0x2e0058109094a 0x14e2a984dd0d3d)) (q (w 0x311203ec4db10a5 0x2c3f7410986a2 0x9dc59d86da8017 0x2c5f682c704ce) (w 0x87406e8b268263 0x2fb416382c10f1e 0x66600582c50eb2 0x2fb4163816508b1))))) (q (q (q (q (w 0x67e00582c50eb2 0x6640cf846119b9 0xb1c160878f0352 0x66600582c50eb2) (w 0x67e4a681a71925 0x59451e84110126 0xb043c788b908be 0xb143ac8bed058e)) (q (w 0x4c45e540938016 0xb5c33487eb040a 0x132c3f8846318b2 0x1fb43f787f30126) (w 0xb145f687590332 0x1e9c0058581025e 0x1bfc06989688127 0xb043c782c7055e))) (q (q (w 0x1fd4049829f0016 0x2e005889f0f4e 0x17e2049c4390845 0x7e45d9412f8bea) (w 0x14744aa83bc8263 0x15cc25484168333 0x2454313899c835f 0x82e0a486348413)) (q (w 0xa1a108c0910b15 0x177416081d3049a 0x92c5c5424d90c6 0x9342f5845b0492) (w 0x92615185570582 0x92e137814b049d 0x42e0ec810b04a9 0x52c2c880c90b15)))) (q (q (q (w 0x2eb408582a702a2 0x176c2e58a8f050e 0xb042ab85f90b36 0x23e04782108193) (w 0xb04274819513cd 0x141c2b584fa8217 0x23dc434866d0cba 0x8462f582e282a3)) (q (w 0x54c60488ff0c69 0xc142928506849b 0x12134c63d0272 0x23c2c84047808e) (w 0x273c0148b0885b7 0xcec558431f898e 0x6ec0e184c2867b 0xd6e0ca828686af))) (q (q (w 0xa2c143807f1659 0x624552407f8582 0xdde2a084f886bf 0xdee119823904bd) (w 0x13bc2b1833b13c5 0x52404582628737 0x22a42ef8ca68767 0x9ec61343bf832a)) (q (w 0x1c342908710878f 0x154c2aa87fc879b 0x103e13686f487a7 0x2d3a215c5511001) (w 0x2bfa223c2b5056e 0xbfc2464477834e 0x8262aa8208897b 0x5240e781e50011))))))))) (q (q (q (q (q (q (q (q (w 0x2afa0e7c1e9007a 0x13c64af872d01fa 0x10aa284c05d13bd 0x1544413442b8aaa) (w 0x13743ee45418aa6 0x156c41a456789ce 0x1c5a215c42b100a 0x2af436845779852)) (q (w 0x27c436a45a99382 0x52425e45b39382 0x16fe4448b3e8b7b 0x14ec2768153121d) (w 0x14c42ad85f88b9b 0x13bc27187dc8bbf 0x1b1413686aa8bc3 0x1e9402286ae8beb))) (q (q (w 0x1efc52887c68bef 0x81431c460585d2 0x185e2ab88048c0f 0x1afa111c1630445) (w 0x14d438746198676 0x22405b461b8dea 0x188e4bf84f88c3f 0x3da31ec18d1911)) (q (w 0x21407b46578076 0x196e0be82628cb3 0x2b0230bc5630c2d 0x86462e466984fa) (w 0xc4039469f84f6 0x1b6e26d84c28d6b 0x18e23a0c4c91811 0x10523bac539041e)))) (q (q (q (w 0x18d219bc417066e 0x157c415478f9342 0x1ffa1e9c3d3100a 0x2f223f2c8310aaa) (w 0x1f723f3c2b7056a 0x327a3f5c7db0996 0x1c3a3f6c6fd056a 0x9b43f0440f881e)) (q (w 0x9b462847ef8ee6 0x103c17147f3969e 0x216e04280ba90ab 0x21b639885330e51) (w 0x1fdc3a187bf11e1 0x22260be816890f3 0x9f432dc65b0171 0x160678004913f))) (q (q (w 0x952450c17d0171 0x65414648a3840a 0x22e6071829c851b 0x51a45dc3270171) (w 0x14e438b48d78376 0x14dc3be48df8e5e 0x158464e48f18a72 0x156441548ff976a)) (q (w 0x209463a8828921b 0x31d43cf490f9036 0x1dda488c7970f36 0x1c6249cc8030a6a) (w 0x1cb24afc72b0ac2 0x155c3cc4991991e 0x15842a987a0933b 0x1e1c29a88369343))))) (q (q (q (q (w 0x1cac2a98732934b 0x1e3402587189353 0x1dd62ae87749383 0x20d230bc61711c9) (w 0x1e72472c55d0aae 0x239647287a10aa2 0x27563b685350f3d 0x16560c684c90b29)) (q (w 0x276624881490919 0x1b4a4edc4550425 0x20ba4f1c6dd0ac6 0x27c63c089e78a6a) (w 0x2856368853b0dc5 0x304a52bc80f028d 0x1fe40a34a5d8abe 0x29b635d814694d7))) (q (q (w 0x29e65a181bf15c5 0x2a263e980450d6d 0x1adc54481f303ad 0x15ca544c5e10ffe) (w 0x1ec254fc7e30fd6 0x29e619a833b14f2 0x8f24cec9a11339 0x243441a423d88ba)) (q (w 0x144c33d45418a82 0x20aa486c423084a 0x20124cec9a1133a 0x1e7a4d0c7a1019a) (w 0x207a552c7970a66 0x20ca40fc5310a66 0x14c43624aab8a6e 0x6544154aad8d86)))) (q (q (q (w 0x2ca41b44abb8f42 0x2c5c5a0887d057a 0x2af623a830f1742 0x276a111c13d0445) (w 0x1b0c36386ad0996 0x20824edc6bf0d82 0x121a40fc81f1556 0x14c44174aab88de)) (q (w 0x2b0618783ee957f 0x124c4d1c8691345 0x2b2e04b800a9593 0x25da568c4c90985) (w 0x31741f680b707aa 0x2b5e0058977812e 0x16fa56cc35115e1 0x1a5a2dfc5330926))) (q (q (w 0x87443f4af18996 0x58c0c2848895fb 0x2bcc5d58c7a95ff 0x246a582c42b0a82) (w 0x1c140a34b078aa2 0x2c4629988089613 0x168a589c9ed0ffd 0x34408945a381a2)) (q (w 0x2ca604c800a962b 0x275a596c05b1665 0x1342cb49d7809a 0x2cee0268a7c8b2f) (w 0x196e05c865b002d 0x625b0c5331051 0x1c60388077065a 0x27aa0e3c1c706e1)))))) (q (q (q (q (q (w 0x7ec081432d8396 0xa2616082888207 0xa1a145c2c10515 0xb0428842878582) (w 0x144616088a886e3 0x2dea454c2c1194d 0x14e464849eb8882 0x2c7e10b8b1e96c7)) (q (w 0xefa125c5350495 0x15841ad43bf8582 0x27a616089e886b7 0x242a26ac46909a9) (w 0xb041cf4135826a 0x242e16082e2873f 0x922085c5610215 0xb3c2e642498afa))) (q (q (w 0xa362af828c8b9b 0x32ca547c2c1151d 0xb046624b6989de 0x28b60998a2c96d7) (w 0x3182097c2c1025d 0x4ec0b54b7b827a 0x241e160890682d7 0xcda0d7c553035d)) (q (w 0x15440a843378ab6 0x9a6298826882a3 0x145209bc2c5026d 0x137c54a4b8388ba) (w 0x2d8e1608b62952b 0x301a125c2cf0495 0x110452e4b8989be 0xd6e160835a94bb)))) (q (q (q (w 0x4d2582cb0511c9 0xb04146413588d6 0x11ae6508b6a851b 0x2ea219bc441066d) (w 0x2b6c35f4b6b804e 0x2e5e5c487fe9717 0x1b4a0dfc1bf028d 0xa225cfc6e90aba)) (q (w 0x81414a4ba9840a 0x2eb606387109757 0x1b2a5dac1210d45 0x46c5da4a5f94be) (w 0xf408b4a5f94be 0x18de0638636976b 0x21765c4885d10cd 0x313a49ac15f1269))) (q (q (w 0x30f25ddcc410a42 0x13ac3ee4bcb82ca 0x1bb241ec83d103a 0x5d42a54bed8a42) (w 0x300602e8c5497f7 0x16aa564c4df1591 0x3092006c47d001a 0x230424045ab80b2)) (q (w 0xe441c982ff1406 0x124c6584c07871a 0x207c52b8c670a96 0x286c46a8a9a94af) (w 0x5fc55e4c0f8776 0xa2255ecb17171a 0x18da5c6c2a9017e 0x1cac3778723085a))))) (q (q (q (q (w 0xbf231bc72d0e32 0xffc4bb4aef95de 0x304e2168c4a9823 0xeec51788bd0c81) (w 0x16d4000815c9843 0x609985a71162 0x423284690425 0x7640da822902e2)) (q (w 0x654288828d1152 0x168447389e511f6 0x49c35240018b3e 0x4ce52f86ef0d96) (w 0x606684e90001 0x1c8a0aecb971005 0x2a520b8ccad194a 0x51a0dac38905fe))) (q (q (w 0x13c083419d833a 0x84e15b8294820f 0x29cc22f8b1f14a5 0x282451e428d843a) (w 0x70c4c34465843a 0x1740f184c3071a 0xa322d0c1ab069e 0x14462a428d81ae)) (q (w 0x16d62af87a88b4f 0x261e06e80d70ddd 0x2a504c0511665 0x25c3504a3d87da) (w 0x1ec42ac87b494bf 0x2cce0f488c88ab3 0x1ec43d48c570f49 0xbcc1e789f8972f)))) (q (q (q (w 0x13943d84c298782 0x30a45be4c2d8f5e 0x7be0f785109853 0x56e0d58c8302b5) (w 0x7be37281ef0d41 0x30be16082c70f11 0x30d601580230b19 0x1f4a622c3bb0015)) (q (w 0x312e6578723088a 0x1f5a627c3f90a5d 0x1f6262bc727088a 0x1b6262cc729088a) (w 0x11143ee4c618246 0x6040ce4c798e5a 0x1b6263dc1e503ce 0x1ca2641c6cb088a))) (q (q (w 0x1cca642c7fb0886 0x1fe2644c8050886 0x1f62647c7270886 0x1f72648c7fb0882) (w 0x1ada64ac7ff0882 0x26544de4c9b8882 0x26f60d3829c932b 0x328639984450fc5)) (q (w 0x146429781410db5 0xd4420f8435192e 0xeec610845f1436 0x1d0408c46db8016) (w 0xc2462c8c790986 0x1d040f38bb08e83 0x25c454a884d0cba 0x114c2c386db04ba))))))) (q (q (q (q (q (q (w 0x27fc0118c9705fe 0xbf41848c7918b2 0x20e41a8841f086a 0x286c46a83ed0132) (w 0xeec4bc8c2108be 0x110c39646db8016 0x110c38a47418ffe 0xfac1c447158eb6)) (q (w 0x30861fc83e51763 0x30ae1fc8c2b0c81 0xedc1f383eb12a5 0x1b7422186ca994b) (w 0x13f45998848994f 0xe8c2a5867f12fe 0x114424982770726 0x97428f896d0232))) (q (q (w 0x30ac652851d0a2a 0x312c642857f0b06 0x25c6538c8f0e82 0x212636d800b0132) (w 0x2cce1db83e71761 0x197433b8a6505c5 0x2ec6325884d0be6 0x7c42498277152a)) (q (w 0x168438a896d0232 0x32142bf85830b0e 0x32a664487411896 0x308459983e905fe) (w 0x3086229845f069e 0x329c6478c4b1092 0x1b6c0058099012e 0xf9c4458b329093)))) (q (q (q (w 0x312c42488bd07d6 0x1b6c0058099191e 0x308442488bd0c82 0x25c6538c8f1896) (w 0x212636d800b0132 0xedc17e83451669 0x2c4248c8f1402 0x227c099488b8db6)) (q (w 0x10f41b682bb0402 0x119410c805108a2 0x222c59088db071a 0x28041db82fd068a) (w 0x1b6c0058849191e 0xfb410c8c4e8403 0x2124100851d0a2a 0xedc4f942018016))) (q (q (w 0x236a15dc39d07d6 0x32a465344658a26 0x17423283ed07fe 0xd3c1c4838d05fe) (w 0xaec100845308be 0x1b6c0058849191e 0x8044248a428403 0x312c42489408403)) (q (w 0x1cb2100c6db0402 0x1196394872f0d06 0x216432e868717f5 0x18941fa86510c9a) (w 0x15e42bf85830d06 0x145622a84cb0926 0x152417f83ab1539 0x264c42c8a95172a))))) (q (q (q (q (w 0x15fc343868d109a 0x107a28ec49308aa 0x110c400465193de 0x1d04642868308ca) (w 0x179c22a86c288cb 0x21343268715152a 0x19dc0f481f103f2 0xe244e888c705fe)) (q (w 0x1194653833504ee 0x15e42c183f307fe 0x1d042658c4b190a 0x110c39545e78232) (w 0x110c35b46db8ffa 0xfac0a182029093 0x277c590848f1772 0x8c014892f1726))) (q (q (w 0x257421183b501c6 0x222e1a6800b0402 0x205c497c51d15b5 0x204c406881918ca) (w 0x10924a0c809101e 0x1134509838907ce 0x1096445834d0016 0x319440b851d0ad9)) (q (w 0x206426588130af2 0x28044a082fc92bb 0x109c21b8435084a 0x109600582011116) (w 0x222e1f18a4711a9 0x11544f7c4450fbd 0x1974326862512ea 0x25d62c184cb09ee)))) (q (q (q (w 0x291e39584450fb5 0x2e524f7c9ef0e5d 0x197420f89930756 0x14844ba84f7066a) (w 0x291c26585830926 0x25c4543897593de 0x31e462b800b1116 0x109462c82011942)) (q (w 0x2e544db88669117 0x26de1f989710a42 0x25c424985210cd5 0xeac4db83ef05fe) (w 0x15e42c1888b16fa 0x11546508c790016 0x3164523820113de 0x1484497466b884a))) (q (q (w 0x19ac21389711117 0x31e46508a4713de 0x2c100842518b2 0xd442308aa8884b) (w 0xd4433d84250402 0x1096212820108c2 0x179a335c3fd1645 0x2c10083f907d6)) (q (w 0x25b436d8c8f1896 0x2f8a2f3c4251912 0x15fc13b854b025a 0xf5405a492f8926) (w 0x196c13e89f3002e 0x24be4978ca7012e 0x11441d1839d07d6 0x1c54604866110b2)))))) (q (q (q (q (q (w 0x312c3358c8f190a 0x23045c449b78232 0xbfc0a481e912de 0x17ec1c781e703c6) (w 0x230602e857f0b06 0x13dc3308859125d 0xe4c1d1839d07d6 0x179c08c89b71182)) (q (w 0x312c3358c8f0b06 0x25b424982010016 0x1d0464484cb190a 0x1cba2f3c4250db6) (w 0x222a335c8010886 0x25b42f38c89084e 0x19ac3a08c850016 0x179e21286db0402))) (q (q (w 0x12fc1ce8ba509b5 0xd3c54c89cf139a 0x11842128c4b0bce 0x21d443744258402) (w 0x319422a86830bcf 0x12da341c813101a 0x203440c8c650996 0x2e5225bc4930b06)) (q (w 0x21be2c184cb16da 0x1d040f988491321 0x21d65b784c29093 0x2a460c0df1245) (w 0x2a491c42513f6 0x30a2497c42514fe 0x248c49788f90132 0xfa2100c201084a)))) (q (q (q (w 0x37c45b4425994a 0xd240718422916f 0x201422087e28693 0x24be1a68b249247) (w 0x2d024c8c1f103ad 0x37c57349b79556 0x2c58e820093e7 0xf84231887c94ff)) (q (w 0x1c62554c3bb153b 0x28ba555c78d088a 0x1144554c3fd1552 0x29fc62b800b0402) (w 0x2a0403981329643 0x22d406c8023003a 0xd1c50d83e30776 0xffc1fe88d50692))) (q (q (w 0x315c0058b2108a2 0x7c427c413394fe 0x1a3c4ac849112fe 0x132c56d82d7090e) (w 0x8042c18a4708c6 0x4644f7897118f2 0x1bc437d8b449503 0x24641fa82af0556)) (q (w 0x1a1c2a6854b0ada 0x114c28289930cee 0x46413b8a810cf6 0xeac20d8c830a42) (w 0x20e41f4809713de 0x235417e830d07de 0x10dc21a84391942 0x31e44b88133084e))))) (q (q (q (q (w 0x8042bc857f18ae 0x2c4fd8a7f0016 0x1d5c220875a8267 0x1d5e64d86b287eb) (w 0x4cc00589431895 0x374498413394fe 0x1c02498cc25043a 0x1a924fdc6fd0882)) (q (w 0xea253fc6b3088a 0x172c1a481d714aa 0x13ec4f486671556 0x25645ff832d0082) (w 0x28bc26582d7076a 0x160c2c38a4708c6 0x31e462b83930402 0x256662589010266))) (q (q (w 0x130c22984c9183d 0xeac01489cd0546 0x2bcc20f84231556 0x464290895906a2) (w 0x15e42bf8ca112e2 0x240457589ef1896 0x2566099844d1896 0x13f252ac3b507d5)) (q (w 0x172c4bf81d713b2 0x160c2c386730cde 0x276609983930402 0xfac46a83b511dd) (w 0x11d45d08133073a 0x20ec4ec4a818402 0x28345ab803d0e2a 0x118c290834f0a0a)))) (q (q (q (w 0x15fc55e896d08a6 0x1d0418783a30af2 0x235447783ab0cd6 0x4cc1ce84751742) (w 0x2a04644820112b2 0x23ba4ecc00b12b2 0x2e841f588d5076e 0xe741008a8188ea)) (q (w 0x8064ec813312b2 0x1fa41f586090771 0x25644ec820112b6 0x88a099c9430266) (w 0x4cc005420186be 0x1c5c22287728267 0x315c55442238266 0x52424543b99202))) (q (q (w 0xee422844458922 0x2e541d58a2e8773 0x124c2a586771326 0x15fc52383b918b2) (w 0x27bc650852118f2 0x88c4b8811904da 0x19dc1d58be08773 0xfcc46a854d1436)) (q (w 0x83c22885790afe 0x2352245c26d0a42 0x114462b89010692 0x4641dc848b1556) (w 0x315c48089711942 0x121a1dcc22313de 0xd2417e830d0656 0x116a245cc571202)))))))) (q (q (q (q (q (w 0x122c3338aab0be6 0x9b40fc8c591406 0x32844b8811912ea 0xed45ff8c7914fe) (w 0x24045238463145e 0xee41c9822318ae 0x83c4ca845a8917 0x1fa613685790afe)) (q (w 0x7e43f48af31555 0xeac1da8bff14fe 0x25c463c8119145e 0x88c4f78c571202) (w 0xee6650848b0772 0x203a1a0c34111a9 0x205a245c809096e 0x202440788190d06))) (q (q (w 0x118c55e83f30682 0x1fa659a841e896f 0x214225bc3b9096e 0xee425b8a4907c2) (w 0x122a25bc00b08a2 0x11b440b8a31157a 0x21ba480c3f311aa 0x319440688090926)) (q (w 0x203c40c8813102e 0x25661d583b507d6 0x28c41da846d07d5 0x1942428c39d10a2) (w 0x21442318abd12b2 0x12dc1ce83931202 0x9b408c43b98772 0xee61dc800a896f)))) (q (q (q (w 0x75427d818d15a1 0x19cc33785cb12fe 0x1dda328c5830b0e 0x19ce09987170886) (w 0x148462585e708c9 0x19ac64284550e82 0xc6c205887888cb 0x211c0a7862515da)) (q (w 0x152c33b884d0c9a 0x15bc13682ab055a 0x222c28e81190792 0x3214249845508ca) (w 0x160c3a08abd0996 0x312c4ad85790afe 0x19ac4b685210ce6 0xc6e23183b90db6))) (q (q (w 0x216423e8499175d 0x1974330884d1326 0x3214249845509ee 0xe4c3a08abd0996) (w 0x160c36d84630636 0x19cc625895b0afe 0xee4335896d0a42 0x11961a188d48637)) (q (w 0x15ba24cc34f11e9 0x464264885d05be 0x219c33c8915097e 0x256c2bc83f308ca) (w 0x11842288c4b191e 0x256c3a08499190a 0x19ac4b685211896 0x14761dc8c890636))))) (q (q (q (w 0x179e64788d512b5 0x1c5401e88490ca1 0x14141a78b57141a 0xc3c47784530756) (w 0x256c2bc857f157a 0x179c3a08c4b0cd6 0x110c35246518772 0x25fc27e81f90d6e)) (q (w 0x464136854b0cfe 0x1d043288c850926 0x14741c983a3073a 0x160c4b685210636) (w 0x19cc3358c4b0afe 0x21d218dc3b91912 0x94c42785d9031a 0x160c2c381531092))) (w 0x32143a086730afe 0x2c575831a8773 0x887 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,390663100894647685971235939760735902752782),(2,122407096840672632358789126),(4,95663820357678),(5,214),(6,3991994022093162792976896163989088157567615047),(27,977399330398003357),(31,7505368051775523558423482646446162),(32,927828394320977935),(35,122406174417886809864421391),(41,309520677302469797786337919024),(48,972895731106570441),(56,6494010602255776071820),(62,129207784538284),(63,427414925892076731037272061131940495179816),(71,14351864157160289329175),(73,120410080518298),(98,133604085973038),(100,11419297435355251057101802397398068619661736689695),(101,122407096840658888262115334),(126,1094503917570736158),(129,11745468561),(131,129204428857489),(132,129208053096635),(133,35667259705234688779370543),(135,16242098295),(136,12416393279),(140,778304),(151,302093036956018486206422925338),(152,13577312602188029632529),(153,1499231),(154,37783396502000237560561704),(155,1271288134118283426971757827006145081196797986),(156,14905419600110310195234),(167,108203325463027739284398121),(168,1393957207295295253370546210317789728772341808),(172,10603716638),(173,15772434607),(174,13577785482349537607728),(181,1035927981665935533),(182,128452869835063674763034666),(184,981871590654828571),(186,2329668603827992449123508991316224334333540157312899424290),(199,123617129618052973334986786),(200,27587070084458534076700648891946116545352124661794),(203,194621209362531),(204,1094498968896454834),(205,1342130966965354539),(206,8412557569709665771688),(207,1022419932166873240),(208,222109000056931),(210,2842959),(215,63145347823023719496319548222385512474),(218,886427939908814077713378500706),(223,1067478468093370536),(227,1941645),(231,423372453121941519),(247,6125867102185684126416274194628622),(255,7674629255566067875980),(256,8929264587446643253417),(260,8458366497383650343857979038072858),(261,11437733493362508881970),(264,15200409884801337065520),(265,6899884019420209848474),(266,12617998387),(272,133053592027315),(273,113260301639734),(280,102816753819818),(283,8966135553749580988598),(286,1094503917570973879),(289,73751338014049648795418772),(292,309520977762821076142776508458),(293,11437526291494759424041),(294,299615645646426766220475121711),(308,4505254168279410255556399132841752717999538210),(316,73450914479689449346547758),(323,11585104750433446281258),(324,11585104750433446281242),(325,11585104750433446215706),(326,1094501165839081629),(349,8966144558749409992854),(350,15638077608),(352,516155),(353,119858981978175),(355,10603733055),(356,968388282986971311),(357,96217939001489),(358,129758144102575),(361,10603716655),(363,127008761110703),(365,2028404385075001391856204877389847),(375,940872213290302521053276504121),(386,194620672491619),(387,127558852821031),(389,102816284008621),(397,133055672205407),(399,8670996659618042208458),(406,9664077871),(407,1094503917571219657),(411,57491443542417847953778846112267059206),(414,104576031414278396255363103),(415,55501962291568291390370549320192196678),(416,8412701705241391390923),(419,129207314784410),(420,120960977576123),(427,129206173704365),(429,11585037196439035723823),(431,1040455771153162409),(434,129207784546474),(436,8929264583050610270409),(439,8154384220769223950478),(440,11585118278274758623261),(442,511845826872498372792515987967441275166768),(443,911160443310917281639444193328),(444,134702725243058),(445,103916131229862),(453,586853402463107160786244788366),(461,109411771653779054783848495),(463,232760536037143348928926007322),(473,101167350997015),(476,319903644632626441116736526447434780762134),(479,32340979549718945017839630),(483,7969817698090674757768),(486,1089956879851757596),(489,15705260155),(491,1026942225773961431),(501,125358554357967),(504,8412710711340798935190),(506,981897980142149678),(513,125358889861273),(514,12765709898993713274909),(518,2974031),(519,819740898450939932),(520,1094477526137757862),(530,73450656229782064824107159),(533,16242131067),(537,247616118703174372530829410332),(545,120960977191007),(546,1040455772024938535),(547,6973711533059362496566),(555,194621209395299),(556,129204361674911),(557,11806479192865622130736),(559,15705358563),(560,16242229475),(561,16242262243),(562,8670996654669971448011),(565,747786514375139103323181146126),(571,103366643802269),(581,599233709661105173605787566160),(583,113813010899089),(588,1058472920455184591),(592,128108541313191),(593,15638003880),(597,15975425339125202829350),(598,12550660241),(603,66526829289527),(606,127558852329543),(614,153825742750172195952898288667683769876514),(615,1040432681274720431),(618,277331515939597768003812868140),(619,8966104026902922125513),(620,15906717900),(621,15906472108),(632,133601266884638),(644,113811198918825),(647,104577802436819111333552210),(648,11142315338119512449038),(650,11419330894642318347098441393805727450726991675417),(653,1094498968359288949),(662,15643401989337689866299),(663,16443408564),(672,16242262139),(673,517290344743235864994702917160069933506608),(684,133056611442752),(691,13825335403),(699,7600878300365559554063),(708,15643388478538807754814),(709,1751936541212688390),(710,1035945575932575886),(711,2312442300355490579888528234397714),(712,14315123789751604543522),(713,15089887040847405711394),(714,4807354485715094538661062613786638),(715,13624402065),(716,3514655),(717,3547451),(718,309517654286876930768894509116),(720,15772278959),(721,13892837533),(722,3547423),(723,1058472370632253585),(724,100065759207481),(725,968376736504209567),(726,117659825176744),(727,1765463286771990558),(728,113811198918822),(729,10201014327),(730,119855022694464),(731,8523233530552564129959),(732,3514715),(733,3186987),(734,127558851551271),(735,20273181387089707052892361249954070575),(736,309519164374091654748703113254),(739,11179276412701096263742),(740,2744623),(741,3547439),(742,36876037950893978760372238),(743,14315123807345938333762),(744,8523413685532976595112),(745,13893157023),(746,287236849347511855567058911254),(747,126456253759655),(749,3547447),(750,3383611),(751,130568453148420225175871550),(752,13825335343),(754,2842939),(755,981904029469884511),(756,16443482301),(761,3547457),(762,819734301381173264),(763,927820692370874383),(764,15938536383718160580670),(765,13960339627),(766,3187043),(767,14942313105852063088706),(768,15052993570294320398402),(769,123616834470152191827386402),(770,70730203759347282951561278),(771,443219410655591433639253467162),(772,1026942225773895887),(773,3318091),(774,3023183),(777,3481935),(778,3514703),(779,14631256187),(780,8633724794875492786192),(781,100066028085276),(782,3219795),(783,65289816507438526236926102),(785,15680241429891399876656),(786,13356005721448725102666),(787,3416411),(788,3039579),(790,120410617757883),(792,1044962122311065775),(793,13577348635934796931113),(794,11437526296992653131814),(795,579421831705627415874185322526),(796,302093036956018486206422990874),(797,133056746512539),(798,102816283074603),(800,133605831114962),(802,968369587530244159),(803,8966176092744169717970),(806,3383659),(807,2973999),(809,3481963),(811,8117490716677812420753),(812,8117526745474831425676),(813,65289373785582406273777808),(817,3023169),(818,309520072913288418322299707421),(820,7969817691493336531089),(821,1089990967195222111),(822,3449203),(825,119857371406390),(826,100949106390483070995275783),(829,129207784677578),(830,8486470664938361307336),(833,40213893523380369419058556848378273880),(834,8560329705972183711912),(836,100615985504398),(837,14056968488199786315838),(841,37782916783065480691146781),(842,2535581007851665260734022372622370),(843,2535603293493636254492482014511166),(844,133606502392039),(845,129207382007965),(846,15790962431128484167742),(847,1094492919233421465),(858,936835043887792264),(877,1053962170176192607),(906,981880386882363438),(922,2535600817311215543840439949131810),(928,119857371545695),(939,981897978128883728),(942,104575551798932480008347677),(944,8966176092744169619654),(945,134706080940236),(946,10671595662),(948,6863008519275973943350),(949,129758144315567),(954,34760676020988159155691546),(967,767579650770084912868771586086),(1010,14630740080),(1011,6973711525362110013470),(1012,66499000730108219992170698),(1013,1053955570891857998),(1014,62266653421680964301078556),(1015,927841584031473721),(1017,6715425585332478287929),(1039,16242229367),(1052,1094495120471548102),(1053,95667176218673),(1054,15436726383),(1055,13208400242012188368963),(1056,13208400242012188368931),(1057,125359158403281),(1058,113813011112078),(1059,108203325463028289376108614),(1061,113812809629815),(1062,3383655),(1065,15839617250),(1066,792336637023112760624935206940),(1067,102816283074587),(1068,3449209),(1069,7969952807728763314312),(1071,1094503917638443206),(1072,1026940026482163865),(1073,3383599),(1074,12215238719),(1075,13872496542763753201752),(1076,15237560108917197619262),(1077,309520677302469803284835729470),(1078,126454441369630),(1079,20771540478413699246004402465329004624),(1080,118208171548814),(1081,3481959),(1083,302093943871829718097587798078),(1085,99517681959056),(1086,1040456873416392902),(1087,12617998514),(1088,1094495670428688586),(1089,8523422700980246069390),(1090,8412692695292820635790),(1091,711635265403674654),(1092,126455515504777),(1093,4361027586369179789662458217226332),(1094,1058448728514674830),(1095,747749032988717620942231429162),(1096,103366643630123),(1097,1094477526137757846),(1098,3023151),(1099,8670739917045080899614),(1100,12483674175),(1101,12215107647),(1102,102266795728959),(1103,972878136168620182),(1104,7969822195093903450262),(1105,93698355485970993640685590),(1106,15436529783),(1107,127005875372207),(1108,11585037196439035658266),(1109,12483739711),(1110,113812742217870),(1111,8670992151613790937178),(1112,282280554095039643588122443794),(1113,968374535870169230),(1114,1089973376687325334),(1115,120960977576095),(1116,120409074057386),(1117,7969898772781384016022),(1118,133605831188693),(1119,118211527385238),(1120,120960977592479),(1121,2535581007247571375893920432644156),(1122,2454463750954141699482737642504240),(1123,309521583996834513706558095408),(1124,11812593830),(1125,7490080713748104462364),(1126,118208171557017),(1127,12215115830),(1128,1058470170870636714),(1129,113811198828698),(1130,125358889951436),(1131,1026919682966642856),(1132,87420771991598),(1133,1035928531555958934),(1134,3449143),(1135,1089971175985963038),(1136,1058432781971808286),(1137,3383643),(1138,16241868923),(1139,3416379),(1140,2580767),(1141,86322065391674),(1142,3121499),(1143,1040450275608510671),(1144,126456051982451),(1145,95667175825457),(1146,1040449725382910154),(1147,15495814525949131341886),(1148,119861130412127),(1149,3481903),(1150,125908712800351),(1151,8633913994994351669371),(1153,129207784399023),(1154,3568289393221541573823341087926548426066985008),(1155,6369280803736156874078517545369659),(1156,113261912449102),(1157,11806208974139200831536),(1158,8966176086145354850458),(1159,113647661155894431759286328),(1160,113647513383783458478178360),(1161,1040432131183337622),(1162,3416445),(1163,13893066911),(1164,14020088509752073224252),(1165,98967590600828),(1166,100066162303006),(1167,113260301770782),(1168,833262149740863630),(1169,119860592869471),(1170,11745353878),(1171,11745353882),(1172,101716571013289),(1173,133606032556210),(1174,16309330098),(1175,120960977600719),(1176,1094492919501873311),(1177,87420771614784),(1178,8670811988390934077609),(1179,1058470169796755610),(1180,119858982215770),(1181,16241320000),(1182,12214788160),(1183,10671538319),(1184,73148646198865383945658460),(1185,14429905055),(1186,1094504467595583658),(1187,3383631),(1188,1094503917571162290),(1189,2744607),(1190,12416557208),(1191,14832607381),(1192,114363102445711),(1193,13960339654),(1194,133605831123122),(1195,102265185591326),(1197,119861130018911),(1198,599232197949905907855213191260),(1199,1053944577990287390),(1200,1044962120432017583),(1201,1040432130981970062),(1202,85766269542459),(1203,7047274560),(1204,103366643802266),(1205,11678236735),(1206,119857371611231),(1207,886401642488316187993707167782),(1208,113260301844575),(1209,2454451367624186462040841685164049),(1211,7969961814929762910361),(1212,16309330130),(1213,102816149790879),(1214,113812004274351),(1215,3481969),(1216,15704899695),(1217,10671472667),(1218,129206173802669),(1219,102814739316764),(1220,120960977658069),(1221,14832754847),(1222,117112015798416),(1223,96768500048008),(1224,747749939941350263593151807502),(1225,3383667),(1227,12416630957),(1228,11476918426),(1229,3121515),(1230,15704998011),(1231,103366643761203),(1232,981886981669904411),(1233,2474753588802381284501911199268920),(1234,12214829175),(1235,102816753819802),(1236,128653464657950),(1237,2535603294400404433201347169058872),(1238,247613398103517356855681761286),(1239,247607957051759260403119570950),(1240,86869271273502),(1241,102816283836477),(1242,3416435),(1243,127008761389254),(1244,330784038505651788419230822538409901785114),(1245,37783101309053563100954672),(1246,102816284008602),(1247,10671538203),(1248,7600896314764337471503),(1249,10670530575),(1250,886400735498758529246915125295),(1251,927810247950049339),(1252,3121467),(1253,309521584070634995852744572988),(1254,15772434587),(1255,15772434575),(1256,113643491664804369251631160),(1257,916112505662629218849355423799),(1258,102266796171322),(1259,14698143889),(1261,896341737088615979290546528272),(1262,103915594293390),(1263,96218677321870),(1264,1062960574143217728),(1265,981886983549706264),(1266,3416427),(1267,7986872375),(1268,309519165923712734181814820878),(1269,12322906976431257542726),(1270,14020088508102268911676),(1271,1089984370125455455),(1272,12214788208),(1273,14765744287),(1274,1026942225236975816),(1275,121510666354899),(1276,8486475169637231820950),(1277,981897978934190108),(1278,702630265642000443),(1279,1094495120404332698),(1280,118211393167510),(1281,13577366650333239574576),(1282,3449191),(1283,118209782210714),(1284,129206576603281),(1285,292188005410719009064314601542),(1286,1040449725315760270),(1287,927828388952268815),(1288,995415928333394070),(1289,13960339611),(1290,1035927980054863896),(1291,1044962122311000233),(1292,911161652162949919973512290352),(1293,129207314825421),(1294,125359158419656),(1295,111225787599529898527817745),(1296,8412710711340798976150),(1297,111225787599531549674766416),(1298,102815746965555),(1299,114363102126222),(1300,1094495120403980442),(1301,121506236194840),(1302,247607957310063223078939590662),(1303,14765744338),(1304,1058470171944542412),(1305,119860592836703),(1306,10671571089),(1307,981897980679020598),(1308,981897978665754648),(1309,573075883649696088432383189173180679249958),(1310,14497235094),(1311,1094477526070542490),(1312,309521584070634995852476137528),(1313,13892837526),(1314,1094495120471548054),(1315,1053955573106425951),(1316,1058466322915647686),(1317,765691111020175409),(1318,120410617782426),(1319,1094498968359362743),(1320,35667259696244533498601534),(1321,133605830852786),(1322,8412701704141611344079),(1323,931004058041005668197806841912),(1324,7674741834561635860620),(1325,126034464712438064106168349),(1326,12765628834750780792858),(1327,7932924193449707765776),(1328,8412692696942356586638),(1329,109963579097225),(1330,511845826872498372792515987967441006690352),(1331,111225640025578960065142825),(1332,1099011914909311159),(1333,981883686357368922),(1334,810742502202146832),(1335,134156727762995),(1336,133604756594739),(1337,1094503914618151066),(1338,126455716888743),(1339,15348240573359454928958),(1340,73450766716523544792621120),(1341,15200680133768086650940),(1342,118209782210702),(1344,8966158069548292104396),(1345,104576695564619044209549341),(1346,2474746160557867156877481502982206),(1347,14765719633),(1348,747781677786245809525953519654),(1349,20771662180298961502433198091367071804),(1350,810743601982406719),(1351,302093036956018485656063131674),(1352,2474746158743703448008567464280086),(1353,123617277192009961460531234),(1354,13208413754460270772294),(1355,130870573684138420438614038),(1356,129207784571087),(1357,8486475169637500305608),(1358,599233709697994210938191503560),(1359,114856586867424867289514044),(1360,12550660246),(1361,824256049930616982),(1362,126456320417850),(1363,10671595665),(1365,927843788423684154),(1366,133050571612176),(1367,896342341883292443312474710090),(1368,12765561280205473407007),(1369,118210788794518),(1370,1094495670428688589),(1371,66498742205441671552999564),(1372,8117522241875204046988),(1373,1053944575707963435),(1374,1089998118585032911),(1375,7986897008),(1376,1040450275608486038),(1377,14295613486),(1378,8006855317920656318642),(1379,972895731106177177),(1380,2474753588802491960462753829208120),(1381,12282175639),(1382,1094503917571113162),(1383,130306826453197),(1385,104579868836962329917358171),(1386,129359527328805596001165374),(1387,972878686863982745),(1388,1094503916765896861),(1389,114852565094406983399596124),(1390,3858483572481521083620998521262091103413854282),(1391,8929206035155875692742),(1392,8412683683694915084441),(1393,1094504467595583690),(1394,972895730301067417),(1395,120960977199258),(1396,8377472050651288254484417142800468),(1397,133605428519127),(1399,69823878770938177635631308),(1400,20771662180299868307491891451347566654),(1401,129207382007995),(1402,127008761258150),(1403,9039940540592490430638),(1404,16443408573),(1405,1089973926376063130),(1406,133603280773303),(1407,1040455771018895529),(1408,129205234262173),(1409,96718677800186443045756969),(1410,16242098299),(1411,810742502201974899),(1412,810742502202245148),(1413,284378989985809742634159955213967892797199856072884258),(1414,1094478076094898330),(1415,13577366650333038239821),(1416,126459206115447),(1417,114855996206814692429742140),(1418,10671595670),(1419,1044962122311327951),(1420,1058466323519676623),(1421,1040449725382910150),(1422,127008023118031),(1423,8966135536155247419546),(1425,8929206035155875651785),(1427,1058448728716075162),(1428,12282224791),(1429,14020088512500852293692),(1430,129206576603295),(1431,1026942225639629000),(1432,1094503916765667511),(1435,1058460275534569670),(1436,118211460325577),(1437,118209782210705),(1438,133605830336563),(1439,13577312602188096602159),(1441,1094503917571096746),(1442,2535600816102142132265419658395682),(1443,119309226336310),(1444,129205167079578),(1445,1026924631440031901),(1446,125359158263965),(1447,819754099772031030),(1448,1058449279075868826),(1449,1094503917571219669),(1450,100066162507830),(1451,113813011087535),(1452,119861331804371),(1453,100066161770521),(1454,1035927981598785678),(1455,12214255646),(1456,128650847273063),(1457,11437499272096421175318),(1458,1040428282691272873),(1459,114363102478481),(1460,1906744597028558015456429025345550),(1461,8929210537654111912079),(1464,111228886706580777876676712),(1465,96218677100583),(1466,103915862761628),(1467,1094498968359354550),(1468,1035927981598662798),(1469,8966171564952333508777),(1470,1035946125889749142),(1471,1094498968963571890),(1472,1040432681274695830),(1473,1099011915513651410),(1474,128104850071694),(1475,1040455772025569454),(1476,13577348635934797389872),(1477,7707895048851962056212470370631696),(1478,94905289075238411090255901),(1479,8523422700980582056135),(1480,8523413693780991590574),(1483,7018293144695921301700897181007898),(1484,11031603344631304355874),(1485,126035018231867612016033842),(1486,2474746158743703448004168880832550),(1487,1089973374606598168),(1488,125908511481958),(1489,3652689537967054798854),(1491,1089970077414260850),(1492,11585361489697134043162),(1493,846779545692618803),(1494,702629717698109467),(1496,488666250540365522891256685519419453407280),(1497,13577312602188029493265),(1498,10671538191),(1499,986391134678106271),(1501,8929260026118024339561),(1502,103366643761295),(1503,100615985512601),(1504,133055739805907),(1505,133055739748507),(1506,1094503916765896891),(1507,213862662881379),(1508,810742502202261534),(1509,1040455771018879144),(1510,98967590600768),(1511,12550848575),(1512,1094503917571063974),(1513,1094503917638443174),(1514,13356005718149586042944),(1515,1035943376841785408),(1516,842269349196808334),(1517,12550660238),(1518,12550791327),(1519,118210050842783),(1521,1089950282781990928),(1522,12617998495),(1523,1094495120403939471),(1524,833262699832221838),(1525,102816082550941),(1526,684613671666475032),(1527,819754099772031039),(1528,100066027626524),(1529,1058470170803527855),(1530,121510666248348),(1531,8633787863964255625246),(1532,7969961829223346978968),(1534,102816149790865),(1535,125358554357905),(1536,1058472370632253615),(1537,1094501713648107550),(1538,995405479415865374),(1539,2308402099796724131998143935266975169005355046),(1540,111225640025577860217970735),(1541,299616250072389050440062844942),(1542,711654512695713822),(1543,601709891971126388097375912136),(1544,968375087236612249),(1545,114852565094406981922807837),(1546,990912328639144093),(1547,599232500292505206097327014088),(1548,15638143161),(1549,6863017556719449718934),(1550,1094498966547349654),(1553,968374536943952026),(1555,7969822201690302128264),(1556,8929260079450915717270),(1557,8966135553199959629975),(1558,128658296397888),(1559,12483543103),(1560,73450914556265487358607560),(1561,8670996655768945770638),(1562,126458200187035),(1563,309517654766501283884396142621),(1564,1925349),(1565,11812593819),(1566,127008760987814),(1567,1040418382992457758),(1568,126452159619177),(1569,11745353885),(1570,16309248211),(1571,113813078007967),(1572,96217938968721),(1573,119860593147999),(1574,129207784276138),(1576,98967590600824),(1577,8707628864760642625600),(1578,1058472370632253582),(1579,125907907100767),(1580,1035941174596911199),(1581,896305464738879200475201789994),(1582,968375087236792473),(1583,1094498966815842487),(1584,927825091357057055),(1585,1026942225639727261),(1586,16242221173),(1587,1089970077414260853),(1588,124806650757288),(1589,8412557571359201657000),(1590,8929151952371149840465),(1591,133049028092016),(1592,981870489063325789),(1593,111613048217770),(1594,113643491687329515422146616),(1595,1099011914909573335),(1596,113260301779039),(1597,68915671633582329186009230),(1598,68915671624569631903293594),(1599,842273747780321437),(1600,1094478076094898346),(1602,1035947771666677855),(1603,833259400894595135),(1604,119857371643999),(1605,711654507393826841),(1606,7932924197298468274200),(1607,125908712407135),(1608,1035947774887903327),(1609,8375664084311025746090),(1610,119860592771167),(1611,133605361377451),(1612,66801232180508277658476742),(1614,1053941280395296874),(1615,927840490828922958),(1616,113260301877343),(1617,102266259095598),(1619,981871590386688024),(1621,104878816388611050562011186),(1622,711654509138894875),(1624,1035926881885814886),(1627,1035927977906790439),(1628,8966144560948835467414),(1629,13959405657),(1632,122105824769582096451960866),(1635,101716705263788),(1636,109412398870107956040917039),(1637,1035914785915191361),(1638,113261912113215),(1639,1099011913835569335),(1640,1067467472507117710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235428ec34511e9 0xf844a88a608ca3 0xfe4328845f0c82 0x256c18d8c8f1896) (w 0x146a328c4510886 0x161c128854b040a 0x176c42c84b70afe 0x124c27b86670cc2)) (q (w 0x321422f84cb12da 0xedc04588ef1912 0xfac15d874111aa 0x1b6c3288393073a) (w 0x19cc6478c4b0b06 0x146e18d844312b6 0x213454a84530c81 0xbfc1f089d10cee))) (q (q (w 0x23d41c48271190a 0xffc1fc8465194e 0x25b418d867307e6 0x312c647851b0e82) (w 0x9c6228844312b6 0x110c4b684b70ce5 0xee42d0871488cb 0xfa4477838508ca)) (q (w 0xaec2f383b70116 0xe4c1d1839d07d6 0x312c647851b04e2 0x9c618d844312b6) (w 0xc6e11184b712e1 0x216412984450a95 0x22c348868d0bb6 0xc3463c83ef15b6)))) (q (q (q (w 0x9c4213857f0b0e 0x32842908a470446 0xee44458c588773 0x291c18d897118f2) (w 0x32844f7842708c6 0x10d421b82fd11aa 0x2caa1dccc5704e2 0x83c3438aab1366)) (q (w 0x14142ea8993040a 0x1074045867b08a6 0xfa41f783ab0836 0x88c21385790afe) (w 0x148421b8c5711aa 0x19ea20dc2711942 0x106c186846106a2 0xbf41dc831b12e2))) (q (q (w 0x10d421b8c5713de 0x1264231431b84e2 0x205c17e43b9957a 0x28c44a0441b87fa) (w 0xee4184846105fa 0x10dc213844b1932 0xc6e138831b086a 0x19dc1288a710a95)) (q (w 0x11ec325884d0bb6 0x464136849308a6 0x31644b8864118f2 0xbf441c82ff061a) (w 0x160c2c3822311aa 0xfc404584350afe 0xeec4bc8271086e 0x135c17e42238636))))) (q (q (q (q (w 0x88c1dd897911aa 0x9c421a84370636 0x88c22682708447 0x222c64242238016) (w 0x1b6c2318741157a 0x3224335896d084e 0x88c138895b1896 0x12642308a988637)) (q (w 0x88c4ad8c4b0636 0x26aa18dc271089a 0x9321dcc5790afe 0x147c38a8517040a) (w 0x46413683b90592 0x2c74642845f0926 0x109c0998c890996 0x25b43398c4b04e2))) (q (q (w 0x1d0436d895b0636 0xee6138844d0446 0x19ea221c1530e29 0x111645e864113ea) (w 0x54c0f88bb108f9 0x124c2bf85830b0e 0xb2438a446584da 0x1174642811908ca)) (q (w 0x32243a0844508a6 0x19cc64782710266 0xee418d895b12da 0x280224cc2231896) (w 0x12641fe8309084a 0x312c4ad831b191e 0x6ac22144258446 0x13242ed84c304aa)))) (q (q (q (w 0x124c54a8a0b0c96 0x321417f8385040a 0x114c22e83e90a32 0x11141db83db0116) (w 0xe841f582bb0e82 0xee421283930892 0x15fc2c3896d0636 0x323c625895b04e2)) (q (w 0x18d2111c2230ce6 0x4ac350427182a6 0x4b4364431b8252 0xc6e18d83858d46) (w 0xf8c52643b987fe 0x88c1dc80d50226 0xe644db848a81ab 0x203c3eb86bb07c2))) (q (q (w 0xfcc06a88d5145e 0x35611189d708c6 0x88c1fc88b70835 0xee457580d48773) (w 0x4a455389fa81ab 0x88c1dcc12d0eae 0x4641ff84259472 0x35608c80d50887)) (q (w 0x2352224c8b70445 0x110c06a84491872 0x110e094870481ab 0x11063ed84410ff9) (w 0x114406ac44b01a9 0x2545088ac68893 0xbf438281290dc2 0x112421b84350872)))))) (q (q (q (q (q (w 0x126606a81190446 0xfd225bca1d08a1 0x1d5c0f880951892 0x4a409582e31472) (w 0x32544f686910be6 0x9b411185870882 0x109c5198133146e 0x11245a689fb055e)) (q (w 0x126447e89230232 0x3141b6876a87eb 0xedc4fa846505fa 0x114c22e8a9b1922) (w 0x28dc08c8445192a 0x3544918a330266 0xfd424c88fd0892 0x2b1c5e18112818b))) (q (q (w 0x4a451c83f5812a 0x11245a689fb018a 0x35408c849911fa 0x1a8a062c00b0446) (w 0x290a06ac129025a 0x88c47a845f1856 0x1e04138881c8883 0x112609982c884e3)) (q (w 0x1266111898b08a1 0x126446a83450881 0x4ac3604441818a 0xfd4111451b8e16) (w 0x160e06a811887eb 0x160a2eaca270445 0xfd451585d500aa 0x3141118451169a)))) (q (q (q (w 0x2eec63743f58882 0x160e2bf854d0a9e 0x1756360812d0dcd 0x1b9437688c70dc5) (w 0x1af44ed86a88bcf 0x2f942ea85e7025a 0x161c47982e3053e 0x22122c3c1190446)) (q (w 0xfe4111811707ca 0x17cc326858687cb 0x2af42c186810cee 0x88c46785b308c6) (w 0x4b436245838266 0xf9402a85830dd6 0xfd41f983ff0892 0x46411180c50882))) (q (q (w 0x12641f0897880ab 0x250465d868287cb 0x203c58e895307ca 0x15440b88191742) (w 0x3545154055818a 0x154596822287cb 0xfd625b8055818a 0x19dc1e4845515d1)) (q (w 0x2574341881318ca 0x31dc64e8b1714ae 0x20644078a310fe6 0xbe423788171742) (w 0x11b409f84730286 0x4cc2bc857f028a 0xdcc20385af0c3a 0x1fa21e4c2230202))))) (q (q (q (q (w 0xf2450e83f50682 0x2c06280550232 0x2540968a3880ab 0x2a9c06887570226) (w 0x114447c822317ea 0x15447c83fd0232 0x15459c800a818b 0x4a41c240c5818a)) (q (w 0x10e404a8a2b13ae 0x28441f643418446 0x46422883410446 0x2c062805507fa) (w 0x31615789ec80ab 0x1e6a1a0cb8f1071 0xe16356878d0262 0x1e643cd80c50f41))) (q (q (w 0x113402a43c98dee 0x88c1dc811887eb 0x25449f88708773 0x88c1dc8a390883) (w 0xe8c28d43b991f2 0x2a02224c0550772 0x2dda24cc055073a 0x88c099811501ba)) (q (w 0x23541db83e9070e 0x12de02a839d07d6 0x146e1dc849908be 0x146c35d812d0231) (w 0x146e02a83b90746 0x5e04a80170171 0x1b8413f857987fe 0x4cc25b8145027e)))) (q (q (q (w 0x1541d083a30446 0xee424c845f0a36 0x88c2d18448896f 0x102c28a44498772) (w 0x1b0c5f186bd1116 0x1afc35b86b90d8e 0x4b436286a70d62 0x12dc2318abd0746)) (q (w 0x102e22480550772 0xfe446a848b0835 0x2af41ce839307e6 0x21ba20dc05508c6) (w 0x124c290888b0812 0x1b8c36e86e50dd2 0x2af41c986eb0dda 0x464205805508c6))) (q (q (w 0x21c2204c3b9096e 0x11242048ae1070e 0xee408c8055073a 0x9fc00b43878446) (w 0xe1c0a2813f0dc2 0x12dc20d81190816 0xe841d182230266 0x1b8200bc3b900aa)) (q (w 0x5c0054387825a 0xee60958b08802f 0x102602a839312e5 0x88a205c1a716b9) (w 0xc841f4441b93e6 0xc8457083e48893 0x10d421c8a1d17fe 0x5c02a822306ce))))))) (q (q (q (q (q (q (w 0xd9c20d801686cf 0x275c11143678232 0xd9c17a82f90752 0x4521f2c01700aa) (w 0x10243af805f16f2 0x2e9c58b880908aa 0x203440786bb18ee 0x50c23788170ef6)) (q (w 0x514236813f08e6 0x4cc1f283a306ce 0x2c00b80550446 0xd9e33182e2802f) (w 0xfd420d84250231 0x1b8c23286e687cb 0x114c06a86eb0dda 0x4543b28279139a))) (q (q (w 0x4cc467805b0b42 0xe841d1839d0446 0x46424c801700aa 0x273202ac00b07ca) (w 0xd3c08a8a0d08c2 0x5e00b822300b6 0x2a08cc1c70985 0x5e02a83e5002e)) (q (w 0x12fa02ac4410445 0x5a099c46d08e2 0x8ec044401780aa 0x2a02ac0b50172) (w 0x258c6514017802e 0x1b4c09486f68113 0x9e629a877e8447 0x20121f2c5b30edd)))) (q (q (q (w 0xfd641587e314ba 0x2092204cbad1009 0x1ff220dc56709c2 0xfd420a84259626) (w 0x119600b89150c4e 0x1ee4245c4cb186d 0x1be43d487b10f4a 0x1cb224cc0170f66)) (q (w 0x1c7c39586ef0916 0x1a8a245c0170e46 0x1b8225bc125023e 0x105228ac77b011a) (w 0x1f6228dc017019a 0x27e22bfc7e10a66 0x12c2e645838132 0x5c395877f1036))) (q (q (w 0xcec656839e8b0f 0x47c38045af802e 0x1b5408d871a8bcf 0x47c384411b8df2) (w 0x48c364461d8e56 0x198e09186e08ca3 0x12cc52e828513d9 0x21a432985b90d0e)) (q (w 0x132c160852d0d3a 0xa8c2124285802e 0x1145b444b38f52 0x9e613c8828808b) (w 0xcf63ff833d0e59 0x5c16086071371 0xdb445e843e8c0f 0x16ba333c69908ba))))) (q (q (q (q (w 0x16be151861d032a 0x187639185e70f51 0x19ae388811f0e65 0x1ec2339cba90411) (w 0x76233cc7a509ce 0x5c0a9853b0b8e 0x19fe5d485188b8f 0x17ac2f685dd0ce5)) (q (w 0x146c2f2828a8bdb 0xa8c54f45e5819a 0xa8c3d846738f4a 0x29dc313860714ba) (w 0xa12340c0170582 0x1ecc3d882858676 0x1c2c14287088d07 0xa140fc86be8d1b))) (q (q (w 0x17cc2d485d508b6 0x233400b82c10bf2 0x1a0c05e8943154e 0x19cc34080c70d1a) (w 0x185c1608a77122a 0x175600b84270506 0x175439682850e55 0x109c53b89150ce6)) (q (w 0x5c14186170582 0x14d44a187728bab 0x2bba353c71f0fc2 0x5c46146a992f2) (w 0x10ec21e8b8e8d73 0xeac30d897907d2 0xcec26586b90d26 0x24f44f882a304f2)))) (q (q (q (w 0x250c36dc017084e 0x1aa238ac5d50d4e 0x10f415186b90756 0x1cb438d872b0876) (w 0x175435387150916 0x1a044e3448b884e 0x89429745d58c0e 0xeac28c88b107b6)) (q (w 0x146c0c982050102 0x238c581828b0512 0x1a4434385f30b36 0x1f8433982a30a6a) (w 0x1f543ee87db0f4a 0x20606684ff084e 0xfbc092812314bd 0x145c23682fd061a))) (q (q (w 0xa242b882050a3e 0x18bc471859b0d0e 0x10f435483ab0a36 0x185c21384b70876) (w 0x89615180cd0506 0x7c4b0869f14b1 0x7f44b184a318d2 0x11344648103009e)) (q (w 0x16bc65182d702ca 0x5c141842717ea 0xf402580888b5f 0xc341f7808b021a) (w 0x147c28b846d169a 0x1a1c1448571040a 0x238c0c6859f0b36 0x146c2f284650c5e)))))) (q (q (q (q (q (w 0x10ec21e86a90756 0x109c15182250b5e 0x40414186170582 0x2f2a044c017019a) (w 0x114c09a8ca302de 0x12bc1cd856d054e 0xeac32986870d72 0x2974354862b11c6)) (q (w 0x10ec21e833b0996 0x12643d987b70f62 0x175404086db0112 0x109c23a848b019a) (w 0x20600b82830c2e 0x2265a683171615 0x202c41288290546 0xcec341880d0e92))) (q (q (w 0x104c339868d05ce 0x17cc3138915018e 0x109c2fc8a770baa 0x160a112c0170582) (w 0xe6e04c8b1517ea 0x11961448b3d0ae1 0x122e3db85330f5d 0x166c34384650546)) (q (w 0x33428d862f11c6 0x894452839b10da 0x117c45e86410756 0xa0c30b84270102) (w 0x25c09186dc8103 0x179c5a6830d07de 0x14cc3fd89430e46 0x200c34388691272)))) (q (q (q (w 0x2043fc87a90966 0xa0c30b82c1084e 0x106c3ed4081802e 0x20604082258ace) (w 0x106e15480c70c0d 0x17cc48a80890df9 0x109c2fc8a770836 0x1cfc3dd87d50582)) (q (w 0x22600b82a30fae 0x11961d583350b39 0x132445e86410cf6 0x20f42b3c69908ba) (w 0x15fa2c1c017084e 0xa8c2c180890ace 0x109c3ee87a50fc2 0x22600b82830c2e))) (q (q (w 0x13541ac835d15b9 0x1e04136845b036e 0x14a439686990736 0x15c418b80cd0992) (w 0xa8c5a686070ae6 0x203c3e487b30e16 0x106c0408089094a 0x189c2fc85f3084e)) (q (w 0x1a7430a8a77122a 0x5c16082830c2e 0x1bd40ab8ba2836f 0xc041cd884708fe) (w 0x33c65684d30a56 0x15cc2b88b0b0926 0xa8c58187070c0e 0x199c38186f10df6))))) (q (q (q (q (w 0x106c04080890df2 0x24542fc85f3084e 0x185c47b8a0514ee 0x5c0db82c10506) (w 0x2d3418b8694819f 0xd6640487c50e8e 0xc0431f84571529 0x210441f8b0b0b26)) (q (w 0x109c58183590926 0xd6626984690582 0x173c0a7cbc7029d 0x1ebc5a683170e6a) (w 0x1eb439d87a30ede 0x14ac294869906b2 0x15c4264846909a2 0x129427f84270ae6))) (q (q (w 0x29dc48a85f90be6 0x5c16088f7140a 0x191c5698acc88d3 0x22ec570447f802e) (w 0x1eb413383e5012a 0x173c0a7859289ab 0x2b242a583cb0c02 0x1ebc2498b0f09aa)) (q (w 0x1dbc5a6831708fe 0x1eb43d5873b0f46 0x11a415182a5054e 0x22425284ff084e) (w 0x197453b86270102 0x23dc50288690cee 0x6dc16082830c2e 0x5c067843d0876)))) (q (q (q (w 0x3f41ac414f9286 0x33429585290e36 0x109c30385730ae2 0x17e42f984a509fe) (w 0x23dc5028a77122a 0x2a52152c0170582 0x1904153c2ff08a6 0x146c3d783ab07d2)) (q (w 0xa8c3d6871b08fe 0x10ec21e814f054a 0x22421381b7019e 0x281453b86270102) (w 0xb04141861711ee 0x1466040cf802e 0x4c433a890b02ee 0x2a9c36281f90732))) (q (q (w 0x33426988210e62 0x181c2b9857108fe 0x1c3c151843b087a 0x1f3440a882f0f6e) (w 0x197406788170e9a 0x17cc31389150c2a 0x29dc34e88690836 0x185c16084270bf2)) (q (w 0x5c04080890506 0x138415187b2819f 0x47c470414f8b06 0x229438387af0736) (w 0x53c06785330cce 0x11920dbc0810112 0x191c152cacd0992 0x1ecc40e82a30d32)))))))) (q (q (q (q (q (q (q (w 0xd6600b8427101e 0x109c34c82a50d51 0x5c2f642a5802e 0xfb404b8cca88cb) (w 0x1a1c47184150756 0x1f1440382c11616 0x1ebc00b80cd0e8e 0xc5c47080cd08ca)) (q (w 0x22944048b4d0736 0xa0c30b8427054a 0x6dc21d843d06b2 0x2240a780cf0a66) (w 0x97452943598102 0x136c57a83ef0282 0x119634c845d061a 0x1eb449e87af169a))) (q (q (w 0x6dc21e83590546 0x2240a780cf0a66 0x47c39841b78102 0x199c38788a50736) (w 0x204044814f019e 0x1baa1acc1b70f6e 0x11a61f680970246 0x253c07881fb0391)) (q (w 0x2d41e38c5111b6 0x1bac04b80110cd2 0x81409281230d8a 0x18bc0c6859b0512) (w 0x11a41d5851b0bca 0xa8c0668817169a 0x11a20e4c4c9084e 0x1a1c47184150756)))) (q (q (q (w 0x1cc406681c90ae6 0x10f415288a50736 0x1edc15183590876 0x2240a780cf036e) (w 0x2041418617084e 0xc0419f4089802e 0x1a6409c87fb0c16 0xe5c26484d30a56)) (q (w 0x2c2c2b9857105da 0x17cc48a86151606 0x109c2fc8a770d3a 0x1fdc3df84a50582) (w 0xa8c3e984e10e86 0x1d454440cf802e 0x172c0138ca30386 0x217c34883310656))) (q (q (w 0x5240b2857309b6 0x13241b681c7061a 0x1a64222867b15ea 0x22bc49c85330ff6) (w 0xb0421382a3019e 0x1ffc3fc82830c2e 0x2243d480171006 0x47c37e40758102)) (q (w 0x27b44768a5c8103 0x33e5fb872c8113 0x2364045810d0e65 0x5944b18265007a) (w 0x328c10289a5002e 0x29dc0c68abb0512 0x189c1cf85a50b36 0x20ac1fa833b0c5e))))) (q (q (q (q (w 0x109c333840912ca 0x201414186170582 0x1d441887e309c2 0x11fc415414f802e) (w 0x206453b8a510c4e 0x6de00b883109c2 0x26437681230e65 0x26940db41c9812e)) (q (w 0xeac1f781c9036f 0x10f45a686a9061a 0xb04213814f0876 0x1f8c40c82830c2e) (w 0x1d43dc8075100a 0x29dc2998836829f 0x2a6c1d5875d0c4e 0xb042138bf50e22))) (q (q (w 0x138440282830c2e 0x53c41188310fc6 0xfa20e4c01700ea 0xeac19a867b054e) (w 0x33428d8ab107ea 0x4c43638aa70e66 0x23dc313865d140a 0x31042998a7710d2)) (q (w 0x185c1608427106e 0x1f8c27088050506 0x72400b88231062 0x1d603a814f0f72) (w 0x1d2098c11f0ca1 0xcf441240758896 0x72619d8624829f 0x1904152c3ab14a1)))) (q (q (q (w 0x20dc411845f0a66 0x2d8440d42a79056 0x1c7c09286b285db 0x2a443b743018f4a) (w 0xcf600b893d07ca 0x11b409f846f0d09 0xd665888816867f 0x2e1a1cfc1f105c5)) (q (w 0x102622e83c7861a 0x11a62b18cad0511 0x1f5c4bc82a51019 0x29a410e8af6854b) (w 0x1c6c52d8a7689ab 0x1e9449e87b10df2 0x114c0e4451b802e 0x15fe32686410acf))) (q (q (w 0xf2435c86870756 0x1bdc3c4879b055e 0xf263c687990f42 0x24f43d98a8b0f61) (w 0x12b435045838f72 0x352256c1290256 0x12b43648987146a 0x5c2c140d58202)) (q (w 0x4c464586ca895b 0xa7c256411b8236 0x1abc59d8bcf17ca 0x35436a86f9024e) (w 0xf2411283d30236 0x2a82098c42700ea 0x1a2c54f44ad812a 0x160e00b82251212)))))) (q (q (q (q (q (w 0x1cb448e868b0189 0x5c08f87330e56 0x279428f8aae8b3b 0xcec53b8af114a2) (w 0x1c2430d870b0b3f 0x146c2ce87110dfa 0x146e00b8225179e 0xfbc60e84850625)) (q (w 0x146c10e809704ca 0xf2409883ff095a 0xf4c5fa8075084e 0x7244cd80c48263) (w 0x1e8437b87890f36 0xcf21e4c78d0f32 0x2f3c28d8ac701aa 0x22c10283c9199e))) (q (q (w 0xfe41f8851908a6 0xbdc1e883db117a 0xf4c112813105f6 0x2aca06ac075084e) (w 0x47c38c80950626 0x1e2437b8bf50446 0xf4433e413180ea 0x3543338130867b)) (q (w 0xf260d684c28263 0x10fc1b683630262 0x3545fa8667067a 0x1c4408f87b881ab) (w 0x1c8c25686dc8263 0x1d43c8811f0252 0x35606a87a90e02 0x9421f8c0170b3d)))) (q (q (q (w 0x101438f44ad944a 0xe64022451b8dfa 0x1ec43d986af0676 0x1aaa022c017065a) (w 0x1dba2cec6bd02a6 0xb4c50787af0b8e 0xa6410d819c85a7 0x67c62f419d8536)) (q (w 0x5941328411012e 0x34c466419f843a 0x15b453381348b3f 0x25fc32986870392) (w 0x104c156862b11c6 0x5c265833b0d72 0x10f463186a88adb 0x15b41d585af8876))) (q (q (w 0x1e843c4879b0f3e 0x109c3ca878d0f32 0x143a2e7c475044a 0xa7c53b82990c4e) (w 0x5c11285831212 0x18ac32981c88533 0x294420989f10a1f 0x2c2a2eac0170676)) (q (w 0x24542f5841510ae 0x209453b88690c4e 0x202c41487b104f2 0x6dc2ea87c70e92) (w 0x144c5a683170532 0x894213845308da 0x5c1d5843d0876 0x2bd446e820a882b))))) (q (q (q (q (w 0xa645a688f7040a 0x1e943f087731212 0x5c11284270fae 0x5845a584768417) (w 0x205a14ccb4d15ea 0x20343d6880f0ada 0x82c0db82990adb 0x2f3c35483ab082a)) (q (w 0x894213819f0896 0x175621e843b08ea 0x11220ac8650829 0x24542f58a9f05c6) (w 0x1040ea85c310c6 0x331c0c3898f065a 0x51c0c68b7b04ce 0xad415b8009053a))) (q (q (w 0x2bf44b580d7053e 0x144c1f784150132 0x318c5a685af061a 0x1754112842708da) (w 0xf1c5a64045802e 0x6dc2b680450baa 0x89421388650416 0xeac2ea843d08ea)) (q (w 0x6de21d80450c82 0x6dc53485e915f9 0x24f41f84045808a 0x6de3dc87b10f66) (w 0x3541e980450b9d 0x3bc4de404580ea 0x1f6c3f584b08417 0x10921e3c2250fc6)))) (q (q (q (w 0x279448a84b10c7a 0x24e4229851314ee 0x109c0cf82990586 0x20143fe84cb07a6) (w 0x5c3fc85af0ffe 0x9b410a8a90833f 0x200c57e87771272 0x4c1994215802e)) (q (w 0xe4c1cc849f0d6e 0xad415b89bb14d6 0x19140f88215053e 0xfbc045819f0eb6) (w 0x109c6318b4d061a 0x1ea440287f907a6 0x1f4c3c887ff0ffa 0x89406a8075008a))) (q (q (w 0x11629a88168027 0x25fc5c482d50f11 0x1ae452884130c56 0x1e5c552833b0996) (w 0x1e643d0879b0f3e 0x67e00b84270f1a 0x22f432083ab08ee 0x3541e9801308be)) (q (w 0x1cd4412421580ea 0x15cc2b887491052 0x2454528831702de 0xa9c3028b4d028e) (w 0x2f3c1528a770b06 0xadc2f48a69114a 0xf4c213829f056a 0x22f432083ab044a))))))) (q (q (q (q (q (q (w 0x1f620b7c01708be 0x1f843f587dd1812 0x209214cc7e30f4a 0x29440db858703e2) (w 0x2294434865d0532 0x8544b584d50012 0x5bc5f28225084e 0x22f432083ab033e)) (q (w 0x1d41e9801308be 0x21a20b7c01701aa 0x109453486870586 0x5c213829f0bd2) (w 0x7c42e68776833f 0x1c8c3ad84d50096 0x1ea40cf8be508ee 0x201422f88bd07a6))) (q (q (w 0x200c3fd85330ffe 0x5bc3e98791002e 0x4c11280d500ea 0x8741058afc8027) (w 0x180c587860082df 0x14a42b584931712 0x2c2c4888797045e 0x17ac32e867708fe)) (q (w 0x29dc4348627122a 0x1db444e853504da 0x1e2c3c987390f2a 0x1e6c27087a10f3e) (w 0x13c5b9419f802e 0x1974502838508fa 0x124c617886911ee 0x11743cb8aa50736)))) (q (q (q (w 0x67c0d5815b08a6 0x10f46318b4d062e 0x1e5406a84270876 0x1384009879f0c2e) (w 0x1d43c4878d0f36 0x109c0cf41b7802e 0xc5c21e843b0f12 0x4a0cfc795169a)) (q (w 0x5345cc420b88ca 0x75c15682ab0336 0x17ac47d8b0b03aa 0x21a42c489c1122a) (w 0x1e5c552839b14ee 0x67c3cd81f10416 0x10f46318b4d062e 0x4c25280d5084e))) (q (q (w 0x1e2c3c987390f2a 0x13bc3d0879f0c2e 0x1d43c4878d1946 0x67e00b81b71132) (w 0x144c5fc80150175 0xa746348c9302de 0xad407982b7126e 0xbf45f5847701de)) (q (w 0x10ec21e8c3911aa 0x5600981a901aa 0x1024222416f833e 0x29920dbc45d067e) (w 0x1fbc58581f10926 0x1cfc3f187dd0fb2 0x29dc48a87d50f76 0x21a433b865d0bd6))))) (q (q (q (q (w 0x82e00b88a5107a 0x85635e81250e51 0x20bc65b804b1321 0x12b214cc7e10e62) (w 0x44c2d989990116 0xa96069859f119e 0x63414e80ef052d 0x54c025820503b2)) (q (w 0x20743c0872d04e2 0xb8c14f8b0081df 0x17ac00980d504da 0x5c0f8883d10d2) (w 0x2c2c249837483b3 0x1dc439b87790efa 0x3bc0f881d90f0e 0xc5c0cf84270416))) (q (q (w 0x29dc48a8009169a 0x21a433b865d0bd6 0x162447d88f711ba 0x5bc0db88a5107a) (w 0xa6400b80d50026 0x20f42c488fb0012 0x4c0b781b7114a 0x35c49b40ef802e)) (q (w 0x6340a9847d08a6 0xb4c3d7876f12ce 0x237450282a501de 0x229441e819f11ee) (w 0x2406a8013036e 0x3be00b816f10ca 0x1cca0ecc26d1475 0x75c14f804b17ca)))) (q (q (q (w 0x7642f785c505c6 0x31040f8815304da 0x1ee44118787106e 0x3bc2aa87e50fc6) (w 0x20f40cf88650012 0x4c0b781b7114a 0x3be0098c39002e 0x354077823d0519)) (q (w 0x752077c19f0026 0x15a40ae416f8082 0x17bc33088f705c6 0x54c0f8849303b2) (w 0x1d6c41e87ff0ff6 0x3545a680150812 0x1d43c887f90026 0x9b416188051272))) (q (q (w 0x3bc40187770f52 0x49435b4015802e 0x1e444758a7282bb 0x4c03a801501aa) (w 0x47c38c401381de 0x1d625b8c0c802b 0x356009833d182d 0x3be29a85391065)) (q (w 0x67e60989c906e1 0x6de5a68c6306d1 0x105a086c0170219 0x5c20c41d9802e) (w 0x8f600b837e8417 0xdf2138c0170701 0x5c1c1428d802e 0xa9600b8a408533)))))) (q (q (q (q (q (w 0x21a2153c0171521 0x5c33242c3802e 0xb5600b85f885a7 0x29da199c01711ed) (w 0x5c34e4371802e 0xdf600b858886eb 0x1a4a1bfc017151d 0x5c56a4381802e)) (q (w 0x2600b80088707 0x2a121c2c01710d5 0x5c43b439b802e 0x102600b8b6887e3) (w 0x328a209c0170d2d 0x5c4e54415802e 0x106600b8638882f 0x14b2212c0171371))) (q (q (w 0x5c0d74465802e 0x42e00b810a835f 0x822029c01700a5 0x5c0a84209802e) (w 0x32600b80c882a3 0x177a23fc0171739 0x5c2e6449f802e 0x73e00b81ce895b)) (q (w 0x1dd2097c017025d 0x5c56444b1802e 0x14b600b8af089ab 0x2e5a2b4c0171345) (w 0x5c2df456b802e 0x15b62dc8374802f 0x2206aca1d01a9 0x484357457183c6)))) (q (q (q (w 0x160e01880f68243 0x204c0dbc439036d 0xcec0ca84088b0f 0x167e45380088b13) (w 0x9c22d7c1e903e6 0x250c3c144bd897a 0x118a2dfc10f01de 0x31ac0c0835f126a)) (q (w 0x5945c08265129a 0x69c0e08bbc86bf 0x9ec13e8ba718f6 0x204c0b28b811192) (w 0x207c0778783012e 0x49455645c3821e 0x17362df872f0f6a 0x167e0f481f10b3d))) (q (q (w 0x207c41687b50b02 0x22d22e7c0ef0f06 0x25c40f81650b86 0x170e08780ef0f06) (w 0x31ac23182b71601 0x175613288b5187a 0xe4c0eb85c904e1 0x161c2ea84510292)) (q (w 0x1d9c025811f0e1a 0xc3c3ef85cf0b86 0xffc559866905fe 0x15f42c08813012e) (w 0x1e0c08787b5103e 0x17342df872f01de 0x16fc091872e81df 0x3be3da80ef0dd2))))) (q (q (q (q (w 0x31f2087c04b04e1 0x5cc0e9458781b6 0x169416a41918322 0x2f3c3ce45bf821a) (w 0x3745a445c38582 0x17cc3438b0a8b93 0xb0415182d50586 0x209c10285c88b9b)) (q (w 0x170c1368053054e 0x44c5df808b0f06 0x20442e6879d01a6 0x109c077874b0f96) (w 0xc5c092872f106a 0x20b40fc84390856 0x204c095870d169a 0x1f7c63684e10f6a))) (q (q (w 0x1cbc41688331316 0x34e3da86c3024a 0x34c02688710fe1 0x113402886b48b9f) (w 0x47c3868b4d0022 0x34c3da85cf0e5e 0x2c0441340d39026 0x164c31f81970392)) (q (w 0xab4532849d0926 0xa7c16f82dd0556 0x1a1c329879d1616 0x17342f9865d0cee) (w 0x138416a82c306fa 0x10ac41980d30fbe 0x2d3421c83171002 0x1cbc163811f0e1a)))) (q (q (q (w 0x1f2c40888130b9e 0x20d421380ef0e96 0x1fc2069c82d0f6a 0xb76069845107fe) (w 0x1e741618af30855 0x25fc3b38465058a 0x136c27d81030cba 0x20b407784c909b2)) (q (w 0xc432c42df906a 0x28d4397811f0e1a 0xb1c06e879c89b3 0x131c41380530582) (w 0x1364015863b0052 0x20d43da80ef05be 0x13845ff83a50726 0x20b416e83a30fbe))) (q (q (w 0x3fa16ec81301a6 0x71e26d81c7038a 0x20b40f88c3b0011 0xb740f487b505b2) (w 0x3dc057807a85bf 0x1144201803b09b3 0x2e9c0338be88b9b 0x1b401c80bb0472)) (q (w 0x2ffc04280f701f2 0x47c38685cd089e 0x2416f82cb0e5e 0xb740f482d903e2) (w 0x34c3da8813105a 0x19e16182108073 0x1d9c07d84e3053e 0x16400d81f904da))))))))) (q (q (q (q (q (q (q (q (w 0x20b458287830b86 0x23345df81151066 0x49439780d301de 0xe4361812b0e1a) (w 0x1cbc38680d10f6a 0xe436181250256 0x2a9c38640398f6a 0x1cbc09686c30252)) (q (w 0x1ed401c86e90246 0xca41918a488073 0x1c6c0fe812081a7 0x13c090421192d6) (w 0x1b540d3821103be 0x57c3d38263012e 0x25ac38d82c10f12 0x2dd40f041df9136))) (q (q (w 0xa7463e896904ba 0x1e240d3889b0f5a 0x46a108c96b0582 0xb043c4821101ae) (w 0x77c44d80970423 0x84c5e642cb8f4e 0xb043c48c7f01ae 0xb6608e86ae8427)) (q (w 0x2f5a16ec50f1505 0x18a410542df8756 0x115419d82df0a16 0xac3d484c70f62) (w 0x16042bd80bd01c6 0x2e0423087af06e6 0x1ed41658261040a 0x25ac1608789034e)))) (q (q (q (w 0x32ac54143299136 0x1c6c2c0857b05be 0x2e043d7845506e6 0x1eca16fc89b12d6) (w 0x1ee4211842713da 0x71416687b1053e 0x9844b48b7518d6 0x1eb444d81a718fa)) (q (w 0x25ac160878903be 0x143c19a8bd48a1f 0x19bc4c986530d0e 0xb343d884550f72) (w 0x25a45ba8c6b038a 0x1eb40d38c7d04c2 0x1ebc160878903be 0x1ed444d896b1702))) (q (q (w 0x2df45b589dc8a1f 0x1ea4287850b0756 0xb343d8845505be 0x1ee437c8b75038a) (w 0x15ec1948c7d12d2 0x2e043d783730b02 0xb2c1308c6b040a 0x226c4b581a70f6a)) (q (w 0xb043c481df0f5a 0xb3661487a6838b 0x84422f80970331 0x87414e80e3094a) (w 0x1e244b581a71136 0x259c23e41998582 0x6643d884c708a6 0x1ea421682090c86))))) (q (q (q (q (w 0xac37c87b90f5e 0x5240b280bd01c6 0xa7414f82610426 0x71457e821d0822) (w 0x1e242c28581034e 0x77c44d896b0582 0x115460387b88333 0x1ecc260802b0f62)) (q (w 0x118463581c317b2 0x52444982610f6a 0x25f402e81e903ce 0x16142c087ad034e) (w 0x1e940ef82c10f12 0xb2c5c087af0332 0xafa0ccc89b12d6 0x108c4d389690872))) (q (q (w 0x1e243d6835f059a 0x9c011889b0582 0x4444a6896b00ba 0x25ac0d38a3f0332) (w 0xb043c480231136 0xb7460387a48223 0xa543da802b08aa 0x16044ee87b31902)) (q (w 0x258c3d7871b0b0a 0x1be40f181e90292 0x79c12b87b90426 0x66408889211136) (w 0x25ac1608789034e 0x7141188146838b 0x44449087ad0f52 0xb043c481a70332)))) (q (q (q (w 0x79c12b88b912d6 0x1e240d381991136 0x716088896b0582 0x8c412b830b1799) (w 0x24840e287b1111a 0xb043c481a70222 0x4460cc889b12d6 0x84c02782d90df1)) (q (w 0x44412c896b0e36 0x321c0f381991136 0x226c088825b12d6 0xb043c481a70332) (w 0x277c0a3411192d6 0x8f20ccc1a717b2 0x250c5e741c58c1a 0x1e2408887a703bf))) (q (q (w 0x16a41f241118582 0x1e5c256876c8413 0xb1c088421188d6 0x8c643280088427) (w 0x141c12bc66d0665 0xb1e4bf837c84b3 0x13ea165c2ab1689 0x10b420d42cd83f2)) (q (w 0xb7e098873285bb 0x432194cb9b06e1 0x5b41be435f8096 0xf9621e865682db) (w 0xdf220dc98d1571 0xb0c53d446b8ca6 0x12f2287c5530996 0x2d940f38185007a)))))) (q (q (q (q (q (w 0x8a42c7416182c2 0x12f630a83748453 0x139c2af833b02d9 0x15ee276888e82db) (w 0x1db22c7c33b0415 0x1eba2e1c2c1179e 0x64c4d745cd952a 0xe5c1ca86008b9f)) (q (w 0x17560168390872b 0xb0a2efc4170f09 0x104a2f2c2c10aba 0x2cba2f3c5510a42) (w 0xc8e1c6838f0646 0x17a615882b30b21 0x1cb436081250f65 0x17e610983708bdb))) (q (q (w 0x2a302c11f0e15 0x100c2288b4d0612 0xe3c0a3808307ca 0x2fd2303c3a300ae) (w 0xa74121460b869a 0x97416480a08487 0x2a121c0b70486 0x79c121827b0592)) (q (w 0xf6c1ee8147005a 0xd8c191860b05fa 0x234c1d18057091e 0xffc00542438c0e) (w 0xe8c12184510647 0xd8e23584b48487 0xf6e384811f0f61 0x90a1eec40308a1)))) (q (q (q (w 0x7f40fd83a31426 0x11ae31b87328487 0x1bbc3808ab10ded 0x182e06081d88c0f) (w 0x212a056c0ad1479 0x182c30e462995ae 0x18a41b886270c0e 0x704639846b015a)) (q (w 0x109c561821303fe 0x27d417e8981115a 0xf4c0088451169a 0xd141a780730806) (w 0x165c013802d0042 0x2b619a82430746 0x2b20ffc5cb05a9 0xe8c5b340ad869a))) (q (q (w 0x47c38740ad815a 0x2a5c16a42438f6e 0x165e290850688d7 0xdfe29c820f06fd) (w 0xdd2303c1f103a5 0x48c352460b89be 0x23a408646298d42 0x1f1a31bcb8d017e)) (q (w 0x18e617382eb095e 0x131a31ec53701dd 0x562322c34f0356 0xd2c18f42d185a2) (w 0x7160e284fa863f 0x962328c04b0531 0xcb40b7425988aa 0x1544374416f8426))))) (q (q (q (q (w 0xb1408846578dda 0xce0198070858b 0x2a038c2c506e9 0x273449b4665861e) (w 0x19be0d484c08ccf 0x51a339c39904e1 0x16fa33ac17b134e 0x2a2dfc10105a2)) (q (w 0x234c0148b5d141a 0x19f60ac805f048a 0x19f2340c245179d 0x9146668159188e) (w 0x19f45e787508cfb 0x19f61608245059e 0x56416080dd0ea1 0x1d3c04c87588d07))) (q (q (w 0x19f40ac86830226 0x19f42e14683858a 0x30040d589628cfb 0x30d2345c05f0132) (w 0x264469802912c6 0x56402f811700be 0x1f42346c67d0d06 0x19f4346878d0b56)) (q (w 0x19f616081590d06 0x19f633e81010425 0xa72241c4830941 0x1c7a250c5fb1426) (w 0xfa43e84683823e 0x14bc242850d07b2 0x50610e814114a6 0x8740a08379193d)))) (q (q (q (w 0x193c1e3414182c6 0x1f74271867d0c0e 0xde63ed87e30aa6 0xa741e3c0dd0d05) (w 0xde63f68379031a 0xa741e3c3c70df9 0x2bf41bc81a3056e 0x874534845308ba)) (q (w 0x240b181490f4a 0x5060a0867d02ca 0x87414e80d7078d 0x45418041a38f4a) (w 0x29d41bcc025131e 0x68c14881a71112 0x50610e887f0282 0x327c0c0818706f1))) (q (q (w 0x8e40d18291037a 0x8740a0841110fe 0x128c24483148283 0x61e13e809718d2) (w 0x117c50681150139 0xe44422818718be 0x6f40d68025005a 0x2bf41bd84110522)) (q (w 0x374565811a813b 0x87404e829d01ae 0x317425b8720813b 0x35c10e811b0746) (w 0xe8c357418781ba 0x61c38d86f9023a 0x87425080d701ba 0x293a08ec09d04b6))))))) (q (q (q (q (q (q (w 0xe442c6845f07ce 0x2c7c2398146830f 0x61c0b184850a2e 0x6f4012802d0722) (w 0x27408e8a3f14e6 0x24aa04ecafd043a 0x28fc0de867518d2 0x47611c817b043a)) (q (w 0x1214634830b0bad 0xac011839118be 0x9840bd8239023a 0x87457e809d04ca) (w 0x2c320a0c141013b 0x8741308265023a 0x1ed42ac8258823b 0x2ffa0c3c7b10f5e))) (q (q (w 0x11c40df41a39312 0x1e242b087b0837b 0x9661c98270837f 0x96e37b85610e11) (w 0x1d437c82d90e35 0x43e277810e84c3 0x1942132c2cf0af5 0x1384339427d89de)) (q (w 0xb6626f896e8523 0xca18ac55f18b5 0x14cc26a40338276 0xf1e27685c686f3) (w 0x162219ec2f30679 0xb0431b43d98582 0x12de29885e68943 0x5ba0e2c4e10389)))) (q (q (q (w 0xbb4487416f8bc2 0x1356552891085db 0x662142c4e70509 0x4440c3419981ba) (w 0x61608000830f 0x78a16ec55505b9 0x14cc16c41e38352 0xc56273831485b3)) (q (w 0x12821e3c2cf078d 0x137428744a18aae 0x143e26e852c8a1b 0xa1200bc4e3002d) (w 0x1640cc42858aaa 0x61e61681868333 0x1e2a296c5b50f61 0x1c5a297c7c70ac2))) (q (q (w 0xc942414559910e 0x120e07c811a864b 0xfd639989a107e9 0x396072801d01fd) (w 0x157e50b818516c9 0x2a8a2b0c0cd0b1d 0x394241457b82f2 0x162631385608907)) (q (w 0x1cc22acc5590e61 0x8f22c6c72918ea 0x1a92206c4af081a 0x1c6c2c7c72d03f2) (w 0x24d40c084108b6b 0x31843d2415f82be 0x12c3ee45c78e3e 0xabc3d045d78e5a))))) (q (q (q (q (w 0x1cca2f3c9650dee 0x3e2303c7230aaa 0x6f426340e581ca 0x121426341bd897e) (w 0xac014845916ba 0x45c08a868b0ba6 0x137c3d7445980be 0x158c3ca44858f66)) (q (w 0x155c36946378ff2 0xf414c464f8dda 0x1ab42ab86c68ca3 0x19d61a888808ce7) (w 0x155c38846838016 0x9dc398468b8dee 0x264646468d8d96 0x7ec0fe8bc88d27))) (q (q (w 0xad434ccbfd0d2f 0x4f434c469d8236 0xa5411a80f48d33 0x1a5c06b81a70062) (w 0x8d608d869d17fa 0x105c1d585190e5d 0xa560ac842d0d72 0x114434ec3ff0e41)) (q (w 0x1a9e01080768d3f 0xe9c50e81a30e41 0x140439746a98e4e 0x1934161819d0392) (w 0x22435c8687017a 0x10b4393815913da 0x25fc1bb82e28113 0x1a1c34785f30586)))) (q (q (q (w 0x109c34f419d8d22 0x564398819d0ae6 0x1c8c35487330e36 0x1cac4d480cf0112) (w 0xabc38f891f0e5a 0x141a044c71b0e66 0x15441b889b51362 0x85c10d88df0e5e)) (q (w 0x313414b8453040a 0x72c3998089112e 0x7a448f828302b2 0x1c9c056869703f6) (w 0x24742ac80668113 0x1c6c0ac81db06f6 0x1c8a0e5c29f03d2 0x1cc414a81db81c6))) (q (q (w 0x72c14e872b0e66 0x2b438f891f0e5a 0x904119829f0e4e 0x1c8a0e5c6971352) (w 0x1cbc07e84250212 0x2f43998159082e 0x76a14ac8e1164e 0x2c9c3988295085a)) (q (w 0xa7c11987330396 0x1a5c056891f0112 0x8d439386ef17fa 0x1f9c23b40898d32) (w 0x11420e5c0890d32 0xffc15d8a01169a 0x1d409686cb0d26 0x76e39380510d4a)))))) (q (q (q (q (q (w 0x23bc1e883eb1635 0x1d438d4235861e 0x2d340ac800900ae 0x76c38d42958e4e) (w 0x27d447741db923a 0x28341c783a11086 0x76c393886d061e 0xff41a0886c83b7)) (q (w 0x4c50e8437086a 0x76e390872703b6 0x76c06289150bf1 0x3014213872d09e2) (w 0x1c9c5a686ef0e66 0x2b0448f42bb8e36 0x56420b8721012e 0x1a7438d82af0e62))) (q (q (w 0xdde39986ef0236 0x1cbc212c2bb1805 0x109c3938b4d06ee 0x67e107819e86ef) (w 0x2221bc4e3082d 0x105c03a84e30112 0x1c6c0cf82af0e32 0x109c0ac872d0e62)) (q (w 0x1bbc3998a1d0e46 0xddc38b8727169a 0x1c6a03ac4250e5e 0x56426f8417055e) (w 0x1ccc213872d0e5e 0x1d43948b4d0dde 0xe3a0cfc7270e62 0x11f417f8153052a)))) (q (q (q (w 0x124c2298717152a 0x1cc422287190282 0x1c8c00982dd06e6 0x1ca45a686ef143a) (w 0x13c41be887300ea 0x1c9c399872d180a 0x1c840cf81db02b2 0x1d415d872a80eb)) (q (w 0x20a203ac44d033e 0x12543a687cd099a 0x13ec2338493092e 0xcec11e415989fa) (w 0x2e411d80b4852b 0xdde0ca812e8577 0x1e920aec15d0f51 0x57439140818102))) (q (q (w 0x10440c4848c82bb 0x1814396416382c6 0x103c08f8558884b 0xd9e1b384fa888b) (w 0x13ea166c3990599 0x23541b4446783e2 0x36006847a88ef 0x287a246c2770df1)) (q (w 0x12563d986af065a 0x1b2224bc9ff0025 0xd74257448d891a 0x5cc23e435d86aa) (w 0xfec1f6417382ee 0x48c39844cd876e 0x91c22d45018dd6 0xb0c085847f0bd6))))) (q (q (q (q (w 0x42e15181950492 0x11e428180050341 0xd6c45483150092 0x1774326851103a6) (w 0xbf2002c19510c6 0x1e9a024cb1901a6 0x9c29680d393fe 0x9ec5e642478046)) (q (w 0xd6e22e89ce8493 0x11e60118be70f4d 0xec41d683031359 0x115414c835d0632) (w 0x184c19d829514a2 0xa6a181c37d0ca6 0xdb426d84b9130a 0x1654263435d8cf6))) (q (q (w 0xd3c5ab436d897e 0xcbc17e43b1861e 0x8fc07d432f96a6 0x12e60188ab688ff) (w 0x2cfa281c0cd0415 0x2d2163c4e3058e 0x18da296c3d5079e 0x1bb22cac42b14d2)) (q (w 0x130a302c6dd0aaa 0x2bcc0d680e306ba 0x2742a0842b0696 0x23921aec617013b) (w 0x2d0c62a468f813a 0x257c08f825a8d27 0xa40118693037e 0x2304440842301b2)))) (q (q (q (w 0x26720dfc34d013a 0x32e4005425b813a 0x107451046938046 0x1a4c619838d18aa) (w 0x6fc12d831f08ba 0x23fa0dfc68f069a 0x4fc0a18471097e 0xd340df814508da)) (q (w 0x1daa0dfc35d013a 0x4944ab441d869e 0x3154339805b08f2 0x4cc18f845d0b4e) (w 0x2b6408d41338696 0x2740998099012e 0x274472835d037e 0x174205409d84b6))) (q (q (w 0x2421b87308267 0x98410987190396 0x1c6c21286ef055e 0x6fc4d882d2837f) (w 0xeac39986ef085a 0x46c04b83ff07da 0x1c9c08f8704837f 0x43c28d425b8f5a)) (q (w 0x17841c186150b72 0x4c40a381030012 0x187401c81bf0486 0xe9417e83b5099a) (w 0x84c1c983a3074e 0x9843348ab305fe 0x25dc13d83ed0756 0x96c08d83ff012e)))))))) (q (q (q (q (q (w 0x28745e083ec837f 0x6fc12d8451012e 0x4a13dc11b07fe 0x28744fa827b16ce) (w 0xfb4228825b04c2 0x46c1ff81bf012e 0x9ec193805484f7 0xffc22883ed07a2)) (q (w 0x46c0df80971566 0xba13dc00b00ab 0x284c1a280350bf6 0x2cc4222402f80a2) (w 0xc7e1c2870885a7 0xd762aa85531195 0x1c040d68b430211 0x15442aa868b0e1a))) (q (q (w 0x1c442a987090e22 0xe0e1a887008213 0x102e0f481f10ae1 0x11a221bcc770dfd) (w 0xac21b8701022a 0x145c10288e7004e 0xcd44f2862508a6 0x24542b783cd0a3e)) (q (w 0x1c3c38884cb0aa6 0x93461e8706886f 0x2fc409d800902ce 0x86c15f89dd0dea) (w 0x10dc37b829b147e 0x147c1e68517040a 0x2454312856f08a6 0xac19a870f13ca)))) (q (q (q (w 0x132c2a98027005a 0x15437f41678e22 0x28d42fc861b0437 0x59c32f82cd0d46) (w 0x1c4427085530996 0x22cc02a41678056 0x9c015824d8dfe 0x103c344821a857f)) (q (w 0x10de38782e3091a 0x14cc30d89630e0d 0x1c3c21b85eb0586 0xafe15f861a886f) (w 0xb542f9824d10a9 0xac270840b057e 0x1722126c027005a 0x1bdc3798199042e))) (q (q (w 0xb04162821317e2 0xd443808555049a 0x1c4438281670e12 0x85e1c1870882cf) (w 0x18d412980911459 0x232437b86ef0292 0x1a8c61d8bfd124e 0x7e40fb81f50012)) (q (w 0x176c17181e903e2 0x186c20782d50be6 0x1c3c37d87030dea 0x1bfc611821a8123) (w 0x13840b381090122 0xa2c4598cac83eb 0x1c245a1818d004a 0x1bec37885dd000a))))) (q (q (q (q (w 0x1232002c9ff0e02 0x17ac17182671822 0x1bfc3868707000a 0x24438785310a66) (w 0x7c427081670212 0x86a002c1f50012 0xb8c24681f7977e 0x7c400282d50be6)) (q (w 0x24438781f50012 0x1627081670212 0x524377804b03ad 0x99c246825f0d12) (w 0x17cc2e5820505c6 0x138438782d50832 0x4dc0ce82ee849b 0x1c1c5a187090996))) (q (q (w 0x93429885330e1a 0x8c20584370012 0x1bc400280bd0052 0x914388870f0df6) (w 0x13840b381090122 0x1c344988054800b 0x24438785310dfe 0x1bdc27081670212)) (q (w 0xecc0864137800a 0x2f44c3804b03ae 0x99c24681f7049b 0x17cc2e585a505c6) (w 0x1c3c0f8813705aa 0x13840b381090122 0x10da048c0050dee 0x7d40d380230816)))) (q (q (q (w 0x1437b80910012 0x160b3810909c2 0x25ec51a813d10f5 0x1bcc048c0dd0332) (w 0xb0416282130dee 0x119a002c705000a 0x130c16184c90cba 0x6b414d802b0212)) (q (w 0x1c442f380530e12 0x1414f84e10c36 0x18fa09bc1f1058a 0x14c182849d1526) (w 0x14c40a88017058e 0x2bf4102870d0aa2 0x1c0c38885e710fe 0xb1414f870f0de2))) (q (q (w 0x14270813703e2 0x6441268890826f 0x914152886704ce 0x19dc16a85a50b96) (w 0x13842a885310586 0x127413a8a6482a3 0x5441e283951526 0xca4161865d0cee)) (q (w 0x1c341e685510a62 0x1bec378870315fa 0x7c416284e10e1e 0x81438882ab055a) (w 0xa7c09b85e710fe 0x137800a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(2,5755893101190344835100),(4,11677450286),(5,214),(6,487303957775044286252062520018199237984328),(9,1094496220117393614),(10,837756396472057885),(11,302093943761104205012525252655),(23,114363102503057),(25,792728652374745230),(27,977399330398003357),(28,1982578),(31,7505368051775523558423482646446162),(32,927828394320977935),(34,15368904759),(35,122406174417886809864421391),(36,8670996655769617293516),(41,37783285803524144297918512),(42,118209782202524),(48,972895731106570441),(51,302093036955887882916808032304),(56,1927607718643613743),(58,121509457936414),(62,129207784538284),(63,427414925892076731037272061131940495179816),(64,113260167282719),(68,6899870500374050906142),(71,14351864157160289329175),(72,125356876357791),(73,120410080518298),(78,13893034107),(86,1026934526373470353),(98,114852565058373786924490781),(100,1393957206464263975729614395201538190475542559),(101,122407096840658888262115334),(103,1053929182612791326),(105,1094495119531524160),(106,69521647338553068435914952),(114,66498963705999737104867476),(119,16241320050),(126,1094503917570736158),(129,11745468561),(131,129204428857489),(132,111061144395804),(133,20771662160490105824728043888191078447),(134,10551816850382935736334),(135,12322785372643577421855),(136,524351),(140,129206173646989),(141,10604478616),(142,1094477526070411414),(144,79169132421145),(151,36876591425276533602074650),(152,10469998623),(153,1035941726299537583),(154,37783396502000237560561704),(155,55314112140470475087536156),(156,14905419600110310195234),(160,133603213631566),(167,856725237389422652494229135419),(172,61149234169761082783397298396025192492),(173,15772434607),(174,119857371807834),(175,8966176068551893704873),(176,827013768165842899118565490767),(177,8966158060200966676649),(181,1035927981665935533),(182,35667296657286675126796330),(183,11142761248914890154026),(184,981871590654828571),(185,108203214782563297027104809),(186,2329668603827992449123508991316224334333540157312899424290),(195,73148646198804354406285362),(199,123617129618052973334986786),(203,194621209362531),(205,1342130966965354539),(206,63306958052843909671071793324428329008),(207,1089992619281596446),(208,222109000056931),(209,8412706209940530405521),(210,2842959),(215,7708172341677700124820318760296474),(218,886427939908814077713378500706),(219,8929264588548503953565),(222,1058470170803470504),(223,968388831131975836),(226,34156139261164601313984526),(227,1067474071657357460),(228,109412398870107956041179215),(229,842269348190101534),(231,34088149114895),(236,12765696388745191309338),(237,1094496216090075166),(239,118210050646079),(241,1058448728581857422),(247,6125867102185684126416274194628622),(255,1364657765222301758),(256,8929264587446643253417),(260,12215058489),(261,12765696388194831515674),(264,6125867125761287662359525789655054),(265,1294399),(266,1035914785378320449),(267,914316493377454108),(269,100615918419996),(272,133053592027315),(273,837755302798958650),(274,15705161839),(276,2312442301262406305528384630046738),(280,12215238702),(282,8523422704279385465039),(283,8966135553749580988598),(286,12322920481182758551566),(289,10469965855),(291,1094503361909055552),(292,6826119560573618430016),(293,11437526291494759424041),(299,1670902539883495486),(300,12323366354038542614542),(301,15369224348),(304,10604478608),(306,11142297321521979711530),(308,4505254168279410255556399132841752717999538210),(312,12322920481182758518798),(316,128655075237994),(317,12282216604),(318,12322780866295170981919),(322,309520677302469796687564628027),(323,11585104750433446281258),(324,11585104750433446281242),(325,11585104750433446215706),(326,12322920481182758551622),(328,12322933991431280402446),(330,100949364703452945466384398),(332,12322920480632667160590),(338,37783396492997435614281784),(339,302093036955874368819055443990),(349,972877035583225992),(350,15638077608),(352,516155),(353,1860053724233056318),(354,516143),(355,302093037066743997640271593519),(356,968388282986971311),(357,20771641885508748347518317842450063394),(358,111225344864161880372420625),(360,10603716663),(361,601709891565113337351978360889),(362,1945622117153095742),(363,127008761110703),(364,13208413754460270542886),(365,2028404385075001391856204877389847),(366,73446855759092385027940381),(367,10604478588),(374,13873005512194010202168),(375,940872213290302521053276504121),(384,113260302041166),(385,91302018131255426229166544556901301364128420194435086),(387,127558852821031),(389,102816284008621),(394,13355924648408021327914),(397,85772108693569),(399,4746470122330033721371920358162460),(401,1777817),(402,15637995687),(406,9664077871),(407,8966176092744169758924),(409,1891578921624649790),(411,57491443542417847953778846112267059206),(414,1035949424760234190),(415,127008962429102),(416,601708682971479263127449272524),(419,129207314784410),(420,120960977576123),(427,129206173704365),(428,15436914807),(429,133606435250319),(430,7490080724195679518748),(431,86441110967258649601458198),(433,302093036956077053893306466346),(434,129207784546474),(435,2292184664665230442981363114508336),(436,8929264583050610270409),(438,39050656700914261128406907082330464270),(439,8154384220769223950478),(440,1873564523115167806),(442,1927607718643613758),(443,302093036956077033001578782746),(444,36876702119275416187813944),(445,103916131229862),(446,1909593320134131774),(447,36876480744811541320515610),(448,4612172457219889520669),(450,37783285803524145908678718),(451,125904282460177),(453,586853402463107160786244788366),(461,302093037177474018173520592958),(463,96718234826099057001693231),(472,1058472920455176367),(476,6641602578040792555537),(479,32340979549718945017839630),(483,4501469454986473979918),(484,129758144315579),(489,15705260155),(491,1026942225773961431),(492,264946674421302480245042307086),(493,128653330300959),(494,1026941675279843481),(498,923324245609709713),(501,125358554357967),(504,36876702132791713634910270),(506,856725237389638865962702700636),(513,125358889861273),(514,12765709898993713274909),(516,198094285300995605387404460046),(517,6272532558335103713329),(518,2474726351099091749605553274961934),(519,819740898450939932),(520,1094477526137757862),(521,309521886412797394347226791998),(522,12483674158),(523,37783396492997435882717244),(524,36876591425276533602140186),(525,544756791260407893512422555788),(526,129758144356527),(530,86871888494657),(533,16242131067),(537,247616118703174372530829410332),(544,14429708441),(545,125904550895641),(546,819742004069539897),(547,6973711533059362496566),(548,972895731106586825),(555,194621209395299),(556,129206509232287),(557,11806479192865622130736),(559,15705358563),(560,16242229475),(561,16242262243),(562,1909594969401573435),(565,302093036955874368268963987478),(571,73148535509387695120548041),(572,133605360787520),(575,8117382630286755537036),(577,66498963705999737104826516),(578,15435948096),(581,15436013632),(583,113813010899089),(586,111226488629847895019356207),(587,8966113033551817031834),(588,8634058124475004092475),(591,15938531878469265743934),(592,37781108803954885181751310),(593,15638003880),(597,15975425339125202829350),(598,4501469454986541129742),(600,4243246565901516333082),(601,114856586921469712085499963),(603,37783396492997436956704830),(604,66498742205441671552999569),(606,1508772953298157630),(614,1094492921246458006),(615,1040432681274720431),(618,13872987473606244515896),(619,8966104026902922125513),(620,4462667441651053929332178511077516),(621,15906472108),(632,133601266884638),(640,86871620124737),(641,104576584812092059776671775),(644,113811198918825),(646,37783285817038243526852668),(647,309521886412797395996427124798),(648,11142315338119512449038),(650,1031424380426772503),(654,1040449725382910157),(662,959382729375531144),(663,128655343706179),(672,16242262139),(673,517290344743235864994702917160069933506608),(684,100066161795102),(687,1040455770481967273),(688,856691383370994500845236084767),(691,109416162059945487457017935),(692,302093943945603184142896840760),(693,856725237389638830773229846554),(694,1562816148826603582),(699,7600878300365559554063),(700,64987142330670503045570704),(701,100617193595030),(703,8377236869248049215002203036278863),(705,990878240020267153),(707,68916852234211894783967389),(708,1032478868949518499880911724575),(709,1751936541212688390),(710,931000428606936423729193222174),(711,711647910324215838),(712,14315123789751604543522),(713,15089887040847405711394),(714,9003042556544374202491),(715,916113412504594915006008279090),(716,3514655),(717,3547451),(718,8486322008206566809616),(719,8523219982912391200817),(720,15772278959),(721,13892837533),(724,100065759207481),(725,968376736504209567),(726,117659825176744),(727,8523219982912189767697),(728,113811198918822),(729,10201014327),(730,86871082672158),(731,8523233530552564129959),(732,3514715),(733,3186987),(734,127558851551271),(735,302093036955842829875822116878),(736,309519164374091654748703113254),(737,12214329398),(739,113260302106702),(741,3547439),(742,108207346902780901425987648),(743,17780452848009533727295386665674227718),(744,8523413685532976595112),(745,13893157023),(746,113812742430862),(747,927828392173494287),(749,3547447),(750,3383611),(751,450647957474987960718894530614),(752,13825335343),(754,1860051525008474171),(755,102265050898493),(756,117270416639030957860732957),(758,10604380272),(761,3547457),(762,819734301381173264),(763,927820692370874383),(764,1873584314592968814),(766,3187043),(767,14942313105852063088706),(768,15052993570294320398402),(769,123616834470152191827386402),(770,119856968982552),(771,119857371635742),(772,1026942225773895887),(773,15790962431128685568062),(774,3023183),(777,3481935),(778,3514703),(779,14631256187),(780,8633724794875492786192),(781,100066028085276),(782,119857371906138),(783,65289816507438526236926102),(785,15680241429891399876656),(786,13356005721448725102666),(787,3416411),(788,711652313672458256),(790,120410617757883),(792,1044962122311065775),(793,13577348635934796931113),(794,11437526296992653131814),(795,125908712636539),(796,13356496618756112220227),(797,133056746512539),(798,16241320039),(800,133605831114962),(802,129207784562863),(803,8966176092744169717970),(806,3383659),(807,102264782938136),(808,12323069116463136194630),(809,3481963),(811,133051108515864),(812,8117526745474831425676),(813,65289373785582406273777808),(817,125904282460191),(818,15503843527),(819,129207784399018),(821,86871888592961),(822,3449203),(823,1062978719843836079),(826,1094503916833038551),(828,128656685785152),(829,129207784677578),(830,639039),(831,777500098112278747835133288474),(832,12549873719),(833,133606435160283),(834,8560329705972183711912),(838,711652308370792478),(842,2535581007851665260734022372622370),(845,129207382007965),(851,936860334735630478),(858,936835043887792264),(860,309519165923766794971811274812),(944,8966176092744169619654),(945,134706080940236),(946,10671595662),(948,6863008519275973943350),(967,767579650770084912868771586086),(1017,6715425585332478287929),(1039,16242229367),(1052,1094495120471548102),(1053,95667176218673),(1054,15436726383),(1059,108203325463028289376108614),(1062,3383655),(1065,15839617250),(1068,3449209),(1069,7969952807728763314312),(1071,1094503917638443206),(1072,1026940026482163865),(1073,3383599),(1078,126454441369630),(1080,118208171548814),(1081,3481959),(1086,1040456873416392902),(1087,12617998514),(1088,1094495670428688586),(1089,8523422700980246069390),(1094,1058448728514674830),(1097,1094477526137757846),(1098,3023151),(1101,12215107647),(1102,102266795728959),(1103,972878136168620182),(1104,7969822195093903450262),(1105,93698355485970993640685590),(1106,15436529783),(1107,127005875372207),(1109,12483739711),(1113,968374535870169230),(1114,1089973376687325334),(1119,118211527385238),(1122,2454463750954141699482737642504240),(1124,11812593830),(1126,118208171557017),(1127,12215115830),(1128,1058470170870636714),(1130,125358889951436),(1131,1026919682966642856),(1134,3449143),(1136,1058432781971808286),(1138,16241868923),(1139,3416379),(1141,86322065391674),(1143,1040450275608510671),(1144,126456051982451),(1145,95667175825457),(1146,1040449725382910154),(1149,3481903),(1153,129207784399023),(1154,3568289393221541573823341087926548426066985008),(1155,6369280803736156874078517545369659),(1158,8966176086145354850458),(1161,1040432131183337622),(1162,3416445),(1163,13893066911),(1164,14020088509752073224252),(1165,98967590600828),(1166,100066162303006),(1167,113260301770782),(1170,11745353878),(1171,11745353882),(1172,101716571013289),(1174,16309330098),(1175,120960977600719),(1177,87420771614784),(1180,119858982215770),(1181,16241320000),(1182,12214788160),(1185,14429905055),(1186,1094504467595583658),(1187,3383631),(1188,1094503917571162290),(1189,2744607),(1193,13960339654),(1194,133605831123122),(1195,102265185591326),(1200,1044962120432017583),(1201,1040432130981970062),(1203,7047274560),(1204,103366643802266),(1215,3481969),(1217,10671472667),(1218,129206173802669),(1222,117112015798416),(1227,12416630957),(1230,15704998011),(1231,103366643761203),(1234,12214829175),(1236,128653464657950),(1242,3416435),(1243,127008761389254),(1247,10671538203),(1248,7600896314764337471503),(1249,10670530575),(1250,886400735498758529246915125295),(1254,15772434587),(1257,916112505662629218849355423799),(1258,102266796171322),(1259,14698143889),(1262,103915594293390),(1264,1062960574143217728),(1265,981886983549706264),(1266,3416427),(1267,7986872375),(1268,309519165923712734181814820878),(1269,12322906976431257542726),(1270,14020088508102268911676),(1275,121510666354899),(1278,702630265642000443),(1279,1094495120404332698),(1280,118211393167510),(1281,13577366650333239574576),(1282,3449191),(1283,118209782210714),(1284,129206576603281),(1286,1040449725315760270),(1289,13960339611),(1290,1035927980054863896),(1292,911161652162949919973512290352),(1293,129207314825421),(1294,125359158419656),(1297,111225787599531549674766416),(1300,1094495120403980442),(1303,14765744338),(1304,1058470171944542412),(1306,10671571089),(1310,14497235094),(1311,1094477526070542490),(1314,1094495120471548054),(1317,765691111020175409),(1321,133605830852786),(1322,8412701704141611344079),(1324,7674741834561635860620),(1326,12765628834750780792858),(1329,109963579097225),(1330,511845826872498372792515987967441006690352),(1332,1099011914909311159),(1334,810742502202146832),(1335,134156727762995),(1340,73450766716523544792621120),(1342,118209782210702),(1347,14765719633),(1350,810743601982406719),(1353,123617277192009961460531234),(1354,13208413754460270772294),(1357,8486475169637500305608),(1358,599233709697994210938191503560),(1363,10671595665),(1369,118210788794518),(1370,1094495670428688589),(1375,7986897008),(1376,1040450275608486038),(1378,8006855317920656318642),(1379,972895731106177177),(1382,1094503917571113162),(1383,130306826453197),(1388,1094503916765896861),(1391,8929206035155875692742),(1392,8412683683694915084441),(1393,1094504467595583690),(1394,972895730301067417),(1395,120960977199258),(1401,129207382007995),(1404,16443408573),(1405,1089973926376063130),(1406,133603280773303),(1407,1040455771018895529),(1408,129205234262173),(1409,96718677800186443045756969),(1411,810742502201974899),(1413,284378989985809742634159955213967892797199856072884258),(1419,1044962122311327951),(1422,127008023118031),(1425,8929206035155875651785),(1427,1058448728716075162),(1428,12282224791),(1429,14020088512500852293692),(1435,1058460275534569670),(1436,118211460325577),(1437,118209782210705),(1438,133605830336563),(1439,13577312602188096602159),(1441,1094503917571096746),(1442,2535600816102142132265419658395682),(1443,119309226336310),(1446,125359158263965),(1447,819754099772031030),(1448,1058449279075868826),(1450,100066162507830),(1452,119861331804371),(1453,100066161770521),(1454,1035927981598785678),(1455,12214255646),(1457,11437499272096421175318),(1464,111228886706580777876676712),(1467,1094498968359354550),(1470,1035946125889749142),(1471,1094498968963571890),(1472,1040432681274695830),(1473,1099011915513651410),(1474,128104850071694),(1475,1040455772025569454),(1476,13577348635934797389872),(1477,7707895048851962056212470370631696),(1479,8523422700980582056135),(1480,8523413693780991590574),(1487,1089973374606598168),(1488,125908511481958),(1493,846779545692618803),(1497,13577312602188029493265),(1498,10671538191),(1499,986391134678106271),(1503,100615985512601),(1506,1094503916765896891),(1508,810742502202261534),(1510,98967590600768),(1511,12550848575),(1512,1094503917571063974),(1513,1094503917638443174),(1517,12550660238),(1518,12550791327),(1519,118210050842783),(1522,12617998495),(1526,684613671666475032),(1527,819754099772031039),(1528,100066027626524),(1529,1058470170803527855),(1530,121510666248348),(1532,7969961829223346978968),(1534,102816149790865),(1535,125358554357905),(1540,111225640025577860217970735),(1541,299616250072389050440062844942),(1543,601709891971126388097375912136),(1546,990912328639144093),(1548,15638143161),(1549,6863017556719449718934),(1550,1094498966547349654),(1555,7969822201690302128264),(1556,8929260079450915717270),(1558,128658296397888),(1560,73450914556265487358607560),(1564,1925349),(1565,11812593819),(1566,127008760987814),(1567,1040418382992457758),(1569,11745353885),(1570,16309248211),(1577,8707628864760642625600),(1585,1026942225639727261),(1586,16242221173),(1587,1089970077414260853),(1588,124806650757288),(1592,981870489063325789),(1593,111613048217770),(1594,113643491687329515422146616),(1595,1099011914909573335),(1609,8375664084311025746090),(1611,133605361377451),(1624,1035926881885814886),(1636,109412398870107956040917039),(1639,1099011913835569335),(1640,1067467472507117710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f9412582db0ddd 0x1c0c15382d50bb6 0xb1438786fb0de2 0x4220a8c87f040a) (w 0x5442aa8553042e 0x4dc37a861b081e 0x1c442f382ad0556 0x4de002829f09c2)) (q (w 0x79c16a81490955 0x81401580230212 0x179c0d3887f0536 0x2fc437a829f0e1e) (w 0x1409b86f30c36 0x24410d415189c2 0x4dc37981510bce 0x2bea002c705000a))) (q (q (w 0x1437c40918a26 0x1c441ae8108800b 0xe8c1304109800a 0x54650686fe826f) (w 0x1bf4028805b04c1 0x7c437c4167800a 0x1c1a0c8c70f002e 0xe341c9819102a2)) (q (w 0x124c299831e82a3 0x1bfc18787070b42 0xe441c981510de6 0x1c3c3888167071a) (w 0x42400286fd0cfa 0x59e1c2871082a3 0x1be460484cb0e21 0xb640a481e70012)))) (q (q (q (w 0x59c1c9838f05fe 0xb0c1be865d10e6 0x1c3c38384930a66 0x2c7437f416789ba) (w 0xd3c38481670726 0x4240a8802d004e 0x646002867d0dfa 0x1be420580530e21)) (q (w 0x9c016867d0322 0x1bf40a8834f0e12 0x6fc58e4191800a 0x64430d86ff1166) (w 0x9c1a7870902ce 0x4240a8802b005a 0x1c2c002867d0dfa 0x12240c48c3c800b))) (q (q (w 0xcc40c584a28213 0xb8c27a856e82a3 0x626113826882cf 0x144413280470341) (w 0xf1c0cb418b832a 0x164409c85fd008e 0x33240c581eb03da 0x37c5144047832a)) (q (w 0x62e005853901de 0x6465c383e716ed 0x229429c835b01dd 0x27344934197848a) (w 0x11740cb81170322 0x2c29c80ef114a 0x65c5ed40ef848a 0x2e1415e40ef81de))))) (q (q (q (q (w 0x45e58b8b910592 0x20bc4d284cb0701 0x24e441487e10676 0x14d43cf82450c36) (w 0x45c3b2811501ba 0x9140c588a50016 0x18944d2411781de 0x26920c8c33b048a)) (q (w 0x19542dc8a5d18e2 0xac50687e10322 0x20bc08a80bd01a2 0x2294005811708a6) (w 0x20a4122818b1272 0x102208bc53501de 0xe640f981c5094e 0x13402c86c50012))) (q (q (w 0x45a0c8c03d0b02 0x6442064197809a 0x132c0cb86c50732 0x1f8419d89a5105e) (w 0x20a408b803d00b6 0x1cc40c5893901de 0x91429a85750afa 0x45e2248a9a81df)) (q (w 0x2a0c5c2451149 0x6465e782130b56 0x64444e89430015 0x1d620c8c1110426) (w 0xb1411882131286 0x11744e641918322 0x6663068bb2832f 0x36c60a83471539)))) (q (q (q (w 0x70464940db87fa 0x5940f084cf052e 0x141c29087b68343 0x1e942708371136a) (w 0x114c0d082050b62 0x59408885511206 0x24ec3dc81a90f66 0x27320f3c21d0072)) (q (w 0x6a40f38b270342 0x7841ab82028343 0x13c267892902ca 0x79e0d58963004e) (w 0x235c5e681c31289 0x2f4c10c88a7030a 0x70e0f381650f5a 0x25c02781210da9))) (q (q (w 0x59402c88b50e36 0x6ac4b181a10386 0x30f20d0c7530f4e 0x68423181650402) (w 0xa4c4b441c38ea6 0x70e3a981c3051e 0x118c0e18109099d 0x70e3a981650342)) (q (w 0x684231855f1879 0x70e3a981650386 0x1d4a0ccc1990521 0x229c3a941e780ba) (w 0x1ea441c87a683d7 0x197417f8947052a 0x124460c8bb30332 0x66635787b30732)))))) (q (q (q (q (q (w 0x251c32e8a030f71 0x258417f829103db 0x19e43d881e90332 0xe643a981c30342) (w 0x1abc0f387a50f66 0x7b40b0419983d6 0xe640d086790f62 0x4443d985af0f4a)) (q (w 0x1abc0f388a703ba 0x24c3d441618ea6 0x12840e286f914f2 0x1ecc3d887b90996) (w 0x9c0b08bcd0f12 0x81410c808b0046 0x133c5c084110b5e 0x1c6c3d983990332))) (q (q (w 0x4440f387a500b2 0x70c0d0875302ca 0x34c3d440938d5e 0xa4430789e5062a) (w 0xc3c3d340d385fe 0xa401680d30f4a 0x2bfc0c2845312c2 0x6843d887b30406)) (q (w 0x6ec0c686af0386 0x59404981e512c6 0x28343d340938ea6 0x10c3d240d3805a) (w 0x6660c0824882c3 0x258438d830f02c1 0x7942bd81850132 0x1c6a0b0c165007a)))) (q (q (q (w 0x34c04c87a50086 0x5845e682191226 0x258c0f281bb0f4e 0x5943578093007a) (w 0x120a049c1c30ea6 0xb464b8a0d092e 0x2bf402789630052 0x664489837b0132)) (q (w 0x86426781650476 0x7ec0fe8bcd0386 0x23243d380930ea6 0x1c6a049c75302ca) (w 0x33408640d38242 0x31c37c40018002 0x3a40738b2a8243 0x156c5f683f081d3))) (q (q (w 0x21cc42341618dd6 0x1554320837d08a6 0x58401c86ed0a66 0x1b8c50d84930dba) (w 0x2cdc47a82ff07c2 0x1b8446a83f30686 0x1b6433e86eb07f2 0x23541a286d882c3)) (q (w 0xf8432041658dc2 0xfac0b2838907f2 0x117c1fc86e10db2 0xdf443981b482cb) (w 0x1b8436c83eb0cfa 0x666375853307f2 0x7a40e681e10011 0x6cc0a4831902b2))))) (q (q (q (q (w 0x11f454a84af031a 0x21cc329800d06c6 0x149429183350cba 0xfc40cc82c306fa) (w 0x150422a86e70926 0x139429981650072 0x1bac1f986df0dc6 0x1b8433e88d506a6)) (q (w 0xfac46a851d0dca 0x361fc86e10db2 0x1b8c37384df02c1 0xfac006834311ea) (w 0xfe437088d50db2 0x56630282d4801b 0xfc20b0c1250d41 0x1bb432b85210322))) (q (q (w 0x333a0b2c6eb0072 0x14620ccc89307c6 0xa8c1448205158a 0x1b2c0cc86d3019a) (w 0x147c13385a91286 0x5641f883790b36 0x1b5437686050322 0xfcc0b28c0f0dba)) (q (w 0x13ac1b986e107fa 0x1bac3718533001a 0x17f401f41598dce 0x6e45a28591075a) (w 0x1b5201fc5210a62 0x12dc21486011526 0x1b5c366822b007e 0x14c4199866d0dbe)))) (q (q (q (w 0x62201fc49b02ee 0x10a42698b450bfe 0x1b3401f89190ade 0x1a1c29086df0dae) (w 0x14c4199866d0586 0x26da01fc49b02ee 0xeac1f0850508a6 0x152401f86dd1436)) (q (w 0xb0c19986770cda 0x195c2988521054a 0x23541a983f30072 0x56423a84a50dc2) (w 0x3437384e10dd6 0x1d841f0864682cb 0xfe41fe86e102ca 0x84a0acc6ed02b2))) (q (q (w 0x59616086d303be 0xeec483415982b2 0xbfc30989ea82ef 0x139c1cc887d06fa) (w 0x62432985668313 0xd9a0c4c4e706fa 0x6240fc819d05de 0x132c2a984e70732)) (q (w 0x15bc170819c8313 0x14f431141998a7e 0x67422d856f0be2 0x14d436881990b3e) (w 0xa8c37284cb0aa6 0x4d40e441998da6 0x17cc32981931606 0xb541be816d0a1a))))))) (q (q (q (q (q (q (w 0x1bac36982a30332 0x132c2a9847509ce 0x194452c41358dca 0x72422989b705fe) (w 0xcec27386130ca6 0x31a41f0816282db 0xadc15a8a690a32 0x1b4410e8afd15f2)) (q (w 0xdf429885350072 0x139c375803b02da 0x58e37685530dce 0x1a1c1d5857f0071) (w 0xabc06286b9096e 0x31626584e7085a 0xa7c0218be50d95 0xe640fc8189038a))) (q (q (w 0x31436481630d42 0x23541fe833b026a 0x3437583f90dc2 0x132c36a844f02ca) (w 0x56437286ed0dce 0x30541dd80da818b 0x14c4290850c81b7 0xa8c55a8039026b)) (q (w 0x1b8446a80db0da6 0x1b5422581650dd6 0x56437286ed0dce 0x66206dc0c50dba) (w 0x14d428f86d1199e 0x279434383710ade 0x190422984af0c9a 0xe444083bb066a)))) (q (q (q (w 0x36c00282af026a 0x154c26580c50dba 0x112c36a86ed0dce 0x139c37583f902ca) (w 0x31600681590dca 0x18045c486030da9 0xe5c32e822d0a52 0xe14161856907e2)) (q (w 0x1b5c36685530996 0x23541a983f30dbe 0x3437284e70dc2 0x1bac249853302b2) (w 0x1b9c37680c50dc6 0x12f44f5400d82ca 0x237445140c589ce 0x36e0eb85c5053a))) (q (q (w 0x1b443718a1502a6 0x27fc5a183d282b3 0x2d0c372416395f6 0x8f41668afb0952) (w 0x172c30a865d03aa 0x58c16a83750586 0x1b441cc815901de 0x9404580990db2)) (q (w 0x44c01e802700b6 0x138c0808165022a 0x1b545ee86cf03e2 0x37451a86a10dce) (w 0x4c21a834082b3 0xec436c416d846a 0x138437286e30012 0x62626e84df09c6))))) (q (q (q (q (w 0xe407782dd0dd9 0x1b7436482a10962 0x45405e80df01a2 0x1b4c08086d50da2) (w 0x1b9c0b2818902b2 0x27fc4f1419394fa 0x6dc34d4199973e 0x4ac47d86c903de)) (q (w 0x27fc01c853906fa 0x5940c486d50dc2 0x12b437186a10dce 0x75c2de82908257) (w 0xb1c47d86130922 0x2d0c01c853906fa 0x4ac36e83d90dca 0x1b440cc84ad0dc6))) (q (q (w 0x1b3c4798399140e 0x8c01286a10db2 0x9c026805b00b2 0x1b9c0c48193007a) (w 0x56436986d502ca 0x152c17084fc8257 0x59c01f843282b3 0xf0c0ac84930936)) (q (w 0x47c228839317fe 0x1a1c213856f09a2 0x25fc35085eb0cee 0x119409285e5082e) (w 0x14c409a85210312 0x2e7c37686eb0546 0x1b8436f86d70072 0x1b540b286e7001a)))) (q (q (q (w 0xfe369812b0d96 0xfa40a4851304bd 0x2a5424982ff08fa 0x251426084570dc6) (w 0x1fc2c9818d0c7e 0x1b9427f86df0d9a 0x150c26484d304ce 0xb8410485b304e6)) (q (w 0x25fc36a82a30dd6 0x2203fc46510e6 0x41e0f481f1020e 0xfc372807f08b6) (w 0x2c0c2fc891511ce 0x59432782d50be6 0x1a8437686eb0da6 0x3436a86cb024a))) (q (q (w 0x106203fc6e70256 0x2ffc06683b714de 0x109c0bb84510dba 0x1fc28689ed0a3e) (w 0x1b9c2fc88e7122a 0x193c370803f02ca 0x49435086ed0546 0x1b4c095800d0d96)) (q (w 0xedc33f407f8daa 0x114436e8bff019a 0x15bc213851f02ee 0xfc37384cb13da) (w 0x1bb4151864f0dc2 0x3436581250d42 0x5de36a86d30256 0x3342b78b3d0511)))))) (q (q (q (q (q (w 0x2b6442986dd0992 0x193c0bb86e508ba 0x1b8c36986ed0546 0x1b5436586eb0a66) (w 0x5de01f812b0236 0x1b3c26481f11209 0x1b9c22e82d710a6 0x1b4429986e30daa)) (q (w 0x11420c9c6eb0a6a 0x15bc213853d16e2 0x64c37284cb13da 0x178c2ee897f0bd6) (w 0x193c0b286e702ee 0x1fc36986ed0546 0xfc00686d50dd6 0x132c2cf819c82ef))) (q (q (w 0x1a442f981930dca 0x14d437186d102ee 0x594373807f0a66 0xa8c375864f007e) (w 0x62436a86d30dda 0x46a01fc1650dce 0x1fe09586e1036e 0x1b8c26f84170dd5)) (q (w 0x109c0b286e700fe 0x26a03fc0390dda 0x4c1b98a010282 0x4ac3708439169a) (w 0x4ac08d409b807e 0x1fe03f809b8136 0xcda0bbc4550391 0x5340aa81390196)))) (q (q (q (w 0x1b3c0f8804b03ae 0x27940bb86e51206 0xb542fc85b90b96 0x1b6441e863d0c16) (w 0x6dc59186e308c2 0x181418b809b0072 0x1b2421c8b4d0dba 0x1fc15782ad0556)) (q (w 0x1b7c36b86cd0dda 0x594373800d0dc2 0xfc09586cb0daa 0x19d4372407f884e) (w 0x1bb42a986570c0a 0x7c45fe80088137 0x159c16b40cb83d2 0x1b44371864d0012))) (q (q (w 0x14d4299865d0096 0x32c0298a03038a 0x1b640d186dd0676 0x1b540b286e10746) (w 0x1fc01f812b0d96 0x1bb437384cb0dd6 0x32e006807f08a2 0x2d1414f827302cd)) (q (w 0x1b2427d84fd1602 0x47c2f9865d0d0e 0x14c4290849f0586 0x45a09cc6d70d9a) (w 0xe410e83b71292 0x62457986dd0272 0xf0c04d86ed0dce 0x13ec16584fc8273))))) (q (q (q (q (w 0xb0c2f9865d05c6 0x1b44104853505aa 0x1b5436b86cd0272 0x26c37686e70312) (w 0x2ffc08383c30dd6 0x32c37284510746 0x594373800d0dc2 0xfc09586cb0daa)) (q (w 0x3403f8a8700fe 0x1b5409586cb02c2 0xfe5e88038801b 0x1fe27481950191) (w 0x83c103820d008d 0xdf403f85cb0ca6 0x1f82023c4e905aa 0xf6203fc6c50086))) (q (q (w 0x494362409b8096 0x1cc409287b68193 0x4d43d940cb8d8a 0x1a9a083c7b90f62) (w 0x15c24783a3015a 0x1dba02bc25b04c2 0x4e625887a700aa 0x1e920a6c27b1279)) (q (w 0x138c270800900ae 0x5b202bc11b0426 0x28bc3d7803d06de 0x22c17f8a95021a) (w 0x291441c83bb08a6 0x8140c6861d16fe 0x4bc16e8a050b32 0x15c19983750832)))) (q (q (q (w 0x84c1ff87b70f66 0x155c38d80bf0506 0x46c12d87b90552 0x4e20aac00b0df2) (w 0x2fc01c87b300ae 0x1be43dc82a90e36 0x2fc0a68154817f 0xffc0df8450817f)) (q (w 0x4e6390891d03b6 0x4e40aac11f0009 0x150a09cc14d0236 0xb8c13982750d2a) (w 0x126c50c8548829b 0x17a42c583af0c02 0x63c1378007039e 0x21fc102825104aa))) (q (q (w 0xfb43b7808b0b7e 0x46c00583ff00aa 0x1e243d587a30e76 0xccc46e8859017e) (w 0x39c14f82c30cba 0x189c20283ab0566 0x15c09c821306e2 0x1e0988005023e)) (q (w 0x147c4b38b830f5d 0xce420984f70f62 0xeac003835509a2 0x1974098840503b2) (w 0x84c1b886270586 0x39c08f80570272 0x325c6394007800a 0x58600583bb0c5a)))))))) (q (q (q (q (q (q (q (w 0x1e2412180070c3a 0x1408f87b3017e 0x5843c44007853e 0x586002811f017e) (w 0x73c34a831d09f9 0x151c2a2817504de 0x21fc102825104aa 0xfb43b7808b021a)) (q (w 0xeac1e2800b00aa 0xfcc0b0861d080a 0xa7c15880e7000e 0x1e8c39d81310486) (w 0x237405f87890f56 0xb0c343865d0666 0xdd42cc83710c4e 0x47c3d980570272))) (q (q (w 0xf22003c213000a 0x187406081d9066a 0x189c05f8789178a 0x13244f687b106e2) (w 0xb0c34380070ae6 0x1408f87b300ae 0x1e9c09881390426 0x1082003c005023e)) (q (w 0x10b430e8c4501c6 0x1e240988007084e 0x1e002811f017e 0x7c1a8890d0539) (w 0x28740088073003a 0x187423c8af3089a 0x1c2a985550f62 0x47c09880bf0f12)))) (q (q (q (w 0x1408d826104b6 0x15e191811a800f 0x30630086030299 0x3041c9849b09ed) (w 0x27b4213843108a2 0x14ac2f5865d0d0e 0x26a428682c30a52 0x1c74392872b019e)) (q (w 0x1ccc157872d0e26 0xc5c50e868281cf 0xe4c2958158821b 0x10c421784510182) (w 0x1a1c0868b0b084e 0xb0c42c85eb0cba 0x1c4c38e87250666 0x3f43948493055e))) (q (q (w 0x16342b28c088183 0x17bc2f8885912fe 0xb4c00481f105c6 0x1ca406089570112) (w 0x84c02b80e701fa 0x13c409c826104b6 0x1c6c15787310e5a 0x15e00280070e66)) (q (w 0xb8c1cb81410889 0x2424d81f1058e 0x17ac34380891616 0x10b416e82c30e32) (w 0xabc02b861d0c0e 0x13c439687310e66 0x1c9438e87130e36 0x9841098005000e))))) (q (q (q (q (w 0xac32c40078272 0x1c6202bc02117fe 0x22638d873308b6 0x1e2205fc0bf0f11) (w 0x49436540c18932 0x1eca073c629025a 0xa8c14540fd8b9a 0x24bc52a841e821b)) (q (w 0x182459c4139869a 0x11aa09cc139143a 0xdfc29c820f03a2 0x251401c4141859e) (w 0x5861dd8038829b 0xe20b2c2190071 0x146401c41678a2e 0x5d622e803882db))) (q (q (w 0xe20bbc4ff08c5 0x13fc1e041898a26 0x64e1db8038831f 0x24ea0ccc21d0071) (w 0x13fc31d419d89fe 0x68e27f84608343 0x2b7a0d9c6470071 0x217c01c41b589fe)) (q (w 0x6ee4aa80388373 0xda20e1cae30071 0x20e401c41c589fe 0x7363b080388393) (w 0xe20e7c4d70071 0x13fc45a41d1846e 0x776566803883b7 0xe20efca530071)))) (q (q (q (w 0x31dc01c41e19862 0x79e27f8c6483cb 0xe20f5c4ff18cd 0x333c01c41ed94d2) (w 0x7ce5bb803883df 0xe20facc970071 0x307401c41f79686 0x7f627f881e83f7)) (q (w 0x2392100cb830071 0x13fc614420389fe 0x4e0098038840f 0xe2106c4ff0441) (w 0x2f4c01c4217947e 0x61e27f81868433 0x2bea08ec11d0071 0x13fc215421b89fe))) (q (q (w 0x88627f8540843b 0xe2113c92d0071 0x125c01c422b8cea 0x8c627f8476845b) (w 0xe20cfc4ff033d 0xcbc01c415f82be 0x65e0cb8038846b 0xe211bc2470071)) (q (w 0x13fc0db423b899a 0x1e0038038836f 0xa2a01cc5f50d5d 0x31c21682a9035e) (w 0x6ac5ae40c78aae 0x55c2e741ab80b2 0xa1c29381730186 0x11545b184b104aa)))))) (q (q (q (q (q (w 0x1ea40e8820f030e 0x1e8c3d582a9018e 0x117c3d887af0e76 0xdd42dc82c30d0e) (w 0xdc4473837d10e6 0x22ac616833311ba 0x310c37c87890aae 0x2f740c589250116)) (q (w 0x12c40cb40c38356 0x1e943d9849909c2 0x1be405e8a0d0552 0x310c493802b01be) (w 0x1ee43c480c300b2 0x4a400240c397ba 0x310c04a812b018f 0x13a4004412b924a))) (q (q (w 0xc8c10441578b0a 0x226c5a383f3054a 0x5ce46787870f0a 0x2d7a0c3c0950015) (w 0x62e37a876f023e 0xc40c541978d6a 0x2ffc227885a835f 0x62c3bd81970413)) (q (w 0x1dec104818a832f 0x3dc0b9822c8413 0x14401380230142 0x2ec059804d0062) (w 0x105a05dc1970316 0x3cc116829b0ed2 0x1dbc2288785084e 0x8c027874f09de)))) (q (q (q (w 0x2ac0508025004e 0x13410487870b86 0x62c05d80510ee6 0xc8c05c40ab832e) (w 0x8e45a740ab8156 0x265c03d80ff0302 0x62c3bd8bff087a 0x100c05580b105ee)) (q (w 0xec20140b18ef6 0x2c60c5877b0162 0x3c405dcbff08a1 0x35c15c40f1810a) (w 0x265c07b80ff0472 0xae2079c18b0876 0x6bc07941978382 0x177a079c0ab0152))) (q (q (w 0x8b4277829f084e 0x1dcc07a80f70e9e 0x9c011804f0142 0x1e1c2e1804d00a2) (w 0x2ac0d780a90316 0x2a45ff80728153 0x2a60d7877b01e6 0x2ffc13f818100f5)) (q (w 0xaec0d780ab0ef6 0x2c405480b5010a 0x8c26c40a98316 0x1a40328b4d08a2) (w 0x440c5877b00d6 0x8e413f40658152 0x15dc4f4877e80d3 0xac3a7840b0986))))) (q (q (q (q (w 0xe940e38c3b0052 0x170c03b83930746 0x1e04467818b0f0e 0x3645ac406b8ede) (w 0xffc120823302da 0x7042288b4f02e6 0x111c3b6806b00de 0x2d34032800f01da)) (q (w 0x1dec0c580a90022 0x21405780ba80cb 0xf72035c011169a 0x445a6803b00da) (w 0x3fc03280f680db 0x1dec5a6806b00da 0x19605480110316 0x19603288cf16a9))) (q (q (w 0xec20180f10169 0x1b444678b5a80d7 0x10e400940a980ca 0x2be48186848157) (w 0x1ea2058c1751205 0x2e3c5c340bb8242 0x138c0a085be81db 0x3ce22186e081e3)) (q (w 0x4865e683b914d9 0x1e9a078c53901e1 0x12a44f0414197be 0x75427d823d0992) (w 0xdd42e5865d0c2a 0x13bc08882d50586 0x1abc1cc8753065a 0x86c0fb823682db)))) (q (q (q (w 0x5b20b9c025004e 0x374080817301de 0x9402681410ede 0xf44998059004e) (w 0x6241b6823682db 0x22c14e821b16fa 0x54c25687a701b6 0x1dbc0b687af0a76)) (q (w 0x1abc19683990282 0x3740268027004a 0x24cc3a9837309de 0x16601e811100b2) (w 0x1ee2088c1070f6d 0x16b20a0c5e713fa 0x5b60a2813f0286 0x84c3ca85ab0b59))) (q (q (w 0x4fc1608bef151a 0x5b20b9c143028a 0x2a9c53641819286 0x4fc0a280f3025a) (w 0x20620c4c6e10286 0x7c4407418b8546 0xefc429880c835f 0x1e54025818b019a)) (q (w 0x14c458b81ed0fae 0x11b40a288170b5a 0x11bc0a18473027e 0x240d787f908e2) (w 0x2f34237846d0c62 0x4fc0c08bc902e6 0x7061ac81450286 0x11b420c820502cd))))))) (q (q (q (q (q (q (w 0x203a104c0cd08e6 0x826104820f89be 0x246c40781351019 0x824097818d0982) (w 0x1e5431b818b019a 0x5cc5e6847108da 0x7040c08bc90ff2 0x50c658820f102e)) (q (w 0x98a104c145027e 0xfb41ff81690502 0x198a0b4c13f028a 0x19bc0c78169012e) (w 0x2f245e6847105f6 0x51409f81430302 0x11cc10481ed02da 0x9dc370416988da))) (q (q (w 0x6d41f983ff0a9e 0x203422a8a9505fe 0x2f3417d849302d2 0x281442c816d102e) (w 0x8240f6821d0666 0x32c4107846d08e6 0x7040a2813f0286 0x16520b4c80f02e6)) (q (w 0x75a104c47308da 0x11bc236804b060e 0x1f5c58b85ac8097 0x8241be88fb0096) (w 0x240d7880f09c6 0x2f240e081690c62 0x2f34237846d0302 0x5cc0a18145027e)))) (q (q (q (w 0x4fc0a287f28097 0xffc2d641698286 0x6060a1813f028a 0x1f5c61c84e71019) (w 0xfb20e0c20f1742 0x8140c08167031e 0x94c127808b0a2a 0x11b40e082d50bb6)) (q (w 0x5a40b982fb08e6 0x1dec40b8535179a 0x4fc48d85550096 0x16b43fc81450286) (w 0x6060a18145027e 0x7063fc85551031 0x23c18e862107ed 0x19bc046880d1446))) (q (q (w 0x89c102821f054e 0x31d400481e70796 0x32c41bc81530926 0x11b40a284891236) (w 0x11c42378143027e 0x21640a487c30e8a 0x14d41be897f0666 0x5cc407877b102e)) (q (w 0x51409f8bcd02d2 0x7040c0804b0286 0x83c2448808811b 0x524046846f08da) (w 0xffc563408d8302 0x2345538726811f 0x4fc17a85788303 0x2f340c086bb070e))))) (q (q (q (q (w 0x51409f827f0286 0x5b404687270096 0xffc04a861e8303 0xbec0b6818101e6) (w 0x4fc13f8143179a 0x234393804b028a 0x23621c8c148097 0x1b840c481231791)) (q (w 0x3ce0a1813f028a 0x94c228810504b1 0x96c0a482ff0872 0x1f5c24484871792) (w 0x11bc4048ba10256 0x5a415283f30ef6 0x11cc0f28173179a 0x12c48d881708da))) (q (q (w 0x4ae0a28143027e 0x5a40958c75101d 0xccc46e8859179a 0x7ac0b9837d0c26) (w 0x514236847303ca 0x205c09f804b0286 0x2a1c0ac412b82da 0x203c370849307fe)) (q (w 0x2f2412d81230872 0x4ac3188cb11286 0x5b40f281eb102e 0xccc1be885912fe) (w 0x2f34237847308da 0x5cc0a18145027e 0x1143bd412b8096 0x11b409583590c62)))) (q (q (q (w 0x414129404588de 0xcfc6588153095a 0x62c3ca8be51792 0xccc03388dd053e) (w 0x1dec0b488170a6a 0x5cc0228009035e 0x50c0a2813f179a 0x96c4eb8120808b)) (q (w 0x12c0a1813f028a 0xae409a81ec820b 0x29b401880fb053e 0x2efc40b8bc9024a) (w 0x36434d80f3101a 0x5cc5e6847308da 0x5140a1813f1236 0x203c02581050872))) (q (q (w 0x28c44064045808a 0x203c27084dd0fae 0x3ce02582f908da 0x11458381e50b59) (w 0x11cc236804b01e6 0x1160a18145027e 0x8c00d80f704c1 0x8401580f68097)) (q (w 0x4161f3800a81e7 0x1e22090c3a308a1 0xe42095c1410bce 0xf54025826101e6) (w 0x254c1d183eb089a 0x4fe022800b07ce 0x4fa0a0c3e70ba5 0x50404f41439652)))))) (q (q (q (q (q (w 0x4fc0c3813f0286 0x462030c061013f 0x63c0094119803e 0x23c40ff8210827f) (w 0x114004817701da 0x50602282fc81db 0xfaa0a1c04510c1 0x11446a4145808a)) (q (w 0x5a6022840282b3 0x51a0b6c0450365 0x1140e64147808a 0x6060228ae082e7) (w 0x2ffa0c3c0451105 0x11450e4189808a 0x6be0228c628317 0x3520d9c0451699))) (q (q (w 0x1142c340d5808a 0x2b602280ac8383 0x8d20e6c0450461 0x11402441e5808a) (w 0x6de02281b68093 0x4e202bc04500ad 0x1140364139808a 0x1ae022806a80db)) (q (w 0xd8a022c04507ad 0xb9c20a8157032a 0xb04252852f05d6 0x27c56041578f16) (w 0x494358409f91de 0x15744e941e78e3a 0x9f20f5c2e905d6 0x140a0f6c4ef097a)))) (q (q (q (w 0x7b20ffc2e905ce 0x7fa0f6c2e705ca 0x154c3e741ff8ac6 0xbac17289c48413) (w 0x18d2107c7c909c6 0x18943e7421f933e 0x8b61be8653044f 0x138c10482eb05ce)) (q (w 0x1f32118c7c9059e 0x8c611882338a6a 0xbac2a885210735 0x8de3e7823585d2) (w 0x1f2427182cf0f9a 0x1e3a11ec7550a72 0x176c1cf8265053e 0x2a5432585f30b96))) (q (q (w 0xb3c17582e502a6 0x54e13687c903e2 0x1644248822f1189 0x1f040a4814b0432) (w 0x52e3e484e30e7a 0x1a140bc817d00f1 0x18c24886b10432 0x25fc27d84f90726)) (q (w 0x87c0eb85d9007a 0x7c427182cf048a 0x53426481750f92 0x5e63aa81530f8a) (w 0x197412786330451 0x5e42e2886311ba 0x66c26485bb0296 0x1f040c681b1029a))))) (q (q (q (q (w 0xa0c16780030e7a 0x1f1413687c903e2 0xa7c3aa87c702a6 0x1b5c0bd88a08007) (w 0xfcc05282190d0a 0x147c2a5854d0922 0x93c045820502ce 0x1d54167824504a6)) (q (w 0x52e46e885902ea 0x8642488a650f9d 0x216432e814b0292 0x1d5427185c510c6) (w 0x29436b41798f92 0x41410280b904a2 0x147c1f9820102ce 0x216446e854b0a9e))) (q (q (w 0x1e435840a582ea 0x198427e839300c6 0x12440a88185014a 0xfc10c8c3d0212) (w 0x74c0ea8149007a 0x138c167800302f2 0x5d413687c903e2 0x1d543e681530f8a)) (q (w 0x54405240038f8e 0xfc10c81090922 0xb8c2f7814b0292 0x1f240f882cf0006) (w 0x54c3e2817504da 0x8cc3e387550f9a 0x1e8c3aa8231047a 0x1f3413680668007)))) (q (q (q (w 0xa644e1820a80c7 0x7b430985b90e3a 0x1efc2b1837d06ea 0x138c17482e705ca) (w 0x21cc23287ce80f3 0x5d4052c7c5041e 0xb3c122807903a2 0x1e2c3e4875509c6)) (q (w 0xc11981570f8e 0x7ac2ae825680f3 0xb3c11980790173 0x1e2c3e4875509c6) (w 0xb3c05c40798006 0x1e2c3e4875509c6 0x1e43de41058006 0x2940ba8b9080f3))) (q (q (w 0x55c08287c70f7a 0x1e2c03c87bb0466 0x9143aa84e30006 0x62c11540038f92) (w 0x15b40ff4079839e 0x1e43df80a58ac6 0x4cc1b9867d0f16 0x1f243e284df048a)) (q (w 0x91409940798006 0x16e40ff41058006 0x14bc0e883750f7e 0x117c082814b8f16) (w 0x1f1426f824500f2 0x1e61b9867d0f92 0x91422f81330295 0xc3e487c509be))))))))) (q (q (q (q (q (q (q (q (w 0x1072099c3730cfa 0x1efc0248161159e 0x4cc082878b014a 0x1f1426f800300f2) (w 0x1261b9867d0f92 0x158c1b181ab0f8d 0x1e2c0c681f50f7e 0x1c7402f8bdd16ba)) (q (w 0x91417582e70092 0x1f243e284df0006 0x1263de83730cfa 0x88410e834b17e5) (w 0x1e654a87cc80bf 0x17c052c333140a 0x137c00182eb05ca 0x17e1b9867d0f92))) (q (q (w 0x68c02f80b90f15 0x137c1b9867d0092 0x2e2024c7c90f8a 0xb94052405f8582) (w 0x1f1426f82c105d6 0x155c3e740a58f92 0x1a052c78b014a 0x15543df8161011a)) (q (w 0x2e60018bdd0f9e 0xf4279888d0c71 0x120414c828d0292 0x2814309865308f6) (w 0xb9c172833306fa 0x1f1426f800305d6 0x29402487bb0f92 0x68c48182208093)))) (q (q (q (w 0xb4402480030172 0x1ef4052800317ba 0x2962a887ce8093 0x2e63df81d10f79) (w 0x5d4058878b0ac6 0x1f1a082c003048a 0x12405281050412 0xb04340878a814b)) (q (w 0x7ac0ba8644820b 0x1f1c33880490006 0xdd427087bb09ba 0x4ce3e48105014a) (w 0x19141a7838b1119 0x81402e830b083a 0x4cc3c580b10a16 0x137427087c70f76))) (q (q (w 0xba4175867106ea 0xc02481050f92 0x38c3df4133814a 0x2c9c0a5c0bd0416) (w 0x8b20a8c2e905ce 0x5440a9c7c709ba 0x4143e482eb05ce 0xc09985b9014a)) (q (w 0x1f1c0a58b5082a3 0x142c4da837109ba 0xb9c0a88205041a 0x1f2412282e905d6) (w 0x16e405281050006 0x28343de414b8266 0x1240a8c05d069e 0x13743e381798006))))) (q (q (q (q (w 0x1f240a5878b00be 0xbac11387c68297 0x294082837d0ca6 0x1f240a587bb09c2) (w 0x18c3d1417b85ce 0x78c14b81e9053e 0x142c102817b0352 0x17c01e866d0f16)) (q (w 0x1eec27082990666 0xbac17382e50296 0xc08287c905d2 0x17e0998615014a) (w 0x7fc10589830e39 0x29405c82e905ce 0x1e2c0ba81330b72 0xc024805f0162))) (q (q (w 0x138414c803d048a 0xb9c17281790f76 0x54c09986150f92 0x1f2417582e7014a) (w 0x28ba001c233020a 0x28ba022c161008a 0x1140e4830d0316 0x89a022c7bd02c2)) (q (w 0xb9454a864313ca 0x1f343e482eb05ce 0x12602287c50f8e 0x57c0e08bb7000d) (w 0x11943c581a90332 0x1f3c54a853310e6 0x1f2426f80490f9a 0xc3b882eb05ca)))) (q (q (q (w 0x1c72024c0450f8a 0xe6413e86b113ae 0x197404e8b3f0f76 0x2134439837d0c2a) (w 0x2a5424985330c92 0xb1417582e705ca 0x1e8c0f887c509da 0x1f343aa80030ee2)) (q (w 0x11602280490f92 0x18943e281750f8d 0x18ac4398653152a 0x4740fd80bd0416) (w 0xba417582e705ca 0xc3b881990f92 0x1efc3e785550f9a 0x48c38e4049808a))) (q (q (w 0x12404b80990dae 0xc3b887a30f7a 0x1dc453e87bc8093 0x17544b1405f8006) (w 0x21cc54a87c5061e 0x17c38e81ff0c56 0x1dc417582e500ba 0x1f2402287bf0006)) (q (w 0x1ef43dd80490f16 0x7fc38e405d8f9a 0x19540c385b90132 0x65429984b50f8a) (w 0x1dc417582e702ae 0x1243c585630006 0x1ef43dd80450f7e 0x1f243aa84e30f9a)))))) (q (q (q (q (q (w 0x1f141c9801680c7 0x1f1c1a78a0d071a 0x1e2c2b182c100c6 0x1eec02287bf0092) (w 0x1d540f887cd0f7a 0x1763e487a300ba 0x17402d805103cd 0x432028c7bb0f46)) (q (w 0x1e8c4b187cf031a 0x18bc2cd80cd0ac6 0x18ac309827d0eaa 0x1e2c02287bf03fe) (w 0xb9c17280510092 0x1f1202dc0030ee2 0x18ac439805b00f2 0x1efc17582e503fe))) (q (q (w 0x1f24024878b008a 0x16c02f871c80b7 0x44c04c87bc80b7 0xba42b1820b017a) (w 0x183c31381ff0e3a 0x138402d803d0532 0xb9c17287c900a2 0x1243c580450f7e)) (q (w 0x8da022c0030ee2 0xb1402287cd0a62 0x138c3e440498eaa 0x1ef2024c7550092) (w 0x124160878b0b56 0xe00187710426 0x1f1c3dd81510f89 0x8d426e84e109be)))) (q (q (q (w 0x1f343e785310006 0xe02480450f92 0x1160ba815b170d 0x1260b982f302d9) (w 0x59a028c2f302e5 0xef41f7825d0ec6 0xd940f2804900a2 0x11401f8175029a)) (q (w 0x12617881dc808b 0x5fc022802d0946 0x5b201fc03f0372 0xd940a0830d077a) (w 0x782022c03f02ea 0x136c09d84a3069e 0x7dc0a6819300a3 0x5d402282f306ca))) (q (q (w 0x97405781f280b7 0x4ec1f68c3d0946 0x7dc0a684db00a2 0x6ec179836503ca) (w 0x11602d8175008a 0x146022802d0385 0x14425d82f703b9 0x594342405b808a)) (q (w 0x6f202ec175027a 0x5d410c805d0b6e 0x42409e8c1a80bb 0x5d402e83250946) (w 0x7ec09e85d080bb 0x56c0d6805d03be 0x5d40b6831107ce 0x11402884bb007e))))) (q (q (q (q (w 0x12ec024405b80b6 0x16a022c04500a2 0xfe01f80450cca 0x158c2b081a504f9) (w 0x26fc2b540458676 0x2ed414c860f0c4e 0x101c022871b0132 0x129419d84ef0ac6)) (q (w 0x10e4228404586e6 0x14609187b88093 0x19aa02dc0e30435 0x80c10e80d701c2) (w 0x114202ec5510f72 0x18e1da805f8312 0x1b1c1ff808d0872 0x15409181250dda))) (q (q (w 0x1ee4101821d0202 0x281c39940798aa2 0x16c02e855100f2 0x80c0d6821d0406) (w 0x34c36a405b8442 0x12e41f2405d81ce 0x146028873280f3 0x13bc087861500e1)) (q (w 0x7dc0ba88d080e3 0x6b4333409d835a 0x2be21287b2814b 0x16fa035c06d00d5) (w 0x1b639685e10bae 0xa9a058c1910549 0x64416140b98322 0x3860c882d481a7)))) (q (q (q (w 0xdd2073c19106e1 0x64400441058322 0x4260c88c0a8013 0x105a086c1910709) (w 0x644029411d8322 0x4ce0c8850e80a7 0x12da00bc191002d 0x6441b3413b8322)) (q (w 0x6440018302827b 0x5360c8840a8297 0x42a0a8c19106d9 0x644000410b8322) (w 0xc0c880468003 0x11e0c880da8007 0x41a062c1910189 0x64409a40db8322))) (q (q (w 0x3b60c880ec820f 0x44209ac19106bd 0x64403341118322 0x54e06b821680cf) (w 0xa5202ac10100a9 0x4fc4fb415789ce 0x52e273814a827f 0x1ccc39581070e61)) (q (w 0x12c43b740af815e 0x298c05b415f8f12 0x5961e783d50a5a 0x108209cc1390015) (w 0x17c363416182c2 0x1ee409881250366 0x1ccc02886ed07fe 0x1ee202fc2f705e2))))))) (q (q (q (q (q (q (w 0x1ccc0b3c6c7024a 0x2b409f8a3c82db 0x124228806b00f6 0x5b40c480110262) (w 0x2b60b487330282 0x534415809b0011 0xae44ee87a1100a 0xe4c3f184c30472)) (q (w 0x8c06b80d90052 0x114409081c701fe 0x20c40798583016e 0x4c4042843b00d6) (w 0x2b439981690f72 0x1bb2035c73302ce 0x1fd2035c06b00a2 0x222035c06b00be))) (q (q (w 0x11643d240898b6a 0x137427080090f62 0x28204dc7b309c6 0x20c61380b307fe) (w 0x1ea406687888143 0x4742168004815b 0x3c44e085be8167 0x1b629c85e100da)) (q (w 0x1ea43d8839907b1 0x24cc3c486af0f66 0x1be2078c32d007a 0x3fe18d86af024e) (w 0x4c601d847f07c9 0x292c004804101d9 0x121c04b811102d6 0x22fc14f81970572)))) (q (q (q (w 0xea407d832b0642 0x8401381890106 0xed40798361005a 0xffc2288a2f0846) (w 0x89406c816102ee 0x8609c84390d36 0x3dc25c83d5145d 0x364010805d0062)) (q (w 0x18c20f40218872 0x2bc08e8351084e 0x47c399891f0e62 0x9840038139000a) (w 0x179c020c11b07fe 0xc6a010c021017e 0x1aba031c8cd13ae 0x2334006812713ae))) (q (q (w 0x2b9a031c0630df2 0x18e06f80630872 0x60c00c40218042 0x50200cc07300ee) (w 0x6041f6830902ca 0x3203bc143012a 0xf4404780af81fe 0x4b43c440d9887e)) (q (w 0x178408e40df8d5a 0x310c2d180090026 0x4b436286c70546 0xe640a840ed884e) (w 0x9c07881cd0346 0x20ec00987a50bee 0x310c2d187650012 0x6cc35787b30136))))) (q (q (q (q (w 0x37e07680de8137 0x340478077027d 0x36421d809b01be 0x114203bc15908a2) (w 0x2ba01bc43d006e 0xdc03b408f8882 0x233420d4037811e 0x168c3b2801b089a)) (q (w 0x84047803701a2 0x2a406380c28037 0xde59d8aa7001a 0x1c2c38481f10215) (w 0x30409482230e22 0x64c01f8a9a80ef 0x31c3c480bb02be 0xe9c054802100ee))) (q (q (w 0x2a9c095800d0312 0x241d281591676 0x242f0801b006e 0x134438801b006e) (w 0x7400c40378036 0x134228811517ea 0x56401a8018803b 0x21c4553801d07fa)) (q (w 0xe8c01b401d809a 0x6e010801b003a 0x44425881230e31 0x68405e8853044a) (w 0x3940e380f7053e 0x2a45fc819307aa 0x7600d811b0042 0x140439681070e55)))) (q (q (q (w 0x68426281110246 0xf5407281c7053e 0xac028811b0326 0xae014801b0042) (w 0x4f403388e1019d 0x1c6439682a303e2 0xd6091868d0a02 0x1c6c09a894b021d)) (q (w 0xbfc00485e1006a 0x2a6c1f4808b12c6 0x2f4014802b07da 0xae00d80510b8e) (w 0x8fc15c81970065 0xc401580fb01ee 0x1ec2015c01b0236 0x1e243d481110002))) (q (q (w 0x261404584750e36 0xae41f68a9b006a 0xa7c11f83d50bc2 0x13c07d80f70012) (w 0xac01e8023004e 0xc4028801d048a 0x8408d800d0876 0x6241d383930036)) (q (w 0x2afa000c3a502b2 0x760ca83770b82 0x1f6c414853100e1 0x2704084879e8057) (w 0x2f400e88eb0f1a 0x74015872a803b 0x99c4b181490012 0xbfc189811103b6)))))) (q (q (q (q (q (w 0xfbc11d806b016e 0x214072829f012e 0x894010843b0036 0x2d40078068803b) (w 0x1b438c400f816e 0xddc395402b8962 0x279a019c719123a 0xd60858377029a)) (q (w 0xde3ed827900e1 0x23ac3c689d50189 0xbfc0198037006a 0x6c015819307d2) (w 0xd60548225017a 0xae403782390141 0x2142c181031876 0xdda026c1890876))) (q (q (w 0x1a63d0882b134a 0x1e243d9893d0005 0xd401b873b0f56 0x64c1f4806905fe) (w 0x134004802b0066 0x74054800f0116 0x8c01484c3044a 0x160c0e3829f017a)) (q (w 0x10ec042805701ca 0xe9c1c9801b0042 0x41d281590312 0xe0b884b08003) (w 0x202007c0150ded 0xc00ac91f09c2 0x6fc21280a9001e 0x400380bf0256)))) (q (q (q (w 0x1afa000c01b0042 0x63c29a80c5007e 0xfb436282ff0626 0x26341ff83931566) (w 0x6345254003917e 0x16fc0978067007a 0xe436385350546 0x334001808b0d8a)) (q (w 0x840ae81250d5a 0xc0402e85ed09c2 0x3e122801b0002 0x247404485f301c1) (w 0x1384007801d8ab2 0x6c00083010bda 0xbfc559400f848a 0x16fc30a808b0522))) (q (q (w 0x1abc021893d020a 0x914007871b015a 0x1742f684e10042 0x3e00d80010602) (w 0x1e2404980450f61 0x183c2c485b48053 0x138426589eb027a 0x49435f402b8546)) (q (w 0x49438c4033987e 0xa4019802b0d5a 0xfc32d805f04ce 0xbfc18983ab031e) (w 0x22fc1f783ed0752 0x17b400780a9012e 0x57418083ff131a 0x6c010800100ba))))) (q (q (q (q (w 0x25c11d40018726 0x3e29d853700ca 0x4340c684c30d7d 0x3c26f8493025e) (w 0x1af436386c5019a 0x5741c981250d5a 0x71c1ff809f0bda 0x39414f80f3073a)) (q (w 0x51404283a10366 0xe8c00d805d04c2 0x1caa014c0210002 0x5c0298009083a) (w 0x1ca4399873110da 0x17b41c980290b1e 0x6cc0e383ff013e 0xe740a280850742))) (q (q (w 0x6c1d1805d04c2 0x4344f040298002 0x122c0978967031a 0x2b424287af0f72) (w 0xa7c014871b0f12 0x21407281c701e6 0xffc04f81450366 0xe8402e82610bda)) (q (w 0xe4c00083a3073a 0x2802000c01b0042 0x11440d9802980c2 0x17413083ff0057) (w 0xd60aa80be8067 0x114401480750366 0x50201bc01b0002 0xcc20083fb005e)))) (q (q (q (w 0xde00d80370002 0x46c01781590055 0x400d8033006e 0xbe28087b68057) (w 0x152413b89670f5d 0x53a01bc5210162 0xbb421384b3050a 0xfcc053845109aa)) (q (w 0x16e448a8677006e 0x148408285f901a6 0x4c4043403f83fa 0xec00c802301ee) (w 0xfe41fe81590033 0xfc011c01308a2 0x3402885c70042 0x17408d883d0002))) (q (q (w 0xee00d802f0056 0x8a01fc4b901ed 0x46c000802b0042 0x4ea011c01b00ba) (w 0x214c21380458992 0x19dc01b83f308a2 0x8c0d181fd01a6 0x14441e802f0076)) (q (w 0xac000801b001a 0x1f40138cd08047 0xbe22888530cf6 0x7a4108804f0011) (w 0x1ad401e803100f6 0x20f407085cb005e 0xa4430c8298805f 0x1fc0218b8a806f)))))))) (q (q (q (q (q (w 0x2201bc3f5006e 0x19ec0ad833504fa 0xc042f6801d006e 0x81c04b802f02ba) (w 0xc9c30a85b9122a 0x6d408285f905fe 0xcf441e82f117ea 0xffc228842701aa)) (q (w 0xac000801b0042 0x760fe81a30046 0x7400983ff08a1 0x4010802b0046) (w 0x6dc01a8074803b 0x842288013038a 0x7404f80010036 0x62010c3ff003b))) (q (q (w 0x5641fc83fd035e 0x8408d805d003a 0x8aa000c01b0002 0x6630b899d0872) (w 0x6e00080630c2d 0x6c0008019000d 0x3d2000c0010406 0xfa00cc083056a)) (q (w 0x6e01883f9035e 0x114407b83d50311 0x10ec014813e803b 0x7600e81b30872) (w 0x1ebc263814b0f61 0x171c00981a303fa 0xc3401e8027004a 0x11340d98a590052)))) (q (q (q (w 0xfa43d5873b084e 0x7404687a90aaa 0x406b80310036 0x28c08d805d00a2) (w 0x1c40ce81ee8043 0x6242e3809307be 0x3dc1c983a3022e 0xbfc2aa802108a2)) (q (w 0x2fe404683e90f52 0xc4028801b003a 0x28c08d805d01ae 0x622010c71b0002) (w 0x8e2c18451010a 0x1cc00980250435 0x11340d980110052 0x2341f680970046))) (q (q (w 0x406b8031003a 0x1140d0401187fe 0x2824052821b002a 0x148409983db035a) (w 0x1ee400087b70f66 0x154054853900b6 0x3400880070e36 0x8e213844d0042)) (q (w 0x76409d84c918a5 0x86c07187a9085a 0x44407581328057 0x3a401581ad07b6) (w 0x41407385b9122a 0x1e943db80150a42 0x14e401181210f66 0x15437c805b0152))))) (w 0x43dc8011000e 0x8400683ff0e36 0x47 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761466),(1,2431073904205649874620243270374050437557313552),(2,1277980),(3,10604478578),(4,1425454),(5,214),(6,14429650968),(7,968391028141645927),(8,118208037331089),(9,995415378846400626),(10,927828395126825071),(11,36876702119275415650828335),(12,6899897521421925163148),(13,8006855288231828848785),(14,65289927309487513915236492),(16,118208103710745),(17,118208104374336),(20,118761685901513),(25,968388282986774672),(28,100065222270992),(32,8080642265076556374076),(35,254559459675555666192021404740780013305870),(36,120411020460189),(37,990878789373395087),(40,10604216345),(44,842260551090184256),(45,14429413491),(46,10604445840),(51,36876591425279282448367664),(60,66498742421616103068467345),(70,120410617634973),(72,68614325631402508985647258),(78,129208119943282),(79,127008090284239),(82,15772434619),(84,1490998),(85,995413728974577778),(89,47152719195987749414592572),(92,36876591425274334310449174),(100,79172890796063),(101,10604380280),(103,1053929182612791326),(109,1053908840976220220),(112,237502699847790),(119,7986405406),(121,120959903441044),(126,13208904651217364893760),(130,235303676592238),(134,4612217505313006092368),(140,15772237965),(141,10604478616),(144,120960776265873),(155,114912857931932),(156,1794255),(157,4612231017211601191004),(160,14228750536),(162,14228791503),(163,12081004712),(169,842273747042017394),(171,12322906976431257542670),(172,14564384972),(174,119857371807834),(176,990912328974418034),(177,571993285365976852297480880251),(183,11142761248914890154026),(196,14228791441),(199,119860996235379),(206,7986896960),(207,995405479415799838),(209,15436898419),(217,14832697501),(219,1040453024387145843),(229,842269348190101534),(247,1098993770350174322),(254,15436013683),(259,8486484176836486152307),(266,1035914785378320449),(269,842273197286178931),(304,10604478608),(312,12322920481182758518798),(367,10604478588),(384,113260302041166),(406,9664077871),(420,120960977576123),(530,86871888494657),(586,111226488629847895019356207),(640,86871620124737),(644,113811198918825),(684,100066161795102),(715,916113412504594915006008279090),(718,8486322008206566809616),(741,3547439),(752,13825335343),(758,10604380272),(771,119857371635742),(778,3514703),(782,119857371906138),(1098,3023151),(1103,972878136168620182),(1119,118211527385238),(1163,13893066911),(1166,100066162303006),(1167,113260301770782),(1182,12214788160),(1203,7047274560),(1222,117112015798416),(1242,3416435),(1282,3449191),(1289,13960339611),(1306,10671571089),(1317,765691111020175409),(1394,972895730301067417),(1493,846779545692618803),(1518,12550791327),(1532,7969961829223346978968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2242575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1ec40b788950929 0x6340d381ad0012 0x41430a81568057 0x54c0b0893d02ba) (w 0x1ec406d85530156 0x1abc1cc804309c2 0xa6c14f87b70bda 0x1c6c3dc83010056)) (q (w 0x4011826101ae 0x2b9404883e8805f 0x6742cb4035853a 0x281407e809d00b6) (w 0x9c43078611136a 0x294229803505fe 0x1edc14e8205005e 0x10c27080d707fe))) (q (q (w 0xac2f686af0732 0x8400687b90602 0x401182610e36 0x43408c87b08057) (w 0x3c4b380f301ee 0xe4c22687af010a 0xac019809f028a 0x98406b85ed0f72)) (q (w 0x8400683ff0046 0x5c10a400f8002 0x292c28480090196 0xadc15a801f028e) (w 0x155402580f901ee 0x1740ae85ed010a 0x11441c983a3028a 0x67a00bc1390366)))) (q (q (q (w 0x9840028121023e 0x27c0148017000e 0x17200bc00f0002 0x112c0ac811b00f2) (w 0x5e00b83ff07f2 0x5c06b81371425 0x4436340178002 0x1ccc0288125001a)) (q (w 0x3c00b801f85be 0x7e00f800e802f 0x108a010c16f0011 0x8e0c7821b005a) (w 0x860c681a70041 0xa601c81250ab1 0x172c10280210539 0x2472010c0e10172))) (q (q (w 0x84015c5350192 0x5840ae85550052 0xfa404580a90046 0x419088bf15ca) (w 0x1741ff801f001e 0x11342f6830109c2 0x2a2011c017131a 0x7e4001402b8056)) (q (w 0xac01080670116 0x17400780a90052 0x15542f6830109c2 0x8c0a0834902ba) (w 0x42268017131a 0x25c44f4003803e 0xa7c15b81470006 0x5041b5801901f6))))) (q (q (q (q (w 0x5c226898d0046 0x1741ff800101ae 0x2a401480208007 0x81c0fe808b012e) (w 0x1144009805b036e 0xffc27080030092 0x3c02e85ed0602 0xe00080d7002e)) (q (w 0x6dc0d180a5019d 0x247c21380ab0276 0x7bc29880668027 0x3ec0c483df053e) (w 0x7c4009845101ee 0x72c396891f0012 0x9dc0468bf90c0e 0x34280801d0246))) (q (q (w 0xc008801b0062 0x5c007800101ae 0x2cc30e4003803e 0x47c15787310082) (w 0x1c2128005002a 0x3c00b801f0006 0x2e414f8baa8007 0x11c2ce816300ce)) (q (w 0x45401e8bdd0012 0x44c04c80a90116 0x3ba002c0030002 0x44c04c80a90202) (w 0x1e001800101ba 0x2a4096826b0009 0x1600181130132 0x1c00280590f65)))) (q (q (w 0x9c0128095001a 0x28d408a8113065a 0x2f7400485e101ba 0xc48b80010006) (w 0xb0002 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h16 h43 h67 h69 h95 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u96 := (R u128 (R u127 (R u112 Z3300 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4130,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1233 u96 96) u120 120),Z2258,Z3641⟩,⟨(R u1 Z426 1),(R (R Z1446 u96 96) u124 124),Z2620,Z3864⟩,⟨Z724,Z1752,Z2926,Z3951⟩,⟨(R u82 Z1007 82),Z1983,(R u63 Z3243 63),(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z4156 u124 124),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R (R Z1285 u73 73) u81 81),(R (R Z2325 u111 111) u125 125),Z3725⟩,⟨(R (R Z564 u67 67) u73 73),Z1503,(R Z2696 u120 120),Z3895⟩,⟨(R u16 Z782 16),(R u98 Z1826 98),Z2966,(R Z3970 u43 43)⟩,⟨Z1053,(R u112 Z2042 112),Z3464,(R Z4064 u126 126)⟩⟩,⟨⟨Z308,(R u82 Z1332 82),(R u63 Z2396 63),Z3784⟩,⟨Z622,(R u63 Z1557 63),(R (R Z2748 u119 119) u125 125),(R Z3914 u120 120)⟩,⟨(R u82 Z910 82),Z1880,Z3080,(R Z3995 u43 43)⟩,⟨(R u82 Z1113 82),(R (R Z2115 u73 73) u97 97),Z3536,Z4087⟩⟩,⟨⟨Z353,(R (R Z1390 u95 95) u123 123),(R (R Z2538 u81 81) u97 97),Z3828⟩,⟨Z660,(R u16 Z1623 16),(R u63 Z2814 63),Z3933⟩,⟨Z950,(R u98 Z1932 98),(R u63 Z3139 63),Z4028⟩,⟨(R (R Z1177 u95 95) u119 119),Z2198,Z3593,(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4142,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1239,Z2277,Z3661⟩,⟨(R (R Z510 u66 66) u73 73),Z1470,(R (R Z2642 u119 119) u123 123),Z3874⟩,⟨(R u16 Z733 16),Z1777,Z2935,Z3956⟩,⟨(R u82 Z1011 82),(R (R Z2005 u111 111) u119 119),(R (R u63 Z3247 63) u64 64),(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R Z4160 u124 124),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u18 Z1293 18),Z2335,Z3737⟩,⟨Z594,Z1510,Z2710,Z3900⟩,⟨(R u16 Z789 16),(R u98 Z1836 98),Z2977,Z3975⟩,⟨Z1064,(R Z2060 u120 120),Z3489,(R Z4069 u96 96)⟩⟩,⟨⟨Z319,Z1345,(R u112 Z2472 112),Z3791⟩,⟨Z630,(R u63 Z1566 63),Z2753,Z3918⟩,⟨Z917,(R u69 Z1887 69),(R Z3092 u64 64),Z4007⟩,⟨Z1126,(R u34 Z2128 34),Z3542,(R Z4095 u120 120)⟩⟩,⟨⟨Z385,Z1398,(R u34 (R u18 Z2560 18) 34),Z3833⟩,⟨(R u16 Z675 16),(R u34 (R u1 Z1668 1) 34),(R u63 Z2821 63),Z3937⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1943 98),Z3186,(R Z4032 u124 124)⟩,⟨Z1182,(R (R Z2217 u111 111) u123 123),Z3613,(R Z4117 u43 43)⟩⟩⟩,⟨⟨⟨⟨Z185,Z4147,Z185,Z185⟩,Z1256,Z2294,Z3683⟩,⟨Z529,Z1481,Z2647,Z3879⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z1794 u67 67) u97 97),Z2948,(R Z3960 u126 126)⟩,⟨Z1027,(R (R Z2010 u111 111) u119 119),Z3325,Z4055⟩⟩,⟨⟨⟨(R u69 Z275 69),(R (R Z4164 u120 120) u126 126),(R u69 Z275 69),(R u69 Z275 69)⟩,(R u82 Z1316 82),Z2349,Z3745⟩,⟨Z607,Z1519,Z2722,Z3904⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),(R u63 Z3019 63),(R Z3979 u124 124)⟩,⟨(R u18 Z1081 18),Z2083,Z3496,(R Z4074 u96 96)⟩⟩,⟨⟨(R u69 Z330 69),Z1364,(R u112 (R (R Z2483 u80 80) u111 111) 112),Z3805⟩,⟨(R u69 Z646 69),(R u63 Z1572 63),Z2767,Z3923⟩,⟨Z934,(R u69 Z1898 69),(R u63 Z3125 63),Z4018⟩,⟨Z1141,(R u98 Z2148 98),Z3560,(R Z4103 u43 43)⟩⟩,⟨⟨(R Z400 u80 80),Z1404,(R u98 (R u82 Z2586 82) 98),Z3840⟩,⟨Z715,(R u98 Z1735 98),Z2860,Z3941⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),(R Z3200 u64 64),Z4036⟩,⟨Z1191,(R (R Z2222 u111 111) u123 123),Z3617,(R Z4121 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4152 u126 126),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1265,Z2302,Z3694⟩,⟨Z557,(R (R Z1496 u95 95) u125 125),Z2656,Z3883⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1800 34),(R (R Z2961 u123 123) u125 125),Z3965⟩,⟨(R Z1046 u5 5),Z2021,Z3337,Z4060⟩⟩,⟨⟨Z287,(R u82 Z1325 82),(R u112 Z2359 112),Z3763⟩,⟨(R Z616 u80 80),(R (R Z1548 u96 96) u126 126),Z2733,Z3910⟩,⟨(R u18 (R Z900 u2 2) 18),Z1860,(R u63 Z3031 63),Z3985⟩,⟨(R u18 Z1094 18),Z2096,Z3506,(R (R Z4078 u96 96) u126 126)⟩⟩,⟨⟨(R u69 Z340 69),Z1370,Z2512,Z3816⟩,⟨(R u69 Z653 69),(R u16 Z1614 16),(R (R Z2800 u120 120) u126 126),Z3928⟩,⟨Z938,(R u34 Z1911 34),(R u63 Z3135 63),(R Z4023 u43 43)⟩,⟨Z1155,(R u98 Z2157 98),Z3577,Z4108⟩⟩,⟨⟨(R Z404 u80 80),Z1414,Z2609,Z3859⟩,⟨(R Z720 u80 80),(R u98 Z1740 98),(R Z2881 u64 64),(R Z3946 u96 96)⟩,⟨(R u82 Z997 82),Z1967,(R u63 Z3239 63),Z4042⟩,⟨Z1202,(R u112 Z2250 112),Z3633,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4131 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1234 u96 96) u120 120),(R u112 Z2262 112),Z3644⟩,⟨Z497,Z1447,Z2630,Z3866⟩,⟨(R u16 Z728 16),Z1765,Z2927,Z3953⟩,⟨(R u82 Z1008 82),Z1984,(R u63 Z3244 63),Z4047⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z4157 u126 126),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R (R Z1286 u73 73) u81 81),(R (R Z2326 u111 111) u125 125),Z3732⟩,⟨Z565,Z1504,(R (R Z2699 u120 120) u124 124),Z3896⟩,⟨(R u16 Z783 16),(R u98 Z1827 98),Z2968,Z3971⟩,⟨(R u69 Z1057 69),(R u112 Z2046 112),Z3465,(R Z4065 u96 96)⟩⟩,⟨⟨Z309,Z1337,(R u63 Z2398 63),Z3786⟩,⟨Z624,(R u63 Z1560 63),(R (R Z2750 u119 119) u125 125),Z3915⟩,⟨(R u82 Z912 82),Z1881,Z3086,Z3997⟩,⟨(R u82 Z1115 82),Z2117,Z3538,Z4088⟩⟩,⟨⟨(R u16 Z362 16),(R (R Z1392 u95 95) u123 123),(R (R Z2539 u81 81) u97 97),Z3829⟩,⟨(R u69 Z664 69),(R Z1628 u64 64),(R u63 Z2815 63),Z3934⟩,⟨Z952,(R u98 Z1936 98),(R u63 Z3140 63),Z4029⟩,⟨(R (R Z1179 u95 95) u119 119),Z2200,Z3594,(R Z4113 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4143,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1242,Z2278,Z3668⟩,⟨Z512,Z1471,(R Z2644 u123 123),Z3875⟩,⟨Z735,Z1778,Z2938,(R Z3957 u120 120)⟩,⟨(R u82 Z1012 82),(R Z2006 u111 111),Z3317,Z4051⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R Z4161 u126 126),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u18 Z1299 18),Z2337,Z3738⟩,⟨Z595,Z1513,Z2712,Z3901⟩,⟨(R u16 Z791 16),(R u98 Z1837 98),Z2978,Z3976⟩,⟨(R u69 Z1065 69),Z2064,Z3491,(R Z4071 u96 96)⟩⟩,⟨⟨Z320,Z1350,(R u128 (R u112 Z2473 112) 128),Z3792⟩,⟨Z631,(R u63 Z1568 63),Z2755,Z3919⟩,⟨Z922,Z1892,(R Z3093 u64 64),Z4011⟩,⟨Z1129,(R u34 Z2131 34),Z3543,Z4097⟩⟩,⟨⟨Z386,Z1400,(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨(R u16 Z687 16),(R u34 (R u1 Z1669 1) 34),(R u63 Z2823 63),(R Z3938 u124 124)⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1944 98),Z3195,(R Z4033 u126 126)⟩,⟨Z1186,(R Z2218 u111 111),Z3614,(R Z4118 u43 43)⟩⟩⟩,⟨⟨⟨⟨Z186,Z4148,Z186,Z186⟩,Z1259,Z2297,Z3684⟩,⟨Z544,Z1490,Z2652,Z3880⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z1795 u67 67) u97 97),Z2958,Z3961⟩,⟨Z1032,Z2011,Z3328,Z4057⟩⟩,⟨⟨⟨(R u69 Z276 69),(R Z4165 u124 124),(R u69 Z276 69),(R u69 Z276 69)⟩,(R u82 Z1319 82),(R Z2351 u48 48),Z3750⟩,⟨(R Z612 u80 80),Z1520,Z2724,Z3906⟩,⟨(R u18 (R u1 Z838 1) 18),Z1850,(R u63 Z3023 63),(R Z3980 u126 126)⟩,⟨(R u18 Z1083 18),(R Z2086 u43 43),Z3498,(R (R Z4075 u96 96) u120 120)⟩⟩,⟨⟨Z334,Z1366,Z2488,Z3806⟩,⟨Z647,(R u63 Z1573 63),Z2768,Z3924⟩,⟨Z935,Z1905,(R u63 Z3126 63),(R Z4019 u96 96)⟩,⟨Z1151,(R u98 Z2151 98),Z3572,Z4104⟩⟩,⟨⟨(R Z401 u80 80),Z1407,(R u98 (R u82 Z2587 82) 98),Z3841⟩,⟨Z716,(R u98 Z1736 98),Z2871,Z3943⟩,⟨(R u18 Z972 18),Z1958,(R Z3201 u64 64),Z4038⟩,⟨Z1192,Z2223,Z3619,(R (R Z4122 u43 43) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4153,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,Z1268,Z2307,Z3697⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z1497 u95 95) u125 125),Z2664,Z3884⟩,⟨(R u16 Z778 16),(R u34 Z1801 34),(R Z2962 u123 123),(R Z3966 u96 96)⟩,⟨(R Z1048 u5 5),(R Z2033 u48 48),Z3339,(R Z4061 u120 120)⟩⟩,⟨⟨Z288,(R u82 Z1328 82),(R u112 Z2368 112),Z3765⟩,⟨(R Z617 u80 80),(R (R Z1549 u96 96) u126 126),Z2736,Z3911⟩,⟨(R u82 Z906 82),Z1866,(R u63 Z3036 63),(R Z3987 u96 96)⟩,⟨(R u82 Z1103 82),Z2102,Z3517,Z4079⟩⟩,⟨⟨(R u69 Z341 69),Z1375,Z2513,Z3823⟩,⟨Z654,Z1617,(R (R Z2805 u120 120) u126 126),(R Z3929 u43 43)⟩,⟨Z940,(R u34 Z1916 34),(R u63 Z3136 63),Z4024⟩,⟨Z1156,(R u98 Z2160 98),Z3579,Z4109⟩⟩,⟨⟨(R Z405 u80 80),Z1423,Z2615,Z3860⟩,⟨(R Z721 u80 80),(R u98 Z1742 98),(R Z2883 u64 64),Z3947⟩,⟨(R u82 Z998 82),Z1973,(R u63 Z3240 63),Z4043⟩,⟨Z1211,Z2253,Z3635,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4132 u126 126),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1235,(R u112 Z2267 112),Z3649⟩,⟨Z498,Z1455,Z2636,Z3868⟩,⟨(R u16 Z729 16),(R Z1768 u43 43),Z2933,Z3954⟩,⟨(R u82 Z1009 82),Z1985,(R u63 Z3245 63),(R Z4048 u124 124)⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R Z4158 u120 120),(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,Z1288,(R (R Z2328 u111 111) u125 125),Z3733⟩,⟨(R u16 Z572 16),Z1507,Z2700,Z3897⟩,⟨(R u16 Z785 16),(R u98 Z1828 98),Z2969,Z3973⟩,⟨(R u69 Z1059 69),(R u112 Z2052 112),Z3467,(R Z4067 u96 96)⟩⟩,⟨⟨Z310,Z1341,(R u63 Z2402 63),Z3787⟩,⟨Z625,(R u63 Z1562 63),(R Z2751 u125 125),(R Z3916 u124 124)⟩,⟨(R u82 Z914 82),(R u69 Z1882 69),Z3087,Z4002⟩,⟨(R u82 Z1120 82),(R u34 Z2119 34),Z3539,Z4091⟩⟩,⟨⟨Z380,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨(R Z667 u73 73),(R u34 (R u1 Z1663 1) 34),(R u63 Z2817 63),Z3935⟩,⟨Z961,(R u98 Z1937 98),Z3182,(R Z4030 u120 120)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2205,Z3595,(R Z4114 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4144,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1247,Z2281,Z3680⟩,⟨Z518,Z1473,(R (R Z2645 u119 119) u123 123),Z3876⟩,⟨Z750,Z1780,Z2946,Z3958⟩,⟨Z1023,(R (R Z2008 u111 111) u119 119),Z3318,Z4053⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R Z4162 u120 120),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u18 Z1303 18),Z2339,Z3739⟩,⟨Z599,Z1515,Z2719,Z3902⟩,⟨(R u16 Z794 16),(R u98 Z1838 98),Z3001,(R Z3977 u120 120)⟩,⟨(R u69 Z1069 69),Z2070,Z3493,(R Z4072 u96 96)⟩⟩,⟨⟨(R u69 Z328 69),Z1356,(R u128 (R u112 Z2475 112) 128),Z3801⟩,⟨Z634,(R u63 Z1569 63),Z2756,Z3920⟩,⟨Z924,(R u69 Z1893 69),(R Z3094 u64 64),(R Z4013 u124 124)⟩,⟨Z1130,(R u34 Z2134 34),Z3553,(R Z4099 u124 124)⟩⟩,⟨⟨Z392,Z1401,(R u98 (R u82 Z2577 82) 98),Z3837⟩,⟨Z703,(R u34 Z1719 34),(R u63 Z2824 63),(R Z3939 u126 126)⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z1948 98),(R Z3198 u64 64),Z4034⟩,⟨Z1189,(R (R Z2219 u111 111) u123 123),Z3615,(R Z4119 u43 43)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z4149 u124 124),Z187,Z187⟩,Z1260,Z2299,Z3686⟩,⟨Z545,(R Z1494 u95 95),Z2653,Z3881⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R Z1796 u67 67) u97 97),(R (R Z2959 u123 123) u125 125),Z3963⟩,⟨Z1038,Z2014,Z3333,Z4058⟩⟩,⟨⟨⟨(R u69 Z277 69),(R Z4166 u126 126),(R u69 Z277 69),(R u69 Z277 69)⟩,(R u82 Z1322 82),(R u112 Z2356 112),Z3752⟩,⟨(R Z613 u80 80),Z1532,Z2726,(R Z3907 u43 43)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,(R u63 Z3025 63),Z3981⟩,⟨(R u18 Z1087 18),Z2091,Z3500,(R Z4076 u96 96)⟩⟩,⟨⟨Z335,Z1367,Z2499,Z3808⟩,⟨Z648,Z1608,Z2776,(R Z3925 u96 96)⟩,⟨Z936,(R u34 Z1906 34),(R u63 Z3127 63),Z4020⟩,⟨Z1153,(R u98 Z2152 98),Z3574,Z4106⟩⟩,⟨⟨Z402,Z1412,Z2594,Z3854⟩,⟨(R Z718 u80 80),(R u98 Z1737 98),Z2872,Z3944⟩,⟨(R u18 Z981 18),Z1960,(R u63 Z3237 63),(R Z4039 u43 43)⟩,⟨Z1197,Z2239,Z3620,(R (R Z4123 u43 43) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z4154 u120 120),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1274,Z2309,Z3699⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1499 u95 95) u125 125),Z2665,Z3885⟩,⟨(R u16 Z779 16),(R u34 Z1810 34),(R (R Z2964 u123 123) u125 125),Z3967⟩,⟨Z1051,(R u112 Z2039 112),Z3341,Z4062⟩⟩,⟨⟨Z300,(R u82 Z1329 82),(R u112 Z2370 112),Z3773⟩,⟨Z618,(R (R Z1550 u96 96) u126 126),Z2745,Z3912⟩,⟨(R u82 Z907 82),(R Z1874 u5 5),Z3073,Z3989⟩,⟨(R u82 Z1107 82),(R (R Z2112 u73 73) u97 97),Z3521,(R Z4081 u43 43)⟩⟩,⟨⟨(R u69 Z342 69),Z1381,Z2525,Z3826⟩,⟨(R u69 Z658 69),(R u16 Z1618 16),(R u63 Z2808 63),Z3930⟩,⟨Z941,(R u34 Z1917 34),(R u63 Z3137 63),Z4026⟩,⟨Z1158,(R u98 Z2161 98),Z3589,(R Z4110 u120 120)⟩⟩,⟨⟨(R u1 Z420 1),Z1428,Z2616,Z3861⟩,⟨Z722,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2884 u64 64),Z3949⟩,⟨(R u82 Z999 82),Z1979,(R u63 Z3241 63),Z4044⟩,⟨Z1214,(R u112 Z2254 112),Z3637,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4141,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1236,Z2276,Z3651⟩,⟨(R (R Z509 u66 66) u73 73),Z1469,(R (R Z2641 u119 119) u123 123),Z3873⟩,⟨(R u16 Z731 16),(R Z1770 u43 43),Z2934,Z3955⟩,⟨(R u82 Z1010 82),Z1991,(R u63 Z3246 63),(R Z4049 u126 126)⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4159,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u18 Z1290 18),Z2329,Z3735⟩,⟨(R u16 Z584 16),Z1509,Z2707,Z3898⟩,⟨(R u16 Z788 16),(R u98 Z1829 98),Z2972,Z3974⟩,⟨(R u69 Z1063 69),(R u112 Z2055 112),Z3488,(R (R Z4068 u43 43) u96 96)⟩⟩,⟨⟨Z317,Z1343,(R (R Z2404 u43 43) u48 48),Z3789⟩,⟨Z628,(R u63 Z1563 63),(R (R Z2752 u119 119) u125 125),(R Z3917 u126 126)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1886,Z3091,Z4005⟩,⟨(R u82 Z1121 82),(R u34 Z2122 34),Z3540,Z4093⟩⟩,⟨⟨Z383,Z1394,(R u34 (R u18 Z2557 18) 34),Z3832⟩,⟨(R u16 Z674 16),(R u34 (R u1 Z1666 1) 34),(R u63 Z2820 63),(R Z3936 u120 120)⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1942 98),Z3184,Z4031⟩,⟨(R (R Z1181 u95 95) u119 119),Z2211,Z3596,(R Z4116 u43 43)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4146 u120 120),Z184,Z184⟩,Z1248,Z2287,Z3682⟩,⟨Z524,Z1478,(R (R Z2646 u119 119) u123 123),Z3877⟩,⟨Z761,Z1789,Z2947,(R Z3959 u124 124)⟩,⟨Z1025,(R (R Z2009 u111 111) u119 119),Z3324,(R Z4054 u43 43)⟩⟩,⟨⟨⟨(R u69 Z244 69),(R (R Z4163 u120 120) u124 124),(R u69 Z244 69),(R u69 Z244 69)⟩,(R u18 Z1306 18),Z2348,Z3741⟩,⟨Z606,Z1516,Z2721,(R Z3903 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),(R (R Z3017 u124 124) u126 126),Z3978⟩,⟨Z1076,Z2071,Z3495,(R Z4073 u96 96)⟩⟩,⟨⟨(R u69 Z329 69),Z1363,(R u128 (R u112 Z2478 112) 128),Z3803⟩,⟨Z637,(R u63 Z1571 63),Z2757,Z3922⟩,⟨Z926,(R u69 Z1894 69),(R Z3096 u64 64),Z4017⟩,⟨Z1135,(R u98 Z2145 98),Z3559,(R Z4101 u126 126)⟩⟩,⟨⟨Z398,Z1403,(R u98 (R u82 Z2583 82) 98),Z3839⟩,⟨Z707,(R u34 (R Z1729 u2 2) 34),(R u63 Z2826 63),Z3940⟩,⟨Z970,(R u98 Z1949 98),(R Z3199 u64 64),(R Z4035 u96 96)⟩,⟨Z1190,(R (R Z2221 u111 111) u123 123),Z3616,(R (R Z4120 u43 43) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4150 u124 124),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1262,Z2300,Z3691⟩,⟨Z548,(R (R Z1495 u95 95) u125 125),Z2654,Z3882⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1799,(R (R Z2960 u123 123) u125 125),Z3964⟩,⟨(R Z1044 u5 5),Z2017,Z3335,Z4059⟩⟩,⟨⟨⟨(R u69 Z282 69),(R (R Z4167 u124 124) u126 126),(R u69 Z282 69),(R u69 Z282 69)⟩,(R u82 Z1323 82),(R u112 Z2357 112),Z3756⟩,⟨(R Z614 u80 80),Z1534,Z2732,Z3908⟩,⟨(R u18 Z891 18),Z1854,(R u63 Z3029 63),Z3983⟩,⟨(R u18 Z1089 18),Z2093,Z3505,(R (R Z4077 u96 96) u124 124)⟩⟩,⟨⟨Z336,Z1369,Z2511,Z3809⟩,⟨(R u69 Z652 69),Z1611,Z2789,Z3926⟩,⟨Z937,(R u34 Z1910 34),(R u63 Z3128 63),Z4022⟩,⟨Z1154,(R u98 Z2154 98),Z3575,Z4107⟩⟩,⟨⟨(R Z403 u80 80),Z1413,Z2603,Z3858⟩,⟨(R Z719 u80 80),(R u98 Z1739 98),(R Z2880 u64 64),Z3945⟩,⟨(R u18 Z985 18),Z1963,(R u63 Z3238 63),Z4040⟩,⟨Z1200,(R (R Z2245 u43 43) u48 48),Z3632,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4155,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R (R Z1282 u73 73) u81 81),(R (R Z2323 u111 111) u125 125),Z3703⟩,⟨(R (R Z562 u67 67) u73 73),Z1500,Z2683,Z3886⟩,⟨(R u16 Z780 16),(R u34 Z1811 34),Z2965,Z3969⟩,⟨(R u69 Z1052 69),Z2041,Z3462,(R Z4063 u124 124)⟩⟩,⟨⟨Z307,(R u82 Z1331 82),(R Z2380 u126 126),Z3774⟩,⟨Z621,(R (R Z1552 u96 96) u126 126),(R (R Z2747 u119 119) u125 125),Z3913⟩,⟨(R u82 Z909 82),(R Z1877 u5 5),Z3075,Z3993⟩,⟨(R u82 Z1109 82),(R (R Z2114 u73 73) u97 97),Z3525,Z4083⟩⟩,⟨⟨Z346,(R (R Z1389 u95 95) u123 123),(R (R Z2537 u81 81) u97 97),Z3827⟩,⟨(R u69 Z659 69),(R u16 Z1620 16),(R u63 Z2811 63),Z3932⟩,⟨Z948,(R u34 Z1922 34),(R u63 Z3138 63),Z4027⟩,⟨(R Z1176 u95 95),(R u98 Z2163 98),Z3591,Z4111⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1442 u96 96) u124 124),Z2619,Z3862⟩,⟨(R Z723 u80 80),Z1746,Z2912,(R Z3950 u43 43)⟩,⟨(R u82 Z1000 82),Z1982,(R u63 Z3242 63),Z4045⟩,⟨(R (R Z1230 u96 96) u120 120),(R u112 Z2256 112),Z3639,(R Z4129 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
