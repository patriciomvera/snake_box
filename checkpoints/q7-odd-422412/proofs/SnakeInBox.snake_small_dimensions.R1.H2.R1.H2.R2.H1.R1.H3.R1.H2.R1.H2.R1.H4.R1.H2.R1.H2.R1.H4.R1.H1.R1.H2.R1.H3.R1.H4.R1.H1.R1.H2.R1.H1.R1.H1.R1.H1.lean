import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2570493 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1875998) (lf 90119) (lf 90119)) (lf 127005875314855) (lf 14027399305) (lf 7852679251)) (node (node (lf 25840603750411) (lf 131953610063926) (lf 25840603750411) (lf 25840603750411)) (lf 12685025453) (lf 133605361361107) (lf 3178773)) (node (node (lf 118209782145171) (lf 15369715802) (lf 118209782145171) (lf 118209782145171)) (lf 16443220149) (lf 1558296054712582170) (lf 3178821)) (node (lf 103914386186381) (lf 106115557187757) (lf 127558852821190) (lf 3424633))) (node (node (node (lf 2617368583) (lf 639011) (lf 2617368583) (lf 2617368583)) (lf 11879653543) (lf 129207314768011) (lf 68727597867061)) (node (node (lf 14027202701) (lf 12483231802) (lf 14027202701) (lf 14027202701)) (lf 96768768688294) (lf 14564368595) (lf 3522845)) (node (node (lf 101715631349911) (lf 15436914790) (lf 101715631349911) (lf 101715631349911)) (lf 12282282134) (lf 53332555817037) (lf 3162451)) (node (lf 1288047087694594062) (lf 106115557171377) (lf 59930564976683) (lf 100065759117336))) (node (node (node (lf 1188989886728839174) (lf 16241680498) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 58827026554891) (lf 15906480331) (lf 8121131113)) (node (node (lf 3422773267) (lf 14362001475) (lf 3422773267) (lf 3422773267)) (lf 106114751783081) (lf 119311441748119) (lf 3326247)) (node (node (lf 17044376608787) (lf 131957099724906) (lf 17044376608787) (lf 17044376608787)) (lf 101717107875993) (lf 14967070935) (lf 3490145)) (node (lf 12953329821) (lf 696393) (lf 68726792478765) (lf 10469228572))) (node (node (node (lf 10403045515) (lf 128654538260526) (lf 10403045515) (lf 10403045515)) (lf 8633913990596238000266) (lf 53331750412361) (lf 17248944320)) (node (node (lf 1237015) (lf 16107044942) (lf 1237015) (lf 1237015)) (lf 63225878470707) (lf 53332287348761) (lf 3211577)) (node (lf 120409073885339) (lf 103366643761306) (lf 1089999767986790562) (lf 3309933)) (node (lf 1384611) (lf 127007083520135) (lf 1657386792527921232) (lf 131951865233436)))) (node (node (node (node (lf 1138823) (lf 16241279006) (lf 1138823) (lf 1138823)) (lf 127005338427527) (lf 8560262142083443769480) (lf 7718330419)) (node (node (lf 43433863667727) (lf 105565599039546) (lf 43433863667727) (lf 43433863667727)) (lf 15906218125) (lf 133605361344659) (lf 3162391)) (node (node (lf 963870385950048390) (lf 133055537627226) (lf 963870385950048390) (lf 963870385950048390)) (lf 3825655859) (lf 121510733373595) (lf 3293509)) (node (lf 103914386137229) (lf 106115557138589) (lf 1908841) (lf 3375485))) (node (node (node (lf 4765048839) (lf 14630469667) (lf 4765048839) (lf 4765048839)) (lf 12416589993) (lf 128657491845258) (lf 134705476960436)) (node (node (lf 792721504878035080) (lf 117660629778496) (lf 792721504878035080) (lf 792721504878035080)) (lf 1450033) (lf 16443449557) (lf 3473695)) (node (node (lf 101715094446217) (lf 16108003440) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023607) (lf 68725718605853) (lf 3211609)) (node (lf 18144022470681) (lf 141300197695665) (lf 1630362445917274154) (lf 10201186328))) (node (node (node (lf 900812294652502150) (lf 1335420) (lf 900812294652502150) (lf 900812294652502150)) (lf 90068884532266470469812234) (lf 14027432077) (lf 8121032761)) (node (node (lf 10403111059) (lf 15704342595) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 122609976631447) (lf 3391789)) (node (node (lf 50031738724379) (lf 133057014022256) (lf 50031738724379) (lf 50031738724379)) (lf 833265998702641304) (lf 1585320401323098192) (lf 3228003)) (node (lf 352291) (lf 1745097) (lf 110016824881924623227781164) (lf 100066027552796))) (node (node (node (lf 13624369291) (lf 11677958190) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 62128917192777) (lf 3227907)) (node (node (lf 47830836387863) (lf 119861129461846) (lf 47830836387863) (lf 47830836387863)) (lf 4094074931) (lf 66526963769417) (lf 3506491)) (node (lf 981870491076804746) (lf 35738222026797) (lf 958565) (lf 3408241)) (node (lf 1482921) (lf 1646665) (lf 141303419347177) (lf 286750)))) (node (node (node (node (lf 1335435) (lf 11678277678) (lf 1335435) (lf 1335435)) (lf 8486322021408760414342) (lf 58829979639883) (lf 16376553698)) (node (node (lf 9597722761) (lf 119859250413626) (lf 9597722761) (lf 9597722761)) (lf 1360113478899417126) (lf 1744981) (lf 3375385)) (node (node (lf 48932092846101) (lf 1876064) (lf 48932092846101) (lf 48932092846101)) (lf 3691405335) (lf 999920078253867210) (lf 3342663)) (node (lf 8117288054694580748428) (lf 864795044384964764) (lf 108807456308923179341512744) (lf 3506557))) (node (node (node (lf 13355786375) (lf 1876131) (lf 13355786375) (lf 13355786375)) (lf 15637881001) (lf 5167996941) (lf 991287)) (node (node (lf 936845490254889096) (lf 15369502784) (lf 936845490254889096) (lf 936845490254889096)) (lf 62125695688745) (lf 1761367) (lf 3195173)) (node (node (lf 119309428007049) (lf 1876088) (lf 119309428007049) (lf 119309428007049)) (lf 35737953443865) (lf 53332555702301) (lf 3473755)) (node (lf 53328528793625) (lf 1153027620096901280) (lf 129207851638955) (lf 10201374744))) (node (node (node (lf 1812062219) (lf 11677491246) (lf 1812062219) (lf 1812062219)) (lf 102815948431499) (lf 8707854109071898132620) (lf 13872496542763149099064)) (node (node (lf 1220629) (lf 1015875) (lf 1220629) (lf 1220629)) (lf 16174686381) (lf 999917878962176150) (lf 3457327)) (node (node (lf 50029859659787) (lf 16241361010) (lf 50029859659787) (lf 50029859659787)) (lf 33539064422427) (lf 12986944727638820388896) (lf 3309929)) (node (lf 1400995) (lf 1876181) (lf 132507057627309) (lf 10469621788))) (node (node (node (lf 1207006484530044938) (lf 12214452278) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 7315267629) (lf 1728595) (lf 3350935)) (node (node (lf 47830836371463) (lf 126458199326806) (lf 47830836371463) (lf 47830836371463)) (lf 7852204085) (lf 119311441764505) (lf 3350935)) (node (lf 1286173) (lf 68723570860077) (lf 2007269) (lf 3539313)) (node (lf 1876149) (lf 5973352521) (lf 132506789224625) (lf 12482723870)))) (node (node (node (node (lf 1006706695) (lf 12483584058) (lf 1006706695) (lf 1006706695)) (lf 3825606697) (lf 99740291233316286277107722) (lf 68727597867123)) (node (node (lf 14027071631) (lf 126456320278586) (lf 14027071631) (lf 14027071631)) (lf 97318524510375) (lf 7852466261) (lf 3293467)) (node (node (lf 84628054252200188107194376) (lf 16241279072) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12349530278) (lf 990912328639266970) (lf 3408207)) (node (lf 8117414157133615890572) (lf 1441187618913452080) (lf 1080992019110461640) (lf 10200793112))) (node (node (node (lf 11208417415) (lf 15704809578) (lf 11208417415) (lf 11208417415)) (lf 32438747504683) (lf 7315628109) (lf 843863)) (node (node (lf 5570207763) (lf 133053792796736) (lf 5570207763) (lf 5570207763)) (lf 11216124826914795126824) (lf 5973401623) (lf 3326245)) (node (node (lf 7969822186296669536392) (lf 131956831289446) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719541) (lf 121510666338508) (lf 3375457)) (node (lf 53330676293661) (lf 614467) (lf 129207784521898) (lf 131951596797976))) (node (node (node (lf 9597722763) (lf 11677728814) (lf 9597722763) (lf 9597722763)) (lf 129204361715851) (lf 1504245711217672206) (lf 1711436585126035516)) (node (node (lf 99516339658901) (lf 827470) (lf 99516339658901) (lf 99516339658901)) (lf 16174817457) (lf 1777753) (lf 3162419)) (node (lf 102814874558611) (lf 1414162721943142426) (lf 106994141370980030466244642) (lf 3457387)) (node (lf 368681) (lf 56630687948871) (lf 1080994217999302828) (lf 10469810204))) (node (node (node (lf 11611119757) (lf 12214640694) (lf 11611119757) (lf 11611119757)) (lf 11879686315) (lf 102158438002440724053245970) (lf 3383707)) (node (node (lf 118207768879251) (lf 14362280022) (lf 118207768879251) (lf 118207768879251)) (lf 12685090997) (lf 1794139) (lf 3473729)) (node (lf 85837127663781805736230924) (lf 68723839311917) (lf 128108608643271) (lf 3252619)) (node (lf 100617059377319) (lf 15638012103) (lf 1153054011597390000) (lf 14362001438))))) (node (node (node (node (node (lf 155655) (lf 15435874334) (lf 155655) (lf 155655)) (lf 127004935774343) (lf 15638143177) (lf 7852679219)) (node (node (lf 43432789794827) (lf 133053121708086) (lf 43432789794827) (lf 43432789794827)) (lf 15906250925) (lf 133605361377491) (lf 3277077)) (node (node (lf 118209782145159) (lf 126458467762266) (lf 118209782145159) (lf 118209782145159)) (lf 16443154581) (lf 1558295504352788506) (lf 3195205)) (node (lf 121506572230797) (lf 106115557187741) (lf 127558852821158) (lf 3449251))) (node (node (node (lf 4764852231) (lf 1335374) (lf 4764852231) (lf 4764852231)) (lf 12416524455) (lf 128657491853515) (lf 112434528969722038816768052)) (node (node (lf 11879587977) (lf 12483264570) (lf 11879587977) (lf 11879587977)) (lf 96768768688270) (lf 14832804051) (lf 3359007)) (node (node (lf 101715094462601) (lf 15704342629) (lf 101715094462601) (lf 101715094462601)) (lf 1515577) (lf 68725987057755) (lf 3277139)) (node (lf 1288047087694561294) (lf 141300197728441) (lf 58830516477995) (lf 102264782405656))) (node (node (node (lf 10268778631) (lf 983075) (lf 10268778631) (lf 10268778631)) (lf 58827831861259) (lf 13758980237) (lf 8121131097)) (node (node (lf 5570256915) (lf 14630469699) (lf 5570256915) (lf 5570256915)) (lf 11879702697) (lf 122610110881943) (lf 3162411)) (node (node (lf 17044376608779) (lf 133056611369066) (lf 17044376608779) (lf 17044376608779)) (lf 106115288703129) (lf 14967062742) (lf 3514795)) (node (lf 12953329817) (lf 696397) (lf 68727060930637) (lf 10469269532))) (node (node (node (lf 11476787339) (lf 131953073193006) (lf 11476787339) (lf 11476787339)) (lf 8633913991695749628042) (lf 62127843434569) (lf 3162371)) (node (node (lf 17044108140563) (lf 16241279054) (lf 17044108140563) (lf 17044108140563)) (lf 92487031301390908245950482) (lf 66526426882073) (lf 3359035)) (node (lf 120409073868947) (lf 12550750362) (lf 827491) (lf 3342701)) (node (lf 1417379) (lf 127008023044231) (lf 1657386792527921200) (lf 133051376877596)))) (node (node (node (node (lf 1204359) (lf 983070) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 1663051) (lf 7718199347)) (node (node (lf 11745222795) (lf 12482797626) (lf 11745222795) (lf 11745222795)) (lf 8707709976289488486540) (lf 981902380739747986) (lf 3211543)) (node (node (lf 1253401) (lf 14630715482) (lf 1253401) (lf 1253401)) (lf 3825655847) (lf 122610245066955) (lf 3342661)) (node (lf 121508719730837) (lf 106115557073053) (lf 66528037642343) (lf 3391869))) (node (node (node (lf 9597689991) (lf 14631067738) (lf 9597689991) (lf 9597689991)) (lf 11879653513) (lf 1679437) (lf 991347)) (node (node (lf 936836692953890952) (lf 119859653066816) (lf 936836692953890952) (lf 936836692953890952)) (lf 35737416622125) (lf 16443482325) (lf 3490079)) (node (node (lf 119307280490633) (lf 16241279077) (lf 119307280490633) (lf 119307280490633)) (lf 66524279136281) (lf 68725987057749) (lf 3277145)) (node (lf 35736342749213) (lf 141300197695649) (lf 1630361895557480490) (lf 117657945423896))) (node (node (node (lf 1138699) (lf 100067235512366) (lf 1138699) (lf 1138699)) (lf 102816082665643) (lf 15906611405) (lf 8120901689)) (node (node (lf 14161207443) (lf 16107044931) (lf 14161207443) (lf 14161207443)) (lf 16174686383) (lf 118211661586583) (lf 3359023)) (node (node (lf 32437673615379) (lf 16107110512) (lf 32437673615379) (lf 32437673615379)) (lf 864792845495894168) (lf 1585320401323098144) (lf 3309923)) (node (lf 417827) (lf 1876169) (lf 132507057873101) (lf 102265050841116))) (node (node (node (lf 13624500363) (lf 102266795671606) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 16174948557) (lf 3260675)) (node (node (lf 30238650327059) (lf 14362083414) (lf 30238650327059) (lf 30238650327059)) (lf 7852171315) (lf 53332287234073) (lf 3522875)) (node (lf 981886983818403986) (lf 35738222026781) (lf 1876195) (lf 3457393)) (node (lf 1876137) (lf 5973286983) (lf 132507057856721) (lf 1335326)))) (node (node (node (node (lf 1335443) (lf 12214255651) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 50033081278475) (lf 16376553682)) (node (node (lf 10805698697) (lf 12483035194) (lf 10805698697) (lf 10805698697)) (lf 1360113478899417102) (lf 5973385299) (lf 3424537)) (node (node (lf 84626873552489231146975240) (lf 15435874400) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3691307031) (lf 8191345281055680184474) (lf 3162443)) (node (lf 8117414157133615939732) (lf 1581121) (lf 108807751456828358694338600) (lf 3539325))) (node (node (node (lf 10134610055) (lf 15435874339) (lf 10134610055) (lf 10134610055)) (lf 15637749897) (lf 6241787981) (lf 942183)) (node (node (lf 936845490254872712) (lf 126456722931776) (lf 936845490254872712) (lf 936845490254872712)) (lf 62126769446959) (lf 5973401683) (lf 3227941)) (node (node (lf 6789122479188201341064) (lf 1015909) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023593) (lf 68725987057693) (lf 3490139)) (node (lf 53330676293663) (lf 1153027620096835744) (lf 129758144512202) (lf 15369175064))) (node (node (node (lf 2885804043) (lf 11677581358) (lf 2885804043) (lf 2885804043)) (lf 129205167038635) (lf 1504246261309063238) (lf 1711436585663037532)) (node (node (lf 10182981059645284720658) (lf 14362001486) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12953460905) (lf 972895731106496662) (lf 3506479)) (node (node (lf 50031738740763) (lf 1015928) (lf 50031738740763) (lf 50031738740763)) (lf 1414163272303001642) (lf 1859683) (lf 3342697)) (node (lf 1859747) (lf 125358554317000) (lf 1080994218402152652) (lf 117658213859356))) (node (node (node (lf 10537246859) (lf 117659958689846) (lf 10537246859) (lf 10537246859)) (lf 7315365933) (lf 63228026200147) (lf 3482023)) (node (node (lf 47832447049751) (lf 128657222615126) (lf 47832447049751) (lf 47832447049751)) (lf 4094074901) (lf 119311441666201) (lf 3375425)) (node (lf 85837127537679366701088780) (lf 68723570860061) (lf 1892455) (lf 3359091)) (node (lf 1026919682631073954) (lf 7047159881) (lf 1153054011597586640) (lf 12885426206)))) (node (node (node (node (lf 2617319431) (lf 12885426211) (lf 2617319431) (lf 2617319431)) (lf 3288670217) (lf 129207314784459) (lf 68727329415253)) (node (node (lf 14027202703) (lf 128655343566906) (lf 14027202703) (lf 14027202703)) (lf 97318524510351) (lf 5973385237) (lf 3375389)) (node (node (lf 84122774184073) (lf 983136) (lf 84122774184073) (lf 84122774184073)) (lf 12349530262) (lf 999919527894007962) (lf 3457359)) (node (lf 18144022454287) (lf 1441187618913452064) (lf 1049465172316979368) (lf 10200834072))) (node (node (node (lf 13355901063) (lf 16107044899) (lf 13355901063) (lf 13355901063)) (lf 58827026571307) (lf 7315496973) (lf 843831)) (node (node (lf 1812127763) (lf 12885884992) (lf 1812127763) (lf 1812127763)) (lf 106114751783085) (lf 5839151127) (lf 3162407)) (node (node (lf 7969822190145161576584) (lf 133056342933606) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974297) (lf 121510666338460) (lf 3408225)) (node (lf 53330676293657) (lf 680003) (lf 1941613) (lf 133051108442136))) (node (node (node (lf 10403029131) (lf 11677769774) (lf 10403029131) (lf 10403029131)) (lf 129205167022219) (lf 1712209) (lf 2105567)) (node (node (lf 117108525703317) (lf 1876046) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827497320616) (lf 53332287348821) (lf 3309875)) (node (lf 120407060603027) (lf 103916399583387) (lf 133606435250403) (lf 3506539)) (node (lf 434217) (lf 98531217821732469624815622) (lf 1974385) (lf 15369207836))) (node (node (node (lf 13758603405) (lf 15369420854) (lf 13758603405) (lf 13758603405)) (lf 12684992683) (lf 120410953392339) (lf 3178761)) (node (node (lf 100615582834823) (lf 14362312790) (lf 100615582834823) (lf 100615582834823)) (lf 12416622741) (lf 51133398212635) (lf 3506497)) (node (lf 103914654638235) (lf 68723839311901) (lf 128108608643239) (lf 3277175)) (node (lf 96218610196615) (lf 13490512009) (lf 1153054011328954544) (lf 14630469662))))) (node (node (node (node (node (lf 286727) (lf 15704342558) (lf 286727) (lf 286727)) (lf 100617059360903) (lf 14564270217) (lf 64329148424243)) (node (node (lf 25840603750407) (lf 12214796342) (lf 25840603750407) (lf 25840603750407)) (lf 12684992653) (lf 120410953375891) (lf 3293461)) (node (node (lf 819738705199775878) (lf 128657491050586) (lf 819738705199775878) (lf 819738705199775878)) (lf 1098981675520925844) (lf 121510733439179) (lf 3227973)) (node (lf 121508719730843) (lf 103916399665309) (lf 127558852591782) (lf 3187075))) (node (node (node (lf 2617434119) (lf 14362001443) (lf 2617434119) (lf 2617434119)) (lf 11342766217) (lf 119860459298954) (lf 134706483601589)) (node (node (lf 14027202697) (lf 12885450816) (lf 14027202697) (lf 14027202697)) (lf 96768768655502) (lf 16443416787) (lf 3408159)) (node (node (lf 119307280507017) (lf 15705350250) (lf 119307280507017) (lf 119307280507017)) (lf 35737953558581) (lf 53332555816989) (lf 3293523)) (node (lf 1288046537603203086) (lf 141300197728433) (lf 1630362445917470794) (lf 105563317338136))) (node (node (node (lf 11342651529) (lf 1335416) (lf 11342651529) (lf 11342651529)) (lf 90067113590792198824411146) (lf 14832771277) (lf 8121131065)) (node (node (lf 5570453523) (lf 786499) (lf 5570453523) (lf 5570453523)) (lf 132503030849705) (lf 119311441649815) (lf 3244331)) (node (node (lf 32437673631771) (lf 15704457322) (lf 32437673631771) (lf 32437673631771)) (lf 106115288604825) (lf 53332555800657) (lf 3539297)) (node (lf 105563922071704) (lf 11953940565911115726914) (lf 110016382146554406048989228) (lf 10940022812))) (node (node (node (lf 13624270987) (lf 133052584837166) (lf 13624270987) (lf 13624270987)) (lf 1417261) (lf 62128917192783) (lf 3187075)) (node (node (lf 17044108140551) (lf 983118) (lf 17044108140551) (lf 17044108140551)) (lf 1482805) (lf 66526963769429) (lf 3391803)) (node (lf 120409073868939) (lf 1548349) (lf 860261) (lf 3285391)) (node (lf 1482915) (lf 117661167575174) (lf 1657386792527724592) (lf 10469965852)))) (node (node (node (node (lf 1335431) (lf 1015838) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 50033081294923) (lf 13651113095330339110962)) (node (node (lf 11745222791) (lf 12482887738) (lf 11745222791) (lf 11745222791)) (lf 1433647) (lf 1089988771796639890) (lf 3277079)) (node (node (lf 48929945346069) (lf 14630748250) (lf 48929945346069) (lf 48929945346069)) (lf 3825655831) (lf 122610245066907) (lf 3162439)) (node (lf 121508719730829) (lf 864795044787683500) (lf 66528037642313) (lf 3416479))) (node (node (node (lf 10134560903) (lf 786467) (lf 10134560903) (lf 10134560903)) (lf 15637815465) (lf 5436448843) (lf 991335)) (node (node (lf 936845489046913160) (lf 12885688384) (lf 936845489046913160) (lf 936845489046913160)) (lf 62125695688749) (lf 14832803989) (lf 3522847)) (node (node (lf 119309428007061) (lf 16242221170) (lf 119309428007061) (lf 119309428007061)) (lf 35737953542169) (lf 53332555767837) (lf 3359067)) (node (lf 53328528793629) (lf 869298094524989600) (lf 130307900334251) (lf 119856968712216))) (node (node (node (lf 1006739467) (lf 102266258800686) (lf 1006739467) (lf 1006739467)) (lf 96218878664843) (lf 14832738445) (lf 66528306077785)) (node (node (lf 14161240211) (lf 16241279043) (lf 14161240211) (lf 14161240211)) (lf 12953460909) (lf 122609976533143) (lf 3408175)) (node (node (lf 50029859659795) (lf 16107143280) (lf 50029859659795) (lf 50029859659795)) (lf 864792845361676440) (lf 1585320401323032608) (lf 3342691)) (node (lf 811043) (lf 1745101) (lf 132507057873069) (lf 105563585773596))) (node (node (node (lf 7453250302387237781643) (lf 105565330604086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094042157) (lf 16174948553) (lf 3293443)) (node (node (lf 47830836371475) (lf 14362124374) (lf 47830836371475) (lf 47830836371475)) (lf 4094107701) (lf 66526963769369) (lf 3277117)) (node (lf 981886983818403978) (lf 68723839311931) (lf 1908965) (lf 3482023)) (node (lf 1482925) (lf 7047028807) (lf 141303419347121) (lf 11677319198)))) (node (node (node (node (lf 89070240874630) (lf 12215148598) (lf 89070240874630) (lf 89070240874630)) (lf 3288670247) (lf 58829174300683) (lf 16309305554)) (node (node (lf 11879440521) (lf 12483076154) (lf 11879440521) (lf 11879440521)) (lf 1360113478899384334) (lf 7852433491) (lf 3522841)) (node (node (lf 84628054252200188107210772) (lf 15704342624) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107859607) (lf 999920078253867162) (lf 3342667)) (node (lf 8117414157133615939724) (lf 35738222010417) (lf 132506789404873) (lf 3383707))) (node (node (node (lf 11208351879) (lf 15436374118) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123400) (lf 7315529805) (lf 942167)) (node (node (lf 1543675923) (lf 128655746220096) (lf 1543675923) (lf 1543675923)) (lf 62126769446957) (lf 5973401671) (lf 3260709)) (node (node (lf 7969714099905612644488) (lf 1876092) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023577) (lf 121510733455517) (lf 3539291)) (node (lf 35736342732825) (lf 1153027619828400288) (lf 129758144512170) (lf 126454038577176))) (node (node (node (lf 2885902347) (lf 117659421818926) (lf 2885902347) (lf 2885902347)) (lf 102816082649227) (lf 1504246261309063182) (lf 1711436585663037500)) (node (node (lf 10182981059645553156114) (lf 14630469710) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132504104607913) (lf 999917878962077846) (lf 3522863)) (node (lf 50031738707987) (lf 1414163272303001626) (lf 106993846205060452603936802) (lf 3359083)) (node (lf 368675) (lf 1630279) (lf 1080994218402152620) (lf 119857237147676))) (node (node (node (lf 95118293049483) (lf 119858981978166) (lf 95118293049483) (lf 95118293049483)) (lf 7315234829) (lf 63228026216531) (lf 3514795)) (node (node (lf 84023517546404981246148614) (lf 131955757547606) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7852236853) (lf 119311374647496) (lf 3408193)) (node (lf 85837127663781805736280084) (lf 35738221977629) (lf 7047274567) (lf 3309941)) (node (lf 1368103) (lf 14027399367) (lf 1153054011597586608) (lf 548894)))) (node (node (node (node (lf 4764803079) (lf 12886237248) (lf 4764803079) (lf 4764803079)) (lf 7046832169) (lf 120410282221707) (lf 68727329415221)) (node (node (lf 11879424137) (lf 131953878499386) (lf 11879424137) (lf 11879424137)) (lf 96218744414351) (lf 6241820693) (lf 3391773)) (node (node (lf 101715094462613) (lf 1015904) (lf 101715094462613) (lf 101715094462613)) (lf 101167352037526) (lf 1810525) (lf 3490127)) (node (lf 17044242358287) (lf 1441187618913386528) (lf 1080992018976014504) (lf 10939990040))) (node (node (node (lf 13356032135) (lf 16107462768) (lf 13356032135) (lf 13356032135)) (lf 58827831877675) (lf 14027432139) (lf 712759)) (node (node (lf 3422740499) (lf 12885917760) (lf 3422740499) (lf 3422740499)) (lf 11879702701) (lf 5839052823) (lf 3211559)) (node (node (lf 7969822190145161560200) (lf 15436021862) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719529) (lf 121510666272924) (lf 3440993)) (node (lf 10805813401) (lf 811075) (lf 68727060930667) (lf 10201530392))) (node (node (node (lf 11476770955) (lf 15369355310) (lf 11476770955) (lf 11476770955)) (lf 6862972516324592599178) (lf 53331750412365) (lf 2097374)) (node (node (lf 954862087250813074) (lf 15435874382) (lf 954862087250813074) (lf 954862087250813074)) (lf 32439284441139) (lf 53332287348809) (lf 3326259)) (node (lf 102814874558603) (lf 12617998506) (lf 1053968771944571042) (lf 3539307)) (node (lf 434221) (lf 127008023060679) (lf 62129722695761) (lf 126454307012636))) (node (node (node (lf 112711552966797) (lf 126456051843126) (lf 112711552966797) (lf 112711552966797)) (lf 11611234445) (lf 133605092925651) (lf 3244301)) (node (node (lf 118207768879239) (lf 14630518874) (lf 118207768879239) (lf 118207768879239)) (lf 16443187381) (lf 1558296054712647754) (lf 3522881)) (node (lf 121506840682651) (lf 95509714816837451367415836) (lf 128108608413863) (lf 3309943)) (node (lf 127005338443943) (lf 14564335817) (lf 1990771) (lf 786462))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044894) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875364007) (lf 15638012041) (lf 7718330451)) (node (node (lf 43432789794823) (lf 12214829110) (lf 43432789794823) (lf 43432789794823)) (lf 15906349229) (lf 133605092909203) (lf 3326229)) (node (node (lf 963853893275631750) (lf 131956025983066) (lf 963853893275631750) (lf 963853893275631750)) (lf 1499191) (lf 121510733439131) (lf 3260741)) (node (lf 121508719763613) (lf 103916399599773) (lf 127008761233574) (lf 3219847))) (node (node (node (lf 4764917767) (lf 14362632278) (lf 4764917767) (lf 4764917767)) (lf 15637749927) (lf 128656552321162) (lf 134706416615636)) (node (node (lf 14027202721) (lf 12885540928) (lf 14027202721) (lf 14027202721)) (lf 96218677297294) (lf 14832836821) (lf 3440927)) (node (node (lf 119309428007063) (lf 16107044965) (lf 119309428007063) (lf 119309428007063)) (lf 35737953558553) (lf 68725718605909) (lf 3342675)) (node (lf 1318945) (lf 141300197728417) (lf 1630362445917470762) (lf 10201096216))) (node (node (node (lf 13490135177) (lf 1015843) (lf 13490135177) (lf 13490135177)) (lf 90068884478223274941366282) (lf 15906513101) (lf 8121032793)) (node (node (lf 10403094675) (lf 15435874371) (lf 10403094675) (lf 10403094675)) (lf 12953460911) (lf 122609976631495) (lf 3326251)) (node (node (lf 50029859676187) (lf 15704490090) (lf 50029859676187) (lf 50029859676187)) (lf 864792845495992472) (lf 53332287299617) (lf 3162467)) (node (lf 319523) (lf 1679561) (lf 110016824868412175078228012) (lf 95667980976156))) (node (node (node (lf 11476885643) (lf 11677925422) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 62128917192781) (lf 3195139)) (node (node (lf 30238650343447) (lf 1015886) (lf 30238650343447) (lf 30238650343447)) (lf 3825639475) (lf 53332287332377) (lf 3473723)) (node (lf 837755303000948874) (lf 35738222026805) (lf 893029) (lf 3375473)) (node (lf 1417385) (lf 126457260597382) (lf 1657386792259289136) (lf 10469998620)))) (node (node (node (node (lf 1204363) (lf 11677319203) (lf 1204363) (lf 1204363)) (lf 8486285992611741450374) (lf 58829174317131) (lf 134156727894226)) (node (node (lf 95667109314694) (lf 117660227125306) (lf 95667109314694) (lf 95667109314694)) (lf 26941189349391) (lf 1089990970819895442) (lf 3293463)) (node (node (lf 48932092846103) (lf 827488) (lf 48932092846103) (lf 48932092846103)) (lf 3691405351) (lf 122610245001371) (lf 3211591)) (node (lf 6936696433977169445004) (lf 851282596235411612) (lf 66528037642281) (lf 3473789))) (node (node (node (lf 11208302727) (lf 1335392) (lf 11208302727) (lf 11208302727)) (lf 12416524425) (lf 6241755211) (lf 991319)) (node (node (lf 936845490254889100) (lf 12885729344) (lf 936845490254889100) (lf 936845490254889100)) (lf 35737416622121) (lf 9003002018649834406036) (lf 3178789)) (node (node (lf 119309428072601) (lf 983141) (lf 119309428072601) (lf 119309428072601)) (lf 66524816023605) (lf 68725987057741) (lf 3391835)) (node (lf 35736342749209) (lf 1153027620096901296) (lf 130307900137643) (lf 10201333784))) (node (node (node (lf 2885787659) (lf 105564793733166) (lf 2885787659) (lf 2885787659)) (lf 129204361732267) (lf 15906480269) (lf 66527500640313)) (node (node (lf 945840594210685075) (lf 983107) (lf 945840594210685075) (lf 945840594210685075)) (lf 132504104607917) (lf 999917878962176198) (lf 3440943)) (node (node (lf 32437673615371) (lf 16241328242) (lf 32437673615371) (lf 32437673615371)) (lf 1531963) (lf 1585320401054597152) (lf 3211625)) (node (lf 1368227) (lf 1876173) (lf 130307900154029) (lf 10469531676))) (node (node (node (lf 1207006483456303114) (lf 12214362166) (lf 1207006483456303114) (lf 1207006483456303114)) (lf 3288702989) (lf 131955422757064) (lf 3326211)) (node (node (lf 30238650327047) (lf 15369683030) (lf 30238650327047) (lf 30238650327047)) (lf 3825639445) (lf 103972048106303450790821912) (lf 3326269)) (node (lf 981886983751221386) (lf 68723570860085) (lf 1941733) (lf 3506545)) (node (lf 1876141) (lf 4899528713) (lf 141303419314353) (lf 12214255646)))) (node (node (node (node (lf 1105927) (lf 12482723875) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 99739700883462732043010058) (lf 2007157)) (node (node (lf 14026924169) (lf 15369453626) (lf 14026924169) (lf 14026924169)) (lf 1360112928808026126) (lf 5704933397) (lf 3244315)) (node (node (lf 84628054252200188107210760) (lf 16107044960) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101167352037526) (lf 999920078253801626) (lf 3359055)) (node (lf 8117414155484147122316) (lf 35738221944865) (lf 132506789404841) (lf 85772107743256))) (node (node (node (lf 13355835527) (lf 15704342563) (lf 13355835527) (lf 13355835527)) (lf 1400875) (lf 5436448781) (lf 942135)) (node (node (lf 1812111379) (lf 131954281152576) (lf 1812111379) (lf 1812111379)) (lf 62126769446953) (lf 48934106488855) (lf 3309861)) (node (node (lf 7969822190145161576596) (lf 128658296356966) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 94300641405253634983526424) (lf 121510733389981) (lf 3318163)) (node (lf 53328528777241) (lf 581699) (lf 129758144315562) (lf 128653061865496))) (node (node (node (lf 5033385995) (lf 119858445107246) (lf 5033385995) (lf 5033385995)) (lf 129205167055019) (lf 1504246261309030414) (lf 1711436585662906428)) (node (node (lf 86321931657363) (lf 786510) (lf 86321931657363) (lf 86321931657363)) (lf 16174686377) (lf 999917328870719638) (lf 3326257)) (node (lf 85232590957988797898440714) (lf 1414163272302936090) (lf 106994141352965631956762658) (lf 3391851)) (node (lf 434211) (lf 47834058006599) (lf 1067481769849749676) (lf 10469769244))) (node (node (node (lf 112710479093899) (lf 12214599734) (lf 112710479093899) (lf 112710479093899)) (lf 90673421238059478307651596) (lf 63228026183699) (lf 3547567)) (node (node (lf 100615582834835) (lf 133055269191766) (lf 100615582834835) (lf 100615582834835)) (lf 93091568025198314593337364) (lf 119311240331416) (lf 3440961)) (node (lf 85837127663781805736280076) (lf 68723839311925) (lf 6912794663) (lf 3342709)) (node (lf 88859811120682653817520134) (lf 14564270279) (lf 1085497268139327664) (lf 639006)))) (node (node (node (node (lf 1543626759) (lf 1335363) (lf 1543626759) (lf 1543626759)) (lf 7046897705) (lf 129206375243915) (lf 68727597867093)) (node (node (lf 14026907785) (lf 133053390143546) (lf 14026907785) (lf 14026907785)) (lf 792729753094504590) (lf 7852433429) (lf 3490077)) (node (node (lf 119307280507029) (lf 15435874405) (lf 119307280507029) (lf 119307280507029)) (lf 101167352037526) (lf 53332555817045) (lf 3539279)) (node (lf 1288047087694594070) (lf 1441187618644951072) (lf 1925227) (lf 95667712540696))) (node (node (node (lf 22541666164743) (lf 16241279011) (lf 22541666164743) (lf 22541666164743)) (lf 58827831894059) (lf 14832738507) (lf 13798705061769037660214)) (node (node (lf 5570224147) (lf 639043) (lf 5570224147) (lf 5570224147)) (lf 132503030849709) (lf 122610110882003) (lf 3309863)) (node (node (lf 1269787) (lf 15436054630) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 121510263619740) (lf 3473761)) (node (lf 106113677893785) (lf 630857) (lf 68726792478797) (lf 10201563160))) (node (node (node (lf 13624254603) (lf 126455514972206) (lf 13624254603) (lf 13624254603)) (lf 8633859947400709554314) (lf 62127843434573) (lf 17248952513)) (node (node (lf 954862087519248530) (lf 15704342606) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225878454323) (lf 66526963769431) (lf 3473717)) (node (lf 120407060603019) (lf 12617998490) (lf 1089997568963535010) (lf 3244397)) (node (lf 10773348927599370633250) (lf 118210990497927) (lf 62129454063665) (lf 128653330300956))) (node (node (node (lf 1171471) (lf 128655075131446) (lf 1171471) (lf 1171471)) (lf 15906218155) (lf 118211795902611) (lf 3293453)) (node (node (lf 118209782161559) (lf 14630559834) (lf 118209782161559) (lf 118209782161559)) (lf 12685058197) (lf 1558296054712647706) (lf 3547567)) (node (lf 103914386186389) (lf 106115557187765) (lf 127008828350631) (lf 3342711)) (node (lf 100616656707719) (lf 15638077641) (lf 7852679267) (lf 827422))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x114a4aac5670b8d 0xff41e9495788ca 0x256e3ca86a292b3 0x257e0cf895d8de6) (w 0x1bca4b0c4ed0f69 0x13b43dc49638f2a 0x67a4b2c94b122e 0x22840d9896782a6)) (q (w 0x1bf24b4c90b1016 0x258448946fd8cee 0x19d437d4961927a 0xd7a4b5c6ab073e) (w 0x1e0c3c0496d827e 0x25be0a988928f03 0x16024b8c3fd09ed 0x13cc1e949738ab6))) (q (q (w 0x25de3ca86ca92eb 0x1ce24bcc1b30a9d 0x25f60d1897b92b6 0xc6a371c7950dc5) (w 0x1b2a4bfc3210446 0xc8c18d498192c6 0x2616113859c9307 0x1d9a4c3c43d12b1)) (q (w 0x11441e949898f2a 0x263607b831a9317 0x263e30a857f0641 0x1d7a356c6770d59) (w 0xf142e387050ef2 0x264612b82a68b8f 0x4fc4c9c23706c1 0x1a8c36581a10526)))) (q (q (q (w 0x81418f49958cf2 0x25dc3b3499781f6 0x266e159839e9333 0x267648385250fc1) (w 0x267e368876d0d51 0x1f524d0c36b0fc1 0xc824d1c39b06d6 0x3f426a49a583ea)) (q (w 0x18b431788f0934f 0x24f431c88f89353 0x54c0d049ab9352 0x21524d7c1b3135b) (w 0x22124d8c8670c5e 0x21ca4d9c62f0c7a 0x26d64d988f90c62 0x26de316863110f9))) (q (q (w 0x26dc442863b1279 0x26e60308516936f 0x179a4ddc23f0525 0x1d9c1cf854f0c9e) (w 0x1612327c6f30e72 0x156c48149bd8412 0x26fe315862d1212 0xb8c35787850db1)) (q (w 0xdb41cc46d983be 0x270e17e86289383 0x2716310836f0ca9 0x271e158858f0bc5) (w 0x27261fa83fd09a9 0x16f448382bf0be9 0x1942db49cb8b76 0x6841b2896c939b))))) (q (q (q (q (w 0x19cc37986a90736 0x273e36586d10cf2 0x27460d880e70345 0x160a4e9c6e30de5) (w 0x25740d149d5840e 0x1cea4ecc39d13af 0x524edc78b0f1a 0x19e43c449dd904e)) (q (w 0x27863a1874093bf 0x27962a689e38df6 0x1db438d49e7873a 0x27a616a83b48e37) (w 0x1b4c38ec7430e39 0x1a8a4f6c45713d7 0x25ec2a649df93be 0x1e2c3c686f493df))) (q (q (w 0x56c0af801493e3 0x27d63ca872c93e7 0x19d437449f78e72 0x27ee3c686e493f3) (w 0x27e439949fd8d4a 0x20644f9889093f3 0x20ae415801493e7 0x27cc0b0815902ba)) (q (w 0x27fe4fa878893e7 0x52500c8490029 0x20bc00a481d903a 0x206640c8014905f) (w 0x77c34187650d69 0xa041c7468381a6 0x1c2a501c3b1076a 0x281635c83c50ce2)))) (q (q (q (w 0x25d2503c23f1009 0x81c150497589e2 0x282e24184ce9413 0xa54368c6730da1) (w 0x25dc3c44a0d8df2 0x19e43658294941f 0x5b4007816a8d97 0xf4c418801482d7)) (q (w 0x23ec317895282db 0x1a8e4c486a29063 0x2394508c63110e1 0x285606481089427) (w 0x285e454863d10d9 0x28663f7863d0ff1 0x1b5240ac8150029 0x93415146d58cee))) (q (q (w 0x287615d83b29437 0x22a4439832911f1 0x28861038320943f 0x1aaa511c78d0f15) (w 0x1e1c35846758cea 0x246a355c1df0dc2 0x7ca512c8eb0c5e 0xf12413c8ef104e)) (q (w 0x21240f94a278e02 0x18bc4504849926a 0x18bc4054a29911e 0x202a516c7f91457) (w 0x28c63f78a2f8c62 0x19c60ef86710d71 0x1ae61e282ef0e16 0xe041d7827906b9)))))) (q (q (q (q (q (w 0x28d62b886109467 0x19c1ae4a378ad6 0xe7251dc35f1473 0x73c1904a3d93c6) (w 0x290612b85b6947f 0x290e45d862b1171 0x291643686311175 0x21dc523c6311235)) (q (w 0x22a431a88b89493 0x293616483ae9497 0xe72527c55b0b69 0x81c1524a51941a) (w 0x29563ca871694a7 0x296622b8a578e72 0x185252dc78d0e5d 0x1c6c3544a5d8ab6))) (q (q (w 0x1612530c45714bf 0xeca531c1fd0b2e 0x62c06f4a65859e 0x68a06fc2ff095a) (w 0x81c18c4a6194c2 0x29a6103858494cf 0x1f9a535c207054d 0x21a2536c36d06d6)) (q (w 0x68a3e3c7c706f6 0x1aac19b4a6f92d6 0x204400a46ab925e 0x28fe51f80149023) (w 0x23f2411c8230029 0x183a538c7d7028e 0x68a539c56b0ae2 0x134253ac295133e)))) (q (q (q (w 0x83a23fc4f108fe 0x89c2fd420f839e 0x17d41ff859a94ef 0xdfc1ae4a798bf2) (w 0xff420185fa94f7 0x29fe339876a94fb 0x2a0642a84df10cd 0x1f5c48e852911f9)) (q (w 0x9ec14385b69507 0x15bc22385d8950b 0x2a263ca8754950f 0xdcc545c23f06ad) (w 0xd2c0f48346951b 0x79c0f68348868f 0x2a3e506839e8697 0x2a4602e80630151))) (q (q (w 0x169c2f189890ea9 0x1dce3ca87729527 0x1e223cac9f10735 0xbe41c74a959512) (w 0x175e2b785d6952f 0x198a54cc2f906bd 0x1c3578a9b8f0a 0x8ec1208a9d83be)) (q (w 0x2a7e11f82968477 0x260614989810739 0x198e3328663000d 0x199633c87550b4d) (w 0x9823aaca230ed1 0x1e343664aa184f2 0x14fa372c6e51547 0xca43de4aa58946))))) (q (q (q (q (w 0x274c1ab4aa7864e 0x228411f88669553 0x212c194884e9557 0x195c54a85aa955b) (w 0x2ac61b28992955f 0x157a33bc6770dd5 0x1e222afc1d30ad6 0x1a42dc46eb8dc6)) (q (w 0x16ec2da4ab380ce 0x16e255ac655046e 0x1c5a55bc06300ca 0x19cc37c47179312) (w 0x58c28a46738ed6 0x26263b687588ed7 0x2aee2d58ab98dce 0x2af613d82810545))) (q (q (w 0x16a2170c2e106a9 0x2ae41ab4abf847e 0x1e343ab4ab98b52 0x2b0e4cc82929583) (w 0x1c823abcaa30ead 0x1c4a390c7010f0a 0x105c38087138f0a 0x17ec45b4417878a)) (q (w 0x2b162de86589547 0x146a195c32b1175 0x16f42f24ac78906 0x2b2e1b987cc9593) (w 0x2b3601c803d09ad 0x1344567c4a707a5 0x166a568c4451392 0x166e2f985f9045a)))) (q (q (q (w 0x2b4e254840507a5 0xf4a56ac1e70699 0x2b0c2f24ad78946 0xc6c111820e95b3) (w 0x1e7400a4adb8642 0xed417c83b28f3b 0x19e43c4865895bb 0x1c54d87008cf3)) (q (w 0xc043144701878a 0x1d41c5818e9537 0x7860f0801495bf 0xecc1d882290691) (w 0x2b8e1c0836095c3 0x1572502ca0503bd 0x28f42a5455d8ad6 0x14ec1e6853c947b))) (q (q (w 0x14f63a1876e8a77 0x269a3b7c48309a1 0x12ac30749a792ea 0x2b9e240851515cb) (w 0x2ba626b83f709a1 0x2812575c2c70545 0xccc24f843b04ea 0x5dc32b8659065e)) (q (w 0x1a6c3c4839b02ea 0x25ec2a54aed8de6 0x1452578c19f15df 0x67a579c51b087e) (w 0x1e343524af581d2 0x1034209870095ef 0xdec0a38aec8827 0x27f41ab4aed8356))))))) (q (q (q (q (q (q (w 0x1444034842695f3 0xdec1cd4afb8a2a 0x13f433c872c95fb 0x132c26284ae8cf3) (w 0x197c16a85f4895f 0x115452b8548898b 0x16f42d24aff88ca 0xc41fd80489603)) (q (w 0xec2582c22f1607 0x2bdc3974b07837e 0x54c28089670e5f 0x10440a3850095ef) (w 0xd8403584269613 0x196c0b08af30a36 0x1d643b687309617 0x1db62d584fd0eb3))) (q (q (w 0x9340f94b0d8822 0x2c3e10481fd002a 0x29f42fa85d107a5 0x2c4e180835c9623) (w 0x68458ac97b0a9d 0x2c660a2819e962f 0x2cc057802b0091 0x2c7629185009637)) (q (w 0x13fc58fc9f70a95 0x14f629e87409643 0x163e2c782b70bc5 0x2c8e2a78a5708a5) (w 0x67a592c2d9109d 0x11942f04b27962a 0x2cae039806c9653 0x217a596c25b06c5)))) (q (q (q (w 0x160a597c8670c5a 0x2cce1008b318b2e 0x152a59ac4610a9d 0xb4c1da4b3789da) (w 0x2cee29188689673 0x152a59ec4f90a85 0xf9c2694b3f8e76 0x18542ad8b2e9683)) (q (w 0x7fc1a0831e9687 0x2d1e1c18b06968b 0x4ca385c70b0789 0xf342124b498086) (w 0x17641018b309697 0x3fc3cf420383e6 0xe6c4f886589663 0x15325a6c36d0376))) (q (q (w 0x2d4639c8b4f88b6 0x67a5a9c3e7099d 0x1bf457e4b5592f6 0x70c1da4b578e8a) (w 0x133c01d84d096b3 0x2d5e5ab854a96b7 0x15225aec37306a9 0x2d4a5afc5e10a7a)) (q (w 0xaa40574b5396b6 0x2d8e01d831e96c3 0x83a5b2c4650bc9 0xc6418d820f8072) (w 0xc6c0f4820e96cf 0x27dc2a6420f8632 0x2dae0d987ec96d3 0xc6a5b6c33d0631))))) (q (q (q (q (w 0xec1904b6f8196 0x2ca5b9c58716e3 0x1c141e24b75834e 0x2dde32086528e0b) (w 0x15243a087430f22 0x219c429846516be 0x4da3a0c8690a46 0x1cec265854d034e)) (q (w 0x1e2c2ce878d0b02 0x18a4181865303d2 0x194a3c5c6171386 0x191c32185e10eaa) (w 0x11943c5861096f3 0x2a04276879f10a6 0x21a4291874109b2 0x156c5a185bb10ba))) (q (q (w 0x1d064338863165e 0x1e2e2c1803d07c9 0x1ce42a44b7b8b02 0x1d0423e89b096fb) (w 0x26142c347419686 0x120c4d849858b02 0x21645a1874110ae 0xf4c25286108e83)) (q (w 0x2d0c42e87410b96 0xd623a0cb2f0ab6 0x54c2804b2f82a6 0x135c07f84f696ff) (w 0x1c241e24b81899e 0x1c8639083c48e13 0x2c9252cca590a9d 0x1d0c3994b258366)))) (q (q (q (w 0x2e0e0b2851a8e67 0x1092396c9630e59 0x258e2da85b300d6 0x213c55683351661) (w 0x2cc62548b52955b 0x195a5c2c38306bd 0xe418c4b878dd6 0x3844d24b898636)) (q (w 0x15760e9855c9717 0x189a106c1cf0419 0x74c2b046278ae2 0x9760e8825c8ac3) (w 0x97a130c1d104c1 0x73c108425f83a2 0x270e2b889c28423 0x98a314c5710c51))) (q (q (w 0x15b42cc426383a2 0x16762b6859c8b33 0x174a2ecc56f0bb1 0x15bc2ea45d38ade) (w 0x2b1e2a08ac68bab 0x2a82569c57115a5 0x12ac54d4aa183a2 0x91e0e482469537)) (q (w 0xf6a2c8c5650b21 0xee420c43db876e 0x9260e482488833 0x188a2c9c5650b25) (w 0x72c17146238ad2 0x17262b385c885c7 0x11e22e2c5670b89 0x72412244798776)))))) (q (q (q (q (q (w 0x7de0e381f6848b 0x15522abc1cd0aad 0x7342ac4555839a 0x11fe07c847e8ab3) (w 0x1b625a2c0fb1689 0xe8453346d98396 0x1aae42186aa971b 0x8ea587c1d1161d)) (q (w 0xee4209423b8392 0x80e00682028827 0x1a336c66d000d 0x199c003466f8cde) (w 0x19a633480068ccf 0x77a003c66b000d 0x1ac40ef466b8d5e 0x1ac635981de8d5f))) (q (q (w 0x77a359c6b503bd 0x1b2413b41df8d6e 0xbde36f82f684ef 0xf1235ac7030789) (w 0x1dec31f43c58e0e 0x1b263be863e8d6f 0x1a7231fc77f0c7d 0x1e3413b469d8f1a)) (q (w 0x1a4e3c1869284ef 0x1a5234fc7430d3d 0x1bfc35046958dfe 0x1b7e3c287468d43) (w 0x1a2237fc7850e19 0x1e1435d46898f0a 0x1b0e3c286c28d77 0x1aba333c7870ccd)))) (q (q (q (w 0x1e1c35a46af8f0e 0x1c0e3bc87488d6b 0x1ac2334c7790cd1 0x1de438246b18ef2) (w 0x1e3b280068e0b 0xf12359c7650d65 0x1cdc33f43c58eca 0x1a1639b86848cff)) (q (w 0x1a62347c7370d1d 0x1cdc39246998e6e 0x19b639b866c8e0f 0x1a1a384c7370e11) (w 0x1bc436046878de2 0x1b1e37886c68d83 0x1b7236bc6f10dad 0x1bc437746dd8de2))) (q (q (w 0x19be378866e8ddf 0x520e7c1cf0029 0x74c00a41e583ca 0x7460e8801483a7) (w 0x520f1c1e30029 0x1fac00a46f1903e 0x1c9641a80148e1b 0x5239bc8410029)) (q (w 0x1f1400a4743907a 0x1d2642280148e8f 0x7ca00ac8390029 0x440f9400d801a) (w 0x4e00981f28023 0x15520f9c3bd0aad 0xef42ac4555877a 0x7ce2b181f28aaf))))) (q (q (q (q (w 0x155a2aac5630aa9 0x15ac2b045578ac6 0x15862b88a9a8ab3 0x1c62101c56f0405) (w 0x5245ae476594b6 0x1dee1b5839a8ef3 0x97a3bec44b0bf1 0x9ec12f477f80ce)) (q (w 0x3343c1c36306be 0xd442d44785801e 0x1e360fa831e8f0f 0x18523e2c4a315c9) (w 0x6823f5c611094a 0x20d622c881f94be 0x68c07880ed0cdd 0x20f61bc86709073))) (q (q (w 0x52432c89ff0a01 0xeca420c3730a52 0x14a458448458716 0x2b96065848a9537) (w 0x1d325aec6290c25 0x97a5c7c1f30cde 0x344084b9180c6 0x184a5c9c0110026)) (q (w 0x8dc5894b9588e2 0x2e661f184d6972f 0xe6a23bc4770825 0x104433c4b9b8dfa) (w 0x1cbc27f46798b7a 0x19642dd85f8973b 0x2e8638d8458973f 0x17e25d1c95d0735)))) (q (q (q (w 0x36c0c94ba58b9a 0x2ea613f85d8974f 0x38426a4bab8b72 0x2ebe01a81ce975b) (w 0x1d825d8c7090ea1 0x9cc5d9c5c50e12 0x2d6c0648810976b 0xe041d94bb789a2)) (q (w 0x16f42f04bb9859e 0x18045c387789777 0x67a3bcc5290c16 0x4fc28b4bbd827e) (w 0x11c42684bbf8816 0xe7c33985e69783 0x51c29484fe9787 0x2f1e1ea84d6978b))) (q (q (w 0x11e25e4c03709ad 0x1c4439383db0782 0x8c02880c30cde 0x2f2e4ab84fd0a02) (w 0x28f25c9c85d1725 0x1c8423c4bcd8372 0x2f3e20884fc8e43 0x255c5e8c02307b5)) (q (w 0x15225e9c46508aa 0x2c943f64bd593c2 0x152c22d8b258bf2 0x102c27e4bd78a92) (w 0x2d0c2ad84710b66 0x1c44061866e97b3 0x14045edc0550046 0x2bfc5e9895709fa)))))))) (q (q (q (q (q (q (q (w 0x21842c684110b52 0x21442dd874116be 0xe6a5e9c465101e 0x131c4c24bdd8376) (w 0x217c2ad865d17bf 0x21945a1862d1362 0x219c42e88610c56 0xf5423884ce97c3)) (q (w 0x219a5f1c95709fa 0x1d7c2e24be58c56 0xf742ca858097cf 0x2fae5b5884e97d3) (w 0xeca5f6c47109fd 0xf1c4b14bef85b2 0x16f4430855b17c2 0x18b45bc885f0b76))) (q (q (w 0x219427c886710d2 0x2f86431846517ca 0x114c5ec841110c1 0x3fc2dd84d507aa) (w 0x191c42f884b0bc2 0x27d453f862d0c62 0x136439c873f14aa 0x3fc19f831a97e3)) (q (w 0x2dac42786311096 0x2f8432d8bf10a9a 0x2194540886308ca 0x219c276879f17ca) (w 0x2fc62ad8be897c3 0x1d025f9c0c308f1 0x1c1c3a54bf597e2 0x169406181f308f2)))) (q (q (q (w 0x27d45448b1d09fa 0x21a4383c6530f12 0x16ec5fa88610822 0x161a5fbc85f10ca) (w 0x20445fcc3e30416 0x258c5a1841f090e 0x213a20fc55b0b66 0x2fee15482d9073e)) (q (w 0x2fce58e8bf309f9 0x2f4622a8bd108a5 0x116c2a38bfb0bf1 0x1cc437e871b17a2) (w 0x1c3c3918bf30e6a 0x1c1c2df86b5078a 0x21a4208885110b6 0x212c5fb841f10c2))) (q (q (w 0x18c4325864310be 0x137c27484f90c5a 0x2f944328a8109ca 0x9122a3cbe110ce) (w 0x7cc1cd85ab06da 0x1b143a586fd1312 0x1c2439a87310b82 0x10ac27e87070e0a)) (q (w 0x20441e984110096 0x11c423e848710c2 0x134420f83e307ba 0x212c07f8bf709aa) (w 0x18c4325864310be 0x213c4348b6b0c5a 0x2f842a3865b0cbe 0x137c27284ed0f3e))))) (q (q (q (q (w 0x217426c8a8109d2 0x13e4433885110b6 0x2f422a3cbe510ca 0x13f4280895717b6) (w 0x218420885a915fe 0xfa41ee858912e6 0x21442dd8bd316be 0x16fe42f8465101e)) (q (w 0x21842088bcb15fd 0x27d454485bf17b2 0x18bc39c885f14aa 0x11942a4862d1362) (w 0x2194433880f10a2 0x17ea2dfc54717ca 0x21a2382c65f05b2 0x1c1e2dd84950ca6))) (q (q (w 0x107a57fc65f17d5 0x30c5c7441f97ea 0x13f42d280510046 0x2a2422984550a02) (w 0x152439c8a5513ea 0x154c30a4b6b8822 0x1e2454485a5171f 0x30c23887210e0e)) (q (w 0x214442d850109fa 0x194a383c5bb10ca 0x21a43848bcb8c3e 0x1e242d281f30e96) (w 0x1c1c39889f51312 0x2184433885110b6 0x13e4432885f083e 0x2dac230845d0b76)))) (q (q (q (w 0x151c40788510b76 0x107c43084110c5e 0x18b442f86311096 0x16fc43189b110ce) (w 0x1c1e27c8be510ca 0x1c3c23c83c117a1 0x30c00386670e46 0x140427e80510046)) (q (w 0x29544fa845308aa 0x2f5a011c5490e72 0xc6a1e0c54b15fe 0xb643288323155a) (w 0x219c2f985f90b12 0xd944c9884c8e1f 0x154c32b836d0b56 0x197c30a884f10d2))) (q (q (w 0x2a2451187810e1e 0xf0439c873b0e7a 0x30c2388721092a 0x216c28084fd027e) (w 0x107c430841110a2 0x30e27c88651096 0x30a1e0caff1649 0xf042a5873913ea)) (q (w 0x8c22d846108ba 0x107c43084110e0e 0x26c4317885f1096 0x16fc431862d0c62) (w 0x219c40788510a8e 0x8e5f2886509f2 0x1612061c55b0b65 0x3fc26a43c18402)))))) (q (q (q (q (q (w 0x8e59d8022883f 0x2d0a2a3c33303bd 0x106c2d945bf8906 0xe2400847078b96) (w 0x1cf622180aa8e1f 0x2aa407c1031731 0xc74221812f0262 0x15fc4c38afb09ee)) (q (w 0x135c254855b07ee 0x40404786130c2a 0x1a45db880f1022 0x219424185110a2a) (w 0x18c4315885f1096 0x1474433885d0c5a 0x8c42b89b10a82 0xc763388752825f))) (q (q (w 0x110e32b89db0a95 0xdb43e38b0b1099 0x1cec511865706ca 0x197c57f884f0a96) (w 0x16fc24185410cba 0xe6c4f1854a8b7f 0xdb45cd87448ea7 0x213630b86128f8f)) (q (w 0x18ac43284830b7e 0x16f45bb85e08b7f 0x29fc5118a5d10c2 0x11942a4873f0e76) (w 0x217c09785bf10c6 0x18ac43284830c5a 0x8c42b89b110ce 0x3fc3b7412f90d2)))) (q (q (q (w 0x18c4315884b10ca 0x2a0427685410f3e 0x8c42b812f09b2 0x11411a402390ce) (w 0x16fe2058454825f 0x160a3cfc6170c21 0x83a42dc58707f2 0x2f32107c6291386)) (q (w 0xc04314485d86d6 0x30c21f896290bf 0xf8c26a48618ab6 0x219e4f7819e90c7) (w 0x122a434c15d06c1 0x2bb24c9c425001e 0x94c1b049b18a52 0x170c2f04a818702))) (q (q (w 0x33421385168b87 0x123657d848d001e 0x67a556c5530f3d 0x19c43bb4aed973a) (w 0x8e011885895ff 0xf4a585c3230735 0xed2592c5370a6a 0x112c5d44b3b85b2)) (q (w 0x91a5a1c5b30b72 0x164a123c6b10d8a 0x276c32c46c59762 0x14cc1b9854d16d7) (w 0x2e6616c85f896ef 0x160c2c0803d0419 0x2e7608188629737 0x2ea629584db0a91))))) (q (q (q (q (w 0x2566253844512b1 0xe6a5d8c1c10761 0x56c28a4bb786da 0x2f461b6839c979b) (w 0xc825e9c5890b01 0xe141af4bd78202 0x2f6e022813a97b3 0x28f2239c47308ed)) (q (w 0x27dc280447786da 0x2f9616885f897c3 0x1e5432b4beb88b6 0x2fce129835c8f2b) (w 0x2d7a5fac4890c29 0x2f8a5afc4650b7a 0x67a5f1ca5513ea 0x11042884bf781ce))) (q (q (w 0x38426b4bfb8896 0x3ec105831e97fb 0x300622283d297ff 0xd82601c4651775) (w 0x2a2602c253150a 0xe041d74c0780f2 0x302e0ce84fe9813 0x155c606c6df0cd5)) (q (w 0x2f962e68be48aaf 0x145a607c30106bd 0x54c0d24c11964a 0x305630c86569827) (w 0x305e15a82b70ce1 0x188a60cc2e70db1 0x2b3a3bac7090eea 0x1ab44b34c1b887e)))) (q (q (q (w 0x2bfe57f8622983b 0xbd617a84990ee9 0x134260fc1651659 0x194a610c4870202) (w 0x146a17ac65905ea 0x13d2611c48902c6 0x13d2612c3c7079a 0x1cbc0d24c278806)) (q (w 0x2b5a614c1530a02 0x8dc2d54c2b887e 0x30be29e854e985b 0x90c2d54c318bc2) (w 0x2f362448bcc8487 0x179a619c4a1091d 0x27e41ab4c358a7a 0x8e011885293f3))) (q (q (w 0x1d6a429c0e715ed 0x2dac2a54c378e3a 0x30ee16683b29873 0x261261ec14909fd) (w 0x7b42ec4c3f8ab6 0x32c0e74c418c52 0x8242ae4c438072 0x221a622c257054a)) (q (w 0x17b41514c478a46 0x148c23b4c498b6e 0xbbc05c868288ef 0x86413781110936) (w 0xe740bb817509fe 0x1bf435089f50736 0x2e61b587450e72 0x9bc21b849b0d71))))))) (q (q (q (q (q (q (w 0x4460bb81750432 0x2d5a137c1b30fdd 0xcd444242ef8a66 0x1ae612b83628d07) (w 0x2f425abc06703a1 0x16e24f2c52313ca 0xdcc32c4c4b8ab6 0x198c34080d2989b)) (q (w 0x313e04488708d03 0x19622c8c5910ca1 0x30436c4c5184e2 0x13b419a875298a7) (w 0x315e2728a0498ab 0x31660a5814f0cdd 0xcbc62dc3770735 0xe6c178865698bb))) (q (q (w 0xabc3354c5f86ee 0x2aa45e84c618556 0x16c41534c6386da 0x19b2632c2090b0e) (w 0x2172633c14d02a2 0xcb41cd4c698a4a 0xabc0ef4c6b86ce 0x4440a4c6d8556)) (q (w 0x2c82637c87b0026 0x346374c718a4a 0x2f4e2a98bd298df 0x183a639c2cb0bf1) (w 0xa9263ac4a90942 0xb2c1514c77811a 0x54c5f0854898f3 0x31d62ad8c7497c3)))) (q (q (q (w 0x31ee2bd85f10549 0x17ca63ec2bf0545 0x2a841534c7f8af2 0x69c1d94aa1854a) (w 0x320e28e854a9903 0x13f2572c4a115c9 0x1092642c54b13ee 0x321e2dc85b50882)) (q (w 0x31ba644ca5708a9 0x6c443b4c6f90f6 0xd141da4c8b8fde 0xd0c1d84c8d85a6) (w 0x21161668844991f 0x2c0a648c3890761 0x324e05580af0456 0x32561c5838918dd))) (q (q (w 0x31e0ca80c70331 0x2cc11984071635 0x325e11382109637 0x2eaa64cc46510e1) (w 0x194a5d5c0c30ab6 0x7f4150464d8c9a 0xe041bf8c6e9937 0x327e39c854a993b)) (q (w 0x31ba650c1491519 0x682651c343068a 0x1bac5624ca5828e 0xa52375c373151a) (w 0x310c26a4ca783ea 0xafc53c4ca9899e 0x8fc5614cab83ce 0x129c28a4ac39592))))) (q (q (q (q (w 0x2aa41ce4cad87a6 0x30ce61984d4995f 0x146c28b84a31801 0x32c62e086549803) (w 0x1344659c3f707cd 0x32de2428cb589ae 0x2a7265cc4830c29 0x2bcc6564cbb84d2)) (q (w 0x32f6103831e995b 0xd941b6835f111d 0x7440e782a6997f 0x330e13f85f49983) (w 0x16042c382270419 0x331e32f85fa998b 0x2a2664c23f0521 0x1b941a94ccb8752))) (q (q (w 0x1d5e3ab85a8999b 0xf4a667c4030b09 0x14f42a84cd187ba 0x102c2d545519592) (w 0x19a433e807099a7 0x134401b8cb299ab 0xa1c2ec4cb389ae 0x98e031826299af)) (q (w 0x336601a80370b0d 0x135c26883dd1959 0x336e1ee84d4995b 0x161a66ec4d909a9) (w 0x7d418c4cdf8076 0x338e36a829119c3 0x2412672c0cb0c25 0xa2c0084ce78b6e)))) (q (q (q (w 0x16d422085b899d3 0x33b631c88b299d7 0x33be47a86391271 0x22cc678c63b10d9) (w 0x21c431d88dc99e7 0x21dc31d891299eb 0x220431d893899ef 0x30c62328c3099f3)) (q (w 0x32262328c890a9d 0x1fe267dc07b0165 0x18ec4394cfd8112 0x18f443e4cff8c72) (w 0x1fe267fccff11e2 0x5143e84d018362 0x1f82681c88d0fee 0x341644e8807028a))) (q (q (w 0x29ba683c5330a95 0x17342da4d0981ce 0x343623284549a17 0x33ac2da8cd706c1) (w 0x229c04487f299af 0x4400687369a1f 0xaec0064d11925a 0x9ec1304d138582)) (q (w 0x3440c4d158542 0x115268bc8970022 0x73c1504d198eca 0x346e008800d03a2) (w 0x3268ec8010021 0x34743864d1f9002 0x1845d74d1d9a3e 0x345a5d7c2a30542)))))) (q (q (q (q (q (w 0x4c68d4d178026 0x347e125835c9a37 0x3472690c8011a36 0x207268ec8010026) (w 0x22c400680110026 0x349607d83209a47 0x1fac4e14d27840a 0x111c2eb4d298c22)) (q (w 0xd7a695c5f50bf6 0xf92696c36304f6 0x156c2c34d2f90b6 0x34ce2ad85829a63) (w 0xa8269ac2f906b9 0x161a69bc2290446 0x128c2454d3987aa 0x8a4111829e9a77))) (q (q (w 0x148c29287e6853f 0x1f9427687969a7b 0x242c27687ac9a7f 0x224c29287ca9a83) (w 0x19c43a681f29a87 0x114e20884529a8b 0x32d26a3c41108a9 0x2bcc2134d49890e)) (q (w 0x2e843984d4b8a36 0xc825d0c4fd07aa 0x14cc4864d4d840a 0x2b1a6a7cd3d0faa) (w 0x22c1514d5180ca 0x95c6434d5384aa 0x355e30b8b949aab 0x184a541cd4f1505)))) (q (q (q (w 0x20126acc35f019a 0x7ec63b4d5b8b7a 0x9540e88d1d03f7 0x22c0e74d5d8496) (w 0x357415182a1011a 0xffc2f5846e9abb 0xe415245eb888e 0x57c28b4d5f8066)) (q (w 0x16ca6b1c4211ac3 0xd7a6b2c5b500d6 0xc045898d6780ce 0x9fc14182a09ad3) (w 0x35b6232854c9ad7 0x982640c2a91901 0x34dc6b7c2a500c6 0x35c6114822303ce))) (q (q (w 0x35ce16882d71a39 0x70c6bac0470269 0x35e603481669aef 0xf4a6bdc4110a01) (w 0x58428a4d7d88da 0x3606201859c9aff 0x76c1714d838462 0x19b435f86db03ee)) (q (w 0xd4c1ab80210182 0x25dc37182910526 0x1afe11f83990de6 0x1b8c149805106ad) (w 0x1afc3798d8592ee 0x361235fc23f0732 0x8fc2d34d85847e 0x362629187fa9b0f))))) (q (q (q (q (w 0x362e20183f712e5 0x122a656c5411959 0x1c326c6c3e50016 0x36326c7c3e3090e) (w 0x1c326c8c3d30836 0xf1c1f089630912 0x18543f58d8f1b22 0x156c40085af00d6)) (q (w 0x1224210870c8b5f 0xf741f086151326 0x156c2d78ceb0792 0x264c3f583d29327) (w 0x156c40085af19d6 0x264e2ad87ea8b5f 0x2e6c6c8cd290635 0x18426c9c1e90b3a))) (q (q (w 0x132c6c98d958c52 0x264c1e985cb0c2a 0x2004004825907ca 0x156c2d785b90186) (w 0x156c6c786149b27 0x156c6c686149b1f 0x264e6c98d8f1326 0x120430786250405)) (q (w 0x8b40564203879a 0x1c1c22784470b3a 0x3364018820307a6 0x9fc4008b7b07ca) (w 0x156c2d785b90186 0x19c6c740319326 0x16e44c98031158e 0x28b2018c55b0b5e)))) (q (q (q (w 0xf4a018c03107ba 0x2eaa101c5cb0b2a 0x1fac101859d078e 0x89c400806b0186) (w 0xc44b9855b0b0e 0x310c18d8a308b5f 0x161c30882fd0c2a 0x16be2d780310ab6)) (q (w 0x264e30887eb0c51 0x36522d7c55b0b5e 0x161c113859d0792 0x17640f6803112e6) (w 0x156c2d785b519d6 0x36343f582029b1b 0x16d401889731002 0x5ba018c55b0b5e))) (q (q (w 0xffc2ce45af80d2 0x137c27187ae9b1b 0x1ef4270891a89c7 0x13b43d54d8f89c6) (w 0x13b43cc4d9391d6 0xb0419e83b49b2b 0x363c6c988f89b2f 0x366620889469b1f)) (q (w 0x366e26783f916a5 0xa826cec2c7075d 0xb1c1da4d9f80c6 0xe2c1c48d1c9b43) (w 0x367e6cf82a49b47 0x200c6d2c0311011 0x36a6316862b1b4f 0x36ae11682270549))))))))) (q (q (q (q (q (q (q (q (w 0x346a5fbc1a917ed 0x36b62b5855d03fa 0x36be28e85151505 0x15941db83d70d89) (w 0x1b164d9887287af 0x31ba64ccc991101 0x4f26d8c2cd05a6 0x185c1824db381b2)) (q (w 0x288c0ba865701a2 0x26da068c3730d3a 0x11942a74db58ab6 0x36e60448c889b6f) (w 0x279e1b581b913cd 0x282a260c4c115c9 0xcfc6514a0b8a82 0x138e2718d9295cb))) (q (q (w 0x19725dcc65f1771 0x197c5264ca38cbe 0x35360818d4c949b 0x1c82101c56f0405) (w 0x15a43ba47218776 0xf5e1ec83d68eeb 0x32aa1ecc1ef1621 0xdcc3bc4b1183de)) (q (w 0x31560dd8c548ef3 0x1f9a05cc1490171 0x345a655c91d035a 0xcc5e44d17912e) (w 0x2400581669793 0x364e1bd879482cf 0x1e2e4b9855b0f15 0x9826ddc9e10a95)))) (q (q (q (w 0x36f61508d9f04fe 0x36fe68d8339075d 0x370619e83391a35 0x258a6e1c43d0849) (w 0x15ac6e2c3cf0ade 0xcf419c8b929b8f 0x15b42b785f49727 0x81c0fc8a789b93)) (q (w 0x1cec5118ac49b97 0x373e2de85a69b9b 0x16726e8c067175d 0x29a26e9c58310b6) (w 0x1fda534c58907aa 0x1ac12e4dd588ca 0x9726ebc5b50b66 0x293c061806b04f2))) (q (q (w 0xc7618e85929bb3 0x376e2da8ceb0bb1 0x446eec0131981 0x344e15d82c11a26) (w 0x3400880130e91 0x34bc2c34ddf9262 0x378620885029a5f 0x5a26f1c4110b55)) (q (w 0x93c1504de58192 0xe041bf8d1a9bcf 0x37ae064835e9bd3 0x29ec3bfc77f06bd) (w 0xeba6f6c37f03da 0x3fc18d4def85b2 0x1d663ac85aa9be3 0x37ce4c982010ab9))))) (q (q (q (q (w 0x150432e4df58632 0x2d9c11083189bef 0x37062b58dc09bf3 0x34008801303a5) (w 0x4c0e74dfb8ad6 0x253430c89489bfb 0x1f94294890a9bff 0x1bb635986ec9c03)) (q (w 0x183a701c25706b9 0x120c5ad460f8906 0x381e6e68d6c9c0b 0x145a704c0e50cdd) (w 0x1a840ba4e0b82c2 0x383e0e183b09c1b 0x1d5656287551591 0xeca708c08d054d))) (q (q (w 0xb4c1d74e138382 0x385e60b870a9c2b 0x2b3a70cc20518ed 0x386e26884d707ee) (w 0xa8a70ec3f709ed 0xf8c2c24e1f857a 0xcc18f4e218aba 0x18455e4e23806a)) (q (w 0x376a712c35d06c6 0xa0c2da4e278702 0xb2c1524e299bb6 0x38b6080831a9c57) (w 0x202a717c2011a5d 0x804718c8030c5a 0x38ce1c0837f1a3a 0x355e27f8d570cad)))) (q (q (q (w 0x276e2a589db1829 0x347419e8e330631 0x202a60ac38106fe 0xb0464d4e338c56) (w 0x38de0b18bae9c6b 0x28c271cc5bb0cb1 0x18ec4014c15982a 0xc44024e3b8fde)) (q (w 0x37ea71fc8091c7b 0xc62720cd351a6e 0x8042c18e438462 0x303e60786109c8b) (w 0x2b1a723c71d08b1 0xe62724c06700d6 0x4c3ce4399941a 0x1ecc00687b30022))) (q (q (w 0x283625e81a28f67 0x4c008800d0029 0x340e84925924a 0x37ec4c94e4b8026) (w 0x2352727c33d1c9b 0x344114e518a82 0x394e46d80130022 0x26b472ac1450fa9)) (q (w 0x1d5c4dd4e578342 0x8fc55c4757847e 0x235c20888fc9573 0x39560a98e549cb3) (w 0x346a72dc41115ed 0x8dc1504e5d9b92 0x2b5e56b8b5a9cbf 0x20ba730cd9f1031)))))) (q (q (q (q (q (w 0x398e0088013001a 0x39960a481530f81 0x242a733c1470f95 0x24447314e698c56) (w 0x4c00687249cc7 0x3442392c9210022 0x27ac22a4d118026 0x386c28a49eb8526)) (q (w 0x39ae2a0848315e6 0xfe61fc84031415 0xff61fa83fd1415 0x1f1450585791b35) (w 0x2b1c1fc83d31836 0x120c2a0851515e6 0x35b4044897c8807 0x39b604484589b37))) (q (q (w 0x12241b185b10c29 0x16c632d81631846 0xe8c19c8bf31c9d 0x39c604488d69cdf) (w 0xacc1ce4e738ffa 0xc9c0d7839a9ceb 0x16d42f68e289cef 0x113e22785d89c53)) (q (w 0x39e607c80fd03a1 0xc046b48deb039d 0xbf418c831b0072 0x18ac52e89189cf7) (w 0xa5c11f89151236 0x132446b87fd0112 0x7a45b38859144a 0xbf418d831903ea)))) (q (q (q (w 0x39f63698e7b1126 0x304a73fc08914e9 0x15043fe88fd0112 0x39f433a88d7144a) (w 0xc6c0708e7b1126 0x2166524885905fa 0x189a609c72f1789 0x1ec29c4e7b8952)) (q (w 0x1dda73ec193031e 0xbac17186230dba 0x18c02c8ce885d7 0x1b762de8d868c47) (w 0x2bc055822b05b5 0xe04128835c8457 0x1dde0f68ad485b7 0x35aa56ac9f90a01))) (q (q (w 0xcbc35f4ce9840e 0x18ac318862d06ce 0xa2414180ae9d03 0x3a1623288d29d07) (w 0x3a1447a4e878bca 0x3a2e0d987f89d13 0x3a3e4548e8d91d6 0x9c430c86210aad)) (q (w 0x1c22138c6570cb2 0xcd45ee45578a56 0x20f61bb883c9d23 0x179a749c5db0cc1) (w 0x170a744c5db1d12 0x15cc4d5446788ce 0x14e02982488b87 0x2b2274ace8b17a1))))) (q (q (q (q (w 0x3a5e3b38e859d0a 0xbc629582f10ee9 0x3a66297852b0e15 0x234a74dc4990ee9) (w 0x14c14a4e9d9806 0x34a418c40538522 0x310c12d8b129d3f 0x185418d83191326)) (q (w 0x2cd2750cd290c22 0x14bc2ab4b3589d2 0xa9401b8d2e8aaf 0x275410385ef0b0e) (w 0x154c42a8661136a 0xd4a751c5c311e2 0x154c30485ff156a 0x1bd451186f30dc6))) (q (q (w 0x1714132825c8c13 0x16ec21c85b51aca 0x176c55686550cae 0xa3430488f70cc2) (w 0x154c37a8a231d46 0x1554381875f11e6 0xa42304c88f0b86 0x182474a4ab5999a)) (q (w 0x23ac1c9888f06da 0x18ac75088f68c13 0x1824666c8f9136a 0x3172304c8f30aa6) (w 0x1712746cc611d1a 0x23e413889c50a5e 0xabc1558c6111d6 0x23b41b68ea30566)))) (q (q (q (w 0x1d7c36f8393104a 0x18242e185550e06 0x3a7a138c6f51446 0x170c4788553040e) (w 0x1c0c74688548e07 0x23e44da862b11ee 0x1824666888f04e2 0x23b447985550dbe)) (q (w 0x9c62e18553104a 0x155630c86211a89 0xe6c1918a67143d 0x374a304c3931d16) (w 0x277230cc2071c8a 0x32f41038d5f1b3e 0xa4c01081f69c8b 0x5641af40218522))) (q (q (w 0x17841f9854e9d1b 0x35a44c94e9588d2 0x34a45c4878513ba 0x32c274fc6110c2a) (w 0xccc67186710f26 0x3a0435f83230c8a 0x8fc1b6862b0c62 0x3a8e17289929963)) (q (w 0x23b44608cb118c2 0x1d341388553104a 0x21542e181f30dbe 0x23e431588f70e06) (w 0x3a7c4474cb1936a 0x18ac47b87031962 0x9c42cf88f9136a 0x374a138c8fb0aa6))))))) (q (q (q (q (q (q (w 0x1522658c5831b56 0x3a7e2ab864d8c9a 0x2152752ccfd11a5 0x376c38182370042) (w 0x154c6e981e70426 0x18c44da865f11e2 0x7cc3a686c111ee 0x9c445488f90c56)) (q (w 0x3a9414a42138b86 0x84c0fa820710aa 0x84e4da85c311e2 0x1c24272861f0ca1) (w 0x19462f3846708d2 0x155c2a485dd0ca5 0x19442c686470c82 0x288c3c089e10ece))) (q (q (w 0x1b3436786d312ee 0x23ac47688c10426 0x1d2c32f88f511f6 0x22a447c862b03e6) (w 0x37d22eec5c304e2 0x160c6e981e90462 0x26d432f88f10aa6 0x22a447c862b11ee)) (q (w 0x18a2328c5c304e2 0x184430a8a7b094a 0xa4411b823f111e 0x19440fa820710aa) (w 0x26d42e188f10aa6 0x22a447c862b11ee 0x194a252c8f304e2 0x178c23486410aae)))) (q (q (q (w 0x25dc51187671592 0x23cc2de84a50d9a 0x23ec47588ed1182 0x7cc3a5865f11ea) (w 0x9c445488f90c56 0x1d9c74444a58b86 0x84c2ee89770c92 0x197c47a88eb094a)) (q (w 0x84e13888a911f2 0xac41568ea30ce1 0x7cc381874d10aa 0x23b44da862b11ee) (w 0x23d42e18553104a 0x9c445488f90cbe 0x3a7447542138426 0x1296272870884e3))) (q (q (w 0x14bc2958465082d 0x95471244178a46 0x2b2474a84168b87 0x288c53f89e1158a) (w 0xe7437a86f90df6 0x3a944c044178b7a 0x12642a545dd86da 0x1946039818e8bc7)) (q (w 0x82367cb131325 0xd62010c66b0d76 0x5843e94703846e 0x23e2712c37b197e) (w 0x23da744c8f70c56 0x23e44d5862b0ab6 0x3a8e244876a9d3b 0x171a669c23719a5))))) (q (q (q (q (w 0x96415144398872 0x1f4a752cab70b8f 0x148c29988e9179a 0x8244ee4ea78a3a) (w 0x3aae0458a1a9d53 0xdec1af81590fa5 0x2a2474b4ead86ca 0x84c15082370b4e)) (q (w 0xea418c4e978b7a 0x186474e88f31d2e 0x176c4da89ab040e 0x3a5e74988fb11d6) (w 0xf6a757c66f1d31 0x115a758c66f0e22 0x234c2328c0314d2 0x1d6c544871d0ece))) (q (q (w 0x1fc47985bd0b4e 0xa841528e9d046e 0x84c4da82070c32 0xaa447d88eb0bb6) (w 0x19c2534c9ab1d2e 0x33f46864e97938a 0x3ace2058cfd91d6 0x2b1475ac5330fa5)) (q (w 0x264a75bc3650706 0x359412e8eb983da 0x16ec7434ebb949e 0x8c45b14e879d76) (w 0x160c6e985871a5e 0x8dc75985b896c7 0x234c5b181f50522 0x1dc43b386d514aa)))) (q (q (q (w 0x215447585db1d0e 0x23dc4d589b514d2 0x3a7466688f90c56 0xa245ba8b229d0f) (w 0xfec5d585d90816 0x1e2c1ea83c707ea 0xfee2c4864712e6 0xf1c3c5c59d16f5)) (q (w 0x295467e840b1756 0x16ec1fd8b290ece 0x2d8c23282011d76 0x333474382a911a6) (w 0x215447585db1d3a 0x23dc4d589b514d2 0x2f2a1fdc8f90c56 0x119c23487090aae))) (q (q (w 0x119e3c487670bc2 0x119c2ef858d1d3d 0x3a1447544678f12 0x163647d83fb11e6) (w 0x223c11b8eb706b9 0x2a2451186dd0b4e 0x23ac10987670ed2 0x77a2efc8fb0b7a)) (q (w 0x27843c48467138a 0x16f436e875b1512 0x9c447d4467855a 0x9c642a88f30bbe) (w 0xd7c51d80c913b9 0xc842c283a30076 0x2a5432947698632 0x277411b8ea70b4e)))))) (q (q (q (q (q (w 0x209c1c082db06ba 0x19043b4820b0402 0x223c6f682710b12 0x177c4e3858d08ce) (w 0x23dc1fd88f30b7a 0x21544da89ab0c56 0x23ac47d88f914d2 0x209447688c11d26)) (q (w 0xf4a138c2130cb6 0x1c1c66c8c6507c2 0x148c75388e913ba 0x1fac30886170cae) (w 0x196c47785b31aca 0x197c454836d11d6 0xf8613888f511f6 0x3a942c18ea71d51))) (q (q (w 0x16ec2f685e90cb2 0xdb4475865b07c2 0x23d447d865f1152 0x2240d043e184e2) (w 0x163610282a487f7 0x156c37a8a2307c1 0x1636711858c87c3 0x22a447d8ead13b9)) (q (w 0x190c32b45df8cbe 0x23da3b4ca3d0bdb 0x3a7447c862b0c22 0x171411c85dc94d3) (w 0x1d8453486170caa 0x2cd43b4852f0aae 0x234c51189e110aa 0x2f4437a86fb07c2)))) (q (q (q (w 0x26ac47d88ed1182 0x197c45488eb1d16 0x223c47c862b11ee 0x23d44798e9d199a) (w 0x17a45bd423984e2 0x18ac3cf88f68b8b 0x17764798e9d11f2 0x22a447583e10c11)) (q (w 0x18ac47b89ab0cbe 0x3a74666888f11f2 0x36ea1f0c27111ea 0x195c3ca87910c96) (w 0x195459a8bb28bd3 0x1bd437d8a2313c2 0xfa42e28eba8c13 0x182462e8c6d0aae))) (q (q (w 0xaac2f4852f0a56 0x177446983e110aa 0x23cc74e8ccd0472 0x23ec41288ed1182) (w 0x22a44758e8b1356 0x23e431588f70cbe 0x68211cc27111ea 0x5c03f87f918b2)) (q (w 0x209446089dd1542 0x197c45488eb1d16 0x26d44d58207111e 0x367a00bc27111ea) (w 0x2cd474c80170596 0x23b4460820711a6 0x22a474589ab136a 0x23dc753859f0cbe))))) (q (q (q (q (w 0x23ac32d88f90c56 0x5e13888f511f6 0x318c1a9833318a5 0x3a0411f86bf0b82) (w 0x223c00b88551b0e 0x84c41288ed1182 0x256c11c862b0c5a 0x27843798a890dc6)) (q (w 0x1bd451187690df6 0x23e43188e8b073a 0x23ac47d865f1152 0x145a00bc27111ea) (w 0x5c0b0836319a6 0x148c29988e90fa6 0x2a2451187690a3a 0x196c1ce86f30dea))) (q (q (w 0x23ac74588fb0426 0x23d447c865f1152 0x1d4a00bc23904e2 0xf862f486450c86) (w 0x9844ee8d270eed 0x81c72282a11b3e 0x8e42cf89ab136a 0xf8475380170552)) (q (w 0x23dc32f88a91d16 0x23ac47d88f90c56 0x171632d827111ea 0x2a241ab8bbf0b55) (w 0x2cd446945dd8dc6 0x1ce462e81df0aae 0xaac11f85dd0de6 0x223c2e28855055e)))) (q (q (q (w 0x84c41288ed1182 0x196c28e80170472 0x3a2c1f0852311d2 0x23ac32f88a911f2) (w 0x84e13888f511f6 0x2774152803714c5 0x1ac12f8b0f104e 0xd8c28b827b070a)) (q (w 0x1f4c109816106be 0x148c2998ea711d2 0x5c15483e10a3a 0x196c47782390b3e) (w 0x23ac74589ab11f6 0x18ac47b865f1152 0x5e13888f511f2 0x3ec0cf84e315dd))) (q (q (w 0x1fe4105832101c2 0x23a409f85df0a46 0x223c712835f1476 0x3a2c00b836506da) (w 0x22a447c89b51356 0x23d432f88eb11f6 0x53c331401784e2 0x8e63588be68427)) (q (w 0x16da138c1450fa5 0xf4a271c5cb0836 0x1fac24545c5808e 0xfc439045dd8c2a) (w 0x17a611b8aea8bbf 0x18265118a5b1aad 0xa923a9c38b104d 0xd0c583476180fe)))))))) (q (q (q (q (q (q (q (w 0x35bc64d47698712 0x29a61638e128f3f 0x384a3a9c3890ea5 0x3bc3314a958592) (w 0x2c3e1f8870095d7 0x13424f80b5003e 0x152c2a68657086e 0x5dc0ba81a1033e)) (q (w 0x1a7c33a89e10f12 0x14cc1aa86e90dc6 0x219a5b1c373028a 0x2c225d5c1530a46) (w 0xd464b4bbf8e5e 0x2f9e4ad81a09797 0xd5261ec5251879 0x17e2629c39b0612))) (q (q (w 0xc3c1a94b4f969e 0x11ac4b1430f8522 0x25dc371830e92c7 0xc241858ab4861f) (w 0xdb418786f31382 0x29f422583d2861f 0x2ab432a4a7d8bf2 0x7041d64aad9b0e)) (q (w 0x84e0a58212956b 0x195a575c0eb15d5 0x70c1d64c638a46 0x29f62538a7c98cb) (w 0x325e29181530c11 0x67c0d1808718b1 0x334e0708320999b 0x234c59a8e99199a)))) (q (q (q (w 0x27844d583e1040e 0xe6c37986fb12b6 0x209447688c10366 0x23e4447836d11d6) (w 0x1062666c7f9136a 0x9c14b8459047e 0x53c62c8713004a 0x6840d18e99144e)) (q (w 0x14ac4698089166a 0x27841f085230a5e 0x1bec4ad897714aa 0x23040d9839b0de6) (w 0xdb4475882511da 0x333442a88f9111e 0x1972389c7f911f6 0x156c6974ccd802e))) (q (q (w 0xc8c53389aa99fb 0x155c6364d57936a 0x1ce45e88b351b77 0x38418d4e238de6) (w 0x256c722c1a31c4b 0x234c0448e231d0b 0x6cc6ab885507c2 0x209447688c10ff2)) (q (w 0x223c47d836d11d6 0x23e4389832f0646 0x325c37a4713936a 0x355e2088b7e90ab) (w 0x16da743c3c50d6d 0x1ca42774e8b849e 0xa0c2db47298d6a 0x105c2d44e9d84f2))))) (q (q (q (q (w 0x2a2411f85bd1b0a 0xdb4159839d0de6 0x35f62358d7c882f 0x25dc0d18b8b052d) (w 0xdb41cd86f312b6 0x329c18f4b8b8366 0x276437980e112ee 0x16ec5a74ca7873a)) (q (w 0x1bec51189e10cb2 0x30460c4b4f8dea 0x3a6a060c35706a6 0x317c32b846108ba) (w 0x2ba60cc54d0a96 0x1c4c4544d8580f2 0x151e2a3839e8e27 0x68c0d080270425))) (q (q (w 0x165423685fa9d37 0x2e9e5d383d29d3f 0xc62752cac10b55 0x2244d64ea785f2) (w 0x2afe2088abe9d53 0xc7a756c1f90631 0x3ace0d181f501c2 0x8fc4dd86e506ad)) (q (w 0x13c13a8cd48dcb 0x196407180e50876 0x288c58c817706ae 0x1cec35686a10cee) (w 0x13e0a283730e8a 0xcf43a98c3b104d 0x26d438980170672 0xed416987528877)))) (q (q (q (w 0x1c4c00b843b0762 0x221c194839a8877 0x18d44a74753917a 0x148c4854cd58c5e) (w 0x2ac41494eb792a6 0x25f42a74ab1873a 0x21a612a886892fb 0x4c0068011147d)) (q (w 0xd8c13d83909d77 0x1a5c0ab4ebd86be 0x22447246978cd2 0x256c0708bbc9d7f) (w 0xe74379831b06c6 0x95404582a30552 0x1f94405874906f6 0x26344cb862f12a6))) (q (q (w 0x68c4cf8296932f 0x7d40708237177b 0x3b0618c831b06c6 0x3b0e143827f06c1) (w 0x265c0118ebf1d81 0x69c0de862f1016 0x3b1630486a4932f 0x3840b2819f1216)) (q (w 0xc645c4831b039e 0x18cc49e4ec7827e 0x265c7638cd49d93 0x1f94405853306f6) (w 0x6f40d3862f12a6 0x18bc45d4997931a 0x265e4d989971d8f 0x3b421b804d0e01)))))) (q (q (q (q (q (w 0x67c0d0817701e2 0x26cc19d8ebd027e 0x256c34e89e10a9a 0x1bd437d84dd09b6) (w 0x14cc1bd82ef0de6 0x254c3f2880b15fa 0x233c49788431176 0x6f44cb83230c5e)) (q (w 0x13434040ed834e 0x5dc0ba86210c3e 0x1bd434e837b0f2a 0x3b4512404d95fa) (w 0xa9401140ed8962 0x152c25d8b5481e3 0x12e4576461f9642 0x115a30fc61f0966))) (q (q (w 0x1ce43568a55141a 0x12d453046818e8a 0x265e340854f0972 0xd7a376c6ed06f9) (w 0x2ffc39b4a61870e 0x2bb631c86351276 0x16da5aac05d032d 0xdec3e845cf8b9e)) (q (w 0x384612b8e109d97 0x1f8a766c5330f81 0x94c2e74ecf8c6a 0x11d623a894e8b9f) (w 0x196c604827915c5 0x2bc60a38af09813 0xd7a076c1c301d9 0x3b4e0c38ed182fa)))) (q (q (q (w 0x387a76ac6351011 0x313c3f74e1f8496 0x2a9c34187a0989f 0x2a9c19587a48d07) (w 0x3b5e1968c6c8657 0x3a476cc0890345 0xb0c0fc82a49db7 0x3b7e31587ba9dbb)) (q (w 0x18ac4984ee18f7a 0x392e0088e4a9dc7 0x3b96009801102d1 0x3b9e07a86670d15) (w 0x3aea774cc6718d9 0xc6c775c3410676 0x2bc62928af09ddb 0x34423bfc77f06b9))) (q (q (w 0xacc5b24d11925a 0x3bbe0e7831896cb 0x3b02778c00d0022 0x3b244a74ec18112) (w 0x2d9429e8d6c9d93 0x21c431b88e28a7b 0x119461a8d6c9de7 0x3bd62088b1c986b)) (q (w 0x203277bc2b31869 0x278c4cd4d899b12 0x11743804ef99ada 0x15340a0814301de) (w 0x256c4f081a10346 0x1bcc37d84e509d2 0x2bf429982ef0283 0x23e450f87d30112))))) (q (q (q (q (w 0x234c43988fb0ff2 0x230447688251152 0x214075804c8e03 0x1bcc4ad81a1033e) (w 0x1f44194814715fa 0x229c47288bf1042 0x394447387f710e2 0xbbc0a08afc809b)) (q (w 0x20a446187d50652 0x30620a0c90b11fe 0x256c51186f30e72 0xdec65286370d4a) (w 0x18c404488cf0fca 0xf820a0c0890282 0x1f24442882586f6 0x117462b41418282))) (q (q (w 0x152c15582af06ea 0xe7c3a98b350a9a 0x32944ad86f30e72 0x243444387e70652) (w 0x2344499884712a6 0x1f020a0c0890282 0xdd6406880b104a 0x2a0c0268a450282)) (q (w 0x2924026c7010a82 0x3b40d3810b037a 0x265437941418046 0x1d4e5df8ca48e03) (w 0x21ce44086371291 0x23b67258ee506c5 0x1c2a380c701073d 0x339a4cac5310a5a)))) (q (q (q (w 0x102c27d85bb0b42 0x6846868b651ada 0x256c52a8a7f13c2 0x1bcc37c86fb046e) (w 0x224159839d1302 0x287e29983e08df3 0x1f4c47c88fb06f6 0x23ac45481bd16cb)) (q (w 0x3642076c0ed034e 0x7d414b4bbf8ab6 0xd7419089cf046e 0x339e1918df098af) (w 0x329262bc0ff18ae 0x20944734ee58d5a 0x2a0c46b88e50fa2 0x180460c4efb8a82))) (q (q (w 0x1bcc39c8bc50cae 0x1a944ad8a5b1446 0x242c3f2837b194a 0x2a0c467891b12a6) (w 0x1bcc09f8be69833 0xcec1cd8ebd17cf 0x315c6f883650646 0x3bfe31587e29dfb)) (q (w 0x3bf2780c62b1231 0xdd43fe4efd8112 0x15045418efb1dfa 0xb5c53b831e86eb) (w 0xdd253bc65b0682 0x5040768023034e 0xaa45d24f03837a 0xa5445a845b116e))))))) (q (q (q (q (q (q (w 0x7d4584854d1ada 0x296c36887391dda 0x1a94354895b0642 0x343c4558ca50a4a) (w 0x22b445387cd0fe6 0x3fc0de8f031162 0x50401180ed0a82 0x187a076c1a70cb6)) (q (w 0x26cc389414182a6 0x5243e84ba581da 0x80418c4f0391aa 0x3c1e31787e49e0b) (w 0x5147834f0986d6 0xe74379895b0342 0x3c2e31788e49e0f 0x3c247838f0d8112))) (q (q (w 0xb9c5b189529e0f 0x256c379839b0d56 0x210c3f281450342 0x3c3431788cf125e) (w 0x3c1c15582af14da 0x69c0858a29037a 0xc1c07687130046 0x2e965168a25174a)) (q (w 0x2e94784cec70e25 0xc8c18f4ba581da 0x3c3614a839f03ea 0x118445089b11145) (w 0x32944ad87390a9a 0x22443e580891a86 0x205c4458895111a 0xe7414783569363)))) (q (q (q (w 0x2c3a147c6fb0dd2 0x152c24d80b5086e 0x5d40bb89670a9a 0xa3c34f867513c2) (w 0x3c0c3e8836b0a4a 0x22fc41088d91ca2 0x150404280890102 0x10dc30585de851f)) (q (w 0x15342a58493018a 0x149461e817706aa 0x394478187d106d6 0x10de2a084b111b2) (w 0x18c41cd8ce710e9 0x1bcc48587d506d6 0x15041478e5712b6 0x27ec34e84368937))) (q (q (w 0x256c39c86a514b6 0x10de2a0828f1cae 0x177e3e486310fc9 0x12962a5840d0949) (w 0x1c22305cb3516fe 0x2cd430585210a3e 0xcbc1b3839a8c17 0x1f0c3f2860b18da)) (q (w 0xe6a34fc7cf0fb2 0x1a7c1b587c399ce 0x10dc02680ff1e1a 0x1b4437987390936) (w 0x1a94354895b14b6 0x42c4d8828f1cae 0x12c40768023034e 0x1360de8ba50a82))))) (q (q (q (q (w 0xc8c1848df110ed 0x27ec37983550736 0x3aa41b586a512b6 0x235c47e87d714e2) (w 0x69c0de804d1126 0x2e942a080ed0046 0x1b443798f0c809b 0x281a147c6a912b6)) (q (w 0x1bcc37183571b52 0x202c5188ce70736 0x6f43e08e6506d6 0x69c02687f10ff6) (w 0x2e942a080ed0046 0x3143818c4a809b 0x18b452187211166 0xf1439584ef0c56))) (q (q (w 0x15342a584610926 0x14940a988a5115e 0x2dfc45a840b081a 0x1f342928c3d1612) (w 0x27ec52d8739037a 0x22ac4d686a512b6 0x22243f988a71a1e 0x12c42a0804d115a)) (q (w 0x69c0768023174a 0x6cc653404d8216 0x195c21a8bb481db 0xb446c244358ca6) (w 0x126e03c8194886f 0x5a2277cc6d0a8d 0x2ca2a3c0090016 0x3c2c469469f88b6)))) (q (q (q (w 0x5940b188228e07 0xd8413e818e8e57 0x2c945d347d9870e 0x23d42fd846d08d6) (w 0x6cc32d87010566 0x22407649b182c2 0x281e41e8e9881db 0xd7a538c1b31d81)) (q (w 0x18bc6ef4b0f82c2 0x5845ec8b0f070e 0x2e941a08a70974b 0x2c925d2c1610046) (w 0x4a405989b107fe 0x1e43ec8279032a 0xd044138363070e 0x2e944778a710646))) (q (q (w 0x1340b089b517b2 0x1c0c2a180230112 0x74c30a8aec8fb3 0x2e244c6850d02ca) (w 0x1f9457e895291df 0x1bcc47783230c5e 0x6cc09f81a112b6 0x8a477c0230112)) (q (w 0x1f644da88ef14e2 0x3af24d8c7030a86 0x26d447789b10676 0x2d9438185430fb2) (w 0xa2a3ecc1b30fb2 0x54c43548ef86ca 0x25e425b81a29363 0x256c52a89e108ae)))))) (q (q (q (q (q (w 0x2cc37986fb08b6 0xd9414081290736 0x1e40d981950322 0x31c2d744b78646) (w 0x36c0c845af88a2 0x36409949798a6a 0x57c0ad882294e3 0x506291814095db)) (q (w 0x3a625b2caab1289 0xd9c3554ba598b2 0x2764537821706d2 0x2e9e04481b31cfe) (w 0x377a5dac36d12a5 0x28f419d851d096e 0x68409f8bb501da 0x38425c828f14ee))) (q (q (w 0x116c232894b174e 0x6cc0858f07132e 0x8c4728089060e 0x68c4ef82f4896f) (w 0x277e31a84b90a8a 0x196432a82f10735 0x1a944ad8a230de6 0x20e474c8c3885e3)) (q (w 0x277c17881a1029e 0x2ed44a986350366 0x117423085f90b76 0xacc4a5899708b6) (w 0x239404484b70552 0x196c467892f1086 0xbc60118a290366 0xbc225bc36d11cd)))) (q (q (q (w 0x1f6438989b50c5e 0x4fc55842f1809a 0xc3473f47d98342 0xc4c365430b8616) (w 0xe7c365ca6f0de6 0x2240d988398616 0x124c5e78238932f 0x1174230870b05ea)) (q (w 0x288c39c854b0a9a 0x148c352895b14b6 0x6840a88aea8473 0x318431b82390346) (w 0x233c0d98377107a 0x23940448843125e 0x277e15782ab0566 0x18dc18682390345))) (q (q (w 0x2d3c1cd83250ce2 0x6cc32d852313be 0x224421892f119e 0xabc15582a911ca) (w 0x265c4a982b31296 0xbc447285411216 0x315a11cc8850046 0x277e47289978112)) (q (w 0xd941c38eeb01d9 0xa3c65287e513be 0x150448589310366 0x277e07f88e50112) (w 0x1c2c2dd84990ca5 0x116c22e84610bf2 0x288c39c854d0a96 0x126632d86a512b6))))) (q (q (q (q (w 0x1264558c96d0341 0x24bc4678523107a 0x2242a0890b1086 0xabc15481b311ca) (w 0x254c1b282b31296 0x8c178823913be 0x2d3e0128ee693bf 0x5341b08237052e)) (q (w 0x68c0d0813f02a2 0xe6c379895b12ee 0x233c258810b19ce 0x2242a0890b1086) (w 0x30625d3c30711ca 0x277c5d38eed070e 0x2242a080ff1262 0xbc411c81b311ca))) (q (q (w 0xe1c77d49df8046 0x2f3e31588e2974f 0x239a5edc34117b5 0x56477d4c198a46) (w 0x2e9c1af8a3b1046 0x23741908eed0416 0x21c407f88db0c5a 0x21d2411c1b30c62)) (q (w 0x2e9e2a088db8c62 0x1f6261cc2f113be 0x6cc37e86d50d5a 0x192c623854a8fb3) (w 0x1d141b287010652 0x6cc01180890fb2 0x1f6631889de8e03 0x278422c8b350949)))) (q (q (q (w 0xa5c36984a58e3a 0x941b08027046e 0x6840d1813f18ce 0xddc41e849918da) (w 0xd9404481b30a46 0x21e444382af0552 0xacc440886f1026 0x208c61c87010fb2)) (q (w 0x1c0601189df05e2 0x2d3a345c68b01e9 0x68414a8151029a 0x2764379895b12ee) (w 0x148c1f047d9873a 0x18c40d98887194f 0x1c064ef8c390e02 0xd9461cc1b318ad))) (q (q (w 0xdd26c2c0230112 0x6cc61c8eed070e 0x208c38080ff0112 0x150448089df0046) (w 0xe1c7764c3985e2 0x6cc4cb80229d7b 0xdd449a8ebc932f 0x6cc653899701fe)) (q (w 0x8c41187011b0a 0xdd661c82f113be 0x314a380c5411215 0x1a944ad89fb0de6) (w 0x24d619d8df09047 0xe6c1aa82e70d55 0x1bcc15582af176a 0x1a944ad828f13f6)))))))))) (q (q (q (w 0x23940a98ea90112 0x8e418380ff1142 0x6cc011810b0e02 0x223211cc37505e2) (w 0x18c44354701896e 0x21bc30584ee932f 0x1ce431888791026 0x1a944ad8a5b0de6)) (q (w 0x265c754836906ce 0x13be5d381b30e02 0xe6c30582e718d9 0x296c379873906aa) (w 0x3aa4352895b13f6 0x21bc43587d902a6 0x22431888791026 0x6cc5d384ef1422))) (w 0x13be011810b0962 0x1c062a0836d1219 0x3b419189a50731 0xed8112)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1053922586415644778),(11,17248731222),(16,411078048925814595148352666896638757109794),(17,1425454),(24,133606435250206),(38,1004408281698148505),(39,58654720843010786032086032583426809881),(41,747805852612901954708832616486),(92,58654213782778251633642296189116481565),(96,52174511276858908223245567086349860904),(97,1094504467595583690),(99,8117414157133615882380),(104,69289822828910869351608530264234631194),(111,121508719665298),(118,3712052368799407305650184667914271),(120,96768164479022),(136,212523165492200682788326650029407069528578917757329434),(151,8560118009301034123417),(160,37782510941182860168790047),(179,102265051635847),(181,119859250954395),(182,7822338331537795268742),(231,91819019944070),(232,94018043199622),(233,124804368777350),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(249,194621209362531),(251,10847144912192706764806),(253,96768768680071),(257,8892398125847945208020),(262,819750800968704134),(263,1103508366771544238),(264,1035927981128999046),(265,117570471193471488694116358),(277,594274090083935937877033205900),(284,552179292380777159176514707487),(285,2170465435547780508135207559380998),(289,13355924648406880313355),(290,10994520702001000833034),(291,2150183021712667094620374800023562),(292,10994736881380184383498),(302,837765199746654346),(303,1053937981860438154),(304,1053944578930204810),(305,1053944579064422543),(311,819708462857895969),(312,7895909072372517560347),(315,126034501461787381667807244),(327,710632896440371629556918124558),(335,833262149740863630),(365,106115422855307),(368,11585073225236054728730),(369,11289920813158069854226),(373,36272091640008663909163026),(375,37782510927659966457446429),(376,552185942136962420024636088351),(378,517249969341432039186687935647780430217282),(379,128150416794022560659816468),(389,23878388113937700028153887),(391,37781330205429361757511722),(398,2434149150677748454006948261855266),(405,105563317280823),(419,105565532897432),(421,101717040799896),(442,552179292860487098827079688223),(480,1044962120432017577),(482,14794739153262386675778),(491,297137346941367964621597106216),(492,77380144830934219975164077),(493,12027736550504451858438),(496,37783396411922745173442592),(508,1094502817254269129),(509,10551893420373096783898),(510,1094495120404390089),(513,8966167083895043580058),(521,2028466290842674116885172300431366),(523,20771479611373918284407259527203119136),(524,12175328519691929477130),(527,8191327264457341984921),(538,517249969260297448407461202620828797698114),(539,8892267487368991449230),(540,2515288693821595332952751874785324),(541,963872585577373782),(545,37783211944482009621430304),(551,131957301543053),(553,12322906976431257542726),(563,11419330890557600452357785333550205835935274565666),(569,2332724719933924086383570313297926),(570,1089937086628946003),(571,309514329630174497402702397472),(572,12470512451469814947858),(575,999917329071677587),(582,599233709365916789913845137612),(588,4549742704704989144384223925503853759912493088),(589,8117414164280642871450),(594,4784061122625832501565616253937743593889595406),(599,73752592532275843088703636),(603,42885316059195),(608,119861331779735),(610,1085497268139204777),(625,1085496717511073962),(631,37056591561138022225444753275139661855),(669,14832844956),(670,279807093454708262015361998880),(675,119857237680263),(680,2535581007247682056356713288040480),(682,2535600817310809674953263623241762),(683,122408351372412926619615298),(684,16242262243),(686,15705358563),(687,16242229475),(688,16443482301),(710,828762948562706567),(711,13577348635934797078569),(712,62481017768964913116192491671568973864),(713,13282196222757367775272),(716,131957033582792),(717,77380144848955766384230600),(718,131957033337000),(727,321263112565330333312722423503567870713996),(728,9482720957803475198099),(735,1504313881341321230),(737,102816082665611),(738,1026937276964479113),(739,1058442681200525451),(740,13429788193594314162220),(743,1058458625931436205),(745,131957302051020),(746,131957302050988),(747,130307833036972),(748,131957301805228),(750,1094498968896454802),(751,12215091228),(753,12987034802380415344672),(756,106114617294891),(757,15906709713),(758,14020088512499308765244),(772,126039482375445451368792090),(773,4516380077766641104394520402734461919988809759),(775,1099011914909573335),(780,1080990919330029743),(783,29319845736439717038383130),(785,584376614251204040031361687691),(787,16443654356),(788,16443408564),(799,15053083658781287170102),(806,7708187196958688130282974519984208),(807,1020099166546597742856454406176),(808,6936696433977169445003),(817,14351864145614343323654),(818,1860046026913366058),(819,14499438098204019736582),(820,14647012050793696149510),(821,14315123789751604543522),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,3023169),(826,3514655),(827,3547451),(828,309519165923766794971811274812),(831,3318029),(832,106690913674791253176475662),(833,100065759207481),(834,3318037),(835,3350805),(836,3186967),(837,118477903405421912725274630),(839,3318039),(841,3449113),(842,3547417),(843,1825580289944514897476308764278790),(844,3318043),(846,3416349),(847,792721504743784529),(848,3547421),(849,3023135),(853,36269877760486248263516184),(854,3547423),(855,14499591230488700059682),(856,14647165183078376472610),(857,14794739135668052885538),(858,14499591248083033849922),(859,14757935753601934344246),(860,129205167055002),(861,3186983),(863,1271288134118283426971757827006145081196797986),(864,3350823),(865,3186987),(866,14362787894),(867,3350827),(868,14905509706191610757174),(869,6510814431904284138174343830298638),(871,1103515514536681642),(872,3481903),(874,3547439),(875,3350833),(876,282280554095039643588122443794),(878,109412398870107956040917039),(879,3187043),(881,3383611),(882,32340979549718945017839630),(885,309519165923766777377276010522),(886,2515266397298923014271456770277404),(887,3350845),(888,80273610948675),(892,4421845097364308652347995860500511),(894,3547457),(895,3187015),(896,8228216180276730503227),(897,1753166),(898,132506722107585),(899,1085496717980950733),(900,14942313105852063088706),(901,15052993570294320398402),(902,80273610948638),(903,68915893012521213693763723),(905,117660630597718),(907,3023183),(909,3481935),(910,3514703),(912,282280555275775397087943393298),(914,1035926881885814886),(916,2434136767347830231678982132613144),(917,986391133134307406),(918,2842945),(919,2842911),(921,3514715),(923,1089951383434608754),(926,7674768884197953224840),(928,8966185102140568354862),(929,1080944184179867760),(931,702641815480746012),(932,80273610948728),(937,264946977058585738679398146062),(938,37783101309053563100954672),(939,32644945066125572801159182),(940,1562807901146923050),(944,96768768655375),(946,2842959),(948,1153027619626918041),(949,8191345281055680061587),(950,32342381650910976496189482),(951,8966117539351138853014),(953,3383667),(954,297140974714950986839901093940),(955,105565532823704),(956,4612203982417885093917),(957,11806208973589243494429),(958,9445818454759481909424),(959,1053945679448490156),(960,3449209),(961,1053945128820097162),(962,1053958323832209555),(963,109411771653769707727052827),(965,8855477611153684234408),(966,101167351906343),(970,37783211921949166198521888),(974,684627416971264024),(975,579425760714622238660811366566),(985,810742502202212376),(993,96721998493364877894582304),(994,133605831188693),(995,13023964301730452537376),(1004,8313249584208393225750338569944852313174033235982),(1013,16309305557),(1031,8523395679382683443335),(1032,783706608773414958),(1034,819735405792378934),(1036,837749804301860922),(1038,864771402066083904),(1039,1508723469435748366),(1041,86742825904327642453377050),(1042,37783396411922745173213213),(1043,963869287847886934),(1045,981864992377716826),(1047,80273610948704),(1048,1753212),(1050,23879015370781403396653070),(1052,195614173281016867888986054670),(1054,123617277192009961460531234),(1056,4612172457219889520669),(1058,1153027619090071709),(1060,98967590600828),(1062,16309174389),(1065,227808473021290068920909422617),(1066,794830952076878642830650073119),(1068,1103504516400398432),(1069,127008761258150),(1070,29319845722916825340444701),(1071,16443408573),(1072,8966180598543021744346),(1073,8523395679932774531207),(1075,29319845686869884500394006),(1076,846779546028187787),(1081,133057014579312),(1133,119858982232154),(1142,68916815340722098231640220),(1143,8707655931444491026493),(1170,1053941280395296874),(1178,118209782390937),(1194,13429788191944845393964),(1195,12322934001327489499206),(1196,125359158403281),(1197,3383583),(1198,2629919),(1199,1445673074652561430),(1200,126454038577241),(1201,8892393622247847968977),(1202,131951596798041),(1203,10551947470165694996502),(1204,86446239720597631254667286),(1205,1292568830941724704),(1206,12617998363),(1207,837722313356206107),(1208,119311240405144),(1209,1094503917638443206),(1210,1026940026482163865),(1211,3383599),(1212,66196547657538609962229900),(1213,2892063),(1214,29319698112917294823948302),(1215,12282306710),(1216,19647258394225192691040270),(1217,12282150969),(1218,8855477612254001168582),(1219,1026940026280878283),(1220,3481963),(1221,584376615431939793531317059724),(1222,101167351931027),(1223,8966158066798841749654),(1224,1058448728514674830),(1225,16309305524),(1226,123314123386407213708361757),(1227,102266796187706),(1228,3023151),(1229,11806425149669892284448),(1230,8855419025868775497821),(1231,2482463),(1232,8855139778499468304443),(1233,792347517355601883927392223264),(1235,68916963040788673358667911),(1236,15436791929),(1237,1884374),(1238,10551947470165694996494),(1239,86441775180659589822799886),(1240,6863008500583537827867),(1241,1491031),(1242,1753270),(1243,1884342),(1244,8191345281055142830219),(1245,11142315338119512449038),(1246,1044962120431952007),(1247,1058470721632542810),(1248,11806479192865622130736),(1249,16443408569),(1250,14020088512500382261301),(1251,13577348635934796931113),(1252,999917328803635350),(1253,5192871328605970353592600214986842),(1254,1062978716085379211),(1255,91583030210856491608694798),(1256,10551974489564368805902),(1257,2629947),(1258,1044962122311065775),(1259,1445673074652528654),(1260,19647258394216945615552526),(1261,309521584070576447957808676896),(1262,963850593868234838),(1264,3514721),(1265,2892097),(1266,309514329630138468605683433504),(1267,29319845686888028321480733),(1268,9445818439364708212896),(1269,24181431311148993462222862),(1270,1364634672860545038),(1271,1292586425543950368),(1272,3121473),(1273,707150362641645626),(1274,3383643),(1275,2892123),(1276,1562782060006162458),(1277,3416379),(1278,2580767),(1279,3121499),(1280,80273610948732),(1281,77378373736319416909693084),(1282,2028448957264014187371642338213922),(1283,20771215915288153484462613428554760226),(1284,1040432131049119914),(1285,1094495120471548102),(1286,10551929462364255281166),(1287,3121455),(1288,12214804558),(1289,1491022),(1290,963870386218524806),(1291,117660630564928),(1292,14362787870),(1293,792729753295634571),(1294,9445602263833211412640),(1295,37783396411907901430693917),(1296,127005875363990),(1297,3416445),(1298,1753184),(1299,14315123807345938333762),(1300,14362820666),(1301,712734),(1302,1753118),(1303,450590),(1304,1490974),(1305,1153027620029792429),(1306,16309330146),(1307,1990885),(1308,103366643638411),(1309,12617998475),(1310,29319845722916825407553568),(1311,824241204979908742),(1312,1062978718233223343),(1313,16241918016),(1314,12886392896),(1315,786487),(1316,1491040),(1317,133055269830720),(1318,1085473625686343855),(1319,1094504467595583658),(1320,19647258394225192422604814),(1321,1040432131049119886),(1322,3383631),(1323,2892111),(1324,29319698112943135964528654),(1325,3416411),(1326,133606435250386),(1327,2744607),(1328,102815948316826),(1329,1085494517078286505),(1330,9445818439364976681120),(1331,127005942538415),(1332,1153027620096827549),(1333,1040432130981970062),(1334,85766269542459),(1335,19647110820264355939139598),(1336,55617266144289887205113992),(1337,16309330130),(1338,14508844000472858901004302),(1339,72846008816487621385724054),(1340,77380144848955766383968424),(1341,106115422920874),(1342,77380144812922020824744112),(1343,3481969),(1344,1058452027854921882),(1345,14631010397),(1346,129206173802669),(1347,131957301846188),(1348,3383659),(1349,11585037196439035699226),(1350,94905289007684416478355482),(1351,19647110820272602746191886),(1352,792727553399939208),(1353,34156139382775536758947882),(1354,9445818439364976697501),(1355,851282596570955932),(1356,102816753819802),(1357,104576695564619044209549341),(1358,2028404384168011861222355525255174),(1359,11142315338119445266446),(1360,8633913992245169733770),(1361,77379812681440755834552384),(1362,121510196510876),(1363,83567246254135),(1364,1445688469694529562),(1365,837765196256469035),(1366,7708211991422933090473719861043247),(1367,309520072618158528090675314730),(1368,10552384389698294112270),(1369,129207784136843),(1370,869298094524989597),(1371,129207784038539),(1372,32644945066126123295170586),(1373,1418692713071067178),(1374,103915594293390),(1375,109411771653779054783848495),(1376,3416427),(1377,309519165923712734181814820878),(1378,14020088508102268911676),(1379,1094495120404332698),(1380,13577366650333239574576),(1381,7084252354570109820987),(1382,999917328870465671),(1383,1026942225639637192),(1384,68916963067816319242608790),(1385,134704738697353),(1386,27808651491857247890653210),(1387,564567761451555793583522513031),(1388,34156139261147557071765518),(1389,1035928531287326854),(1390,1153027619627073696),(1391,58337054090517623562469515),(1392,77378373745325516652806296),(1393,869297544030929050),(1394,869296444452053046),(1395,8966135555399117086874),(1396,999917328870744214),(1397,117570471175457090184601610),(1398,986374640459890766),(1399,1292586425544015904),(1400,29319808829410534100279318),(1401,999919527894032538),(1402,10551929440923711389721),(1403,27808651491856696322809878),(1404,1292566082363932698),(1405,8634076146574324023500),(1406,11806479192865420607517),(1407,2434178864865468816020628893401122),(1408,13356005721448725102666),(1409,109412682498185),(1410,109413823348873),(1411,9445602263833815261337),(1412,104576031414278396255133725),(1413,1441253589946695712),(1414,32342381650910976496230442),(1415,120409141239965),(1416,9445818463007295266989),(1417,134702725243050),(1418,1292586425275514912),(1419,29319698112917294823981070),(1420,10551803340134145040406),(1421,8597119583838906024076),(1422,12765709902292852490266),(1423,1562802403186245664),(1424,29319845736440270149648410),(1425,29319698112943136233275424),(1426,1026942225773822109),(1427,29319698112917294823981078),(1428,13577312604388730871887),(1429,7453250304037310546059),(1430,129205166882955),(1431,11584965138294637936671),(1432,74055192953587272416641224),(1433,1085494518957400233),(1434,12987052816778052313120),(1435,12987052816778924392473),(1436,1153027619828342944),(1437,1153054008711512224),(1438,14967029851),(1439,1873550777474809888),(1440,69521204589670402100478086),(1441,1080993118353596618),(1442,100616656593031),(1443,9445602263284059447449),(1444,6789122479188201341063),(1445,119861063278730),(1446,309517654397557380915957006361),(1447,1744450650321166890626576512335882),(1448,1855597951952060448),(1449,8486502191785355919560),(1450,66497856824778177679360139),(1451,94018647244934),(1452,1153027619828400281),(1453,999917878962176135),(1454,133604891574452),(1455,309519165923820841466545766479),(1456,936836692953890865),(1457,20771215915279992755492794126762762269),(1458,1053944579064004651),(1459,1035929081647317160),(1460,1562802403186180128),(1461,1589839395187032124),(1462,106115154387110),(1463,116010826260627),(1464,109413689245831),(1465,1040455771018805383),(1466,936845488912662561),(1467,37782916796570231252451357),(1468,37783396483989137116569680),(1469,1044962122311319752),(1470,1855536378965327952),(1471,12765561280205473407007),(1472,67103316043442197450244279),(1473,8191340772507713495179),(1474,106115422724250),(1475,1418702609883824188),(1476,12349530247),(1477,30408625944960421894378119083044626446),(1478,8523265060698026549423),(1479,16309174371),(1480,1053937981860438159),(1481,7121276478999942758446),(1482,16376553555),(1483,134702725242923),(1484,1153054011597390017),(1485,8560329705972183711912),(1486,8523395679932774801543),(1487,940911810001611834206425153596),(1488,60147454136610015368790030),(1489,1292568831210225696),(1490,170157800778040553344717702170278820536326),(1492,12987070831177098764368),(1493,309514329630138465305336471574),(1494,999917878962077719),(1495,792729753094414482),(1496,1153027620096901277),(1497,2271899778577775247328590166507564),(1498,65975060242491),(1499,11806479192865622130720),(1500,1085473625619144864),(1501,13577366650333239771216),(1502,14206428078128464511811598),(1503,1094503917570941078),(1504,999917878961684563),(1505,34155991687204313848217632),(1506,12765709898993713274909),(1507,999917328870326343),(1508,999917328870269063),(1509,1049465169229701263),(1510,8966117539901095518355),(1511,16241336398),(1512,11806479192865622065184),(1513,127006881423459),(1514,1932097572630626384),(1515,118209782268051),(1516,102816485187738),(1517,7969817691493806317718),(1518,11806353092076122865689),(1519,594281042735798510523736809672),(1520,240188176272918691969226989599),(1521,68625898512183373512982781257176440906),(1522,1153054011530281133),(1523,1445740694684819470),(1524,1085494518957662409),(1525,1153054011597103185),(1526,1558361475721682970),(1527,1153054008711544992),(1528,8966203116541158547657),(1529,129205234262189),(1530,133605831172243),(1531,10551785325185745502233),(1532,1040455773166428295),(1533,1067475172176052429),(1534,999917328870719511),(1535,1040432681274515591),(1536,68916963058805820916039834),(1537,111225787599529900205940815),(1538,1058456975657246874),(1539,6494033124652764741768),(1540,8228117154419229171866),(1541,104575478007447634317598735),(1542,13097638680886774136866),(1543,1094498966815809690),(1544,68916963058801972490772634),(1545,10588994098295986184221),(1546,106115557187614),(1547,123616834470152191827386402),(1548,53332555817038),(1549,1026942225639629000),(1550,15975290227836303171606),(1551,129207314636939),(1552,8966117537701804040339),(1553,8966117539350199099539),(1554,14564376781),(1555,128107669012692),(1556,27808651491856696255627278),(1557,1026942225236975816),(1558,1630397080533745738),(1559,1661881594719895584),(1560,34156139369260888915304480),(1561,599230082440861471039386992786),(1562,34155991763780352463994912),(1563,2974031),(1565,1153027620096811168),(1566,12765583798204147130397),(1567,73451099037217024275710150),(1568,1103513866007642316),(1569,116009685147786),(1570,68613440138143526198296711),(1571,819708464737247286),(1572,77682376299340427330666638),(1573,1094503917571096746),(1574,14020088505352482938909),(1575,100059182391311),(1576,14020088496554242351149),(1578,4464548965583463874585),(1579,35726815942769989292305555296864165902),(1580,123615100291544634567647238),(1581,11806479192865420779552),(1582,11806479223652350337056),(1583,114859759342597481028821024),(1584,117269494144196338226946082),(1585,14020088509750865256508),(1586,869298094524989593),(1587,122407096840658888262115334),(1588,29319808829428677921341469),(1589,11806208973589042167833),(1590,122105197422654854925770786),(1591,819754099772031030),(1592,29319808829438021958082586),(1593,1153054011597389999),(1594,1094503917571219669),(1595,96768768655495),(1596,132502896590990),(1597,72846377854976078946623630),(1598,1085463729074946190),(1599,77380144848956316072935623),(1600,1153027620095795233),(1601,1585388571379564576),(1602,29319845736440270149992480),(1603,1058470171877130378),(1604,34155733468823776722681870),(1605,100059182276633),(1606,1153027618821636249),(1607,9445602263833613959321),(1608,9445602261634590703773),(1609,7674741838960152133772),(1610,7121294492848293650486),(1611,1032515439619671655611281924127),(1612,1080963972637270070),(1613,1040428282691272873),(1614,7121294495598012334134),(1615,1855536378965327904),(1616,94905289007702009469853725),(1617,16175055041),(1618,10551947455322220896270),(1619,37783396411922195417628704),(1620,8191327264457341853834),(1621,85770228736031),(1622,69823878784448976383066262),(1623,19647258443765338347929626),(1624,8855477611151066710158),(1625,8486502191235264069775),(1626,8486502191235264069766),(1627,69521425968616430548181126),(1628,133605831172311),(1629,16616688737389691836617105506075492358),(1630,1040432681274695830),(1631,7895900086615551778877),(1632,788210208669253766),(1633,9445818460804648116395),(1634,8523413684433464967302),(1635,1085495067505336496),(1636,11142315338119512449062),(1637,77680605186706277886165128),(1638,14899920982),(1639,1040450824424702118),(1640,8523422700980582056135),(1641,12282282007),(1642,1982551),(1643,8855495625550381531290),(1644,127008760782983),(1645,8523395679932774949014),(1646,999917328065019993),(1647,1040455769877831815),(1648,12349530151),(1649,15975709130772443422762),(1650,134156727279763),(1651,118209782161465),(1652,1067480117562171565),(1653,129207784546474),(1654,126456722808896),(1655,131956832125040),(1656,105565330923584),(1657,126456723587136),(1658,15436529742),(1659,15436529760),(1660,131956831862896),(1661,7674768869354546372744),(1662,8966176092743229816966),(1663,15436791990),(1664,963823652342865945),(1665,102265051004955),(1666,1080966175620202523),(1667,12987070831177165439005),(1668,160949132097932079029763121166),(1669,1085496717980573866),(1670,12322934001327489499150),(1671,105557411618831),(1672,1089970077414260850),(1673,8412584591307564245134),(1674,70729134154481968390389898),(1675,837768498281513018),(1676,1562793056464879630),(1677,8412526042313250930856),(1678,98967590600734),(1679,103366643802285),(1680,56826413414915840278855710),(1681,864790096045736000),(1682,100616455266439),(1683,100617059246215),(1684,16309305529),(1685,9445818461907917865132),(1686,12550774938),(1687,1040455773099180166),(1688,1094503917571063974),(1689,1094503917638443174),(1690,102816753819818),(1691,101716571013289),(1692,127008760971335),(1693,995415378779332754),(1694,85768417288283),(1695,702645111263797276),(1696,981868288160776281),(1697,837755298839748666),(1698,282281160255261575416230772770),(1699,12322906976431257542670),(1700,73450730043779953600913542),(1701,8634076146023963771018),(1702,118209782341767),(1703,119857237205085),(1704,8966104026349072146571),(1705,102816149790859),(1706,8670987648018593210506),(1707,104576031414278396255363103),(1708,1099011912359174291),(1709,1053911039865626654),(1710,6899893028269067485214),(1711,96768768532615),(1712,8191345281055142944907),(1713,8670969634721742692491),(1714,129758144512139),(1715,103366643769483),(1716,134702725243019),(1717,130303873360038),(1718,12987016787981905813536),(1719,70729023428980979902275750),(1720,1053944579802652841),(1721,132503232192542),(1722,7969898751338826875028),(1723,7969898769480768733332),(1724,914332989407846546),(1725,12765628834750780792858),(1726,132506453704913),(1727,8191345281055680061597),(1728,131957033476264),(1729,131957033476281),(1731,13355929156955920621615),(1732,119853277749278),(1733,1094503917571219657),(1734,131957033410728),(1735,14362542169),(1736,133605830877334),(1737,37783211921949165929889821),(1738,684613670324084766),(1739,9445602261084432310432),(1740,1053910488633172043),(1741,279803768724178316658479456278),(1742,1153027620096901295),(1743,96768768655499),(1744,1153027619828392096),(1745,869298643206905886),(1746,129208119345182),(1747,129200267509790),(1748,15771574302),(1749,128104850071694),(1750,70730536080009972552138919),(1751,999914576467411037),(1752,869294795721678902),(1753,65288783476248604570755208),(1754,133606435217590),(1755,12987016787981637378080),(1756,279803768576604378913216659487),(1757,170157800778040553344717729201773397532706),(1758,8744810635517526139046),(1759,5192861417530349358368923378352296),(1760,68613661539609205741576364),(1761,119860794843274),(1762,129207986045146),(1763,15772459226),(1764,140753663467696),(1765,633898146602636606279203020967),(1766,13023964328121953124412),(1767,13356005721448725102634),(1768,792729752087707787),(1769,1080990919329906854),(1770,62128917192734),(1771,8707921672960638042284),(1772,73450951463264431780536494),(1773,1080993118353195178),(1774,564555066033151200969620537478),(1775,98967590600824),(1776,12765628834200420999194),(1777,13355924648408021327914),(1778,981870491076845706),(1779,1058442681200779430),(1780,68915893012529460567990440),(1781,103366643605651),(1782,1053948428227616942),(1783,1153054008711545016),(1784,118209849516185),(1785,8966171562753041703079),(1786,8966171563302998933673),(1787,17181663447),(1788,1035929081647341742),(1789,124806650757288),(1790,68915413320611904489603206),(1791,1090003059340124272),(1792,981870489063325789),(1793,129205234262191),(1794,8966117539351138852999),(1795,309519165923789313519502458912),(1796,1012654900665982928595003260938),(1797,8191345281055143190685),(1798,130869614444426742494085140),(1799,1153027620096901273),(1800,1058448728514674823),(1801,1153027620096835741),(1802,1153027620096901289),(1803,18777373889419200718953653516160606242),(1804,100617126535303),(1805,68916963067816319242567830),(1806,119311240323224),(1807,102816082665614),(1808,8634121186418619629703),(1809,308306420716002846433253543688275952361873741141262368),(1810,12349530135),(1811,72544220164512025314549930),(1812,1157554312018534570),(1813,132502896558222),(1814,118209849516179),(1815,8523413693229625057414),(1816,1884190),(1817,942110),(1818,1040437628540108969),(1819,8080516174183870578843),(1820,1711498158918041660),(1821,15436529694),(1822,133606165790750),(1823,127001244287006),(1824,8375664084311025746090),(1825,128105386942630),(1826,10552366373100761374734),(1827,1932087675817869326),(1828,1094495120404078731),(1829,1026919682631098536),(1830,133602743779496),(1831,8965986916268032557228),(1832,122609975640142),(1833,98967590600782),(1834,981870484633411611),(1835,86446239585456102966550542),(1836,119853948862539),(1837,264946977058585753522872246294),(1838,77380144596724496880468136),(1839,96768768655403),(1840,56221544654215406439940154),(1841,98967590600800),(1842,85768014356507),(1843,6862891406993494630427),(1844,14630674522),(1845,8966144560948835467414),(1846,12322780866295170981919),(1847,77682450086311775171977399),(1848,52779712503823),(1849,6442835983),(1850,11806425149670160719904),(1851,11806208974138932191257),(1852,968367938397724810),(1853,16443654361),(1854,65894279435249244284600468),(1855,23878056036510077672480790),(1856,2454436501159933558788927737159714),(1857,1067467472507240590),(1858,15237839367822987485198),(1859,19940732384038548716911702532657004598),(1860,16242098262),(1861,1062978718233125037),(1862,103366643654803),(1863,117660629778465),(1864,11806461196059701379097),(1865,17248551025),(1866,111234162421339913628229664),(1867,67964488909674795449303759492183556130),(1868,123315045737123898500644930),(1869,7890565458983839566541192421433358),(1870,129206173704365),(1871,1153054011261788336),(1872,1094503917235429559),(1873,8966117539901095764115),(1874,1878059875062857770),(1875,103916131229862),(1876,86441553765684210439553055),(1877,96768768712843),(1878,101167352111273),(1879,20771215915288153484462596383238602758),(1880,2069018727022511956627962493747206),(1881,86444985328445285539766286),(1882,7895909093815544946774),(1883,119854821285981),(1884,16309305517),(1885,8412539555310954938518),(1886,68915745429567471338332310),(1887,65973852037135),(1888,463045192032636424508483567647),(1889,130304678666394),(1890,86749393237970003190841370),(1891,12885614656),(1892,16242229368),(1893,702630266581557309),(1894,702630267856855070),(1895,133051376656412),(1896,995398884292567197),(1897,121508585545885),(1898,16241057822),(1899,1000285777286411089550051131417),(1900,10551893420373096783894),(1901,86441406191725022686732313),(1902,100617059377294),(1903,133051108499480),(1904,16241590296),(1905,1876083),(1906,15975290212992829071374),(1908,136128068075627420567365118791552516448262),(1910,1026921331898392726),(1911,828762946549137542),(1912,68915560944110687472648338),(1913,16241836110),(1914,104576695564622343550132250),(1915,279805884528888647386187292704),(1916,279803768724178326555694850080),(1918,292674740817169645650444696696717240959007),(1919,133051376934940),(1920,16241336416),(1922,127005942538409),(1924,117660630597696),(1925,712782),(1926,6491118844266153468700924303376398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570493,get4 s2570493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256c52a8e9b08ad 0xf8474c8e2308c2 0x19c448680890366 0xabc155832f18c2) (w 0x23fc41488c301da 0x150407f8e510e02 0x3a645d98e968733 0xf8411f852f0a56)) (q (w 0xe6c37a8a231716 0x278459a890d0366 0xabc1cc839b0df6 0x1c0437c80ed0556) (w 0x23fc41488c30112 0x15040d988911ca2 0x2d3c14a40ed81fe 0x339c1cf86f312ee))) (q (q (w 0x6840d18151029a 0x12c40d9810b051e 0x205c07680ff060e 0xe6644680891116) (w 0x16ec52a8b510bf1 0x92420885a508b2 0x196c369875b052e 0x5440138025094a)) (q (w 0x68c3618c6703e6 0x3184636874d0342 0x148c1bb883d0932 0xaac15480890366) (w 0x18b431588a3055e 0x22341cc82b3113a 0x3b440b888b112a 0x31b21ccc02309de)))) (q (q (q (w 0x211c49988d10c16 0x256c39c86a514b6 0x20d224cc1b31d52 0xa3a252c3b70772) (w 0x12dc0448ea90932 0x6cc1cc836706da 0x8e427780ed01fe 0xa3e01182f106ea)) (q (w 0x3b40d98ca71145 0x239a1ccc02309de 0x1f0a24cc1b3194e 0x1264754895b0de6) (w 0x8c076828f0732 0xdd411c84ef0366 0x8e648d80ed85e2 0xd7451d8b8903a1))) (q (q (w 0xbc632d8be4851f 0xdd60ae8159105d 0x3b4475862f0471 0xe6603980aa8473) (w 0xa5a24cc36d1239 0x173448a44ef99c2 0x182e11b823f0516 0x292237cc55b1c5d)) (q (w 0x11ac4ba470181da 0x11642a98d388f87 0x269646b8e590b56 0x1e412985cd0515) (w 0x2d3e315891a93bf 0xd9462b4b8b9232 0x2314416810b0fb2 0x2242a088fd0962))))) (q (q (q (q (w 0x1f66183802311ae 0x82c776837514c1 0x246c31689130642 0x24443ec81ab0fae) (w 0x224c11c80ff01da 0x315a1bac0ed0e02 0x2244888efd1d7a 0x1f6607f889311ae)) (q (w 0x3fc5ed87c314ed 0xac0ae808e8f87 0x17e405980af1d86 0x157253bc0790cb6) (w 0xc843f584d30afe 0x25d41e9891908fa 0x29dc235846d0c56 0x6ac3eb838713be))) (q (q (w 0x3bb4154891b0fb2 0x8c1ba82b3122e 0x244411c80ff009a 0xdd607688930e02) (w 0x2462236c5af0329 0x18b4489862b177e 0x1b9448a80ff1236 0x235c044891d06da)) (q (w 0x8c2a088fd02a6 0xdd407682391492 0xbc42ad89628b5f 0x7d44d289150b9a) (w 0x1b4438d8989052e 0xd5c31686e71226 0xa245278a788e03 0x8dc11f860b122a)))) (q (q (q (w 0x196c49a8e630e02 0x182e48d85411222 0x29e411f8a4f1229 0xe34143827b0e02) (w 0x18ac48c89350c16 0x291c43b87c31236 0x16bc15482b3122e 0x13432d891d06da)) (q (w 0x8c46b80891222 0x23f41ba8153069e 0x13607682390a82 0x3a22076ce591229) (w 0x3dc386423999aa 0x134516437581f6 0x18ec31b8da68b5f 0x140423984fe8c17))) (q (q (w 0x154c75286cc88e7 0x8dc6c881f50522 0x18ac404835d0642 0x104407f87f11016) (w 0x20143fb85410ff6 0x1c046d4880a8e03 0x1343f685af1462 0x1f0e291893e8e03)) (q (w 0x9fc6c8857b0be9 0x2024401835d0642 0x202c32d862b0c5a 0x201c51880ff1dda) (w 0xacc2d787f11002 0x1343f687010552 0xe1c1c28d1c8e03 0x237c2de88e08fb3)))))) (q (q (q (q (q (w 0x26961c2882692c7 0x291e438832911c9 0x28c253bcd6d1295 0x3af43e04ba7809a) (w 0x362440583e10372 0x200407f8365101a 0x3b3c3e94bbf8a82 0x1345df8a2c97cb)) (q (w 0x1343f88ba70e02 0x3400987428e03 0x230c5024ba78022 0x2412502c8ff1052) (w 0x375a5dfc9470a46 0x195a61cc5b504f6 0x26243c485ab0aaa 0x2aba629c6e70dc6))) (q (q (w 0x1b646c886210aa6 0xaac1578c5306a6 0xd4e1b6823f060e 0x191467187930cad) (w 0x5541a986bf0646 0x20346c4836d15aa 0x2014404823f0822 0x202c6d4862b0c5a)) (q (w 0x1fec518830701fe 0x1fa43fa87ff0fee 0x1fb438085af0a82 0x13602687fd009a) (w 0x30fa1a9c65b17d5 0x13452245af878e 0x22cc31688ba8c8b 0x1f32380c04d0d7f)))) (q (q (q (w 0x8fc59747ed835a 0x300c20783d6955f 0x1d9c68684571752 0x1d6c544871d13c2) (w 0x119456186dd0562 0x103e29287cc87af 0x2c22344c689144d 0x18bc4544b2f8a4a)) (q (w 0x1345f5c8bb1753 0x8fc3ac8b7e98a7 0xd7414385f48eb3 0xa5c14a82370552) (w 0x16ec1a94c578cb6 0x2b0438e85a508aa 0x315e62b86cd0da6 0x22dc6868c371601))) (q (q (w 0xc840fa857b18ae 0x34a42a987591112 0xd0419d8d231486 0x22ac20885231be2) (w 0x150407f87f31a1e 0x1c0432288ad18a6 0x22d445e88a7109e 0x1345214c37809a)) (q (w 0x314c07f8d90809b 0x1c04322804d0ab6 0x57440e404d986e 0x1c0613c8e4a8c8b) (w 0x2d1a61bc089052d 0xe047254b478cb6 0x682629c35f06c6 0x33860d68c57828a))))) (q (q (q (q (w 0x339e31586371109 0xed414082d31a2d 0x6fc32d8769160e 0x220c318894e9a73) (w 0x3b9439a4d8599ce 0x388e59781ad1b4f 0x20143ef808919c1 0x395a670c89b11be)) (q (w 0x1fec3ea8089035a 0x377a744c89111aa 0xd145728e978c62 0x121c2694e9b8686) (w 0x329275ec0f91d4b 0x242a767c52513de 0x8842c148db91b6 0x196c1a283b5045a))) (q (q (w 0x323632d8c8c8443 0x1842106c20d1ba5 0x32844854ee58602 0x22844a289530fca) (w 0x3b9e77289929943 0x3bae26484bf026d 0x284277dcdfb1a51 0x3a246708ca11612)) (q (w 0x1ce4356867713ea 0x15044da4a118e8a 0x3c0e6528e889dfb 0x3c1e052809d08a1) (w 0xed41c583451df5 0x3c3e32d87690766 0x3252655ccab1019 0xec4169838b1d2e)))) (q (q (q (w 0x3c46787865b0ed2 0x3c4e44e823f1281 0x3c441a282cd1df5 0x3bee32d87691e1e) (w 0x28462ef8a111461 0x18c43218657110d 0x1a944fd8a231942 0xa14057807f1e06)) (q (w 0xecc56e8365071e 0x153422d854b0cb6 0x28c42ef81ad1422 0xbfc77586129423) (w 0x3a6c1d8838f0602 0x3bec5418a11059a 0x13432d89b50a82 0x2032508cd850046))) (q (q (w 0x2842650c8a3135a 0x254a508c04d0386 0x323a77dc8870c62 0x3a6a787c65b06fe) (w 0x196c1d983b50702 0xb4c6fd8ee69e23 0x3c3c32d8e9b0762 0x1346c28a111e22)) (q (w 0x28440268f11059a 0x3b9e3b88ac89423 0x292402681c31421 0x3c461c08c3a9423) (w 0x3bc26d3cda71535 0x70c59d4ef18026 0x3c5e19f8f158cb6 0x3b9a78cc04d1422))))))) (q (q (q (q (q (q (w 0x8fc4948ce308ca 0x3bc472989251092 0xa0464687691a72 0x70c1da82a90762) (w 0x39fa69cc33f0cb6 0x237c40287df035a 0x223404487f09dcf 0x1194564880c9e37)) (q (w 0xd5c6818d050336 0xa443b886cd13f6 0x3c7678d823f19c6 0x340c68284651591) (w 0x1b940d287f09e3f 0x19d43b38cab1e3e 0x3c7414a86d312ee 0x3c7c044880c9957))) (q (q (w 0x1b344fd83571a06 0x8fc67182910ee2 0x3c7c37246cd9e36 0x25dc3f8880d0ece) (w 0x32ac366829514ea 0x7d418d80e11dce 0xaa469c838f1d4e 0xec41da83650502)) (q (w 0xcfc011865b0386 0x1b3678c804d1422 0x1aa4368823f09dd 0x14cc232875489df) (w 0x249472987db1252 0xe041548ef11092 0x3c3c1d883b506ca 0x2d1c32d81c3191a)))) (q (q (q (w 0x14cc6cd46e5867e 0x23d447d87d311a6 0x240a53ac0e101fe 0x29d43fc4cab8a82) (w 0x3c643724a7581fe 0x1b360268a110d9a 0x2d62372cf170099 0x3b9e19f8d398cb6)) (q (w 0x2ab432a85ff1231 0x16f43ae87931b0e 0xec41b2891d19c6 0x8fc19f865b0386) (w 0x24544498ee70552 0x28443728917009a 0x1322ffc6cd0046 0x3c3c73146e59a72))) (q (q (w 0x1b940e18c8d059a 0x284419f86cd0bfe 0x3c5402645ff809a 0x376c2b78e4a8d9b) (w 0x366a372cdfb1872 0x28460798533035a 0x3b3a556cc8d0dc9 0x6b4044887308ca)) (q (w 0x184c2ef8a3111b6 0x1da418082ff1dd6 0x2ab42a0865b0762 0xec414085ff136a) (w 0x134011865b076a 0x6b458c48738d9a 0x21ce4398a12955b 0x156c77282210dc9))))) (q (q (q (q (w 0x18ec48986371232 0xa04366887310ee 0x17fc32d83b1076a 0x182c3f74221809a) (w 0x1b3678187ca8c17 0x70c11048739cae 0xe2c74d4221809a 0x3c0a671c65b0766)) (q (w 0x26d42ef8541035a 0x22422a871f0d5a 0x102c2ad8a311de6 0x2a146858a7908b6) (w 0x2a5c2e682f104f6 0xecc6e4834519c6 0x8c0e1865b05b2 0x292402685ff0442))) (q (q (w 0x10f4023846e952f 0x2d72671c0af0152 0x11bc2af850b0792 0x363421e8585084a) (w 0xd401580370166 0x30e46718065011e 0x1b941438285150a 0x17fc32d81c30766)) (q (w 0x88454b8343068a 0x3bf4643402b809a 0x375c2b78e4b0022 0x228254bc2cd1bf6) (w 0xaa671c86b0c62 0x8841a28343152e 0x314a015c04d0bfe 0x392c47685b90a1e)))) (q (q (q (w 0xecc6e48dfb0706 0xb646468f0f1772 0x23b2110c65b0386 0x392a287cdfb1b8a) (w 0x2a5e6fd8c871b8a 0xac02682210bfd 0x24a450887da8443 0x376c2a08e4b104e)) (q (w 0x37ec73188490a1e 0xe0460a8c9d1ca6 0x2d1c7078a1186fe 0x13401185ff0cb6) (w 0x28425dcc2210056 0x2fcc74d4a118706 0x8c2ff8bb91422 0xae110802b009a))) (q (q (w 0x2b62110c1c31919 0xaa508c2370b76 0x3b52015c04d0442 0xaa56cc7f90062) (w 0x37625dcc04d1e2e 0x1d9c2f28be50b76 0x224232829512ee 0x2b640d687d10fc2)) (q (w 0x3c2a5f2c2a90046 0x2f9453a8ad91cfe 0xaa4011802b0bfe 0x267c0d24a7581c2) (w 0x1f5c0448145052a 0x29d446b88930ffa 0x7d418d8b6701c2 0x196c37287691d4e)))))) (q (q (q (q (q (w 0x1342ff802b067e 0xa0415480231772 0x134015833f1be2 0xac19f865b16b2) (w 0x9c444746e5809a 0x196c3728e0e84e3 0x1b96026802b067e 0x15b46fb8b7b16cd)) (q (w 0x3bc46fd850f0796 0x143e32d837f0702 0x1c3253acdf10a85 0x7d439588111cfe) (w 0x2e241af8a3b01c2 0x29d4395c31b0632 0xec41d781a70552 0x1b944c68b470a1e))) (q (q (w 0xac19f85ff0cb6 0x10840f0402b809a 0x134110802a8a1f 0xd7c51d81688057) (w 0x6cc0d887a4809b 0x6cc0dd87988bff 0x1e8c75487988377 0x252a372c7a90f5a)) (q (w 0x1ed253ac8810c62 0x377a56cc7a10c76 0xec416682d30672 0x2d1e32d81c10766) (w 0x2d660098dfb0bb9 0x4c008800d1055 0x6c416687b29773 0x125c038817297cb)))) (q (q (q (w 0x19f439184790786 0x5ce0408669000e 0xd7c51d8de50635 0x6c40d687968787) (w 0x1e640db87c0892f 0x24a45d34669892e 0x3b6c2328b148cfb 0x11940a28b16974f)) (q (w 0x1ee43d487a30112 0x9c41fd4c878f2e 0xc6c6f5872a84e3 0xfee32d83af0552) (w 0x1cae3d484ed11c9 0x1ab435081731949 0x3942a58b210e8a 0x2bc4292862b01c6))) (q (q (w 0x340c7298e5104ca 0x208445f87d111ca 0xa3401587a90962 0x23e45d3894a82e7) (w 0x30ea646cd8f0f7a 0x228261dc65b0382 0x2ee264ec90b02a6 0x13b44504bb99202)) (q (w 0x1cac3728ea91a17 0x3acc14a4d399a82 0x68a6e2c6d50d5a 0x334e3a286ad19a6) (w 0x196c22d84651545 0x2a8c669854e9547 0x88c11888bb09da 0xac2ff87a50452))))) (q (q (q (q (w 0x26b44444aa3851a 0x4fc2a08bd91156 0x334e76d81a11152 0x30a707cc3b1a39) (w 0x345a759cc4b04fe 0x1ab47078ea91876 0x30ec4244ed58e8a 0x3b54779c54b0a46)) (q (w 0x3b5461d8e529dab 0x3c0e61d87b29dab 0x1efc785c4ed12a5 0x2d1c27687b29e1f) (w 0x3b5478ac3391876 0x3b5619c828d0056 0x3c5e4058da919c1 0x1ab47328ea91af6))) (q (q (w 0x3c6639c89f50e8a 0x1b363f88f1b0d99 0x1b3478c81730fed 0x1d1435684f90a86) (w 0x208402741738a96 0x2a0c0b9404f91ce 0x1ab4366417389f2 0x3c6627c87451e32)) (q (w 0x1e4c3568d391e2d 0xdcc42086590822 0x34e63958d3f09f2 0x2592685cd0b0f45) (w 0x35b42dd845b1732 0x196c78c8d390a9a 0xa340158d0b0e56 0x2a0c146802b1e1e)))) (q (q (q (w 0x5ce0b98b9989f2 0x234a69cc3391daa 0x30ec5dc4e519ca2 0x150461d88269dab) (w 0x3b6c3de4ed59daa 0x3c5e258862f145a 0x34e476a862f168d 0x15046a04b478672)) (q (w 0x9c43fc4f1d9b1e 0x9c67288e890a82 0x2a0c2a08eb511f5 0x1d1435682709d6b) (w 0x3c5a78fceb50a96 0x2bd278bc7450d5a 0x1fdc790c7a91a06 0x3c7c3a286ad1e2e))) (q (q (w 0x3c5e146802b1e3a 0x20c4791c5330fc9 0x2532792c4b10c5e 0x239a793c94705e2) (w 0x152a794c7d10a66 0x3c7c78b8f2b9e4a 0xac69c8f1d168e 0x383c3e04b47851a)) (q (w 0xecc5f28799036e 0x196c19c8b47034e 0x2ec45a3c28d0056 0x14cc3f04bb18cb6) (w 0x321c7948ba7129a 0x3b346b64c878a96 0x34e640687f7100e 0xac2588d8f190d)))))))) (q (q (q (q (q (q (q (w 0x3443f04c87851a 0x2534682889d0cfa 0x9c47288d6d0d4a 0x321e69c8c871d6a) (w 0x1ab46e280891e41 0x20246ec88029a0b 0x18d431c85bb19c2 0x138423285e50aa2)) (q (w 0x1e643fb88071d9a 0xa340158d05101a 0x29fc13886ad0552 0x321c3a2873f0d5a) (w 0x34f45cc854a84e3 0x3aa402787d09733 0x3472027c7450d5a 0x13c40687c101a2))) (q (q (w 0x1b3473284ff0776 0x1cec27c8d3d0dca 0x1ce44fa87450d5a 0x37bc16682711732) (w 0xec41d781a71762 0xa34015865b168e 0x9c619e8e14809f 0x2a0a027c65b009e)) (q (w 0xec40e0854b07f6 0xfec1e146e58cb6 0xac78e86e487f7 0xf0a372c04f051a) (w 0x13c37284f90382 0x19f21e1c65b0762 0x394c5d386e585b2 0x3c0c7078ed50766)))) (q (q (q (w 0xac32d81c11876 0xb343724b47851a 0x2e9e79189528dcb 0x152c5a38f251d69) (w 0xce4146802b1e3a 0x3bcc69e4b478786 0x9fc1ae4bb18a96 0x116c6e485f911da)) (q (w 0x35b42a689650dca 0x2ec478a872b1a7a 0xac32d8b4709f2 0xf0c19c804f051a) (w 0xec40e083fa8787 0x209a1fdc28d0cb6 0x1ecc72985411db6 0x3aea372cbb91a3a))) (q (q (w 0x34a4070862b125a 0x34746fd8ddf0346 0x2ec65e788e4968f 0x383c7298089168d) (w 0xfec19c86ad1876 0x2d1e02783c30e8a 0x2243d480e91ca1 0x28b2643c1a1033e)) (q (w 0x4fc64387fb0a82 0x1ab4146802b06be 0x338602783c30e8a 0x184c23c84911385) (w 0x11c44728bb10c56 0x2f14071866f0e4e 0x208445f872b15e2 0x2143e888e70f52))))) (q (q (q (q (w 0xac55880890102 0x378a042c4b1051a 0x34a440282370aa6 0x18ac4048da906ba) (w 0x150c04287f71016 0x1ab45a38ce109f2 0xfec39c8a8913ea 0x9c402783c30e8a)) (q (w 0xb3468e404f8cb6 0xecc19c833d17ca 0x196c02781a70762 0x3c7a027c28d0056) (w 0xac042cf1d1e56 0x1fda138cb99051a 0x34f436689671e32 0x1d1478b86ad09f2))) (q (q (w 0xe2418d80e104e2 0x26b43724271809e 0x22461c892509de 0x37ec68b8e530ade) (w 0xf0e1468ef11a3a 0xa340158f170109 0xf0c1c5808582e6 0x13c146802b04e2)) (q (w 0x13b44ed892c82e7 0x1f6c49886110a66 0x21243d98dfb0ae2 0xdfc1c183811de2) (w 0xd94146802b02e6 0x18bc4134173809e 0xf0e5dc854104e3 0xf0c2918aef1d51)))) (q (q (q (w 0x345c6ef8e5309da 0xe2c6d188490f66 0x216042828d0056 0x34a41e1c62b1a21) (w 0x2141c08dfb1bbe 0x21602781730672 0x368c1c581b10f65 0xac04286690712)) (q (w 0xed2042c04f051a 0x196c0b9c2d30382 0x13be042833d07f7 0x239c372c0891949) (w 0x3c144d54af18fce 0x21419e8541168f 0x3c3c22d8b9e9733 0x288c39c854b0a9a))) (q (q (w 0x2e7e32d86a512b6 0x2354643813f1d81 0x1314113831897cb 0x288c19e86590b76) (w 0x2bc4541854b0e76 0xe3c60a833d17ca 0xb545cf81e703d2 0x13bc5cc8a83010a)) (q (w 0xa34015804f06ca 0x1cac3728d3e898b 0xb545cf84c51e3a 0x30541b2828d0056) (w 0x2140f381e9071e 0x13bc5cc8a83009e 0x1cac2328964898b 0x1822372c54b0a9a)))))) (q (q (q (q (q (w 0x2e7e3e88bb1028e 0x2bc45cf80891c89 0x1d1439d86ad17ca 0x2e6454184c50dca) (w 0xcf41b2828d0056 0x7a4277838f182a 0x13e027808503ce 0xcf402783fb0cd1)) (q (w 0x13e146802b010a 0x240a042c33d13d1 0x23a2262c8e90c72 0x1f4a277c90b0c5e) (w 0x252a578c7e50c5e 0x226a5ccc8f50c5e 0x258c32c4b9f8ab6 0x1504784496391ce))) (q (q (w 0x152c29188ab17cb 0x343c669895b0e72 0x17fc45e87a5114e 0xa34015804f0fe6) (w 0x321e27688ba9873 0xac02787a51872 0x325c78b4c39851a 0x18ac2a588b90e76)) (q (w 0xdcc29988bb09da 0x1e9445e8c390f9a 0x13c3f985ff1112 0x229a61cc28d0056) (w 0x152c3a286ad1d52 0x22f45f288ab0a46 0xac3f985ff1112 0xbc445b4be5851a)))) (q (q (q (w 0x15346b688b508b6 0x256c52d87391af6 0x54c2918ea90d4a 0x22a42a088ab114e) (w 0x22243d28be509c2 0xac3f985ff117a 0x30e46914be5851a 0x2f625f2c04f17ca)) (q (w 0x14cc45587cd02c2 0x2bbc76d4c398a46 0x150445488a709c2 0xac3f985ff0f4a) (w 0x32943e64ce1851a 0x321c2a54cd399a6 0x343c669895b0e72 0x30e467088ab114e))) (q (q (w 0x1fcc2ff87a5117a 0x30e6146802b009e 0x22ac3e68387161d 0x2c3e45e85230a66) (w 0x6843e6813f14c1 0x152c3a286ad194a 0xac2ff8b0f1156 0x35ea530c04f051a)) (q (w 0x4fc669c1a10e5e 0xd4c1788ec3116a 0x15346b6845b116e 0x1c2c22e845486a7) (w 0x3940a8866f0826 0x29540d181a10176 0xd4c3a287390d5a 0x343c53084e709d6))))) (q (q (q (q (w 0x2c3c67088ab114e 0x1fcc2ff8c391a46 0x206c146802b0f4a 0x2f9402788af114a) (w 0x65425680dc86a7 0x13c763481b831e 0x148c577896694c3 0x1d143568e44961f)) (q (w 0x22f445585230a96 0x229c6878aa3190e 0x17fc53088a90a82 0xac02787a50fe6) (w 0x3232027c353051a 0x1c0c317880b1946 0x82c08343538962 0x29865b383190636))) (q (q (w 0x384a1a9c10b06a5 0x2a8e166838b0cbe 0x2f960e082cd0759 0x2cee32f81c11675) (w 0xd4e1a981b11455 0x2012515c65f17dd 0xc6401881f51992 0x23525f7c28d16ce)) (q (w 0x28aa587c88d161e 0x2cec1c74c398382 0x13c1a94c87875e 0x156c75043538726) (w 0x33261c08bf2991b 0x1b92670c0330641 0x34160cf895b0e72 0x34e61c9804f0cb9)))) (q (q (q (w 0x32d269ec48314b9 0x371618f84d7007a 0x144409f851d1a09 0x5c69e8b669a0b) (w 0x376614683531a72 0x14fa682cd050a35 0x25c405581c1094e 0x17c2548afb15a6)) (q (w 0x3414505841d00ca 0x184c070857f039e 0xc6c71683190c2a 0xe4c0278483101e) (w 0x2b4e1e48b3092e3 0x25c4598c55d0c29 0x34e400b84831bdf 0x6c41a98ca31bb2))) (q (q (w 0x37661c9804f0216 0x2b4e3098ad31385 0x12ac57d4e0f8906 0x34f430989c3079a) (w 0x197400b84831c1e 0xd4c1c9804f1bb2 0xb5432f8c869bb3 0x321e19e81e703d2)) (q (w 0xe4c02783531999 0x4042878d04999b 0x143e6e280e10206 0x143c682c20116d9) (w 0x120c6f78483067a 0x376419e8c87199a 0x6c40858393009e 0x10ee0e0843a8a1f))))))) (q (q (q (q (q (q (w 0x79c0f4838f1c29 0x35b465188f4990f 0x148c754895b0e72 0x23a447d888f11a6) (w 0x1b344b38e8891a7 0x2bda366c7450d5a 0x2ee44248d170a46 0x2a0c36686e491d3)) (q (w 0x21cc6058e888d9b 0x1d1439c86ad13ea 0x21ce54186cd0dca 0x662490c62d1241) (w 0x10444744af78382 0x23a65dc8e53124a 0x148c0a984ed1641 0x2ee44248d171bbe))) (q (q (w 0x32844864b218362 0x328619c8e4e9817 0x184426585af1881 0x15bc2ad847d0636) (w 0x82c0e78d650b5f 0x121c32f855b1ba6 0x239c3958b0e9883 0xe2c1c488e8961f)) (q (w 0x2c3c73f82a9075a 0xc6407081f50382 0x234c62088e98636 0x21cc1c9804f06a6) (w 0x143c69c865f08e2 0x2c6a620c10b0362 0x132c2c280791b1a 0xf1c29c44cb8642)))) (q (q (q (w 0x135403a84f715ee 0x82c18a857f039e 0xe4c0278d290996 0x121c23e833901ba) (w 0xeac1d483a31642 0x11c44398c410672 0xd4c28788d30216 0x197c1c9804f0362)) (q (w 0x23a436644cb9a72 0xc6c30a80e10ab6 0x2f961c58be495ef 0x2bda620c57f09ad) (w 0x188c0584af78cbe 0x174c2378c2103c6 0xf241e684a90092 0x34a4309855b1386))) (q (q (w 0xe8c650880f14e6 0x2bdc19c83ab0752 0x143c469810b0996 0xe4c02781b106a6) (w 0x2d9a265cd390cbe 0x33362658af7851a 0x14e42228e830515 0x6640b7806700c2)) (q (w 0x2c8406e80791cfa 0x11c4243847d10e6 0xd4c28788d30216 0x197c1c9804f0362) (w 0xe8c1d483ab0672 0x33345698d39199a 0xd4c28788d30996 0x3761c9804f0362))))) (q (q (q (q (w 0x27320b9c173190d 0x1cc05980a9150e 0x8dc36681c10997 0x8942ae82971946) (w 0x13c5b6899303ea 0xb4c0f381e90726 0x2240d186a90da2 0x40c08081e1161e)) (q (w 0xcf418d8d0501c2 0xe4c02788d301ba 0x143c1a981b10216 0x228c0a9890c81bb) (w 0x1b360e088448a1f 0x211644c862d1141 0x124582840509a9 0x234e1e684f690e7))) (q (q (w 0x7a4569cdf316d9 0x2c3e03080a8960b 0x894590c3a700b6 0x2d9c6fc8a3b165a) (w 0x3a847168c8d03a6 0xc645c4865d002e 0x74a643ccc91942 0x28fa666c1010206)) (q (w 0x15fc10584d7090e 0x37ec16d8ccd0642 0x5c4c9855d1a0b 0x37166438ded0cba) (w 0x3746438ded15a6 0xd4c1c9804f051a 0x14cc0a286ea81bb 0x1d0c00a874715a7)))) (q (q (q (w 0x377a00ac8191402 0x18b449d4c878786 0xe2c387493b8c56 0xe4c0278ca29bb3) (w 0x254c5b187e49bdf 0x22844678843125e 0x383e31589489be7 0x152c2a784651e51)) (q (w 0x228c11f89469c27 0x2e9c6b1890a9c2b 0x39164a9851d0a46 0x1d247228d9b11c9) (w 0x11945e74e459296 0x2f3a727c54f1c1e 0x1d1435681a30112 0x2f3c2768e4e979f))) (q (q (w 0x39160d88e451ca7 0xa345b28ebf1779 0x2f3e5e78e4e9cfb 0x374c0fa8e531cf9) (w 0x3840d88e450ab2 0x39147298ec89c8b 0x13c07081010206 0x197c06e81b10726)) (q (w 0x391669c8353002e 0x1c4459283e907b5 0x51462c85170fca 0x115c072890b027e) (w 0x29540d18ea90342 0x102c3a287390d5a 0x2242328db90a9e 0x210c49888cf0362)))))) (q (q (q (q (q (w 0x393e2b983e991ca 0x68437280e51749 0x295435687390346 0x22423284570e3e) (w 0x13ac26a83d50e56 0x254c4a58e4f09b2 0x22844678843125e 0x289a5d2c1b10216)) (q (w 0x2384295866308c2 0x2534465883b124e 0x3abc47344338866 0x11a446c8821117e) (w 0x152c2a7843308ca 0xf6c1df84188867 0x3aa422b87110e2a 0x19bc04484651b72))) (q (q (w 0x233444f883f11c6 0x1ab452a8e0f0c56 0x106621987450e72 0x11a6190820b147d) (w 0xeac1d488730161 0x1c462a7845b0636 0x322444647158016 0x383c0d0814f00ae)) (q (w 0x23c38a87450d5a 0x12c04084690016 0x2f3c07180e50832 0x15cc0d8810b051a) (w 0x39145d284ed0b3e 0x37469c865f002e 0x11a61c9804f06a6 0xfa645083e91295)))) (q (q (q (w 0x227c471823f186d 0x10643a286d50c56 0x1540d044198866 0x1d1436a86ad052e) (w 0x12c040808f0e22 0x2f3c07180e50832 0x39140d8810b07d2 0xe4c0278353002e)) (q (w 0x82c0fa828d0ae6 0x37423485591ba6 0xa5a1f4cd390cbe 0x22423283d513da) (w 0x259439584d516ca 0x7d41f484d909da 0xa3423485591ba6 0x3740858393009e))) (q (q (w 0x34e41a980170cbe 0x24ec76443e99c8a 0xfa4219c0dd0833 0xcf4782841887d3) (w 0x25f21f4c0dd07d2 0x792234c08908ca 0x1c4653d837f1ace 0x5940cf8a8315dd)) (q (w 0x37ec5f28a81027e 0x389a38ac0e1199a 0x374c0e78a3b04b6 0x40408187110e2a) (w 0xe0451d81ce8e23 0x15646f68dd3190e 0x404081828d0e22 0x28ec6668dd28e23))))) (q (q (q (q (w 0x1c4638883a3062a 0x2ac238ace0f1295 0x11942a787450d5a 0xe8c5d880890e2a) (w 0x34e400b87110636 0xd4c06e83e91bde 0x252a1a9c4330362 0x1ab476c44338c56)) (q (w 0x1c5470987451762 0x1c5631989388e23 0x25f62998dcd0a95 0x1c444f6c3831569) (w 0xcf418d80e105a6 0x6c41f483531bde 0x16fc28b435381ba 0x1aa46a089f30e36))) (q (q (w 0x68c28e8523174e 0x224787834f1b36 0x121451f45bf88ca 0x148c34b8d410096) (w 0x1ce40d086e50a66 0x115c38f8a550d5a 0x39426884d507aa 0x11942df80e101c6)) (q (w 0x252c3958b9d0112 0x3c3c6c788cf1086 0x6c40858393009e 0x13b426c83e9069e) (w 0x37420c8def06a6 0xd4e12d85b881bb 0xfa6008800d1bf9 0x23522dfc4111b71)))) (q (q (q (w 0x67c0448f1b02a6 0x387426b46978346 0x350c448471189a2 0x2ac631588089503) (w 0x271c0f982ad1819 0x16f436e8ac9138a 0x18b43158da9100a 0x2a2453f8a231016)) (q (w 0x153c39c873f0e76 0x1fa46f7880708ca 0x1fdc3f8880d0ffe 0xcf46d14ab581ba) (w 0x2b22515cb3b1456 0xeb41548bef1332 0x190432a49999b46 0x201458289988cab))) (q (q (w 0x201c232880d0062 0x202c31688031456 0x119a4ccc0dd0fe2 0x2a243b38ac9138e) (w 0x266469485531b0e 0x1fd401888050b7a 0x200c23287ff0fd2 0x28ac403880b0c5a)) (q (w 0x2ac406e880d0fe2 0x2ad40d386691016 0xc606e87f70216 0x37401884ed1015) (w 0x26662cb8d2a8063 0x28ae32f81e705aa 0x2b1432983710aa9 0x29fc51186dd138e))))))))) (q (q (q (q (q (q (q (q (w 0x1ce439f873b1512 0x2d5a558c5bd0a96 0xd7c1ae831b0192 0xc45c48c15156b) (w 0x33345164b3b81ba 0x27846ea854e96af 0x8dc2de85a70eb6 0x32341ae8553100a)) (q (w 0x201c31588091a52 0xe4c027865d0cbe 0xcf419c8d1d0702 0x2cec40584ed0062) (w 0xc825d2c0dd101a 0x564386820b16ae 0x202469482db06be 0x42c5d286690c56))) (q (q (w 0xcf419c8d1d0702 0x37459d880b0062 0x2e962ae8d2896af 0x18ac4048bcf97e6) (w 0x3474405838116ae 0x37459d8339067a 0xe2433440318062 0x16bc08340dd8f66)) (q (w 0x97418d8615001e 0x374c1058ddb1bae 0x156c75c85af8ab6 0x298259dc65f051a) (w 0x148c3d68bcd12e2 0x2b4c55887970a3a 0x13c1468b3b0f6e 0x1e6c3d885730726)))) (q (q (q (w 0x1ee43de87bf0f46 0x3c140188d390cbe 0x2b2423287a894c3 0x7d414889770ece) (w 0x1edc1548319047e 0xa3406e85af075a 0x197c3dc87a30f7e 0x19a45f281a70062)) (q (w 0x1742f58b1a81bb 0x376c2c18dd704ba 0x37212ec2010ab6 0x17ae69c8a611e0a) (w 0x29860df8dd90759 0x441e389350f15 0x1e2e2b7855b0bb2 0x1e2c14382cd18c9))) (q (q (w 0x156c6e981cf1aca 0x2ac65ff898d0cbe 0x3fc58dc62f002d 0x57c30f84ee9677) (w 0x6640c7851d027e 0x3641c4801700e6 0x39340e1893503ca 0x251456987e48c3f)) (q (w 0x28a44188b579296 0x197c49a80170c5e 0x4456987da97df 0x19f468b8849124a) (w 0x197c30f801517de 0x17ac5588bff131a 0x37c400b40159a72 0x197c5ab861f8c5e))))) (q (q (q (q (w 0x5469c8be51562 0x25f43e547db8bd6 0x197c3ed889d1136 0xd945f28d391562) (w 0x70c00a82cd075a 0x278470947db8bd6 0x8fc0a283570dd2 0x228c4a3894d0fce)) (q (w 0xb341d683650fb6 0x2ac40e1801517ca 0x5669c85eb0cbe 0x1e2c14382830759) (w 0x156c6e981cf1aca 0x1e2e5ff898d0cbe 0x14741488a0f0ca5 0xc140cc81f50c2e))) (q (q (w 0xe2403982a90632 0x1d2453085bd01b2 0x2d944a589451bbe 0xa465f2828d1262) (w 0x18bc3edcdf10875 0x1e2c32f898d0522 0x24d4418492597fe 0x24965f289251092)) (q (w 0x6b4492861f0fc9 0x34e42f58015034e 0x2cec34088e4802b 0x2a422d807f0a9e) (w 0x5c0df80730166 0xe3c1d6461f81fe 0xb4c30f81c30d03 0x187e0f381e9008a)))) (q (q (q (w 0x1c0c4a583d71289 0x154c3178a291062 0x2496054807f1c5e 0xeb44928073071d) (w 0x187c0d3804505a6 0xc7c07f80170df2 0x540f481e70402 0x17ac4c68bff1dde)) (q (w 0x224200acd390cbe 0x1ef21c7c7cb028e 0x37c411c45eb8c56 0x70464887b28c3f) (w 0x1edc569879717ca 0x24963d187bf0f72 0x3b824bec15b0e91 0x540188a0f8c3e))) (q (q (w 0x16bc169825c802b 0x37bc1468be50382 0x1ea212ec0311dc2 0x14cc18d80e11b36) (w 0x1ee412e84970f2e 0x9766f780310f7e 0x80437c80ff063d 0x19745ff878b0b5f)) (q (w 0x2ffc2d78ab08df3 0x9741c9804f0cba 0x249212ec25d0c3e 0x25c4474417382e6) (w 0x2b4c69f8d8f01ba 0x1efc3db87a30f72 0x37bc12e801502e6 0x37612e8b050062)))))) (q (q (q (q (q (w 0x5ce0e1829112a5 0x26340b984df0fb5 0x154c1eb417397fe 0x254c450894b128a) (w 0x1fc26f8e2f11ca 0xb4c07f80a90876 0x1cc0b98bdb008a 0x13644c68bff1dde)) (q (w 0x2d5c45041738386 0x2b4c447429192a6 0x23cc47a87d311f6 0x5cc6f8829109be) (w 0x9746f7801501ba 0x1ed200ac031141e 0xc43de80dd8c5a 0x2a442654173802a))) (q (q (w 0x2d1402282d31dde 0x2f940e1898d16ce 0xa341c9804f1946 0x1f940d68df284bb) (w 0xa3400a8b668523 0x79c169868087af 0x5412e83d703d2 0x2bda0b9c1730386)) (q (w 0x5ce0b98015160a 0x560b980150831 0xc43cc8df11459 0x2a8c3d94015802a) (w 0x5419f833d0672 0x119c01041738062 0x1d9c3c489c7138a 0x1b743ae8a890daa)))) (q (q (q (w 0x156c3db823f0b7a 0xc1c2b98d290aa6 0x1ef43d3879b0f62 0xcf419c87b304ca) (w 0x5cc3dc87a30f7e 0x3740188015067e 0xc400a833f0f7a 0x5419f87bd1dbe)) (q (w 0x17b42a541738062 0x1ba437189e10f12 0x9761b98533151a 0x1eec4c9855b01b9) (w 0x51412e87b70c56 0x1ef40b984970f2e 0xcfc3cc87a30f7e 0x5601880150672))) (q (q (w 0x5ce58c89670fa9 0x4212ec0310f79 0x24c43a48ded05b6 0xc645c48201191a) (w 0xf5c19f861e87af 0x5412e833f131a 0x37c45a343d7851a 0x9741eb833f16ce)) (q (w 0x3c146e2425d851a 0xa34315862f0f76 0x97400a8393009e 0xc412e80dd0062) (w 0xa343178dc481bb 0x97400a8393009e 0x97476f80dd067a 0xb6c6fd40318062))))) (q (q (q (q (w 0x2c146f681cf1326 0x2b8a06ecc8d0632 0x187a12ec25102ba 0xcfc4c68bff01ba) (w 0x37600a8031051a 0x28ea16dc1c31671 0x8947778b2d1642 0xc645c48df9160a)) (q (w 0xf5e19f898d16ce 0x119e1c181bf0759 0x106224bc25b1ddd 0x540188d3907ae) (w 0x241a00ac0dd051a 0x18e43e94031958a 0x111c74140dd8fba 0x34a21ebc5d50ba6))) (q (q (w 0x78c65044cb8ab6 0x2bc20080488b5f 0xe2c53240498152 0xa2422744018cbe) (w 0x17b62a08e04889f 0x3a32201c56d0805 0xaf4755461f870a 0x1e2e1c58c3a8d03)) (q (w 0x277a21dc43b0e25 0x372453c47b185a2 0xc762b2831c8fb7 0x1552474c5671765) (w 0x159c21c41cd839a 0x15560eb8e808873 0x37d2479c1ad16c5 0xe1c3d848fb83d2)))) (q (q (q (w 0x7362b481cc8f63 0xbba492cdc914f9 0x6b476742ef8372 0x2f2401b8c3292e3) (w 0x277e13f8e4a931b 0x377a507c14918e1 0x19dc1aa427184e2 0x29e62de891494cb)) (q (w 0x2c6253ec0151449 0xe2c6ef4aa381d2 0x201c0d487e09563 0x27142b18d4495a7) (w 0x24542de86dd138e 0x376a4e2c91b105a 0xb0401149c7850e 0x2c861038dd295c7))) (q (q (w 0x223e44784df1125 0xec259cc62d0e49 0x2c846fd8b8d0672 0x397259dc2bb0582) (w 0x21401182c915ba 0x1f745518802810b 0x23c647888990f6a 0x22843f28aa31015)) (q (w 0x152a5a3c8f90f7a 0x18b449f4b578a46 0x28761c58a1c96c7 0x3452569cad30f71) (w 0x2cec10383b31b3e 0x2e3619f8da09677 0x264a5d9c1a90fad 0x246a5f7c55d1bda))))))) (q (q (q (q (q (q (w 0x545ffc9130c5a 0x2eb2619c023181b 0x18b449c4bad87aa 0x30ee69f87d6986f) (w 0x244a632cdf31235 0x5448e4c718c5a 0x93c1514c878046 0x34e615d83ae9a2b)) (q (w 0x246a392ca1d0e49 0x35160118d43802a 0x359e01180151e01 0x102c6e2c4830a21) (w 0x1bac55c851d1506 0x24541b981450b7a 0x1bae3eb88930ffa 0x227a6e6c14506a9))) (q (q (w 0x1bac48b4dd58c56 0xcf453346eb923a 0x37be6cf8ccc9baf 0x68a5e0c4d91781) (w 0xce46484df39ce2 0x35166b38d449923 0x1ebc6b3c33f0769 0x1af400181f69beb)) (q (w 0xe0e586af0db2 0xc2b185671b0d 0xa5c13682e9042a 0x8fc4dd8aaf06ae) (w 0x27ec56086d10007 0x72e0a986a50d52 0xa8210ac58b1861 0x223c45042e99ade)))) (q (q (q (w 0x223e16083b48ac7 0x14946b689f71af5 0x39543fd49bb8292 0xc5473049f79cca) (w 0x3aa26b7c1030202 0x8a6fcc0890396 0x30343a04dfd94fa 0x1a42db85d9078e)) (q (w 0x38b46668497165a 0x39bc750831b1712 0x197432f8bef1992 0x264a24bcdfd1a8a) (w 0x32345828ded1a0a 0x125e6a28dfd092e 0x359451185bb1899 0x4040b98eef0d4a))) (q (q (w 0x1d0618d80e10206 0x1f5c2ad8cb91506 0x321c449865f0dd6 0x30cc3fe83ab034e) (w 0x5432e8a7d1a8a 0xeae0e084970046 0x1ebc54181a90e81 0x1f5c2ad86f91972)) (q (w 0x1ff464388930dd6 0x197c6198d450756 0x8c00a865d14fa 0x19fc0374741892e) (w 0xab413b874b0862 0x16a44e281f306e2 0x2b045118a7f0dba 0x8fc2de86a50d52))))) (q (q (q (q (w 0x39c40d2406f922a 0x1d5c1fe8b6084ef 0x14542058065164a 0x54c47e8483158e) (w 0x37cc13b813f0336 0x3bbc025807300de 0x8c07081030202 0x15cc2fe88931222)) (q (w 0x245c48a85bd02e2 0x324c61f406f8636 0x2f942ec8a87078e 0x3bbc55b8d65089e) (w 0x244432f81030202 0x1be418d80150ab6 0x1ff4643874100de 0x197c6198d450756))) (q (q (w 0x8c00a865d14fa 0x18440d406f892e 0x40c08085af0092 0x5c619e833f0672) (w 0x98c14584470ba5 0x66e43980490166 0x82c1f18d830b09 0x1e40b8819b173a)) (q (w 0x328426583a30dd6 0x1bc1d4833f067a 0x29f46a28c330756 0x197c24b8023002a) (w 0x37ac083406f8cba 0xc6414c835c82e3 0x98e1258e4a8337 0xd7c51d80c91ddd)))) (q (q (q (w 0xdfc1c08e4c84ef 0xc645c481f904ee 0x2f3c65042778636 0x1bc20c82770746) (w 0x347c6e042778cba 0x186453383a90746 0x1bc32e865f04ee 0xa66163806e84ef)) (q (w 0x1ab4478862d168d 0x3246d7854b0e8a 0x70c6c781070196 0xeb40d381c10636) (w 0x1bc13b82990b1a 0x21140b98e30855b 0x353c37287450d5a 0x3bbc04582a31c92))) (q (q (w 0xc6c07082ad1c5a 0x69c20c81c10386 0x197c14c83ad0b1a 0x9de13b806f0cba) (w 0x39241518baf1aa1 0xab604585c68533 0x12449a8b391bbd 0x1a0404582a300ba)) (q (w 0xc640fc8e2d1dde 0xe942c683a71356 0x2ffc037865d04ee 0x9dc533806e84ef) (w 0x16bc3408ca084ef 0xe9e0e88dda8747 0x106413b83a300dd 0x184c25487108747)))))) (q (q (q (q (q (w 0xeae2438c210202 0xcfc4d584190746 0xea40378e1904ee 0x2c6a1d1c65d04ee) (w 0x93c2ac833f0756 0xea410382a11b82 0xcf403783a31642 0x10c632e865f04ee)) (q (w 0x10c424bc08d0b5d 0x93c2ac82a51b3e 0xea410382a11b82 0xcf403783a31642) (w 0x10c632e865f04ee 0x28b407081b10345 0x1ab424b83ab0642 0x25142de85a70eba))) (q (q (w 0x10c44a9894b0f7a 0x1fc11b824f0ab2 0xa9415085531b82 0xe8c1038b211b3e) (w 0x19741d4806f0cbe 0xeae13b833d067e 0x2894218cccd0641 0x81c5908d9f092f)) (q (w 0xea419e83ab0746 0x197432f806f04ee 0x17fc0dd87f280df 0xe8e607899284ef) (w 0x132e59683ab8aba 0x25822c6c10115b5 0x198432e45af8c5a 0x184a36ec06f0b8f)))) (q (q (q (w 0x3fc51f46eb8956 0x74c6948eee8df3 0x1d062918ac48e23 0x6b43e681590c89) (w 0x1bf44cd46458fe6 0x21ce61785e69037 0x21cc3a286491035 0x266a324c2b30a9e)) (q (w 0x191c32585e70ce6 0x6f409946738566 0x1fb43f9481b81ae 0x137c26887128fdb) (w 0x1be43ce44df89b2 0x1e760de818e8df3 0x7840f2810b0699 0x22aa37cc6f91dde))) (q (q (w 0x6cc3e0440f881e 0x1fda3f6c7ed0372 0x200a478c8a70366 0x1c32488c8b30366) (w 0x271640e89618366 0x22d44558de1114d 0x19140ac896094fb 0xd9458546458fda)) (q (w 0x2c16265841892c3 0x114a585cb6506ad 0x32d44d547658eca 0x202a58dc0cd0192) (w 0x18b44814b478366 0x2f3e2c686f896c3 0xeae1b182570755 0x10641d58bcf1355))))) (q (q (q (q (w 0xf82582cb0500de 0x30362918bef86da 0x211431688b3127e 0x2c165828c2f80de) (w 0x31360e981e51325 0x321e16281f90541 0x2d82588c5cd1621 0x31746dd4b05960a)) (q (w 0x132e2658710991b 0x106428a84831355 0x15843094c93960a 0x132c1af84891a0b) (w 0x22cc5f7893e9a8b 0x35964228d518c5a 0x1bc649851d1a8a 0x1f32582cb050832))) (q (q (w 0x2772649c8bd0a66 0x19c3674d458df2 0x1fac066848b0df2 0x2c1403786150c22) (w 0x2d82367c55d0832 0x240a367c6cf185e 0x30be3168d650f86 0x26aa6b2c0cd0c29)) (q (w 0x10642ae86cf1972 0x7a469a8b668d9f 0x57451d8a850722 0x1634388806900ce) (w 0x106436789ab185e 0x31222c6c06f160a 0x3126034806100ce 0x173412784250b6d)))) (q (q (q (w 0x270c0fc83cd1bf6 0xc6c190861305fa 0x313406480cd1aca 0x2c142c6865d1892) (w 0x163620c86cf0dba 0xf246c1c4a716a5 0x26ac24185110a7e 0x19c0af85b70b96)) (q (w 0x1b745828c4d00d2 0x2c6c2c684190d9e 0x35ec3fb453f960a 0x574322458d900a) (w 0x18b448846458fda 0x14fe29f806f0d9f 0x22c2582c7c50a71 0x325a400c8010366))) (q (q (w 0x4047354b1b86da 0x1bec4c1839a9b77 0x37b66948b889307 0xa94153822904c5) (w 0x37ce01e84d484c7 0x38161b6837b0f95 0xd8a4c6c00b1319 0xaa46cf4e0f84aa)) (q (w 0x344c50d80109c27 0x386624386149437 0x32da70ec41d0a21 0x12143b54cb78202) (w 0x387670e8afa8ed7 0x30ae30a8c2b1685 0x12061e6848115f5 0xe9e0e981e3074d)))))))) (q (q (q (q (q (q (w 0x3bea668ccd11415 0x35ea713c5df06e6 0xcac43647658eca 0x239c6bd890c8657) (w 0xc44824e2f928e 0x36f66de85f88063 0x15a439182190d65 0x11e45e88c5f04ce)) (q (w 0x15a61cd8657092a 0x1c8e01b803309a9 0x2372722c15309fd 0x3912727c8e50c5a) (w 0x3152729c9670e5e 0x214c3fe4e5d86da 0x21dc48a87af1cb2 0x202c72e879890a7))) (q (q (w 0x39863fe8e5d8fe6 0x39be43f863b126d 0x39f643a863b1205 0x3a0643f86311289) (w 0x22d2478c8f111ad 0x22aa741c9150366 0x54c3b24e898366 0xc3405e86d88ecb)) (q (w 0xd5410c82b505ce 0x19dc5e8839b12ce 0x258c3c986fd0d5a 0x2354453815306da) (w 0x258e3fb88d911c2 0xdb45bf89ff1589 0x23f448a8e590ffa 0x260a746c8ad122e)))) (q (q (q (w 0x2daa750c0e10e66 0x1fea5b5c5bd06da 0x3a0c4024e899d12 0x1fc2f480229d57) (w 0x26244d68ea90b52 0x2dfc39a87310d5a 0x245472c87fd0b7a 0x35ea2f4c91711fa)) (q (w 0x2b1453a4e5993ea 0x2b52757c9f50f12 0x1f5275cc4111cca 0x1fca75fc7fb0356) (w 0x3b063e687a50352 0x1e5a761c23f0045 0xdcc56a4797835e 0x1542764c4110292))) (q (q (w 0x11de23b88b708ca 0x249c24a85c115fd 0x318c32c82191076 0xdb462f8bb7158a) (w 0x2b142de87868aa3 0x13f423b8551116e 0x1d1437e8d7b0822 0x288c39c8a8913ea)) (q (w 0xc223bc54b0e76 0x1e42018c8ab06da 0xc4232855197aa 0x23c44b145c1920e) (w 0x30343f9496391ce 0x27d4208847716fe 0x15a223bc54b0e72 0x39141b68357017e))))) (q (q (q (q (w 0x20dc45a815312ce 0x27d45118477100a 0x1cec37e86ad0cee 0x11de2a587450e72) (w 0x201c23285511589 0x2f822a8c36d0366 0x154445b87f308ca 0x170423b8eab0822)) (q (w 0x241c6ab880688ef 0x10443c38d7a8aa3 0x8a2b4ca8913ea 0x8fc7644787857e) (w 0x2f5611f8eb8906f 0x2f8673b80e712bd 0x39de1e383c90a71 0x239275cc63b127d))) (q (q (w 0x2dfa764c8d707c2 0x28c44fa8b1b01da 0x3b65e886f30dea 0x291c58d86f5176d) (w 0x39644a24a4791ae 0x196452483e10f12 0xaa42fc81530b76 0x14740768a31148e)) (q (w 0x128c37540ed86da 0x1114523c5390dd7 0x202a076c0ed1cb3 0x1a92606c7fd181a) (w 0x37e475489151636 0xdb42fe8c0d1d92 0xb2c1038dbc9d9b 0xd3c28e8ecd0046)))) (q (q (q (w 0x36f672c8573060e 0x166e222844b0b35 0x15743e28539079e 0x39dc0768dbd1d9b) (w 0x36f61f0890a81db 0x14741b680ed11fa 0x194c32182f481db 0x118416585f90b76)) (q (w 0x152c011845b08ba 0x1ce43c48ea90a9a 0x35ec39a89f50d5a 0x22b43f988b502a6) (w 0x22bc45588a7114a 0x3b62fe851d01da 0x28c4457c0ff1441 0x3b56015865c9d9f))) (q (q (w 0x3b43fe82771d9e 0x111425185389d9f 0x185c2dd85f90c26 0x8c32b86590596) (w 0x2b544fa823f0f12 0x3a0c0a984111af6 0xb2c76a4edf8a3a 0x14e4222844b0bf2)) (q (w 0x3b3c13b855d0f8a 0x3b44788edf0ffa 0x22bc5224ecf86da 0x30a418880029dab) (w 0x3b540118d0f155e 0x9dc45a85fd0ae6 0x22b435f87f302a6 0x1cd433b86d50822)))))) (q (q (q (q (w 0x54c6bd87311312 0x147445a88f10fe6 0x23f2614c0ed1d9e 0x3b46148ecf9d12) (w 0x156c2258b0481db 0x112c5234b0590c2 0x1bcc4ad8ea89853 0xaa41658bd10046)) (q (w 0x3b5472c85f89dab 0x274c5db4e599c9e 0x30a472c49d386aa 0x30a60768b05181a) (w 0x39660768b051c61 0x30a472c81b317fd 0x1afa614c0ed160a 0x3b661480ed160a))) (q (q (w 0x36f23bec4450ef9 0x23f44558e8906da 0x3b628e80ed1853 0x81c5ce8d9f1a89) (w 0x3a846bd4dbd8962 0x54c48a8a491cb6 0x1ccc4c188849cb3 0x35ec5db80e1061a)) (q (w 0x2c6c4a286f51cb6 0x54c7648e5907c2 0x3472606c36d181a 0x1c6c22c807f086e) (w 0x13f429c8731088a 0x2f6c23884a307aa 0x3fc49a84d109aa 0x201473084111462)))) (q (q (q (w 0x303447881a70a76 0xb2c6de4e618a3a 0x30844898ea18046 0x246c524862d047e) (w 0x54c0d9841115aa 0x30344788e611d06 0x3a82606c51d06da 0x2240114e619d52)) (q (w 0xf5434084591d07 0x24d426a8bdb0022 0x39840d3827701fe 0x30844598b9d1a8a) (w 0x1ab438d8a450c5a 0x10446bd87350e62 0x1fcc45a88bb02a6 0x303445888a7115a))) (q (w 0x1a0632d851d0962 0x38c40a989f91c89 0x16dc11b86bf06da 0x128c29c844b087e) (w 0x1a045828b5308e2 0x3b432d8e770a3a 0x76c51d1852 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,33069976172687890742095584226902422332824149508110),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,106115153797167),(11,17248731222),(16,411078048925814595148352666896638757109794),(17,1425454),(21,14966702233),(24,7707909931336695836263705259753531),(36,53198934889711962890010758),(38,981888085410414738),(39,1004403328727646255),(41,747805852612901954708832616486),(55,14899749047),(66,77380144655275140125556782),(92,58654213782778251633642296189116481565),(96,52174511276858908223245567086349860904),(97,1094504467595583690),(99,8117414157133615882380),(104,69289822828910869351608530264234631194),(110,126458199769116),(111,121508719665298),(118,4929222287587486753331812605337659),(120,96768164479022),(136,212523165492200682788326650029407069528578917757329434),(151,8560118009301034123417),(160,37782510941182860168790047),(179,102265051635847),(181,119859250954395),(182,7822338331537795268742),(184,7896053243092172726406),(185,86446239585456102966550550),(205,6936818046012461818031),(221,83569393803297),(229,47688366808428672603897123629693132814),(230,37783396502000237560561704),(231,91819019944070),(232,94018043199622),(233,124804368777350),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(249,194621209362531),(251,10847144912192706764806),(253,96768768680071),(257,8892398125847945208020),(262,72544072590553387317395590),(263,1103508366771544238),(264,1035927981128999046),(265,117570471193471488694116358),(266,299615645646426783814875996192),(272,122608499892377),(277,594274090083935937877033205900),(284,1982678),(285,2170465435547780508135207559380998),(289,13355924648406880313355),(290,10994520702001000833034),(291,2150183021712667094620374800023562),(292,10994736881380184383498),(302,869297544030822539),(303,1053937981860438154),(304,1053944578930204810),(305,68915671633582329186009230),(311,819708462857895969),(312,117659825176744),(315,105563317608481),(327,846779546632380562),(328,6862891422939030634527),(332,73450324183863695800156299),(335,833262149740863630),(342,129204428857483),(365,1153027619828342937),(368,11585073225236054728730),(369,11289920813158069854226),(372,8633913992795529773222),(373,36272091640008663909163026),(375,4612122915974116999197),(376,1085496717779533997),(378,517249969341432039186687935647780430217282),(379,128150416794022560659816468),(389,23878388113937700028153887),(391,37781330205429361757511722),(398,297137347494716228791800496162),(405,864791194214334521),(419,105565532897432),(421,101717040799896),(425,1058470170803527819),(442,824242854582894622),(455,8043618171433854951451),(460,7674566196924746129544),(465,133605830910106),(467,1080993112984207494),(469,1094501165839016090),(480,1044962120432017577),(481,1089970077414260857),(482,14794739153262386675778),(491,1080994218401595534),(492,77380144830934219975164077),(493,12027736550504451858438),(496,37783396411922745173442592),(500,1026919682631073959),(508,1094502817254269129),(509,1004408832125116573),(510,1094495120404390089),(512,1085473624679514269),(513,1094502817254269082),(519,8043645193034236928064),(521,2028466290842674116885172300431366),(523,20771479611373918284407259527203119136),(524,1982694),(527,8191327264457341984921),(536,1022435325195370634),(537,16107069552),(538,517249969260297448407461202620828797698114),(539,8892267487368991449230),(540,307042076882487431396084695084),(541,117660227706966),(545,37783211944482009621430304),(551,16108069005),(553,12322906976431257542726),(563,7121285486749087408281),(564,279803768576604364068803043350),(566,39216688545572550453213186462837874828),(569,57491443542417847953778846112267059206),(570,1089937086628946003),(571,2676407964344470192688414354987315286564790331),(572,12470512451469814947858),(575,999917329071677587),(576,8966171584196203208917),(582,599233709365916789913845137612),(587,1022417731868246112),(588,52780920709179),(589,8117414164280642871450),(594,2914887322415409610766),(599,73752592532275843088703636),(603,42885316059195),(608,119861331779735),(610,126458468679770),(613,73450729886136374725329030),(623,549708853132626086393535012953),(625,1085496717511073962),(631,14631485530),(647,981886981669904411),(669,14832844956),(670,279807093454708262015361998880),(671,8486502173637977514081),(675,119857237680263),(680,856727050777944906106353082427),(682,299613830707999702000601530415),(683,122408351372412926619615298),(684,16242262243),(686,15705358563),(687,16242229475),(688,16443482301),(689,117660227149882),(692,1022571117394871315027036971067),(710,12766200791903456444442),(711,13577348635934797078569),(712,62481017768964913116192491671568973864),(713,13282196222757367775272),(716,131957033582792),(717,77380144821933068638593224),(718,131957033337000),(727,126454038732889),(728,9482720957803475198099),(735,2292177233700854658721241505202207),(736,326709956585018334067782743625183737274427),(737,102816082665611),(738,1026937276964479113),(739,16107946176),(740,13429788193594314162220),(743,1058458625931436205),(745,131957302051020),(746,131957302050988),(747,130307833036972),(748,131957301805228),(750,1094498968896454802),(751,12215091228),(753,12987034802380415344672),(756,39881586497194923089334035753361432608),(757,10201489432),(758,1094495120471548039),(767,864774697848676383),(772,126039482375445451368792090),(773,15772074014),(775,1099011914909573335),(780,1080990919330029743),(783,102816485187731),(785,584376614251204040031361687691),(787,16443654356),(788,16443408564),(799,15053083658781287170102),(802,7084391982655930638369),(804,299615645240530850851462701088),(806,7708187196958688130282974519984208),(807,1020099166546597742856454406176),(808,6936696433977169445003),(810,14020088512500382638140),(817,14351864145614343323654),(818,1860046026913366058),(819,14499438098204019736582),(820,85772108308513),(821,14315123789751604543522),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,36574175408367542557073440),(826,3514655),(827,3547451),(828,309519165923766794971811274812),(830,1080962878159519856),(831,3318029),(833,100065759207481),(834,3318037),(835,3350805),(836,10293733599277256081474),(837,118477903405421912725274630),(839,3318039),(841,3449113),(842,3547417),(843,86446239720557494717898774),(844,3318043),(846,3416349),(847,792721504743784529),(848,3547421),(849,3023135),(853,36269877760486248263516184),(854,3547423),(855,14499591230488700059682),(856,14647165183078376472610),(857,14794739135668052885538),(858,14499591248083033849922),(859,14757935753601934344246),(860,129205167055002),(861,3186983),(863,15436611648),(864,3350823),(865,3186987),(866,14362787894),(867,3350827),(868,14905509706191610757174),(869,6510814431904284138174343830298638),(870,140750441783453),(871,1035933475532447777),(872,3481903),(874,3547439),(875,3350833),(876,282280554095039643588122443794),(878,16107946167),(879,3187043),(881,3383611),(882,12987588775371487281184),(885,16309264597),(886,2515266397298923014271456770277404),(887,3350845),(888,80273610948675),(892,7932964743438675296390),(894,3547457),(895,3187015),(896,1026919682966642856),(897,1753166),(898,132506722107585),(899,1085496717980950733),(900,14942313105852063088706),(901,15052993570294320398402),(902,80273610948638),(903,68915893012521213693763723),(904,1094475324563996806),(905,117660630597718),(906,131956831314032),(907,3023183),(909,3481935),(910,3514703),(912,282280555275775397087943393298),(913,999917878961627271),(914,5192866369290211315951647549792358),(916,2434136767347830231678982132613144),(917,83569393999950),(918,2842945),(919,2842911),(921,3514715),(923,1089951383434608754),(926,7674768884197953224840),(928,114852565058373787260248124),(929,1080944184179867760),(931,702641815480746012),(932,80273610948728),(937,264946977058585738679398146062),(938,37783101309053563100954672),(939,32644945066125572801159182),(940,264948790484262715057731133471),(944,96768768655375),(946,264946977058590268120166260767),(948,1153027619626918041),(949,8191345281056015605907),(950,32342381650910976496189482),(951,8966117539351138853014),(953,3383667),(954,297140974714950986839901093940),(955,105565532823704),(956,4612203982417885093917),(957,11806208973589243494429),(958,1153054010590732464),(959,1053945679448490156),(960,3449209),(961,1053945128820097162),(962,1053958323832209555),(963,132503030833198),(965,122608499925149),(966,101167351906343),(970,37783211921949166198521888),(971,5756068733877083168796),(974,6936682921528952782988),(975,579425760714622238660811366566),(984,1085496715363328157),(985,810742502202212376),(993,1035883995898552411),(994,133605831188693),(995,13023964301730452537376),(1004,851283145185796126),(1005,9445818463007295275176),(1013,16309305557),(1014,105563586043937),(1024,125906967076897),(1031,8523395679382683443335),(1032,783706608773414958),(1034,819735405792378934),(1036,837749804301860922),(1037,6789108968389319221384),(1038,864771402066083904),(1039,1508723469435748366),(1041,86742825904327642453377050),(1042,37783396411922745173213213),(1043,963869287847886934),(1045,981864992377716826),(1047,80273610948704),(1048,1753212),(1050,23879015370781403396653070),(1051,309517351981630540618521763869),(1052,195614173281016867888986054670),(1054,123617277192009961460531234),(1056,4612172457219889520669),(1058,15436562490),(1060,98967590600828),(1062,16309174389),(1065,4746623644123352340063695841746976),(1066,794830952076878642830650073119),(1068,1103504516400398432),(1069,127008761258150),(1070,29319845722916825340444701),(1071,16443408573),(1072,8966180598543021744346),(1073,8523395679932774531207),(1075,29319845686869884500394006),(1076,846779546028187787),(1081,34155991763778153507848224),(1095,9445602261634188124320),(1111,1040449723704926361),(1129,119310770569368),(1133,14631223386),(1140,277331515939597768003812868140),(1142,68916815340722098231640220),(1143,8707655931444491026493),(1144,12885540897),(1145,2535548817783202240660741470543901),(1149,1094503364661010601),(1160,1035933474257379361),(1168,15436914809),(1170,9445818454760085913776),(1178,118209782390937),(1181,16242229369),(1194,13429788191944845393964),(1195,12322934001327489499206),(1196,125359158403281),(1197,3383583),(1198,2629919),(1199,1445673074652561430),(1200,1441255797023055904),(1201,594281949061075157702457016379),(1202,131951596798041),(1203,10551947470165694996502),(1204,86446239720597631254667286),(1205,1292568830941724704),(1206,12617998363),(1207,837722313356206107),(1208,3579078221848289452046),(1209,1094503917638443206),(1210,1026940026482163865),(1211,3383599),(1212,66196547657538609962229900),(1213,2892063),(1214,8080381054647694049400),(1215,12282306710),(1216,19647258394225192691040270),(1217,15791237168294919634976),(1218,8855477612254001168582),(1219,1026940026280878283),(1220,3481963),(1221,584376615431939793531317059724),(1222,73148203422956718444896391),(1223,8966158066798841749654),(1224,1058448728514674830),(1225,16309305524),(1226,123314123386407213708361757),(1227,102266796187706),(1228,77380144839949113395347625),(1229,11806425149669892284448),(1230,8855419025868775497821),(1231,2482463),(1232,8855139778499468304443),(1233,792347517355601883927392223264),(1234,64684505060910222651138134),(1235,68916963040788673358667911),(1236,15436791929),(1237,1884374),(1238,10551947470165694996494),(1239,86441775180659589822799886),(1240,6863008500583537827867),(1241,1491031),(1242,1753270),(1243,1884342),(1244,8191345281055142830219),(1245,279806791223248854758038175773),(1246,1044962120431952007),(1247,1058470721632542810),(1248,11806479192865622130736),(1249,16443408569),(1250,7084207325725359611937),(1251,8855504637700055998634),(1252,999917328803635350),(1253,5192871328605970353592600214986842),(1254,1062978716085379211),(1255,91583030210856491608694798),(1256,10551974489564368805902),(1257,309504657079788838461712367642),(1258,1044962122311065775),(1259,1445673074652528654),(1260,19647258394216945615552526),(1261,309521584070576447957808676896),(1262,963850593868234838),(1263,1067478468093370536),(1264,3514721),(1265,2892097),(1266,309514329630138468605683433504),(1267,29319845686888028321480733),(1268,9445818439364708212896),(1269,24181431311148993462222862),(1270,869297544769175709),(1271,1292586425543950368),(1272,3121473),(1273,707150362641645626),(1274,3383643),(1275,119857236893723),(1277,3416379),(1278,2580767),(1279,3121499),(1280,80273610948732),(1281,77378373736319416909693084),(1282,539769061058762446553242501160),(1283,20771215915288153484462613428554760226),(1284,1040432131049119914),(1285,1094495120471548102),(1286,10551929462364255281166),(1287,29319808829438023770046493),(1288,71635164107590728847581198),(1289,1491022),(1290,963870386218524806),(1291,117660630564928),(1292,14362787870),(1293,68915892971990466314748043),(1294,9445602256686251507869),(1295,37783396411907901430693917),(1296,127005875363990),(1297,3416445),(1298,1753184),(1299,14315123807345938333762),(1300,14362820666),(1301,1085496168560468137),(1302,1753118),(1303,450590),(1304,1490974),(1305,1153027620029792429),(1306,16309330146),(1307,1990885),(1308,103366643638411),(1309,12617998475),(1310,29319845722916825407553568),(1311,824241204979908742),(1312,1062978718233223343),(1313,16241918016),(1314,12886392896),(1315,133605495619788),(1316,1491040),(1317,133055269830720),(1318,1085473625686343855),(1319,1094504467595583658),(1320,19647258394225192422604814),(1321,1040432131049119886),(1322,3383631),(1323,2892111),(1324,29319698112943135964528654),(1325,3416411),(1326,133606435250386),(1327,2744607),(1328,564558995374124356240726499467),(1329,1085494517078286505),(1330,1950091627960090650),(1331,127005942538415),(1332,1153027620096827549),(1333,1040432130981970062),(1334,85766269542459),(1335,19647110820264355939139598),(1336,55617266144289887205113992),(1337,16309330130),(1338,16107618416),(1339,106394327103728035731988512),(1340,1053911039865626720),(1341,106115422920874),(1342,104580717454782197068726298),(1343,3481969),(1344,981886983817895994),(1345,14631010397),(1346,129206173802669),(1347,131957301846188),(1348,3383659),(1349,11585037196439035699226),(1350,94905289007684416478355482),(1351,19647110820272602746191886),(1352,792727553399939208),(1353,34156139382775536758947882),(1354,9445818439364976697501),(1355,8670951598329846628490),(1356,102816753819802),(1357,104576695564619044209549341),(1358,2028404384168011861222355525255174),(1359,11142315338119445266446),(1360,8633913992245169733770),(1361,86441406101644783734988825),(1362,121510196510876),(1363,83567246254135),(1364,1445688469694529562),(1365,837765196256469035),(1366,10551974491763392094230),(1367,94904624852840169098043423),(1368,7121294491748782022776),(1369,129207784136843),(1370,846779546632380550),(1371,129207784038539),(1372,32644945066126123295170586),(1373,1418692713071067178),(1374,103915594293390),(1375,109411771653779054783848495),(1376,3416427),(1377,309519165923712734181814820878),(1378,14020088508102268911676),(1379,1094495120404332698),(1380,13577366650333239574576),(1381,7084252354570109820987),(1382,999917328870465671),(1383,1026942225639637192),(1384,68916963067816319242608790),(1385,1080949682677350433),(1386,27808651491857247890653210),(1387,564567761451555793583522513031),(1388,126456052252696),(1389,1035928531287326854),(1390,1153027619627073696),(1391,58337054090517623562469515),(1392,77378373745325516652806296),(1393,106114751733806),(1394,869296444452053046),(1395,8966135555399117086874),(1396,999917328870744214),(1397,117570471175457090184601610),(1398,986374640459890766),(1399,1292586425544015904),(1400,14362574876),(1401,999919527894032538),(1402,10551929440923711389721),(1403,1035929081647267887),(1404,1292566082363932698),(1405,8634076146574324023500),(1406,11806479192865420607517),(1407,2434178864865468816020628893401122),(1408,13356005721448725102666),(1409,109412682498185),(1410,1094503917571252442),(1411,9445602263833815261337),(1412,104576031414278396255133725),(1413,777497073694638756173210673178),(1414,32342381650910976496230442),(1415,6493974575107688980616),(1416,9445818462457539453101),(1417,134702725243050),(1418,1292586425275514912),(1419,29319698112917294823981070),(1420,10551803340134145040406),(1421,1032515439619671655611617468447),(1422,12765709902292852490266),(1423,1562802403186245664),(1424,8855477611151603654824),(1425,29319698112943136233275424),(1426,1026942225773822109),(1427,29319698112917294823981078),(1428,13577312604388730871887),(1429,7453250304037310546059),(1430,129205166882955),(1431,104576031436796394391986205),(1432,133606368133330),(1433,1085494518957400233),(1434,12987052816778052313120),(1435,12987052816778924392473),(1436,1035926881885814905),(1437,5192891140484368323577303388250272),(1438,14967029851),(1439,1873550777474809888),(1440,69521204589670402100478086),(1441,1080993118353596618),(1442,100616656593031),(1443,65977207758881),(1444,6789122479188201341063),(1445,119861063278730),(1446,309517654397557380915957006361),(1447,942176),(1448,1855597951952060448),(1450,66497856824778177679360139),(1451,12987070831177367224352),(1452,73450656238788712510881960),(1453,999917878962176135),(1454,133604891574452),(1455,309519165923820841466545766479),(1456,126458467917914),(1457,15436054649),(1458,1053944579064004651),(1459,1035929081647317160),(1460,1562802403186180128),(1461,106692315775975039995224123),(1462,106115154387110),(1463,116010826260627),(1464,109413689245831),(1465,1040455771018805383),(1466,936845488912662561),(1467,37782916796570231252451357),(1468,37783396483989137116569680),(1469,1044962122311319752),(1470,1855536378965327952),(1471,12765561280205473407007),(1472,67103316043442197450244279),(1473,8191340772507713495179),(1474,106115422724250),(1475,1418702609883824188),(1476,12349530247),(1477,1982560),(1478,9445602261084432236697),(1479,16309174371),(1480,1053937981860438159),(1481,7121276478999942758446),(1482,16376553555),(1483,134702725242923),(1484,16107880560),(1485,8560329705972183711912),(1486,8523395679932774801543),(1487,8966158076143817539642),(1488,60147454136610015368790030),(1489,1292568831210225696),(1490,133606368133305),(1491,85769960824925),(1492,117660630065216),(1493,309514329630138465305336471574),(1494,999917878961037335),(1495,792729753094414482),(1496,1982542),(1497,702614320642777113),(1498,65975060242491),(1499,11806479192865622130720),(1500,981883686357368922),(1501,13577366650333239771216),(1502,14206428078128464511811598),(1503,1053962166686457949),(1504,999917324843294803),(1505,34155991687204313848217632),(1506,12765709898993713274909),(1507,999917328870326343),(1508,999917328870269063),(1509,1049465169229701263),(1510,8966117539901095518355),(1511,69521167592584618099949702),(1512,11806479192865622065184),(1513,127006881423459),(1514,386269634417324117662334672943),(1515,118209782268051),(1516,102816485187738),(1518,11806353092076122865689),(1519,594281042735798510523736809672),(1520,19647258425742143007178777),(1521,68625898512183373512982781257176440906),(1522,106115221528733),(1523,1445740694684819470),(1524,1085494518957662409),(1525,14362869824),(1526,1558361475721682970),(1527,37783396411922745173434400),(1528,8966203116541158547657),(1529,129205234262189),(1530,133605831172243),(1531,10551785325185745502233),(1532,1040455773166428295),(1533,1067475172176052429),(1534,999917328870719511),(1535,1884256),(1536,68916963058805820916039834),(1537,111225787599529900205940815),(1538,1058456975657246874),(1539,6494033124652764741768),(1540,8228117154419229171866),(1541,10552519497143533436942),(1543,1094498966815809690),(1544,68916963058801972490772634),(1545,10588994098295986184221),(1546,106115557187614),(1547,123616834470152191827386402),(1548,53332555817038),(1549,1026942225639629000),(1550,15975290227836303171606),(1551,129207314636939),(1552,8966117537701804040339),(1553,8966117539350199099539),(1554,14564376781),(1555,128107669012692),(1556,8043645175991471128635),(1557,73451099037215374874222792),(1558,1630397080533745738),(1559,69521278273050706067595296),(1560,34156139369260888915304480),(1561,126456790704302),(1562,34155991763780352463994912),(1563,131956831363184),(1564,132504104698013),(1565,85772108242972),(1566,12765583798204147130397),(1567,73451099037217024275710150),(1568,69823841904471627846181014),(1569,116009685147786),(1570,68613440138143526198296711),(1571,819708464737247286),(1572,9482711950601267404939),(1573,1094503917571096746),(1574,133600461799558),(1575,100059182391311),(1576,14020088496554242351149),(1577,8412584595156056211610),(1578,4464548965583463874585),(1579,10551803340134145040398),(1580,123615100291544634567647238),(1581,11806479192865420779552),(1582,11806479223652350337056),(1583,114859759342597481028821024),(1584,117269494144196338226946082),(1585,14020088509750865256508),(1586,6862891422935876370463),(1587,122407096840658888262115334),(1588,29319808829428677921341469),(1589,11806208973589042167833),(1590,122105197422654854925770786),(1591,819754099772031030),(1592,15436030048),(1593,1153054011597389999),(1594,1094503917571219669),(1595,96768768655495),(1596,132502896590990),(1597,72846377854976078946623630),(1598,1085463729074946190),(1599,77380144848956316072935623),(1600,1153027620095795233),(1601,1585388571379564576),(1602,29319845736440270149992480),(1603,1085468127255675049),(1604,34155733468823776722681870),(1605,100059182276633),(1606,29231426707906249435325580566021436396928479019040),(1607,9445602263833613959321),(1608,9445602261084834889885),(1609,864776896872423488),(1610,7121294492848293650486),(1611,1032515439619671655611281924127),(1612,1080963972637270070),(1613,1040428282691272873),(1614,981886981401468955),(1615,1855536378965327904),(1616,1094480824739750060),(1617,16175055041),(1618,10551947455322220896270),(1619,37783396411922195417628704),(1620,8191327264457341853834),(1621,1035950524270952538),(1622,69823878784448976383066262),(1623,19647258443765338347929626),(1624,8855477611151066710158),(1625,8486502191235264069775),(1626,8486502191235264069766),(1627,69521425968616432762773638),(1628,133605831172311),(1629,16616688737389691836617105506075492358),(1630,1040432681274695830),(1631,7895900086615551778877),(1632,788210208669253766),(1633,9445818460804648116395),(1634,8523413684433464967302),(1635,1085495067505336496),(1636,129205569806509),(1637,77680605186706277886165128),(1638,1022435325195247754),(1639,1040450824424702118),(1640,601708682971479263127449272524),(1641,264946977058585738679398121486),(1642,1982551),(1643,8855495625550381531290),(1644,127008760782983),(1645,8523395679932774949014),(1646,999917328065019993),(1647,1040455769877831815),(1648,100616455184519),(1649,12483739706),(1650,134156727279763),(1651,1491059),(1652,1067480117562171565),(1653,129207784546474),(1654,126456722808896),(1655,131956832125040),(1656,105565330923584),(1657,126456723587136),(1658,15436529742),(1659,15436529760),(1660,131956831862896),(1661,7674768869354546372744),(1662,8966176092743229816966),(1663,15436791990),(1664,963823652342865945),(1665,102265051004955),(1666,133605495554237),(1667,12987070831177165439005),(1668,160949132097932079029763121166),(1669,837753100084912186),(1670,12322934001327489499150),(1671,105557411618831),(1672,1089970077414260850),(1673,8412584591307564245134),(1674,1058442681200779406),(1675,837768498281513018),(1676,1562793056464879630),(1677,8412526042313250930856),(1678,98967590600734),(1679,103366643802285),(1680,56826413414915840278855710),(1681,864790096045736000),(1682,100616455266439),(1683,100617059246215),(1684,16309305529),(1685,9445818461907917865132),(1686,12550774938),(1687,1040455773099180166),(1688,1094503917571063974),(1689,1094503917638443174),(1690,102816753819818),(1691,101716571013289),(1692,9445602263833815408813),(1693,995415378779332754),(1694,1094503917571236055),(1695,702645111263797276),(1696,981868288160776281),(1697,106115153985583),(1698,7084373963309887570006),(1699,12322906976431257542670),(1700,73450730043779953600913542),(1701,8634076146023963771018),(1702,118209782341767),(1703,119857237205085),(1704,69520318722554369413701664),(1705,102816149790859),(1706,8670987648018593210506),(1707,104576031414278396255363103),(1708,1099011912359174291),(1709,1053911039865626654),(1710,6899893028269067485214),(1711,96768768532615),(1712,8191345281055142944907),(1713,8670969634721742692491),(1714,133605830647955),(1715,9445602261084499345561),(1716,134702725243019),(1717,130303873360038),(1718,12987016787981905813536),(1719,532370438769445161236358684730),(1720,1053944579802652841),(1721,132503232192542),(1722,7969898751338826875028),(1723,7969898769480768733332),(1724,914332989407846546),(1725,12765628834750780792858),(1726,132506453704913),(1727,8191345281055680061597),(1728,131957033476264),(1729,69521425977623634031296712),(1730,1982646),(1731,13355929156955920621615),(1732,119853277749278),(1733,1094503917571219657),(1734,131957033410728),(1735,14362542169),(1736,133605830877334),(1737,37783211921949165929889821),(1738,684613670324084766),(1739,9445602261084432310432),(1740,1053910488633172043),(1741,279803768724178316658479456278),(1742,1153027620096901295),(1743,96768768655499),(1744,1153027619828392096),(1745,869298643206905886),(1746,129208119345182),(1747,309517351944682983435171766286),(1748,15771574302),(1749,128104850071694),(1750,70730536080009972552138919),(1751,999914576467411037),(1752,869294795721678902),(1753,65288783476248604570755208),(1754,133606435217590),(1755,12987016787981637378080),(1756,279803768576604378913216659487),(1757,73450656243292862095245459),(1758,4685786329110905800707286381224082),(1759,5192861417530349358368923378352296),(1760,68613661539609205741576364),(1761,119860794843274),(1762,8966117539901095993546),(1763,15772459226),(1764,140753663467696),(1765,633898146602636606279203020967),(1766,11584825526706189361181),(1767,13356005721448725102634),(1768,792729752087707787),(1769,1080990919329906854),(1770,133053390200890),(1771,1040437629077020841),(1772,8412584596254762442891),(1773,1080993118353195178),(1774,564555066033151200969620537478),(1775,98967590600824),(1776,12765628834200420999194),(1777,13355924648408021327914),(1778,981870491076845706),(1779,1058442681200779430),(1780,68915893012529460567990440),(1781,103366643605651),(1782,133605830877319),(1783,68614473187337401349226647),(1784,118209849516185),(1785,8191327264455261339783),(1786,77378373722804218638368792),(1787,17181663447),(1788,18943669410329915909079727572120764447),(1789,124806650757288),(1790,117660697682094),(1791,1090003059340124272),(1792,981870489063325789),(1793,129205234262191),(1794,837755300987019325),(1795,309519165923789313519502458912),(1796,1012654900665982928595003260938),(1797,8191345281055143190685),(1798,130869614444426742494085140),(1799,102816082509963),(1800,1058448728514674823),(1801,96218408640561),(1802,1053944575707963435),(1803,18777373889419200718953653516160606242),(1804,133605831139475),(1805,68916963067816319242567830),(1806,8634076146574324023435),(1807,102816082665614),(1808,8634121186418619629703),(1809,32342344752912628957028366),(1810,12349530135),(1811,100066027610171),(1812,1157554312018534570),(1813,132502896558222),(1814,118209849516179),(1815,12766200861174904094746),(1816,1884190),(1817,942110),(1818,1040437628540108969),(1819,8080516174183870578843),(1820,1711498158918041660),(1821,15436529694),(1822,133606165790750),(1823,127001244287006),(1824,8375664084311025746090),(1825,128105386942630),(1826,12765561280206010277919),(1827,1932087675817869326),(1828,1094495120404078731),(1829,1026919682631098536),(1830,133602743779496),(1831,1884238),(1832,122601586999374),(1833,27808651527885493341773846),(1834,981870484633411611),(1835,86446239585456102966550542),(1836,38881866215839213048581589455683715103),(1837,264946977058585753522872246294),(1838,58034047714703893999345694),(1839,96768768655403),(1841,98967590600800),(1842,85768014356507),(1843,6862891406993494630427),(1844,14630674522),(1845,8966144560948835467414),(1846,12322780866295170981919),(1847,128658296979562),(1848,52779712503823),(1849,6442835983),(1850,11806425149670160719904),(1851,14832845001),(1852,968367938397724810),(1853,16443654361),(1854,126458468417626),(1855,23878056036510077672480790),(1856,15704965226),(1857,95662813470735),(1858,15237839367822987485198),(1859,19940732384038548716911702532657004598),(1860,981890278393331745),(1861,1062978718233125037),(1862,594281949061075163750039519291),(1863,117660629778465),(1864,11806461196059701379097),(1865,17248551025),(1866,111234162421339913628229664),(1867,98967590600759),(1868,123315045737123898500644930),(1869,106115288629401),(1870,129206173704365),(1871,1153054011261788336),(1873,8966117539901095764115),(1874,8966090515553142882451),(1875,103916131229862),(1876,86441553765684210439553055),(1877,128655746220065),(1878,101167352111273),(1879,104883170108448320330104892),(1880,2069018727022511956627962493747206),(1881,1094503917571096749),(1882,1004388485320908886),(1883,119854821285981),(1884,15436054583),(1885,8412539555310954938518),(1886,8966090515553142907027),(1887,981870486714064929),(1888,864776900563173409),(1889,95664692748331),(1890,86749393237970003190841370),(1891,12885614656),(1893,702630266581557309),(1894,633898751250040901770193617096),(1895,119859653066785),(1896,995398884292567197),(1897,121508585545885),(1899,1000285777286411089550051131417),(1900,10551893420373096783894),(1901,86441406191725022686732313),(1902,100617059377294),(1905,1876083),(1906,133605830926517),(1907,1004408832058065049),(1908,136128068075627420567365118791552516448262),(1909,67405547493827958780666004),(1910,1026921331898392726),(1911,828762946549137542),(1912,8412544060560386654376),(1914,104576695564622343550132250),(1915,279805884528888647386187292704),(1916,279803768724178326555694850080),(1917,1491068),(1918,14967070902),(1919,133051376934940),(1920,16241336416),(1922,127005942538409),(1923,8707854107422429159561),(1924,117660630597696),(1925,68176231211033),(1926,6491118844266153468700924303376398),(1927,83571206004825),(1928,1153027620029702304),(1929,8855491099955487432747),(1933,102258474082319),(1934,1004386286297628761),(1939,8228184700713031303274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570493 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b340e08add1c99 0x28ac29d865f05b2 0x1a0632f8e771d9a 0x370452648b181da) (w 0x21429c81870f8a 0x8c1648b110efa 0x26dc32f853b002a 0x22c458280ed17fe)) (q (w 0x5454a802281db 0x30ba458c65f0a76 0xb2c4a98efb14a6 0x302c754807f0046) (w 0xd3c71787350d5a 0x24340a988bd0366 0x147448e88e7101a 0x24fc316895293f3))) (q (q (w 0x27e4588cb05152b 0xe2c72649f981da 0x24fc4588a2b0712 0x247429d862d1df6) (w 0x2c145b148b192a6 0x3b44a988b11457 0x17f44b140ed93f2 0x29541ea84529163)) (q (w 0x2b142388789099e 0x29d474084650cf2 0x3abc6ab49639492 0x2de24fcca311d02) (w 0x201c40585bd08ca 0x1cec53b4b53900a 0x2d4c58d81b307c2 0xdb44588e8d08ee)))) (q (q (q (w 0x22c628e85fd0962 0x11942de8b7908ed 0x22b445b88bb116a 0x147425888b1114e) (w 0x191c60148b18bfa 0x24142e0878f14fe 0x235448380311216 0x3b428e88b111fa)) (q (w 0x22c60e08b3a8b83 0x5453bc65b0046 0x235c7278a1300de 0x1934421831c96c7) (w 0x178456483f3043a 0x1ce43b387890a92 0x11942b985bd0ad2 0x29d4740836f06e2))) (q (q (w 0x1bc4b18a49136e 0x15346408ac88bc3 0xd942b487390ece 0x3a044fc84650b7a) (w 0x1b924b1ca4914ea 0x1ce459d81a7037e 0x24e400a89f50046 0x15461a789170aa2)) (q (w 0x1cc40118989157d 0x244c0d38b7f1676 0x10441a785e90ffa 0x2dfc5a985488bd3) (w 0x1e243c889f513c2 0x19043218b5e957f 0x17a42328abf0ca6 0x258c31685510b7a))))) (q (q (q (q (w 0x15461a78b630822 0x15d410e83ed0639 0xdbc1b88c031592 0x2afc3988ac514fe) (w 0x252c2328b7f0eca 0x154448d880b1086 0x8761a78b630822 0x18b401188b1126d)) (q (w 0x87448a8945002a 0x2d8c2f0865b12c6 0x3b41a7851d0a76 0x29dc481421d8b82) (w 0x236c316806f002a 0x874485853b11fa 0x876076834f0b82 0x18b44898911185d))) (q (q (w 0x1cec6b6436f869e 0x22ec4058b1b0366 0xdbc48d88e51296 0x874076851d160a) (w 0x32446cb872486df 0x244c00a80230382 0x365c50e8e4c8aa3 0x5401181c11922)) (q (w 0x196c2a8862d1236 0x14ec58289b700de 0x2b21b7c21d06de 0xffc21280650506) (w 0xf742ec8973080e 0x30ac5a1844b089e 0x26fc316890310c2 0x2d82227c90b1202)))) (q (q (q (w 0x8741b7890b160a 0x11742308720843b 0xf545e9436f8926 0x29fc22985a51806) (w 0x1e243c78a551512 0x104456285bd08ca 0x2b144ff8d7a8aa3 0x178664b86a48b83)) (q (w 0x10443ac85530c21 0x6c40738d9a8bd3 0x1c966ad88068c83 0x1e3e0d98b6916fd) (w 0x11944a38411101a 0x239c28e891d160a 0x8744a688bd121a 0x218610e8a9501da))) (q (q (w 0x1efc26a80ff1df5 0x20343b281b107aa 0x10445f187391ada 0x24745828465128e) (w 0x3b44a6890d0a3a 0x87454a821d11ce 0x8843b488489163 0x6c401187bf143a)) (q (w 0x11546b68089034e 0x1cc44fa871b0e72 0x24344a38e2f0822 0x2c4447384650cb6) (w 0x14ec48e880d02a6 0x24344a688611162 0x3b628e80ed043a 0x3a3210ec1ab0f2d)))))) (q (q (q (q (q (w 0x23c41f0447788ee 0x2394453836d11ae 0x351401a83208f2f 0x39643fe48618962) (w 0x2922458c36d07c2 0xb2c72f426f84de 0x10440118ad5040e 0x1ff448a81530bd2)) (q (w 0x2cc0988df09203 0x18a448081b31ae6 0x22c40d3826f126a 0x22c6318866106da) (w 0x32f4165813116e9 0x17a439c80230a96 0x24d45bf862913ea 0x1fcc436841101fe))) (q (q (w 0x18c445888ad116a 0x2cfa2f4c66109b2 0x246c4058b1b0366 0x13642f488b19176) (w 0x111428e865d0f2e 0x13dc5828539089a 0x30a40768e77094e 0x29e448b45e98a3a)) (q (w 0x24065b0890a8f2f 0x1fdc4788b1b167d 0x1b3c6a84903914e 0x1474367c8b118e2) (w 0x17a4076890109b2 0x235c48188d48bd3 0x240e0378a489163 0x24de2f4806f1425)))) (q (q (q (w 0x2df2340c6810bd1 0x27e42de84650ad2 0x24dc3408a751d02 0x13642f4890300de) (w 0x1bc46d851d01da 0x119448345698bd2 0x1bc4db468191aa 0x15a62f48569160a)) (q (w 0x22c423b82cb1249 0x13642fe851d0962 0xac53989590cb6 0x15a425f8e7709ee) (w 0x223a23bc0ed094e 0x28746fd85e9868a 0x113a447c1bf0ed2 0x11dc582859b0d9e))) (q (q (w 0x13dc30a802b111e 0x14ec32d84d90a3a 0x14e473b84bf14e6 0x113e07684a70ad2) (w 0x1ff223bc4111601 0x2dfa2b4c8fd1d52 0x2034367c1b3163e 0x243447389470822)) (q (w 0x254c51588bd123a 0x113c07684d90a3a 0x24de0378efa9163 0x12fc015888f0c29) (w 0x14ec27b89370cb6 0x3b4253844f1cee 0xf7c4d340ed9162 0x3a044dd8a4887bf))))) (q (q (q (q (w 0x1ff2227ca750bbe 0x1fb445687d70356 0x29cc26385808fdb 0x252a447c56b0ada) (w 0x3e409a48b1986e 0x1194403493781ae 0x248449849638fee 0x27e653287449243)) (q (w 0x22da515c23f1619 0x83c30849a19342 0x1e640da87c094cb 0x239a0dacec1043a) (w 0x37cc56d4a779d96 0xcd43d64a798642 0x251c584880c957f 0x221a562c8e70fce))) (q (q (w 0x18ec3ee4ad59d72 0x129c27b4b098f92 0x79c4cc4b119cee 0x1df437583d29333) (w 0x2c7e73b82cb1b92 0xd7c6718c211b79 0x3b458f865b0596 0x2c7e29d817d030e)) (q (w 0x319a59dc0fd10c5 0x1a5c0d08c6d01ca 0x1d1437e86ad073e 0x342c19a83770a96) (w 0x224c3d188a107c2 0x222c44487f11e36 0xd7c59fc817112a 0x69c076851d037a)))) (q (q (q (w 0x8c29d817d030e 0x317c6304b1f963e 0x2c7c1af88909687 0x14ec0be818701da) (w 0x27842a58a48963f 0x6f45884b538da6 0x228a588c53b163e 0x61c0be8b1106be)) (q (w 0xc820c3c53b01da 0xb2c1038a671ade 0x6cc3f84b1199c6 0x2c460768b10963f) (w 0x2eba5afc20918ed 0x2d8e0ae815903a2 0x7445b4c4870c25 0x2dd60fe8c9b1b3e))) (q (q (w 0x377c69183e11cc5 0x14742b08b751092 0xd7c1c3838506ca 0x2c441658b5f16c6) (w 0x20047314b798a76 0xe1c2b08b751a36 0x2d7c5b1835f070a 0x14ec5888b790596)) (q (w 0xb4416b8d169003 0x345c1a08df09623 0x188c4304b63926a 0x14e4222844b086e) (w 0x1e40c784ad01ae 0x24d45888b6303ce 0x334c09f80ff112e 0xf84318836510d6))))))) (q (q (q (q (q (q (w 0x22843f88f1b167e 0x200401181870a3a 0x2224451888d1136 0x188e076853b1126) (w 0x2186039807904bd 0xf8444bc36506bd 0x2247408cd3027e 0x152a588c51d0046)) (q (w 0x1ce427e845506de 0x1aa44ad8a5b0e36 0x11c45d0436f8d4a 0x2d0a59fc4d109aa) (w 0x1cec14a86fd1446 0x13642a58b530e8a 0x2bac3de802b167e 0x3b644e880e10626))) (q (q (w 0x233c497888506de 0x5440a68b111086 0x224740841119a6 0x17f42588a131462) (w 0x200431180231492 0xc4e77d8a450a3a 0x82c1b7c1030641 0x19c0ac81d09623)) (q (w 0x2a25a1c35d06be 0x23ec16b8b53845e 0xe1c1b18e4b1722 0x2d0c0c28385031a) (w 0x14ec1898a371622 0x6363118801030e 0x2c445a1836507c1 0xc4e448890b11b6)))) (q (q (q (w 0x63448688ab11fa 0x63629d80ed0a3a 0x188e4448b1f1125 0x292452281b31461) (w 0x2a425b1c18d163f 0x392c47d8229045e 0xe141c3878306c6 0x2c4451b8b43030a)) (q (w 0x6340c3862316c6 0x61e076853b1002 0x57437c418d936e 0x21140c683ab1bda) (w 0x3b430a84870a76 0x26da0c6c1870aba 0x1f140c6822f94ca 0x32120c3c1870aba))) (q (q (w 0x1df4523418d88e2 0x265a1d5c65f0592 0xeac0118893002a 0x3b445080ed030e) (w 0x1dfc76884008df3 0x61c1d586f90706 0x163c0e641878a76 0x26243c484770ca6)) (q (w 0xde439889f514fe 0x16f4208867909fa 0x1e243268c02839b 0x1d6c54489e10ece) (w 0x11da1d5c4650b7a 0x11c444983ab171e 0x222444e88a1039a 0x1474446889b1146))))) (q (q (q (q (w 0x262423b41cd8ae6 0x5640e944018e62 0x1936434835f0b1f 0x38842ce808d1b55) (w 0x2dd2326c64d0412 0x158472682c316be 0x7343268385070e 0x19345ef86148c9b)) (q (w 0x1936330865d111e 0x29d237cc1870b8d 0x291413b86831df2 0x8c0158a131492) (w 0x80426483208efb 0xe1c2b08e4d0c26 0x1df45888b43070a 0x39dc326851d0df2))) (q (q (w 0x3b429d8187039a 0x35b41cb8ac8839b 0x1d6c54489e10ece 0x11409e439788ca) (w 0x19361f189bc8ac3 0x1be61f182090b0d 0xd7c0ac81d106b9 0x5742c7477d90d2)) (q (w 0x2006392853c8b1f 0xc4a3cbc7971239 0x243428e88fd1d12 0x14ec07681cd1156) (w 0x20640258244839b 0x1be43a684870d8e 0x154c0f982690c2a 0x15441d58b010b52)))) (q (q (q (w 0x228444984110b7a 0x223444d88a3113a 0xa342b985fd0a3a 0x8c476883ac848b) (w 0x8242c2859d0582 0x9141c1877d07c6 0x8c00a8ce2848b 0xe0c5a143139126)) (q (w 0x61c73b82450626 0x16a629d81cd01da 0x1c8c222802d0155 0xb673b8ad710c6) (w 0xd7411b8b0d1d01 0x13dc07e84d708e2 0x5f40c1802d094e 0x2c4450983e31cee))) (q (q (w 0x13da016c5530a3a 0x135c253818381fa 0xb44c244a796b6 0xd7c73b83e30706) (w 0xf3c07683130706 0x91425384a30a72 0x61c0e6853b1cee 0xb62d483e301da)) (q (w 0x196c1d8834b0efd 0x97c1a58c08894f 0xac253817d06c2 0x16a40048b11005a) (w 0x39dc12283130706 0x7340c3853b01da 0x169c11b835c805b 0xe0c3be86f90aa6)))))) (q (q (q (q (q (w 0x215c00a88da82fb 0x16f447e83ab02fa 0x224448289071216 0x147401688d5121a) (w 0x7340c3853b01da 0x29fc6018892805b 0x10442c584fd0e62 0x228c44e88a11132)) (q (w 0x5f628e888d1136 0x7362ae8ded136d 0x1df40c284cb136d 0x11c40be8487039a) (w 0x3b429d81870c2a 0x1f14117802d0aba 0x119a0bec02d0aba 0x5f44804185868a))) (q (q (w 0x18ec435402d805a 0x61e12a81d082fb 0x3b40168b051089 0x112c21f8a4081db) (w 0x8be0d98d6c839b 0x3b401681cd148d 0x9162518d82839b 0xc4e0168b05136d)) (q (w 0x1fba1a5c1c115c1 0x21c44408877045e 0xf3c1e88538845f 0x7fc49a8dfa879f) (w 0x333453c832109ee 0x173c2db825b179e 0x14e4532844b087e 0xb45828e77048a)))) (q (q (q (w 0xc8401a822a848b 0x166c2e784c915b6 0x14ec122865b1da6 0x113422283cf1cee) (w 0x83c3098539087e 0x8ae0168b050dd6 0xe0c6648ca1051d 0x83c30984870456)) (q (w 0x73458283130dd6 0xb6016853b01da 0x334a076c17d1131 0x1d4c45a417d8112) (w 0x6e448b41cd8f9a 0x2d1c48d41b98fc2 0x8ae2088b3e841f 0x9162088d1909f9))) (q (q (w 0xc4e3188637129d 0xc846a6810103a1 0xf46632880a879f 0x113675d8d350635) (w 0x8a253c2630045 0x10443ab44cb8546 0x20145ea87f08a73 0x1f2a29dc7f70ff6)) (q (w 0x2244446889b0ea6 0x16a601a82108b37 0x173e1508bcb0545 0x1bae0cf89671ccd) (w 0x179c2f282730639 0x1d4e019898c8e9b 0xc2c15986cb1335 0x195a185c0890566))))) (q (q (q (q (w 0x2eb422b46cb86f6 0x1f1603981908eaf 0x215e27384eb0e15 0x223e208823f13d5) (w 0x26b4480c95d176d 0x26365338022930b 0x39d41cd89978646 0x34bc12785589337)) (q (w 0x28de15e8b5f0542 0x29543abc7570345 0x2244714a4192b6 0x5415988b8948f) (w 0x299648c83131106 0x12ce24984b30e41 0x68401280bb01e9 0x238a390c1a3052a))) (q (q (w 0x10b43444a7988ca 0x22422c87211482 0x25dc52a83d511c6 0xac37984d512b6) (w 0x192c3dd839f01fe 0x2334495894f09da 0xa3466a88f709b2 0x220c00a88b90366)) (q (w 0x10b648c88090626 0x1532344c08908ad 0x1062390c45d0a42 0x246400a802314ce) (w 0x2b2618988831172 0xce468882bb1bcd 0x375c6e985591592 0x8c2ed8419040e)))) (q (q (q (w 0xc4c44188b9002a 0x54c6694ac99232 0x25444a1889f0a46 0x34440d8824f0496) (w 0x2424404807f0f76 0xa9419f833911c6 0x375c53385410542 0x106411c806f040e)) (q (w 0x8c56489490592 0x24641898883002a 0x40439b48b99172 0x11be21e846e8e6f) (w 0x19ba39bc1030e6d 0x150465b4ac981c6 0x2c160b0836295af 0x29ba5a3c2291d59))) (q (q (w 0x202413b87bb066a 0x246465e80e101fe 0x253c11c88b90726 0xa841548a6b00fe) (w 0xc4c4418419040e 0x202413b8a6e96c7 0xc4c44180e101fe 0x2dd645c83931232)) (q (w 0xaa45b183230642 0x8e453582a100fe 0xc4c4418419040e 0x220c510841896c7) (w 0x6cc4044b798626 0x15641658b2096fb 0x1cdc12c8d9f168e 0x8e41038b6316f2)))))))) (q (q (q (q (q (q (q (w 0x1cde18988830832 0x202439b8a4710c9 0x240078106968f 0x22e45be8918820f) (w 0x2de666a88f696c7 0x246427584e70859 0x3a1a5c7c73710ca 0x13b42758b9189ce)) (q (w 0x11542a7854d085e 0x2e462768b90885f 0x2dd408a82f318d9 0x20fc36483351d22) (w 0x1a4c39b88651172 0x11745c886f30d4e 0x256c39c842f08c2 0x3840d186a90e36))) (q (q (w 0x238c5b18b471012 0x220c07f87bb0ae6 0xc4c48c8b790962 0x25425bac92b119a) (w 0x2e442a58b750aae 0x238c217846108ba 0x2464466892b0ae6 0x2de407f87bb0962)) (q (w 0x1aa438d83131106 0x2d1c0d1895b0e72 0x10644048b6301c2 0x9410b8cba885f) (w 0xa5414980bb00aa 0x1ab436a81a30342 0xe745238b4785da 0x20fc466892b073e)))) (q (q (q (w 0x1bf439b88651172 0x291e48c854f0e8a 0xbcc08c83ef0081 0x1a3407a832d0736) (w 0x198c003867b18c2 0x2ec506802700ae 0x3b6434484550342 0x291c15788e30112)) (q (w 0x1bf4356869514aa 0x24ac2a787450e72 0x2464189883f119a 0x1e39b88651172) (w 0x10645c837712a1 0x15dc2a58a5708b1 0xa5c37681f71d32 0x19b402a814300ae))) (q (q (w 0x2ec36a80890426 0x1aec33886ad1db2 0xd441b0889e8233 0x4640128297046e) (w 0xd940208c6d18c2 0x20fc466892b0736 0x1c23080890626 0x22e415582af1232)) (q (w 0x1ab476c86d5027e 0x106471873710ca 0x24ac4a88e9907c1 0x46645c8919119a) (w 0x19b402a878d052d 0x1b8408c833701ca 0x24ac63686710d5e 0xc4c441883f119a))))) (q (q (q (q (w 0x219415582af085e 0xe5419180bb0e6e 0xcbc4a741199172 0x1ab476c80410232) (w 0x219404488b90daa 0x1c47184610e6e 0x32344a840419232 0x1043a2854b129e)) (q (w 0x22e441f88cd1256 0x238c230873710ca 0x1642020c919000e 0x19c43a8832f0c42) (w 0x15cc4a88e990aae 0x23344958419129e 0xabc2ed8919107e 0x22e439b88650556))) (q (q (w 0x1e044f081198a96 0x118402086f70df6 0x10648c800711c6 0x256c3c087390231) (w 0x22402081a10d4e 0x238c230873710ca 0x19ba020c919000e 0xa4c05d802500aa)) (q (w 0x25dc76c81a1052a 0x253a02ac08912b6 0x20fc495883d0666 0x3a6445c839f073a) (w 0x2464466892b12a2 0x15474c89508233 0x233449581190de6 0x118439b8865107e)))) (q (q (q (w 0x10448c800711c6 0x1bf45a3839e800f 0x1c2a58a3d0e8a 0x24ac47180890082) (w 0x22e448c883f119a 0x1e404873710ca 0x253c27484e50859 0x10639b88651232)) (q (w 0x11ec48485230455 0x17442e683d31286 0x10bc2688919125a 0x46619d831a80ab) (w 0x10bc18988831a22 0x17dc2be83208287 0x224189888300aa 0xf74432880911c6))) (q (q (w 0x13b43dd802b09aa 0x246402082a9129e 0x106426c842f0e6e 0x1560038cd511ee) (w 0x8042cb8341025d 0x13b43dd8143025f 0x1041548919129e 0xc4c4418419000e)) (q (w 0x10402a89508083 0xe745a3871e8083 0xf543798689073e 0x1eec01584d51482) (w 0x20fc466892b171e 0x23dc26c842f1172 0x1cdc432808919aa 0x148c2a640559012)))))) (q (q (q (q (q (w 0x290423d87391212 0x224217891909a2 0x104a0a1c73710ca 0x3b6422a80e501c6) (w 0x1d1439c86ad14aa 0x242427585230a9a 0x50c01585410f76 0x116c6be849112a2)) (q (w 0x23dc47180890082 0x202400384d919aa 0x246441f892b125a 0x1532003c73710ca) (w 0x2f444aa404194ae 0x19cc3244143847e 0x14c2de89508457 0x1cdc4328a65069e))) (q (q (w 0x1d8c0a1889f0f1a 0x19ac33883bf0d86 0x87c13980210e9a 0xe742f2832305da) (w 0x1bf436a8a7f073e 0x21cc2a787450e7e 0xc4c441883f1256 0x299421788b91232)) (q (w 0x1cdc43280071292 0x14e10f831c8043 0x252448c8a790041 0x1922010c573000e) (w 0x22e448c802114f2 0x1cdc43280071292 0x246423280548043 0x2194003894914ca)))) (q (q (q (w 0x1e47180210e6e 0x1bf41cf8b470739 0x45405b819e8043 0x1b54786405581c6) (w 0x1c20c40b78dfa 0x1e48c88b916fa 0x50e0c889590279 0x87e09a89590165)) (q (w 0x3742189c0a10331 0x4ac059431d801e 0xe5603d83378322 0x29621dfc0891069) (w 0x148c27e43ef88ca 0x10b6045881c8827 0x352a217c0c906c5 0x2a6a248c1630196))) (q (q (w 0x14fc45d44018802 0x16462a98b0c8afb 0x161a2e8c71708a9 0x13c4564587840e) (w 0x18860b18542809f 0x129a324c20b16e5 0x140a253c07f0112 0x346ee466b8e5e)) (q (w 0x330c63e46738022 0x9ac1ab467b857e 0x1a0c195426b84e6 0x1a0e40f84548657) (w 0x26b2344c13f0341 0x2242335c1530cd6 0x15320b9c1730dd6 0x6bc5f0468d8a3a))))) (q (q (q (q (w 0x2dec1fa85808d5f 0x1b860ac85dc8b03 0x67a375cd130549 0xc0430944bb8976) (w 0x196c0cd83ae8ddb 0x51c5fb419b86fe 0x17c42bd82a08def 0x1eac0db88ea8be3)) (q (w 0x23aa0dbc7d3068a 0x10ec3fc87d3035a 0x1eac68088ea8877 0x5c1bf83b10686) (w 0x6da38bc43b034e 0xb4c1d983b50706 0x10ec7888717104e 0x6de74781a7002e))) (q (q (w 0x17ea1dac3871349 0x11ac059443b8b2e 0x35c0c8446b80f6 0x1cbe540859a8e2f) (w 0x201c3fd89bb1009 0x1f043fb87f10ffa 0x113e22788da8ec7 0x67a3c0c0891071)) (q (w 0xe74186836512da 0x1e3637e86ad073e 0x1eee125838106b9 0x1fac066850d0915) (w 0x2026772835f0c2a 0x16a615185a90541 0x122a413c5231ad9 0x141e2518507019a)))) (q (q (q (w 0x346a41cc3431499 0x22aa41fc387070a 0x137438548659346 0x8a438044dd89b6) (w 0x2a72439c3b30762 0x86c00c826d05e6 0x45c1cf8055022a 0x35e428a40198346)) (q (w 0x6ac3bd40558a22 0x19f417c831a822f 0x1fc55e421b83f2 0x2bf4379895b0342) (w 0x201c0d5831b0646 0xe0445b894d027e 0xd8c10d83870fc2 0xd7c10dc21b04f6))) (q (q (w 0x5640ae87429107 0x22e610d8d1e913f 0x35644a58dff1b25 0xce417e8ad3116e) (w 0x1f844a683230676 0x58c48385290636 0x22e433e8a390e86 0x1f8410d894d03f2)) (q (w 0x86e1028883113e 0xa8469b82810cf9 0x86c190488385f2 0xcec1a0867c8437) (w 0x6600c839a9173 0x95414f806106c5 0x23361b28ba2853f 0x1fc1e781710346))))))) (q (q (q (q (q (q (w 0x24a41318d371abe 0x201c0d7832301c2 0xcf445b87b90452 0x19f410d8315053e) (w 0x95469a41719172 0x34d41e78b98853f 0x86c18a8171053e 0xa7e4af839a82e3)) (q (w 0x5c4125888306b9 0x5c618c821b062a 0x5c60b882071161 0x2cc210dc1b3122d) (w 0x95c18c82071886 0x40c3a1431584aa 0x3afc455467d8202 0x1f545bf87ca9107))) (q (q (w 0x220c43248b98f82 0x6ac3f248659122 0x196c03741ab9176 0x17fe2ff88ac9107) (w 0x36fa37bcc130ded 0x66a471c65b1bd2 0xd9c60b419b8672 0x23de238850291d7)) (q (w 0x1cf22e8c5d10bc9 0x1e146a5473d887a 0x153a3c2c00f02c6 0x6f46ba492994ae) (w 0x24b66858db69257 0x2b3a4a1c3271a11 0x10160998137080a 0x24e09c8093026d)))) (q (q (q (w 0xc4a4a4c159031d 0x70c05940a7814e 0x145c552851a8627 0x24964ac892492a3) (w 0x1ebc3fe81af0bfd 0x27c463145ff84ee 0x3bdc3f94955873a 0x362440387f70ffa)) (q (w 0x36243fe496d8ffa 0x3b6452f8e6c9347 0x23541598954934b 0x238447388d7114e) (w 0x1fb40ae87c492ab 0xffc23749f1834e 0x20344d1880088df 0x201c3fb87fd0fe6))) (q (q (w 0x28360d380a89003 0x28e60b2815d1505 0x66e0cd81f91de1 0x37ac41780151021) (w 0x20465c4831b1476 0xdfc77882011865 0x196c519819b1022 0x18441e1419b8632)) (q (w 0x7c42b8856b0787 0x196c519893103d6 0xf0c498419b8336 0xce42b5857103de) (w 0xd720f5c19b067a 0x1eec4718e4b0742 0x2e4a1d0c33d0672 0xcf419c8e63002a))))) (q (q (q (q (w 0x1ab473881a08787 0x264c2a985a70eba 0x4fc3cb862b1232 0x24543fe81a7046e) (w 0x314c32d8873002a 0xd74129833d0672 0x7ac1d083c30702 0x15ec24b45a78336)) (q (w 0x17d43ed8f011326 0x9fc51d80150b4e 0xe0432d835d04f2 0xce40f583a10786) (w 0x8c6a1819b067a 0x66e0cd81eb0742 0x7ae32d8df70059 0x9e607081a31459))) (q (q (w 0x223219ec1f916d9 0x226444e8d0b042a 0x26a470c893a842b 0x2a8c4bd8d068743) (w 0x150447c87bd1e3a 0x125e485880b035a 0x125c2d3c1c31acd 0x377a24bc65b058e)) (q (w 0x196c6488d97143a 0x125c3f287db8382 0x125430282ea892f 0x148c5078443018a) (w 0x1cec39042eb86e6 0x1de44a784b30c12 0xdcc291892f018a 0x43470644958292)))) (q (q (q (w 0x125461e8e530e6a 0x1ef417584eb11ca 0x69c0e1880b07a2 0x5241b98523060e) (w 0x254c24b87db0fca 0x1ef23bcc19b1142 0xc6c0ba833f021a 0x394c39a80e10d42)) (q (w 0x23e2086c149187a 0x280c6f886ed08ea 0x11c432d833f0762 0x13ac24a88e488eb) (w 0xf4408684750f7a 0x254c1b985231016 0x4360cd88a10fca 0x43468382eb13f1))) (q (q (w 0x5244a98373060e 0x4360cd88a10fca 0x1de408681ad1015 0x254c24b87db0fca) (w 0x2e32086c19b1142 0xbae33481a70cb6 0x2146fd8b211671 0xbac042cc91143a)) (q (w 0x8c32d81a71b2e 0x196c6cb808485d7 0x81c49d40858046 0x11c468d82a514e6) (w 0x26b472282c700fe 0x27d43a286ad1a3a 0x1ecc276854b0e72 0x15b44ea892088eb)))))) (q (q (q (q (q (w 0x148c23a833f1de2 0xcf468b88491bf6 0x125619c8df088eb 0x38944b34497967a) (w 0x152c3a286ad0672 0x15b45338e308adb 0x299c2d7456d8672 0x125c19c810d0ada)) (q (w 0x8c08682eb08ea 0x70404244978336 0x13e424b8a83010b 0x43224bc023021a) (w 0x3672042c023010a 0x375419c865b0dda 0x2143e58bc508e2 0x152c39c89f508ea))) (q (q (w 0xbac24b88a30a46 0x1fc40cd8023021a 0x158a042c19b092e 0x125c0428d0b092a) (w 0x8c08682eb08ea 0x169c68540858336 0x11d60cd82bb0cb6 0x85224ac2bb1dcd)) (q (w 0x16dc2dd8ce90b9a 0x140444d840b049e 0x1f2a10ac147165e 0x1fc424a82150d9a) (w 0x1ce44fa865b111a 0x228c29184750a96 0x8c08682eb010a 0x93c5d242158336)))) (q (q (q (w 0x7b437582a3040e 0x24ec23ac2bb03de 0x2af437583af040e 0x7bc0f6810d0cb6) (w 0x13b449444958576 0x10443cc845b08aa 0x201419f85f90fee 0x38c46d48a6719d2)) (q (w 0x24fa24bc2bb0cb6 0x17e42dd8ce90ca6 0x15342a5845b0c86 0x1a944ad8a230e72) (w 0xaec32d8497135a 0x70c3da44978c5a 0x15b611b8dce8ac7 0x154c4b28f0f0f6e))) (q (q (w 0x2c84759833f0542 0x13b42b18a67040e 0x1ce45bf854b0816 0x1a944ad8a5b1582) (w 0x18b415d833d135a 0x1fc24b862b0e6e 0x15b22b1c10d092a 0xa842a987f70756)) (q (w 0x36a41038b21100a 0x158c4068e31100e 0xaec19e810d092e 0x2a0a1d5c49500fe) (w 0x13e432d83ab0d9a 0x24fc76289ac8757 0x18b410387371006 0xd9413d82a10c56))))) (q (q (q (q (w 0x28741d98d4f1cca 0x85424a807f0756 0x13e417580850576 0x216011810d0cb6) (w 0x8563168cab1351 0x9e62a082790641 0x367c13c83cf09dd 0x1d1435682070542)) (q (w 0xecc03f81a70a96 0x11d41508f1d04f6 0x8545338207067e 0xaec32d862b0e6e) (w 0xf342134279821a 0x184c06489c30a32 0x150451b84890642 0x2340f186cd1a9e))) (q (q (w 0x93c18c8d9f0a3a 0x1bac32d82bb0542 0x8540f681ef040e 0xa34042810d04f2) (w 0xa841038bff04f3 0x37d2175c2bb049e 0xcfe32d81a70352 0x24721d0c55d0741)) (q (w 0xa8411b835706e6 0x1a944fd83a1040e 0x20bc0a2833f0342 0x224c48d87fd0fae) (w 0x1b3403f82bb0336 0xbac045808d0cb6 0x239c232894c85d7 0xe8625a8456867f)))) (q (q (q (w 0x1bac151827f1b95 0xa841038c708757 0x9e448d82bb04f6 0x2b046f188d688eb) (w 0x289224ac9ad0d4a 0x245424a88fd0a82 0x1fc11b824f0ffa 0x2c8437582a10aa6)) (q (w 0xecc0d38bff040e 0x79c0f6865b08ea 0x9e444982bb03de 0x196c1d544758336) (w 0x7be15d81ef03da 0x11d40f7827905d5 0x2454208868283df 0xce45338bfe84f3))) (q (q (w 0xbae0f7833d1cc6 0x276a1d5c3390635 0x21448689091e3a 0x3fc75a86ed021a) (w 0x26ac25885410992 0xb1c1d783650712 0xce4175828d0cb6 0xce453381a70756)) (q (w 0x43632d83391b42 0x1504042833d1771 0x43417581ef051a 0x7bc19e8270810b) (w 0x1ff2042c085021a 0x2a0c5bf410d802a 0x37e448a8eb30816 0x18ac48c862d1226))))))))) (q (q (q (q (q (q (q (q (w 0x296c512854111fa 0x1f5c0d48c570d4a 0x22448d87af1126 0xac32d86cd11ae) (w 0x3c1448941ef8046 0x398c1e1891b0c5a 0x54183810d03de 0x7be042819b0046)) (q (w 0x247446b88370fad 0x2a0c44988fd122a 0x51c25d8bc485d7 0x202c19cc9f512b6) (w 0x2bfa19ec62f0de6 0x317c15583ab893e 0x1e2401181750d96 0x51c19c8a670d36))) (q (q (w 0x202c442892f1086 0x14a431786350c7a 0xdec1ce82190646 0x9d41d543c395fa) (w 0x5d43658c5f0cb2 0xce434d878902ee 0x20cc401891f028e 0x2bf41ce82190786)) (q (w 0x18bc31c863506f6 0x18bc19e88bb0a52 0x5de1df802282eb 0x72e0a981cb0341) (w 0x9d651085c31bc9 0x2fcc1af855d0dc1 0x335425880dd070e 0x82c692834c8673)))) (q (q (q (w 0x1f941c38b431712 0x5d427c862f0672 0x8a19cc1e703da 0x18bc442433d857a) (w 0x2bd219cc63d0672 0x1ef4379813f12b6 0xaa41cf880b1532 0xa9419182630676)) (q (w 0x15ac2ae82070632 0x1fac4e18b6e8757 0xefe30886150bba 0x1ae406e82050b1d) (w 0x12c41d5855b1322 0x237206eccd50c5e 0x18e42ad88030112 0xe143f243ab99aa))) (q (q (w 0x2d621e1c2011c96 0xc8475381070682 0x1e0c1b183c30632 0x33543bf862f0962) (w 0xe6c4af880a820f 0xc64190832301c2 0x82c2c787e488eb 0x41c09f8475092b)) (q (w 0xeac3bf855d06ca 0x18bc03f80dd0046 0x125449e40dd8ad6 0x33541df862f0c72) (w 0x357c12f41078962 0xd742ad858f0552 0x24f43f28a6f1476 0xc8c07083651016))))) (q (q (q (q (w 0x41c18c832108ea 0x3743178639027e 0x41e2588cd5077e 0x3841cd89d71015) (w 0x97e18c83210646 0xeae1118a991c95 0x8c5de83c31005 0xeac18d831501c2)) (q (w 0xd9411b825f03ea 0x374083835f06c6 0xce44d983bf0ad6 0x18bc31c8cd50962) (w 0x2284763817509f2 0x50448940dd8c5e 0x131449f86391006 0x5446b41078c72))) (q (q (w 0x181463141418046 0x296c51183551c8a 0x26b40a986a513f6 0x70464841758a46) (w 0x2140a0425f9106 0x9fc2fc414180de 0x1f441c38b428673 0xc8c1a082ef1bf6)) (q (w 0x393a1e1c141114e 0x35fa23ac7031622 0x147429188d50906 0x1f445a1836518aa) (w 0x229c276833505de 0x15fc66e44958282 0x3fc4c983210786 0x12543d489351be2)))) (q (q (q (w 0x239438184750a7e 0x1bd21e1c8d711ce 0xf45b844758c12 0x125601a8ce0807b) (w 0x9ec1d58dfb1469 0xeae17c822306c6 0x125e1ae8deb03a1 0xc6c19083ab06bd)) (q (w 0x127e2b789de8757 0x157225ac9cf052d 0x12ee65c84831882 0x131616983450759) (w 0x146645e81b31239 0x1daa294c5411b89 0x70c26245638a82 0x15b60058ad6898b))) (q (q (w 0x125a097c2d7025d 0xf1c1ef44979476 0x1246007849087bf 0x24922b7c1af1285) (w 0x72412345a79b92 0xe560de8394848f 0x31f22d7c85311f9 0x177612785cd139a)) (q (w 0xf7a302c2570545 0x3c14c43cb8796 0xf7e29185508533 0x32001c1530005) (w 0x175a2a8c3450686 0x59470745d7850e 0x1a8615487608d37 0x1b2e03d89750269)))))) (q (q (q (q (q (w 0x1bc2a080851bf9 0x18243528e568dc3 0x4345c580890352 0x224c47e814906e6) (w 0x2a0c3eb87af123a 0x8c12f802b002a 0x1bc0cd81ef010a 0x2be200ac6e10282)) (q (w 0x2512037cc57028a 0x254c3f2890b1536 0x22468a8022810b 0x3840d1410d80fe) (w 0xaec55e83b28283 0x66e68c85008293 0x6a654b8dc70021 0x108a0f7c5bd16ed))) (q (q (w 0x166c3f8425f887a 0x38bc1f08b648847 0x1a944fd8a5b06ae 0x29b429d8e551cae) (w 0x1fb454182eb0846 0x54011804f0a82 0x229c20781cc85d7 0x242a0e6c8ab115a)) (q (w 0x38bc1cd8609157e 0x1a944ad8a5b0de6 0x108c5368e551cae 0x1dd432b421d843a) (w 0x139c479837305ba 0x1f5443a845d09da 0x230c47f88d50f5a 0x1f4216ec3f11052)))) (q (q (q (w 0x325c1b987df19a6 0x38bc2a6854b05ba 0x16bc52d8a230e72 0x395c00a86a512b6) (w 0x395454185fd039a 0x19a45d987ae85bb 0x103c16e8422881f 0x876541821d0847)) (q (w 0x116c2dd8c730045 0xdcc0cd88410a76 0x1f043f88e650822 0x1fdc3fd8805101a) (w 0x202a0cdca83043a 0x1fca10ec7fd166e 0x202c5188015104a 0x1f04334880d0a4a))) (q (q (w 0x14062a087fb0ffa 0x376a29dc55b0c21 0x25cc12c8a4f0406 0x297424384c703ca) (w 0x156c37c81ed0c4a 0x17e46e185b68407 0x173412785dd057e 0xdb442a8bd0898f)) (q (w 0x11d623a839c8b37 0x1fc22d83390545 0x1a9439d89ad0a9a 0x26ba19cc2bf0cb6) (w 0x11d22d7c36d0bc2 0xcd45a644758552 0x20344d1880b0fe2 0x6d22eec7990ffa))))) (q (q (q (q (w 0x21d20dac1a70326 0x2432370c7ad01ce 0x38141f046eb958a 0x148c77d47379df6) (w 0x20342878e2e8ed7 0x5ac02d81988eeb 0x224175416b82de 0x228a175c5010046)) (q (w 0x20344a3890d1bf2 0xcd4450477991ce 0x108c28047b38f46 0x4da211c3930a82) (w 0x5452447b58386 0x20461bd8a448fb7 0x9dc334838315c1 0xf843d24833834e))) (q (q (w 0x291241bc7bf0f7a 0x1e5445d484198aa 0xcac41b884112a6 0x1ef431887a0906f) (w 0x20344f287f29083 0x2232429c7fb0fe2 0x21563fb88d502a6 0x288418d802b0699)) (q (w 0x54c6f04883802a 0x235c2cd888c91bb 0x149462a48e391aa 0x235c47287d10f52) (w 0x8c175804f11aa 0x242600a85410056 0x246672a8af91cad 0xe2c03f8a830845)))) (q (q (q (w 0x16a2211c541157a 0x22da0d4c1a9049e 0x2534483889d0b5e 0x24860448cf4849f) (w 0x249672b838f0341 0x393a10ac2151215 0x105c47049298112 0x235c46f88e711e2)) (q (w 0x22478d88bf11b2 0x65c03988189277 0x684605813f17a2 0x1b4c4bb86750de6) (w 0x93c48b46d3852a 0x69c0b581b49287 0x1026204898a836b 0x19aa4afc06102dd))) (q (q (w 0x243445189470822 0x22d2335c8e7101a 0x2014482889b0b5e 0x20742d7881892f7) (w 0x20bc500882b0e1a 0x229a40cc07f0116 0x196c33d482b986a 0x262e32d8d388cf7)) (q (w 0x38ea4d4c5231cf9 0x366448649219242 0x8560a98214939b 0x1fb24e7c3350f5d) (w 0x22ea4eac1a7032a 0xca44a5420f841e 0x385a194c881116e 0x1ce42f28c6b0e42))))))) (q (q (q (q (q (q (w 0x1aa44ad8a7f0de6 0x119434149d788ca 0x23f413c88d693b7 0x148c0be42798ffa) (w 0x236c77d8a131d02 0xe5c58049df9462 0x3a04291841107be 0x29d446d8efb1426)) (q (w 0x1b342804397948a 0x27e61e68b5c93cb 0x1a40e98425090e 0xd741c38a850a8e) (w 0x37ec696854104a6 0x21cc1ae44259326 0x387a439c65b0702 0x191413b802b011a))) (q (q (w 0x9de69681a710e6 0x184c26984a90c51 0x379415084870afe 0xd741c3828102d2) (w 0x264c2a0824b0b86 0x277c01145c39a5a 0x4fc2b582770b86 0x15746fd85411a5a)) (q (w 0x9de5248993084a 0x23f446b817d1229 0x2144128c3a82fb 0x296c39c8e2f0a96) (w 0x2240d086a512b6 0x23922e1ca8302fa 0x170c3d48a7718aa 0x8c280804f02fa)))) (q (q (q (w 0x2a0c3f682750056 0x9dc00a8b110b1e 0x37ec2a08d2d027e 0x5f64c984250aba) (w 0x5421183491315 0x9d64c98dfb02fa 0x9de32d81c31405 0x3a92211c44f0e5d)) (q (w 0x52450d8cc10242 0x264c6fd856b0cb6 0x256c5a88cc68243 0x48403f89250846) (w 0x15ec2bf820904ee 0x2a0c15d817d002a 0x264c6fd855d0a82 0x1cbc71389188243))) (q (q (w 0xa94150807f046e 0x12fc2788b5c8293 0x5240908a1284ef 0x150415d817d002a) (w 0x9dc51889931bf6 0x29a2090c01504ea 0x37ec32d81210716 0x156c0d441219326)) (q (w 0x6a40908a488353 0x544c98dfb0576 0x2b046f141218a82 0x24542b4823f0d4a) (w 0x9d647e88d71126 0x8fc00a8de31425 0x1ea407386968577 0x12ca212c7f710e2))))) (q (q (q (q (w 0x1534390815507e2 0x268c2c68b571456 0x109475487ff101a 0x1d6c356873313c2) (w 0x9d400a82bb0eba 0x3c6c366872e82ab 0x1e2c16e42bb8fe2 0x55440288df0112)) (q (w 0xe4c32d85fd0576 0x22436682dc82ab 0x55446a87fb1122 0x5561c985530cb6) (w 0x18241b9878b1611 0x2b540a980150a46 0x33dc07689ad0d4a 0x540448e7d002a))) (q (q (w 0x33d42a0865b13ca 0xac01181550ab6 0x264c6fd85410242 0x73a090c01502fa) (w 0xd4045857f1d7a 0x9dc55e85a90542 0xecc13d80150056 0x196c09081a7059a)) (q (w 0x14020aac9931bf6 0x4843c58155081e 0x229a090c9931bf6 0x5563fb88e711c6) (w 0x229a0e7c96310a5 0x305a15dc88d1636 0x1c2c5e88bb7064a 0x17043ae85270dfa)))) (q (q (q (w 0x245c2d2846308be 0x243c22d85f90f2e 0x2454208882d118a 0xd5a16ec91d06da) (w 0x1fc15182371576 0xdb40a982dd04f2 0x224c48a88ad0822 0x23f446b891d10ee)) (q (w 0x4fc0de849a84f3 0x2a6c6bd84111172 0x226c58d88b485bb 0x1cec4fa82bb05ba) (w 0xb76291854d0e72 0x31c0ca831d03a5 0x236a192c1bd00f2 0x1ce44fa877505ba))) (q (q (w 0xc4447942dd8a9a 0x20ec4a087e11cb6 0x227444088cb124e 0xc345db440f88ca) (w 0x1f4437a86a51632 0x21c444688a70576 0x1a0419f840f881e 0x9e416e845b0bf2)) (q (w 0xc945188a83057a 0xaf42ae855316be 0x1fb45af832485bb 0x235c15d88e6867f) (w 0x249421186a511aa 0x134c27883d90ec6 0x2064192848701f2 0x35ac104857f0af6)))))) (q (q (q (q (q (w 0x7ac15e833f05ba 0xac2ae865b0a82 0x19643ba432580fe 0x29b43528a5b1446) (w 0x2a0c0e689250e5e 0x3a0420885a487b3 0xa8a211c8db1426 0xcfc16e849f064a)) (q (w 0xaf42ae81eb0cb6 0x37ec0be81210056 0x292216ec5411326 0x15ec2fa8325872e) (w 0xb7413d82870542 0x150432d855d057a 0x4844c98dfb0aa6 0x250c40342dd8056))) (q (q (w 0xb7415e81a8867f 0x264c6fd85410056 0x17ec4fc85d285bb 0x196c1ec80c70132) (w 0xa2414385bb03d6 0x20642438d6b0af6 0x5f4090849f0546 0xaf40d4855d16be)) (q (w 0xa262a089931bf6 0x1fcc3cc83271699 0x1fbc40689a30fe2 0x15bc3d743978ffa) (w 0x16ec144839687b3 0x150416e812102fa 0x74404c80c68513 0x17c463d8d9f04f6)))) (q (q (q (w 0x17d42fc80790af6 0xaf42ae8b5f0336 0x203439283968133 0x143c4e689da8337) (w 0xc9c480439791ce 0x1b843d688ab0346 0xaea212c8751122 0x1ce439d8a8908ee)) (q (w 0x22342d788a6889f 0x1094291844f1ada 0x66c13c839712f6 0x196c1448099067e) (w 0x4840be855303d6 0x37ec15e81a905ba 0x1aba04cc5411326 0x223445387a906da))) (q (q (w 0x1992144c87110aa 0x2eac37989051396 0xdb419380e717ba 0x1edc1ef87ac867f) (w 0x21d41ef887e872f 0x11941b68397067e 0x148c2278d6c867f 0x2eaa1cbc8911136)) (q (w 0x21b445587a501ce 0xa242328397067e 0x113e60e875c867f 0x251c3df8de301ce) (w 0x239c48688871146 0x39c2918e5a88bf 0x22043dc89071282 0x117c144833f113a))))) (q (q (q (q (w 0x9fc33d819b04f2 0xa94151857b046e 0x154c32d809900fe 0x15740be82dd0242) (w 0x15046fd82bd0352 0x156c67b40999326 0x33ca0cdc55304ea 0x22473e80ed0b5e)) (q (w 0x117a0d4cad50512 0x1d6467142799c2a 0x10944bd85230822 0x156c13c82890112) (w 0x17fc0cd85530352 0x150404c80231462 0xb742ff817d1326 0x2d946f140998242))) (q (q (w 0x2b0446d8e810c62 0x8c04489d10d4a 0x66c31887bc8337 0x166c154810c8337) (w 0x1eb43d187bf0b5e 0x6a63d787a90f4a 0x3c9a13cc0890679 0x9e4341845b08ca)) (q (w 0x9e615481530b36 0x1bcc4ad85690679 0xaa413c891d17a2 0x9e4027833c84f3) (w 0x9e62cf8e9d0816 0x148c2638d6d049d 0x13c45688bd0046 0x10e44eb424f8cb6)))) (q (q (q (w 0x36dc6b684eb09ce 0xa5213fc95b0e72 0x139c2bb870918da 0x116c2a7845709d6) (w 0x131c2e685f90046 0x24cc49f827f1286 0x99439085af108e 0x1b440a984a50b3e)) (q (w 0x31ac39c86a90e36 0x4344d6895b0de6 0x2d9c146824684ff 0xc8c10c8ccd0096) (w 0x2f444c2898306ae 0x9fc487891d06da 0x1bcc39c824f18d6 0x1a944ad867513f6))) (q (q (w 0x196c13c810d135a 0x15740d4859f04ca 0x12e0a985410bfe 0x152c1cd810f033d) (w 0xdb437a86a50e76 0x239c45382bb0a46 0x6a40a9804b11ae 0x12e2a085ff0aba)) (q (w 0x35b422d82f11139 0x3ba401042478a9a 0x1a5c04480e50342 0xadc2f3424f8d5a) (w 0x319c22b81df0aea 0x4320cec0e5033a 0x9e60d1810d857a 0x9e40ce810d0341)))))))) (q (q (q (q (q (q (w 0x8c263889d08ca 0x29fc5118c5f049e 0x1cec37e86ad14aa 0x91c3a287390e7e) (w 0x228c44488990a46 0x223440b888b112a 0x99432d804b1126 0x15042ff855d0352)) (q (w 0x12c4df890a8097 0x1fc2025c5410aba 0x1ff440689a31cba 0x12e2a0804b021b) (w 0x325c6fc83390045 0x17f448588e5128a 0x8a0cec36d0ae6 0xaa403f893b14a6))) (q (q (w 0x266a0d4c59b0b5e 0xc448387930dfa 0xc1c1b6819d0352 0xaf43b08cd28063) (w 0x22d40118153040e 0xc402788ab114e 0x156c45085411d6e 0x2b0c1cb403192a6)) (q (w 0x250c159815508ca 0x1bca0cec93b12f6 0x72c3d68e911d0a 0xc1c3bc804f06da) (w 0xddc12741a98bfe 0x148c5ab83e10e8a 0x222c44a87a31a16 0x72e448888d102e)))) (q (q (q (w 0x148c0d4808911a9 0x72c1b683e1177e 0x299c011804f0ef2 0xc1c2fe80310eee) (w 0x4342ad85730bfe 0xaf46f740318a82 0x9d40118a21040e 0x17fc025855b0062)) (q (w 0xaa018c5530a82 0x2d02025c0ff1442 0x184c31482770792 0xc402580ff090e) (w 0x37ec0be81210132 0xaf415642479326 0xac6a6824703a6 0x264018804b0aba))) (q (q (w 0x264c6fd817d0242 0x264c0fc84308063 0xb0c0fd40998062 0x5f607c881a8243) (w 0xab44c980991b69 0x173a04cc0310586 0x196c2fc85fb0b5a 0x91e6da899283f3)) (q (w 0xdba127c2271c85 0x16b41b1858f03fe 0x93c2fa8391071a 0xc40f389930cb6) (w 0x3c742d78f0e83ff 0x99410a8b1684cb 0x177472788450112 0x16ec2d6835d17fe))))) (q (q (q (q (w 0x17fc2ad865b0bea 0x9942a74215809e 0x21144ad80890e72 0x85213bc6971c9e) (w 0x150412381ff049e 0xac01189930062 0x85601882d70132 0x18b44df85af127d)) (q (w 0x224132854b1d6e 0x256c39c8e4f108a 0x2ffc2ee80e10d2e 0x89c118835d063e) (w 0x16b416b85fb03fe 0x17fc2ad85410b76 0x264011804f0056 0x264c018821508b6))) (q (q (w 0x8b42f941ff8cb6 0x91a113c65b0bf2 0x85422d822703fe 0xacc67c41ff8062) (w 0x26a429e421599e6 0x15bc3df422799f2 0xf6443b4247910e 0x843a2822e849f)) (q (w 0x21d443788130a46 0x93c11385670f02 0x38ec6798215048e 0x24842a08cf50bfe) (w 0xac01189930ab6 0x202a10ac1ff0132 0x200c4b688070b16 0x119445842278a82)))) (q (q (q (w 0x17fc5ff82771c9e 0x1a42db422f809e 0x17641178b2d04b6 0x33343098629079a) (w 0x79c2a080e10992 0x8c01585ff044e 0x7fc10a80310132 0xc44bf89930ab6)) (q (w 0x6743bc4099842a 0x67613a85fd1002 0x2642ae82010641 0x16120ffc0311326) (w 0x7fc26682159c86 0x2642ae80310402 0x37e443541ff9326 0x21c43f7887510fe))) (q (q (w 0x154c2a08324844f 0x7fc4c980990aba 0x201c04488e083ff 0x196c16b8998845f) (w 0x2644c9855d03fe 0xe7c52240998062 0x15720ffc7450dfa 0xc416a865b1332)) (q (w 0x264c6da80991326 0x1e7a123c099002a 0x93e0f3855d1b5a 0x88604c82210061) (w 0x284a127c2c1049d 0x5401182750336 0x17f41138a310a82 0x5411085530a82)))))) (q (q (w 0x93c011855d0ae6 0x66e04c89930062 0x38f440383df1019 0x89e3fb87fb0ffa) (w 0x89c52481b11081 0x69c16983b306ca 0x884123865b0336 0x15740188099002a)) (w 0x3a02018c5411326 0x2b142118a750b7a 0x236c39c89f51512 0xcdca830dca)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,4036862325767564787853464871448049601174822926),(3,1982578),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1581239),(11,17248731222),(12,239478555724302879372056982676053456799775627191435274),(16,71946493676246668789299004826024402958),(17,1425454),(21,14966702233),(22,133605495619799),(24,8966171584745623208116),(30,13356163207),(32,1508759207657734176),(36,53198934889711962890010758),(37,1040454123898986649),(38,981888085410414738),(39,1004408282301333551),(41,297137347494716231541116469282),(42,67103500542408130997485714),(55,18136064199188913963900942),(66,104580717454762408409686047),(73,7969822186296669536399),(76,1094497319427506356),(83,8117508748120295710868),(91,1072111387911702669827462397966),(92,58654213782778251633642296189116481565),(96,52174511276858908223245567086349860904),(97,1094504467595583690),(99,8117414157133615882380),(104,69289822828910869351608530264234631194),(110,7084112724291507142688),(111,121508719665298),(118,126456320933946),(120,96768164479022),(131,8486484176278743638048),(134,981890284366528542),(136,212523165492200682788326650029407069528578917757329434),(139,11806208973589243486237),(140,100617461899414),(144,11745435783),(151,1085494516071604377),(160,1288112508703596558),(161,37887237359087562859652910133361606792),(164,38884340902571092579584840054390128671),(170,73450287186798247999307808),(179,102265051635847),(181,544759510679549847462451773586),(182,7822338331537795268742),(184,1080966727188471920),(185,86446239720617418101612566),(186,2535585955985303143781221217329166),(187,52591188072104872689000474),(190,7932928700348475007112),(193,8006855318471485612167),(194,7121285482350571135129),(195,842269349062525062),(198,63774416067403188022100000),(205,4868357726707958946201224728027168),(206,2709867251578055730049093856113972790310592544),(212,96273216289266283388568093438847323674812160864876208402873966606),(213,864776898415435807),(218,4462669912695872074095269986320417),(219,14362001441),(220,1080949679992610849),(221,83569393803297),(229,296757131589196120772567925162057333473311),(230,579421831926979286975669067790),(231,594277112398538976406295281694),(232,94018043199622),(233,124804368777350),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(245,133605629862103),(247,309519165923789306921090285597),(249,194621209362531),(251,10847144912192706764806),(252,4888642615820127154968210158518447),(253,96768768680071),(255,13024266107226715193376),(257,606664070164388092190322499759),(262,72544072590553387317395590),(263,12885884961),(264,1035927981128999046),(265,117570471193471488694116358),(266,1040440377856041126),(269,1080925487582421023),(270,1585317648517021721),(271,4624936612328584705021965742735496),(272,1094497319427408025),(277,36574175444396339576037408),(279,131948911910927),(284,1982678),(285,2170465435547780508135207559380998),(289,13355924648406880313355),(290,32342160285473544417697806),(291,1094507215569215668),(292,10994736881380184383498),(302,869297544030822539),(303,128657491894475),(304,1053944578930204810),(305,68915671633582329186009230),(306,4929177700887637407184100287307790),(309,1414190210337841178),(311,100059920646177),(312,117659825176744),(327,846779546632380562),(328,6862891422939030634527),(332,8966104026350548803723),(335,19647258430245742634549270),(342,129204428857483),(365,1153027619828342937),(368,11585073225236054728730),(369,11289920813158069854226),(372,8633913992795529773222),(373,4746636033498637976142399694635087),(375,4612122915974116999197),(376,1085496717779533997),(378,517249969341432039186687935647780430217282),(379,128150416794022560659816468),(389,34155069282441135797829663),(391,37781330205429361757511722),(393,7674714826158548025480),(394,73449143452635238231269527),(398,96768768565387),(402,72544183293555620128931938),(404,1080969475899916345),(405,105565331324985),(411,4462667441651053942844626727805068),(419,105565532897432),(421,77378373745325516652781720),(425,1058470170803527819),(439,118209782268039),(442,824242854582894622),(455,8043618171433854951451),(458,544759209186050283942687490201),(460,7674566196924746129544),(464,12322825909438941618190),(465,133605830910106),(467,1080993112984207494),(469,1094477526070411414),(474,7896057746692873887830),(479,1094498968896454839),(480,1044962120432017577),(481,1094496767792570446),(482,14794739153262386675778),(485,999917328266371207),(487,7932924206645660401802),(488,837755300651352096),(491,1080994218401595534),(493,12027736550504451858438),(495,571966081251154743316013768764),(496,37783396411922745173442592),(500,1026919682631073959),(503,34155733468823776454246414),(508,1094502817254269129),(509,1004408832125116573),(510,1094495120404390089),(512,309519165923793816569373777949),(513,1094502817254269082),(514,564567458592767445992035500180),(516,321265106610177820609422879338280969666696),(519,181856112844170137009123582541572139032180216515788831),(521,12765709902292852555850),(523,20771479611373918284407259527203119136),(524,1982694),(527,8191327264457341984921),(529,13356496671537502191714),(534,7084337934513204150336),(535,102815746941075),(537,16107069552),(538,517249969260297448407461202620828797698114),(539,8892267487368991449230),(540,307042076882487431396084695084),(541,9445818460257039810729),(545,37783211944482009621430304),(550,68915671624570731549229206),(551,13392746057516965945366),(553,12322906976431257542726),(563,7121285486749087408281),(564,279803768576604364068803043350),(565,8892253978219376779400),(566,39216688545572550453213186462837874828),(567,131957033410763),(569,57491443542417847953778846112267059206),(570,4929063802243589411366524864954394),(572,12470512451469814947858),(575,999917329071677587),(576,8966171584196203208917),(582,599233709365916789913845137612),(584,8634076146022420242579),(586,12282093703),(587,103366643605638),(588,52780920709179),(589,8117414164280642871450),(591,130304208887976),(595,564557182022306435738145906703),(599,73752592532275843088703636),(601,34458075608697675058839570),(602,3792971545014665126433687238598670),(603,42885316059195),(605,73450877617734746662822038),(608,119861331779735),(610,106115489931417),(613,96768432914478),(622,123314123386405015691821122),(623,549708853132626086393535012953),(625,1085496717511073962),(631,14631485530),(640,1004420924873834526),(643,121510397894811),(647,981886981669904411),(652,105561438035999),(660,1094495670428688586),(668,267427390608980068933149515790),(669,134156727967975),(671,8486502173637977514081),(675,119857237680263),(680,8412584594056007590023),(682,299613830707999702000601530415),(683,122408351372412926619615298),(684,16242262243),(686,15705358563),(687,16242229475),(688,7969822195093433688212),(689,990912328974688403),(694,1035948325248360595),(702,69521425847001647348981824),(704,1044962122311319761),(707,1040455772025577647),(711,1022419930287661190),(712,68610488280743178509344810),(713,13282196222757367775272),(716,131957033582792),(717,4928935048016985983930494062166047),(718,131957033337000),(723,1153054010590830768),(724,8486322025807343861928),(727,601676641603635984366515249166),(728,9482720957803475198099),(735,2292177233700854658721241505202207),(736,309519165923766794971609792538),(738,1026937276964479113),(739,16107946176),(740,13429788193594314162220),(744,34156139261164601313984526),(746,131957302050988),(747,130307833036989),(751,12215091228),(752,710651029405472784137509625887),(753,12987034802380415344672),(756,9445602256685983072409),(757,10201489432),(758,1094495120471548039),(767,12886147105),(770,1058448728581857422),(773,15772074014),(775,1099011914909573335),(780,1080990919330029743),(783,102816485187731),(784,1004420377198420115),(785,105565598990369),(787,16443654356),(788,16443408564),(799,15053083658781287170102),(800,279803768724178321057532600345),(804,127008761110663),(806,1044962121572802695),(807,1020099166546597742856454406176),(808,6936696433977169445003),(810,14020088512500382638140),(817,14351864145614343323654),(819,14499438098204019736582),(820,85772108308513),(821,70730204065609649999839246),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,8412526041763293757582),(826,3514655),(827,3547451),(828,309519165923766794971811274812),(830,8855405529915917942896),(831,3318029),(832,1080983763846643793),(833,24181431311140196295327758),(834,3318037),(835,3350805),(836,1288114707726852110),(837,118477903405421912725274630),(838,1585388571379499040),(839,3318039),(841,3449113),(842,3547417),(843,86446239720557494717898774),(844,3318043),(845,120409074032779),(846,3416349),(847,792721504743784529),(848,96218407903247),(849,3023135),(853,36269877760486248263516184),(854,3547423),(856,14647165183078376472610),(857,14794739135668052885538),(858,14499591248083033849922),(859,14757935753601934344246),(860,129205167055002),(861,3186983),(863,15436611648),(864,3350823),(865,3186987),(866,14362787894),(867,3350827),(868,14905509706191610757174),(869,4624921752212299321535707997118600),(871,240188176272918688670088126495),(872,3481903),(873,1348759220103452943078956349058985857581699689278387511310),(874,3547439),(875,3350833),(876,282280554095039643588122443794),(878,16107946167),(879,3187043),(881,3383611),(882,12987588775371487281184),(885,12766200861177051840604),(886,133604757184693),(887,3350845),(888,80273610948675),(891,37782289539703984942719001),(892,1040455773166362759),(894,3547457),(895,3187015),(896,1026919682966642856),(897,1753166),(898,132506722107585),(899,1085496717980950733),(900,14942313105852063088706),(901,15052993570294320398402),(902,80273610948638),(903,68915893012521213693763723),(904,1094475324563996806),(905,117660630597718),(906,131956831314032),(907,66496823744058005826723980),(909,3481935),(910,3514703),(912,12986944727088460570656),(913,999917878961627271),(916,2434136767347830231678982132613144),(917,83569393999950),(918,2842945),(919,579421831705618354792619565070),(921,3514715),(923,460568706494883067774703771680),(926,923349534779752584),(928,114852565058373787260248124),(929,1080944184179867760),(931,702641815480746012),(932,80273610948728),(934,500915584819723041118006952914951292125218),(937,8929224050653896237191),(938,37783101309053563100954672),(939,55501070142877549440903508809371344910),(946,264946977058590268120166260767),(948,1153027619626918041),(949,100062068449371),(950,32342381650910976496189482),(951,8966117539351138853014),(953,3383667),(955,105565532823704),(956,4746623645331245223080485649244192),(957,11806208973589243494429),(958,846779546028187782),(959,1053945679448490156),(960,23878683261842879380979743),(961,1053945128820097162),(962,8634076146022420430995),(963,132503030833198),(966,130873119348331391104581663),(967,240188176272882659873069162527),(970,37783211921949166198521888),(974,6936682921528952782988),(984,1085496715363328157),(985,837753097937174585),(986,7969862735735947444372),(989,106115422871725),(993,1035883995898552411),(994,8117288054694580748427),(995,13023964301730452537376),(1004,851283145185796126),(1005,1581152),(1013,16309305557),(1014,12886179873),(1028,8966135555948537143477),(1031,8523395679382683443335),(1032,864791192402370589),(1034,819735405792378934),(1037,6789108968389319221384),(1038,864771402066083904),(1039,1508723469435748366),(1041,86742825904327642453377050),(1043,106390084321065885076414496),(1045,475403131077349805912721063968),(1047,80273610948704),(1048,1753212),(1049,77378152357373932982771745),(1050,23879015370781403396653070),(1051,475423986818711160485679956000),(1052,8892199941622327533721),(1054,123617277192009961460531234),(1055,68915745429563624255717533),(1056,12215058456),(1058,15436562490),(1060,98967590600828),(1062,16309174389),(1067,123314123386405014953541657),(1068,1103504516400398432),(1069,127008761258150),(1070,29319845722916825340444701),(1071,16443408573),(1072,1053937981793214605),(1073,8523395679932774531207),(1074,96722109214379864847237176),(1075,29319845686869884500394006),(1076,846779546028187787),(1089,8523400165388111380630),(1095,264946674421302480245042307086),(1099,12550619197),(1103,8855279414832968810608),(1111,1040449723704926361),(1112,16108011632),(1126,1292637001266692128),(1129,119310770569368),(1133,14631223386),(1134,104576031409769848825667615),(1140,277331515939597768003812868140),(1141,1012669107979486760398422941730),(1142,68916815340722098231640220),(1143,8707655931444491026493),(1144,12885540897),(1147,1558361475654434842),(1149,1094503364661010601),(1153,14899748960),(1156,579423343932939206072070275132),(1160,1035933474257379361),(1170,86446239720617418101612558),(1172,126446991564815),(1173,7969898749689559433364),(1174,871566008315838952282819870752),(1178,118209782390937),(1179,65289927079803932852248712),(1188,56826413324833400558870668),(1192,8191340769209178357914),(1194,594277112398223713987824312352),(1195,12322934001327489499206),(1196,125359158403281),(1197,3383583),(1198,2629919),(1199,981886983751221391),(1200,1441255797023055904),(1202,131951596798041),(1203,10551947470165694996502),(1204,86446239720597631254667286),(1205,1292568830941724704),(1207,837722313356206107),(1208,3579078221848289452046),(1209,1094503917638443206),(1210,1026940026482163865),(1211,3383599),(1212,66196547657538609962229900),(1214,8080381054647694049400),(1216,19647258394225192691040270),(1217,15791237168294919634976),(1218,309512515282083774287235506190),(1219,1026940026280878283),(1220,3481963),(1222,127005942538286),(1223,8966158066798841749654),(1224,1058448728514674830),(1225,16309305524),(1226,123314123386407213708361757),(1227,127005874397230),(1229,96722588789153246367678496),(1230,8855419025868775497821),(1231,2482463),(1232,8855301932278463569979),(1233,14630494238),(1234,23879015370789649801011222),(1235,68916963040788673358667911),(1237,1884374),(1238,10551947470165694996494),(1239,86441775180659589822799886),(1240,6863008500583537827867),(1241,1491031),(1242,1753270),(1243,1884342),(1244,8191345281055142830219),(1245,279806791223248854758038175773),(1246,1044962120431952007),(1247,1058470721632542810),(1248,11806479192865622130736),(1249,16443408569),(1250,7084207325725359611937),(1251,8855504637700055998634),(1252,999917328803635350),(1254,1053962167894270027),(1255,684613670256779321),(1256,10551974489564368805902),(1257,309504657079788838461712367642),(1258,8117432186925086769185),(1260,19647258394216945615552526),(1262,963850593868234838),(1264,3514721),(1265,2892097),(1267,29319845686888028321480733),(1268,9445818439364708212896),(1269,24181431311148993462222862),(1270,869297544769175709),(1271,1292586425543950368),(1272,8117432186374928293921),(1273,707150362641645626),(1274,3383643),(1275,119857236893723),(1277,3416379),(1278,2580767),(1279,3121499),(1280,80273610948732),(1282,539769061058762446553242501160),(1283,20771215915288153484462613428554760226),(1284,1040432131049119914),(1285,1094495120471548102),(1286,792711609139134497),(1288,71635164107590728847581198),(1289,1491022),(1290,963870386218524806),(1291,117660630564928),(1292,14362787870),(1293,68915892971990466314748043),(1294,9445602256686251507869),(1295,37783396411907901430693917),(1296,127005875363990),(1297,3416445),(1298,1753184),(1299,14315123807345938333762),(1300,14362820666),(1301,264948790484262719457119920175),(1302,1753118),(1303,450590),(1304,1490974),(1308,102814740209757),(1309,12617998475),(1311,824241204979908742),(1313,16241918016),(1314,12886392896),(1316,1491040),(1317,133055269830720),(1319,1094504467595583658),(1320,19647258394225192422604814),(1322,3383631),(1324,29319698112943135964528654),(1325,3416411),(1326,133606435250386),(1328,564558995374124356240726499467),(1329,1085494517078286505),(1331,127005942538415),(1332,1153027620096827549),(1333,1040432130981970062),(1334,85766269542459),(1335,19647110820264355939139598),(1336,55617266144289887205113992),(1338,16107618416),(1339,85767141990461),(1341,106115422920874),(1342,104580717454782197068726298),(1343,3481969),(1345,14631010397),(1347,131957301846188),(1348,3383659),(1349,11585037196439035699226),(1350,94905289007684416478355482),(1351,19647110820272602746191886),(1352,792727553399939208),(1353,34156139382775536758947882),(1354,1884284),(1356,102816753819802),(1357,104576695564619044209549341),(1359,11142315338119445266446),(1360,8633913992245169733770),(1363,83567246254135),(1364,1445688469694529562),(1365,837765196256469035),(1366,10551974491763392094230),(1367,94904624852840169098043423),(1368,7121294491748782022776),(1369,129207784136843),(1370,846779546632380550),(1371,129207784038539),(1372,32644945066126123295170586),(1376,3416427),(1379,1094495120404332698),(1380,1012654900665982928595003195398),(1381,7084252354570109820987),(1382,999917328870465671),(1384,68916963067816319242608790),(1386,15436529788),(1388,126456052252696),(1389,1035928531287326854),(1390,1153027619627073696),(1391,58337054090517623562469515),(1393,106114751733806),(1394,869296444452053046),(1395,8966135555399117086874),(1396,999917328870744214),(1397,117570471175457090184601610),(1398,986374640459890766),(1399,1292586425544015904),(1400,14362574876),(1401,999919527894032538),(1403,1035929081647267887),(1404,1292566082363932698),(1405,8634076146574324023500),(1406,11806479192865420607517),(1408,13356005721448725102666),(1409,109412682498185),(1410,120409073991837),(1411,9445602263833815261337),(1413,777497073694638756173210673178),(1415,6493974575107688980616),(1416,127008022913159),(1417,134702725243050),(1418,1292586425275514912),(1419,29319698112917294823981070),(1420,10551803340134145040406),(1422,12765709902292852490266),(1423,12886392865),(1424,8855477611151603654824),(1425,29319698112943136233275424),(1426,1026942225773822109),(1427,29319698112917294823981078),(1428,13577312604388730871887),(1429,7453250304037310546059),(1430,129205166882955),(1433,1085494518957400233),(1434,12987052816778052313120),(1437,8523395679932774555783),(1439,4503229787092939360284676012457998),(1441,103366643654790),(1442,100616656593031),(1444,6789122479188201341063),(1445,119861063278730),(1447,942176),(1449,6826088033726422433932),(1450,66497856824778177679360139),(1451,12987070831177367224352),(1453,999917878962176135),(1455,127005405601927),(1456,126458467917914),(1458,1053944579064004651),(1459,1035929081647317160),(1460,134156727804051),(1461,106692315775975039995224123),(1472,67103316043442197450244279),(1473,8191340772507713495179),(1474,106115422724250),(1475,1418702609883824188),(1476,12349530247),(1482,16376553555),(1483,134702725242923),(1484,16107880560),(1485,8560329705972183711912),(1486,8523395679932774801543),(1487,8966158076143817539642),(1491,85769960824925),(1492,117660630065216),(1493,309514329630138465305336471574),(1495,792729753094414482),(1496,1982542),(1498,65975060242491),(1499,11806479192865622130720),(1500,981883686357368922),(1501,13577366650333239771216),(1502,14206428078128464511811598),(1503,1053962166686457949),(1504,999917324843294803),(1505,34155991687204313848217632),(1506,12765709898993713274909),(1507,999917328870326343),(1508,999917328870269063),(1510,8966117539901095518355),(1512,11806479192865622065184),(1515,118209782268051),(1516,102816485187738),(1518,11806353092076122865689),(1522,106115221528733),(1523,1445740694684819470),(1524,1085494518957662409),(1525,14362869824),(1526,1558361475721682970),(1527,37783396411922745173434400),(1528,8966203116541158547657),(1530,133605831172243),(1532,1040455773166428295),(1533,1067475172176052429),(1534,999917328870719511),(1536,68916963058805820916039834),(1537,111225787599529900205940815),(1538,1058456975657246874),(1539,6494033124652764741768),(1541,10552519497143533436942),(1543,1094498966815809690),(1544,68916963058801972490772634),(1546,106115557187614),(1547,123616834470152191827386402),(1548,53332555817038),(1549,1026942225639629000),(1551,129207314636939),(1552,8966117537701804040339),(1553,8966117539350199099539),(1554,14564376781),(1555,128107669012692),(1558,1630397080533745738),(1560,34156139369260888915304480),(1564,132504104698013),(1567,73451099037217024275710150),(1570,68613440138143526198296711),(1571,819708464737247286),(1572,9482711950601267404939),(1573,1094503917571096746),(1574,133600461799558),(1575,100059182391311),(1576,14020088496554242351149),(1578,4464548965583463874585),(1579,10551803340134145040398),(1580,123615100291544634567647238),(1581,11806479192865420779552),(1582,11806479223652350337056),(1583,114859759342597481028821024),(1584,117269494144196338226946082),(1585,14020088509750865256508),(1588,29319808829428677921341469),(1589,11806208973589042167833),(1590,122105197422654854925770786),(1591,819754099772031030),(1592,15436030048),(1594,1094503917571219669),(1596,132502896590990),(1599,77380144848956316072935623),(1601,1585388571379564576),(1602,29319845736440270149992480),(1603,1085468127255675049),(1604,34155733468823776722681870),(1605,100059182276633),(1607,9445602263833613959321),(1609,864776896872423488),(1610,7121294492848293650486),(1611,1032515439619671655611281924127),(1612,1080963972637270070),(1614,981886981401468955),(1615,1855536378965327904),(1617,16175055041),(1618,10551947455322220896270),(1619,37783396411922195417628704),(1620,8191327264457341853834),(1622,69823878784448976383066262),(1623,19647258443765338347929626),(1624,8855477611151066710158),(1625,8486502191235264069775),(1626,8486502191235264069766),(1628,133605831172311),(1631,7895900086615551778877),(1634,8523413684433464967302),(1635,1085495067505336496),(1637,77680605186706277886165128),(1638,1022435325195247754),(1639,1040450824424702118),(1640,601708682971479263127449272524),(1641,264946977058585738679398121486),(1643,8855495625550381531290),(1644,127008760782983),(1645,8523395679932774949014),(1647,1040455769877831815),(1649,12483739706),(1650,134156727279763),(1651,1491059),(1653,129207784546474),(1654,126456722808896),(1655,131956832125040),(1656,105565330923584),(1658,15436529742),(1659,15436529760),(1660,131956831862896),(1661,7674768869354546372744),(1662,8966176092743229816966),(1663,15436791990),(1665,102265051004955),(1666,133605495554237),(1667,12987070831177165439005),(1669,837753100084912186),(1670,12322934001327489499150),(1671,105557411618831),(1675,837768498281513018),(1678,98967590600734),(1680,56826413414915840278855710),(1681,864790096045736000),(1683,100617059246215),(1684,16309305529),(1685,9445818461907917865132),(1686,12550774938),(1687,1040455773099180166),(1688,1094503917571063974),(1689,1094503917638443174),(1690,102816753819818),(1693,995415378779332754),(1694,1094503917571236055),(1695,702645111263797276),(1696,981868288160776281),(1699,12322906976431257542670),(1700,73450730043779953600913542),(1701,8634076146023963771018),(1702,118209782341767),(1703,119857237205085),(1705,102816149790859),(1706,8670987648018593210506),(1708,1099011912359174291),(1710,6899893028269067485214),(1711,96768768532615),(1712,8191345281055142944907),(1713,8670969634721742692491),(1714,133605830647955),(1716,134702725243019),(1718,12987016787981905813536),(1720,1053944579802652841),(1721,132503232192542),(1723,7969898769480768733332),(1725,12765628834750780792858),(1726,132506453704913),(1728,131957033476264),(1730,1982646),(1731,13355929156955920621615),(1732,119853277749278),(1733,1094503917571219657),(1734,131957033410728),(1735,14362542169),(1736,133605830877334),(1737,37783211921949165929889821),(1738,684613670324084766),(1743,96768768655499),(1745,869298643206905886),(1746,129208119345182),(1747,309517351944682983435171766286),(1749,128104850071694),(1750,70730536080009972552138919),(1751,999914576467411037),(1752,869294795721678902),(1753,65288783476248604570755208),(1755,12987016787981637378080),(1756,279803768576604378913216659487),(1757,73450656243292862095245459),(1766,11584825526706189361181),(1767,13356005721448725102634),(1769,1080990919329906854),(1772,8412584596254762442891),(1775,98967590600824),(1777,13355924648408021327914),(1778,981870491076845706),(1780,68915893012529460567990440),(1782,133605830877319),(1784,118209849516185),(1788,18943669410329915909079727572120764447),(1789,124806650757288),(1792,981870489063325789),(1793,129205234262191),(1795,309519165923789313519502458912),(1796,1012654900665982928595003260938),(1797,8191345281055143190685),(1800,1058448728514674823),(1801,96218408640561),(1804,133605831139475),(1805,68916963067816319242567830),(1806,8634076146574324023435),(1807,102816082665614),(1809,32342344752912628957028366),(1811,100066027610171),(1812,1157554312018534570),(1813,132502896558222),(1814,118209849516179),(1816,1884190),(1817,942110),(1818,1040437628540108969),(1819,8080516174183870578843),(1820,1711498158918041660),(1823,127001244287006),(1824,8375664084311025746090),(1826,12765561280206010277919),(1827,1932087675817869326),(1828,1094495120404078731),(1829,1026919682631098536),(1831,1884238),(1832,122601586999374),(1834,981870484633411611),(1837,264946977058585753522872246294),(1841,98967590600800),(1844,14630674522),(1845,8966144560948835467414),(1846,12322780866295170981919),(1847,128658296979562),(1849,6442835983),(1852,968367938397724810),(1853,16443654361),(1854,126458468417626),(1855,23878056036510077672480790),(1856,15704965226),(1857,95662813470735),(1861,1062978718233125037),(1864,11806461196059701379097),(1865,17248551025),(1866,111234162421339913628229664),(1867,98967590600759),(1868,123315045737123898500644930),(1869,106115288629401),(1871,1153054011261788336),(1873,8966117539901095764115),(1875,103916131229862),(1876,86441553765684210439553055),(1877,128655746220065),(1880,2069018727022511956627962493747206),(1883,119854821285981),(1885,8412539555310954938518),(1889,95664692748331),(1895,119859653066785),(1899,1000285777286411089550051131417),(1900,10551893420373096783894),(1901,86441406191725022686732313),(1902,100617059377294),(1905,1876083),(1906,133605830926517),(1909,67405547493827958780666004),(1910,1026921331898392726),(1911,828762946549137542),(1914,104576695564622343550132250),(1917,1491068),(1918,14967070902),(1919,133051376934940),(1923,8707854107422429159561),(1924,117660630597696),(1925,68176231211033),(1927,83571206004825),(1928,1153027620029702304),(1929,8855491099955487432747),(1933,102258474082319),(1934,1004386286297628761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570493 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20cc0cd83830695 0x91c2a9865b0fb6 0x264c04c80150442 0x26da018c0310a82) (w 0x156c04c819b802a 0x1b2a018c9930062 0xe143be81990086 0x36401581f103d6)) (q (w 0x184a04cc1bd0062 0x299c51082fd0992 0xbe43bf42218062 0x156c26488930636) (w 0x39cc3088613130a 0x244c110802310b2 0x17fc3d783350c5a 0x292400a8935115a))) (q (q (w 0x1ff401881ed123a 0x89e48d854111fa 0x2492123c2c715b9 0x1b543568293172e) (w 0x2a0c04486e50e8a 0xb1c0e082d90046 0xebc15483b1034e 0x70c50982fd0602)) (q (w 0xc041d882270a82 0x28c401882fd0cb6 0x8c320894a849f 0x9d640582c705b2) (w 0x1f9430984710ded 0x22820e0c3b30382 0xdfc1c481730bc2 0x39c13a81c106ca)))) (q (q (q (w 0x239475b87bd0362 0x706405890b110a 0x325c43542758c62 0x8a13bc36506fe) (w 0x325c7548e2714d2 0x184c09f8bec84f3 0x9dc13c886b06be 0x1ce439d86ad13ea)) (q (w 0x6c42768b570e8a 0x9d443a87a10a46 0x196c5188a130382 0x15041138efb049e) (w 0x356402641c18062 0x15ec0a4427586fe 0x20e416485fb1dca 0x15346b6845b14ea))) (q (q (w 0x3a0454d89f50e72 0x236c51885df0a76 0x2a0c11389b71426 0x196c3b482751df6) (w 0xc412781c10056 0x69c12341498a82 0x196c0e0802b0292 0x14ec67c41498062)) (q (w 0x2a0c3f6840f08ca 0x7062a082270292 0x2f12123cf0712e9 0x153439c89f5172a) (w 0xb2c0e085df044e 0x1fb40aa8a830056 0x7062a082a90292 0x1f54448868113cd))))) (q (q (q (q (w 0x2a0c0e781c11156 0x5243f682270a82 0x70601582cb0552 0x73e17c82ff1dd5) (w 0x228c63480b91ad9 0x22f454187e7129a 0x243447388471266 0x1fb411385410382)) (q (w 0xac16582a90292 0x26dc2ad83248173 0x93e30a81c18aa6 0x2e417e83031dd6) (w 0xb2c0a480310a82 0x10a412340b98056 0x95c09b81330baa 0xc0c6b48b131cf2))) (q (q (w 0x7b40f5854105fa 0xac165803103e2 0x121c0e7804c848f 0x150405c82470c26) (w 0x132409c40b98062 0x70430841cf897e 0x93a123c1490a82 0x91c17e8303039e)) (q (w 0x150416580b90146 0x28e01581490062 0x2e609984c30279 0x184c25f84c90275) (w 0x2e601880b90606 0x110a067c0f9019d 0x3bec52285df06f6 0x15ec69581c0839f)))) (q (q (q (w 0x15745af81e51b3e 0x14ec4db41c183da 0x150432d81c1048f 0x28c01581490062) (w 0x364a0e0c61116d2 0x22143f282910612 0x29145188efb0e6e 0x24c2bf82a4849f)) (q (w 0x386407c855d09a6 0x28c127804d090e 0x1364180830305fa 0x15040158a83039e) (w 0x1fb401881c10c2e 0xa92127c2270292 0x4e404980430422 0x80c15685a91cf2))) (q (q (w 0x2a0c0e784d9049e 0x70430b82fd0606 0x7a42a0802b0146 0x5243f682270062) (w 0x3c3c4088d3e8127 0x1e92051c837039e 0x185c123413989da 0x5243f682270146)) (q (w 0x28e2a08a830126 0x3a0457e872d1535 0x284c77d8a450bbe 0x1fb42a080a311b6) (w 0x24c0a4832b0a02 0x1f2c1bd88a28127 0x5ac0c940a394da 0x70660c88d482d7)))))) (q (q (q (q (q (w 0x35ec2388a5d1d01 0x3a020e7c9b709fe 0x95c37c84710b22 0x22426c802309a6) (w 0x67c0d08b5701c2 0x1cd44fa86ad0e72 0x3bec1f18523039e 0x79450988db136e)) (q (w 0x28ec2a082271462 0x8dc1af8159027e 0x24c018838506ba 0x7e616581f88407) (w 0x13f40768411173d 0x43c35540ed9c8a 0x166c1f08219061a 0x2914135836d176e))) (q (q (w 0x156c0a984231df6 0x33e2108c55305ca 0x8c108855d03f2 0x116c67189671d52) (w 0x1ce42a5854d1ada 0x27d435686771312 0x1cb407687350e62 0x184c2388a1301da)) (q (w 0x89c0a48a310c22 0x3b610185410062 0xdb40e789ff18c5 0x3bec5228ce302a6) (w 0x28c407686171426 0x236c10182270292 0x150446d40ed8a82 0x3b611380ed0ed6)))) (q (q (q (w 0xbf403d85c50171 0x1bb430981990c4a 0x17fc06c81a703e2 0xc4049814901da) (w 0xbe40b540b983d6 0x13242438eeb0132 0x69c2ff80d90172 0x15040a4809301da)) (q (w 0x12d2049c03103d6 0x8c0278e311252 0x2d0c11b82051622 0x7c40f681e9089a) (w 0xc8c00a89350bfe 0xc6c17c832103ea 0x26601880930992 0x1bf43568bb71815))) (q (q (w 0x2e6132854b0e8a 0xb2c1cf89e30dc9 0x35340f282ad0552 0x211405c80890046) (w 0xc8c24389350bfe 0xbf472786110aba 0x5401884c90636 0x2e62a082270126)) (q (w 0x157431687c3137d 0x184405c8eb701db 0xc4264831b05fa 0x1afc2a082270126) (w 0x1b4a05cc093002a 0x17ec15481550112 0x8c027819d1afa 0x8842ad820b0af6))))) (q (q (q (q (w 0x7c42a080b90ae6 0x5449a85ff060e 0x7d417d847d090e 0x196c0f582f90642) (w 0xc6c17e86110aa6 0x26401880930992 0x542a08099021a 0x2660188093126a)) (q (w 0x24241758a77009d 0x24d4110855b0046 0x13417e8611002a 0x132418d82f90132) (w 0x150424380310126 0x264280804d0172 0x1324243831b05f2 0x24c01889350a82))) (q (q (w 0x3c3c0a380d0809b 0x152c69f8f1d1a16 0x5cc352895b0e72 0xdc447440999506) (w 0x396c32983bb0926 0x176c27f8c630e42 0x3c74685872b1e1e 0x219c2a586e507e2)) (q (w 0x1ce43528a2314b6 0x72a05cc19f12b6 0x13c3bc80890352 0x8842ad8023177e) (w 0x70475b80ed0c5a 0x1cc0cb813f0172 0x384666810d0132 0xc0c716831b051e)))) (q (q (q (w 0x184c30a861705fa 0x24d42ff804d0dda 0x89c0498307002a 0x17f42a081eb0062) (w 0x6f403d81948063 0x16cc24f85b8809b 0x2b40de8b028127 0xb1411a4099815e)) (q (w 0x544da40ad83fa 0x74c30a40b98e26 0x108426885150192 0xc4294848316b6) (w 0x153c2308e9881a3 0xcd440540ed8a96 0xc8c6f8810d8f32 0x4461f881108293))) (q (q (w 0x34720aacb8915b5 0x13120b9c2bd0586 0xd045184197982a 0x5f41ba8a18833b) (w 0x3c022819d1036 0x5cc6ae81970fda 0x19a40fd877c833b 0x5ce0ce81730ffa)) (q (w 0x1ff42ff83830cd1 0x73e70c8d2e8353 0xd220b9c1e902e5 0x17fc00a83ad0c3e) (w 0x38c45af8d530e1a 0x5ce0d48173034e 0x5ce0b982c70bfd 0x5ce0b986690ff9))))))) (q (q (q (q (q (q (w 0x6a61d683431a41 0x6a41bf83811a39 0x6720cbc2c7032e 0x1fb20cec17303d2) (w 0x65e0d38173032e 0x5643868d271461 0x6743ec886906be 0x25220b9c173032e)) (q (w 0xbec09a419781ae 0x39541c7419d8276 0x1f441b588a68353 0x7c6032845083d7) (w 0xf920fcc9b110e9 0x8c42c241fb807a 0x84610082148407 0x856142827d06b9))) (q (q (w 0xe6c2a681110a95 0x1a743798739073a 0x8861b586a512b6 0x3522113cac70059) (w 0x10644d582478062 0x2e0058246849f 0x3592123c0c91441 0x19243a442658ab6)) (q (w 0x26d42ad8ab304ca 0x45a135c2391356 0x134208bc36b1552 0x9d6018847d09e2) (w 0xf746c58ca910b5 0x266a13bc55b0062 0x8fc187427993c6 0x9fe5c3835684fb)))) (q (q (q (w 0x1afa142c3d51c8d 0xa2601a80371a62 0xa3e2a084831791 0x33b2148c33b1a45) (w 0x2fd440e42bb8ae6 0xaec459855b156e 0x34f445442bb8512 0x15b467842c18576)) (q (w 0xa245638065103a 0xb0445982bb1152 0x20740648cb28593 0x150414482c900c2) (w 0xb0415d88a90906 0xaee1bf835e8513 0xb062d98a110b71 0xb2663a8d8b07a5))) (q (q (w 0x140a122c5230489 0x86c40342d582a6 0x2edc4ae89668437 0xe6c15488ee85bb) (w 0xcec53842eb873e 0xa2c225819485ff 0x120c6d7407d80fa 0x3a4a145c65b1a9e)) (q (w 0xe4c3f643098726 0xce600a85de864b 0x28a184c3090f9a 0x14a219ec3651476) (w 0x14746a7828b00d2 0x1f8c192833d07c2 0x1f5c3f2862b15e2 0x1f8432f87cd0fce))))) (q (q (q (q (w 0xd84051428b8612 0x17bc2c1430986ca 0xc961048cd9054a 0xcfe30a848715e1) (w 0xcfc3a38ded0bbd 0xe466f433f8516 0x33641048cb08693 0x160c1188dd28697)) (q (w 0x101c119859c8463 0x121c4c784d68467 0x82c19043718cb6 0x18b457887dd199a) (w 0xdd619f828b0fca 0xcfc1458ccd15e1 0xcfc1b88af0867f 0x196c1ba87470a7e))) (q (q (w 0x177c14587d70fca 0x16d2145c7e51dfe 0xb64522433f938e 0xc1c77d827d06eb) (w 0x156c01189450552 0xb2c3188637000e 0x2d94714865c84fb 0xdd21c0c031046e)) (q (w 0x26d477d8381061e 0xd3c31b8007060e 0x8c13e82a90c62 0xdb4411427d8596) (w 0x26d40188ca2861f 0xdd61838637000e 0x259c188830d13a5 0xdd445d836d061e)))) (q (q (q (w 0x18c440588db02a6 0x2ac2186c3071df6 0xecc3de87e50bd2 0x6c40d6865f15ba) (w 0xc1c0d38a49041e 0xc34188c6311016 0x26ba1c7c27d0703 0xc1c524820f061e)) (q (w 0x18c445d880b02a6 0x8c0448efb06ea 0xc1c46d88e5071e 0x26d465c86311016) (w 0xc3e31b8007060e 0x15e44c38bfb0bed 0x1dbc26b848115f6 0x144428a855b0192))) (q (q (w 0x13da1bac0310906 0x135c1fc80fd0902 0xf8c2f68acd0b0a 0x120c70e83750e92) (w 0x24c418389b50062 0x18dc003855b0c62 0x6c40738b2686eb 0x18c426c84f10f7a)) (q (w 0x1d921c7c307136a 0xe3c26783d51d6e 0xc422d8d7d1492 0x202c0a98931136a) (w 0x1c2ad894511ca 0xdd446d86310c6e 0xe3e183827d061e 0xdd4663820f0619)))))) (q (q (q (q (q (w 0xe5e318827d061e 0x259c0d283111d05 0xc3c1ba88db02a6 0x18c4405830704fa) (w 0x378c1c08aaa834b 0x3840d286a51582 0xe3c1cb857909ae 0xd3c4da803111ca)) (q (w 0x1c2ad89450aa6 0xdd446d86310c6e 0x696183827d061e 0x9f418783750619) (w 0x254c2918a2a861b 0xc440118a4911ca 0x18c42ad89450aa6 0x11c413e837511b6))) (q (q (w 0x18dc00381a5060e 0x110a0d2c30d061e 0x292477d836d109a 0x13642d3865f1176) (w 0xb4241851d04fa 0xc1c4da8631034a 0x2ab2186c637000e 0x292445d81450442)) (q (w 0x15e45928cc70bbe 0x282c30a80e107ba 0x202c018830d0ede 0x9f442188cf125e) (w 0x69401684830a3a 0xc1c4da86311262 0x219a186c637000e 0x292407085df028a)))) (q (q (q (w 0x116c1fe8ad1164a 0x14744058031061a 0x24c40d2802d0906 0x1c18389b50c62) (w 0x3a7c592430d8c6e 0x83c0d6865f0fca 0x694016830d1492 0x18c4405893104fa)) (q (w 0x18dc0038307136a 0x1d220d2c307136e 0x2374485427d8116 0x32e406288e5061b) (w 0x8f417382190db2 0xd5c1aa839d0736 0x256c4fd8a5b0de6 0xc1c4a7892f0d4a))) (q (q (w 0x54405855d1176 0x120c18640c5928a 0x260c65a873308e2 0x239404480231a9a) (w 0x5440588bb0062 0x6840cf80e1128a 0x106440585fd018a 0x54c65c890a818b)) (q (w 0xc3600a820e847b 0x157411e8bb50189 0x31600a88bb1016 0x8f612b833f1c05) (w 0x169a187c3831871 0x6f419b43118552 0x14740208454866f 0x10628d85150816))))) (q (q (q (q (w 0x102c39c868d0a21 0x4fc0d0868312b6 0xcc4c840418082 0x27f462b433f8072) (w 0xe06564885686eb 0xe3e10282070a7d 0x299c1ae82811c81 0x29aa1cbc2070542)) (q (w 0x2faa1d7c015085a 0x288400a83af0202 0xf3c52e8a4a875f 0x96440e80cb040e) (w 0x32e00a8a21075e 0xec6a68d311495 0x81c00a8a210196 0x290a065c015109e))) (q (q (w 0xf3c5f543af802a 0x78c07b87768763 0xa421d9c01504c2 0x378a148c0150452) (w 0x22ac45381b5089e 0x19c0358e49044e 0x22c4448a6b046e 0x40466684970fe6)) (q (w 0x3a9c06588b51a9a 0xbec1488a2101c2 0x299c10382310aa6 0xaf41618d23075e) (w 0x2ea400a884f0596 0xec2065c0151176 0x81c06582a11b3e 0x1a065c015109e)))) (q (q (q (w 0x148451341b59a62 0x6ec3d742918a3e 0xbee65c80068377 0x2102068c2c901a1) (w 0x6ee0dd87a5002a 0x1a1d7cc97000d 0x29ec50d43b18c2a 0x6ac3c6873487b3)) (q (w 0x312c1ec88bb010a 0x22146c282a903fa 0x24c4535831d054e 0x5740b2806111ca) (w 0xc72042c80b00d2 0x254c1b28e0108ea 0x541ae830d1176 0x242c04289b70832))) (q (q (w 0x21609f816502ba 0x35343a48101049d 0x1d220d5c9b71356 0x6ac5358247092a) (w 0x3604391424f810a 0x193415385ef045a 0xc363a48baf0412 0x134430984a910bd)) (q (w 0xc3424380c906ba 0x36144da80310cba 0xd8c04281ab049e 0x26d2127c257010b) (w 0x352a186c015090a 0x3c00a830d1dfa 0x34b4776430d82c6 0x3cc07488850f7a)))))))) (q (q (q (q (q (q (q (w 0x258218ec93101c2 0x256c1af8a670de6 0xc740d181ab1366 0x3c2a088f9041e) (w 0x202c18688bb02c6 0x8e2186c24f00fe 0xc346a584850912 0xc36127800f02c6)) (q (w 0xc3413ec08d04f9 0x8e45eb8d84861b 0x1d6c1428a62863b 0x254c1ef8de31296) (w 0x73c1b2883f0aa6 0xa6c14e831d06be 0x24c404281ab046e 0x564045808d0822))) (q (q (w 0x202c4728e230fca 0x251403f830d1216 0x1a042c27d049e 0x21448d400b8016) (w 0x6ae6b283a2810b 0x13e02780cb1165 0x73e4548a170c72 0xaf4339424f8062)) (q (w 0xdb40ba427d8586 0xa160458b2a82eb 0x1a14dc1ad03dd 0x3654405429d949e) (w 0xc762418006861b 0x1a1d1c611000d 0x156c00343d98c26 0xf962fe862687bf)))) (q (q (q (w 0x123a1f8c5fd0ab1 0x11f400343f98bfa 0x103e2448006880f 0x290a211c487000d) (w 0x2b1c00344258bfa 0x10c62fe855e885b 0x1a225cae7000d 0x2fc4003444d94ba)) (q (w 0x117e4b98006889f 0x1a231c7eb000d 0x282c00340c38186 0x11de2fe848c88eb) (w 0x1a23ecc21000d 0x30fc00344839846 0x12265e68006890f 0x1a246cd29000d))) (q (q (w 0x17b4003448f9326 0x12963078006893f 0x1a25ac8fb000d 0x303c00344bf9c92) (w 0x100e20180068987 0x1a1fec3fd000d 0x16c400344c79cd6 0x13365fa80068993)) (q (w 0x1a269cce5000d 0x364400344f79896 0x144675180068a03 0x106211cc5fd0471) (w 0x17f45d844198bfa 0x14ee2fe87528a4f 0x1a29ecc4d000d 0x1c4400345599bda))))) (q (q (q (q (w 0xa6614c80068ab7 0x1a2afcdbb000d 0xb400345699aca 0x12062408006805b) (w 0x1a294c529000d 0x2024003456f99a2 0xc5618a80068aeb 0x1a2bccd33000d)) (q (w 0x17f473d43c38786 0xeae1d580068af7 0x1a25dc4bb000d 0xc40034227844e) (w 0x160e70c80068063 0x1a2c6c5af000d 0x994003427784ee 0xdc61b8800684cb))) (q (q (w 0x1a164c2c9000d 0x341400342898512 0x31606280068b23 0x1a2cdc76f000d) (w 0xefc003427584ea 0xa3e1478006877f 0x1a2d2ccfd000d 0x6ac00340d181a2)) (q (w 0x1e12780068357 0x93e20c80311355 0x352a2d3c9a11139 0xaf400845a9863a) (w 0x19c5aa45ad8586 0x16c623888dc8b5f 0x5be063816f0329 0x1fba2d9c4651645)))) (q (q (q (w 0xf1c46945b5835a 0x171609580aa8b87 0x138676d84e11629 0x16d63e485b510ed) (w 0x12b61e684ad0809 0x21ec09e89751369 0x9bc43645cf834e 0x3642eccdb10ba7)) (q (w 0x2c403d85cf0bbb 0x173e2da81a70156 0x69c0c483ad0ba5 0x25d436245e18b6a) (w 0x69c43d85e1027a 0x36c2050c0a10892 0x256405385d30712 0x16d40d3887b027a))) (q (q (w 0x173c05080a90bba 0x21fa053c5b5034e 0x121c43a8471048a 0x339c2cc852909ae) (w 0x4ec1ff846f184e 0xd401b8033046a 0x116c03f888710f6 0x16d464a887110ee)) (q (w 0x69c137886d075a 0x21fc27b89b6806b 0x148c0a985c10c56 0x18c032851710ea) (w 0x21ac4428035102a 0x27b41b2818b02fe 0x1fbc137886d075a 0x35c6be88711102)))))) (q (q (q (q (q (w 0x29c04d888701b6 0x21ec0d385b510ee 0x3240198814806b 0x50c099809b80c2) (w 0x69c43d80a1006a 0x26d201ac0a70b6a 0xcc2da881502fa 0x28605381a70266)) (q (w 0x4240c88ce7044d 0x3c039806500c2 0x69c09980330142 0x2ca019c0a70b6a) (w 0xcc01a81a70bc2 0x16d401980d90bb2 0x325410f81988067 0x21ec1a183451b62))) (q (q (w 0x4b409385b5034e 0x16d42e98ae500f2 0x2b942e940358066 0x28601985b500f2) (w 0x63a053c2810719 0x36c464a80a90136 0x16d40d38343068a 0xcc05085d3023a)) (q (w 0x2a439189b48137 0x674137886d1b62 0xd40d3809b0142 0xf4c4e489b4846b) (w 0x2054031806100fa 0x325405980a9046a 0x21b41a28ae51b62 0x67406d80d704de)))) (q (q (q (w 0xd4050809b026a 0x16d40d3887b0066 0x2054031807c8067 0x63c06d80d707a6) (w 0xd62da81a710f6 0xd403ecc950ba5 0xe242e940358b6a 0xd463780d90f3a)) (q (w 0x13444da40358b6a 0x33464a83ad0262 0x9bc40a886d0192 0x16d40d3803500c2) (w 0x2540228043008e 0x16d201ac0330122 0x1f6019804500fa 0x2854048c62b0059))) (q (q (w 0x46c1d6809d031e 0x9bc43680430246 0x2c9403e81a7110a 0xcc023887b0b6a) (w 0xf4c25583d8812b 0x2b9416680af088a 0x13d204dc1a710f6 0x141c04d87b5095a)) (q (w 0x69c2da818f10f6 0x1f401a8ce7005a 0x16d4592826f10da 0x254019804710f6) (w 0x1e45728404806b 0x69c43d803500f6 0x254137886d0b6a 0x4a46d883ac806b))))) (q (q (q (q (w 0x2562da81a701b2 0x1e404e8ae50759 0x21b404a80350332 0x69c019807d04de) (w 0x10442e840338b6a 0x17a463740358b7a 0x16d40d38769143a 0x174c03ec0330cb6)) (q (w 0x1e82019c0330056 0x62019c0331916 0x2eda04ac86d0656 0x26e019886d0656) (w 0x2864da8ce70059 0x2ca09ac1a519c5 0x420cec2d100f2 0x333a11ac343068a))) (q (q (w 0xf7c57d424587ee 0x135c1f189b684df 0x26da168c31d0062 0xb4401d8acd036a) (w 0x9ba1c6c031063a 0x3f41c6855d0b86 0xc7417d849f05a2 0x2a84425426f8062)) (q (w 0x12ec41a807f189e 0x12a41e9841b10e2 0x166c1ec83d507ee 0x144406487ef09ae) (w 0x4fc034826f102a 0xcc29485150816 0x9be18e803110f6 0x110c168c61707b1)))) (q (q (q (w 0x221c019886b06e6 0x212c708855c871b 0xf541f78c4f07c6 0x219c5fe88710066) (w 0x5940e987ef159a 0x89c09f838d0906 0xc45928c1b0f92 0x119428e82fb063a)) (q (w 0x21c443d826f10ee 0x21fa1fbc03309b2 0x221c58089b707be 0x2a2417d88810aa6) (w 0x21c443b8db70e72 0xffe440803309b2 0x89c09f88670fdd 0x386c07083ff0816))) (q (q (w 0x220423283f7078e 0x147418e80310066 0x21c443d826f10ee 0x14dc1c687c887ef) (w 0x1fbc0cf80e11c36 0x1ab418e8031027e 0x21ec43b854b0e8a 0x9bc28e84d90066)) (q (w 0x1c1404d8886871b 0xe342018af312ea 0x256418e803110d6 0x21dc2a587450dfa) (w 0x147426c803310f6 0x25204dc3f704de 0x67c0d180510e0a 0x131c4ba80e10f42))))))) (q (q (q (q (q (q (w 0x21e4284843f0806 0x1bf44ac886f1026 0x152c3a286950d5a 0x1364019887b10ee) (w 0xfdc3f7826f0a3a 0x313c715884a812b 0x74c0d0828f159a 0x89c2418b83027e)) (q (w 0xfdc04d87ef012a 0x1ab417d831d0062 0xcc43b854b0e8a 0x256137851d09b2) (w 0x26e17d83df136d 0x1e4c3568b190fdd 0x38428e80330cae 0x1f241b980310b36))) (q (q (w 0x15741ee8887164a 0x21ec04a847505f6 0xc7443582d104de 0xa9c425426f8136) (w 0x12fc2058065134a 0x12443f788151706 0x26c2ae857f04de 0x127c17d831d0066)) (q (w 0x166c070847507aa 0x2564388031012a 0x22f204dceb71235 0xe8a137c0a31596) (w 0xb462b8856b1dc6 0x6421b9c9c5105d 0x1f1202fc05f00d2 0x2c2c514438d837a)))) (q (q (q (w 0x9bc051888887ef 0x9be4b488ba8147 0x13fa1ffc1bf0321 0x1fb2202ca830352) (w 0x298202fc1a700be 0xb1c6cf80a9044a 0x93411a805d037e 0x16440c7424d85a2)) (q (w 0x18a406d81bf07fe 0x221a1ffc3d90712 0x21dc43a886b1756 0x5aa21fc7ef0066) (w 0x2a422282d30e1e 0x18403b8be50156 0x6fc168815d02be 0xc4a237c2d112ea))) (q (q (w 0xe241c5801105a6 0x1dc237818f0286 0x47c093812512ea 0x2408281bf0212) (w 0x41203bc2d1002a 0x47e00a8009008a 0xb2093c2d11bb1 0x49c328414387f2)) (q (w 0x2408281bf023e 0x2b7c11a411f802a 0x4140df811f027a 0xb4403b80150012) (w 0x2f942628010823f 0x41408f80d9023a 0x4f616880150012 0x29d477d8eb70cf1))))) (q (q (q (q (w 0x3a045248a1311b6 0xd941ff84710c62 0x339c00a8383087e 0x2a1c22d80150b6e) (w 0x145c1c582d30626 0xfec54880a900ca 0x49c0c5818905a6 0x47c08e811b027a)) (q (w 0x2408281bf01c2 0x8d42b0411f802a 0x6fc1c5812702fe 0x12ac1f2413d85a2) (w 0x440b5802d060a 0x2ac16683a90236 0x16c03081bf015e 0x57c0ae813d098a))) (q (q (w 0x4240828077023e 0x42616880150012 0x2f940528db30021 0x29616881bf075a) (w 0x42405281231995 0x131402d8061037e 0x41403b811f027a 0x5aa052c0150012)) (q (w 0x57c0df811d0142 0x1dc08f813d02ba 0x28600a8009020a 0x4f405080a5160d) (w 0x240828077023e 0xd144f44077802a 0x2982050c65f037e 0x63a052c2d105b2)))) (q (q (q (w 0x8d41678075161e 0x49c052811d0246 0x4140df80770142 0x1d616880150012) (w 0x5440a86310e91 0xf4a03bc07501fa 0xb444c340a185a2 0x4261688974814b)) (q (w 0x4a08fc2d1134d 0xb44008401385a2 0x36168800c8023 0x2c92091c2d112b1) (w 0xb44243412785a2 0x62e1688c00827b 0x37a2167c2d11959 0xb4470d42d985a2))) (q (q (w 0xf4e16884c68627 0x392a1f2c2d11d75 0xb4460843fb85a2 0x11be168855e87ff) (w 0x15ba131c2d104c5 0xb44253447585a2 0x121e1688d7c8907 0x23b210fc2d1043d)) (q (w 0xb44380449185a2 0xfa616883e8894f 0x1022254c2d10aa1 0xb44164440985a2) (w 0x34616880d08593 0x16b213ec2d104f9 0xb4411a44ad85a2 0xb4641e839a846b)))))) (q (q (q (q (q (w 0x1fd2263c631119d 0x56c0c944f59cda 0xee416a4507824e 0x12ac06842d58776) (w 0x113c38384a50142 0x6cc3fa40d187be 0xeec1dc8412889f 0x12964ab88c48827)) (q (w 0x2344580875b0e3a 0x1c6c25244ab9192 0x14261ef82fa894b 0x2304288c62f119d) (w 0xedc1dc84aa8aa3 0x13da255c3bd1196 0x133437884bf0842 0x231c40784ab07be))) (q (q (w 0x131c43788cf0c5a 0x22fc2a8831d0062 0x154663c88508957 0x4fc03088350112) (w 0x6cc25583b9076e 0x21bc00a88a50fea 0x15422afc8c5098e 0x10b40708065134a)) (q (w 0x1fd40d9855f07a6 0x5445283b9076e 0x12ac46284c710de 0x233a2a8c8bf097e) (w 0x3442afc8c70c5a 0x157417d45618956 0xc74263886f101e 0x31fa2b5c5610062)))) (q (q (q (w 0xdc426b8bfb087a 0x404266856d084e 0x14a42b0856b0de2 0xc425584c710de) (w 0x21722b0c551063a 0xdc444587cf0622 0x15b40b1815b09b2 0x229423e810108de)) (q (w 0x2314263886f002a 0xc4628e80310956 0x21bc3788acd06dd 0x154418e8031098e) (w 0x3a2a188c5610622 0x321c6fd44ab8b9a 0x2302255c4ab0b72 0x233c18885518c5e))) (q (q (w 0x158616282a48623 0x23141b281b3194d 0x23443788a3b0fea 0x2294018847d173a) (w 0x233c18888c3002a 0x233c2a884c710de 0x154629188c488fb 0x230c291844f07c1)) (q (w 0x54452836d0622 0x234446284c710de 0x113e467847d1116 0xf7c22684c10a01) (w 0x113c18884c710de 0xee42a8876c889f 0x230c46883bb077a 0x11f622788c90622))))) (q (q (q (q (w 0x390424644c1846e 0x27d420988c48aa3 0x154444589c10de6 0xa8419182a9057e) (w 0x54452820714ce 0xc4446184c710de 0x13d41e142bf91a2 0x1c6c31788c10062)) (q (w 0xd8c09f85030e62 0x214423e823f1116 0xedc46784c1057e 0x131c43783bb0772) (w 0x113c46483111186 0xf7c46442bf8abe 0x26243168b01118e 0x140409f85030e62))) (q (q (w 0xeec1de83b90756 0x131c43782bf1196 0xc4446188d1119e 0x231c0c38a6a8777) (w 0x269431688510116 0x1e9c37887f5035e 0x38407f81030202 0x230401883c30776)) (q (w 0x22941dc83b70a22 0x233c263886f002a 0xb5425287308777 0xc4446183b9076e) (w 0x232c45f83bb1116 0x373215fc7f5057e 0x18ac46742d586d6 0x1a840d142bf857e)))) (q (q (q (w 0xc4637e86ad073e 0x13a003c637000d 0x1c018886d0c66 0x5440d04007839e) (w 0x38c704404f8106 0x7f42b040e3857e 0xfb402b8eb0839f 0xfbc58b80bb004e)) (q (w 0x11940448db908d2 0xc42a14057857e 0x2e241148b52876f 0x156a006c00d092a) (w 0xe1c006815d02b2 0xd740bd8181070a 0x5ee4b581a0801b 0x11ec1ff841b0141))) (q (q (w 0x2e74407820b048a 0xee623d80a08303 0x67a10ec21d0f31 0xb2466d43bb95f2) (w 0x152a1dec0310142 0x1dac64243ed8136 0x1cf21f7ca4911b6 0x30c20583ef034e)) (q (w 0x11c418e813d0b96 0x6d426b820b005e 0x336413b84d90592 0xc4004886307c6) (w 0x108c226400987be 0x123c0f4820c805f 0x101c1de8ceb04b2 0xbc1d383df0762))))))))) (q (q (q (q (q (q (q (q (w 0x101c268420d8012 0x9de01882c9077a 0x83613b85cb0419 0x24921dec3df091d) (w 0x25540448297133e 0xc0c4ea85af0146 0xe8c0fa861710be 0x36941de81e91ba6)) (q (w 0x8c2e5820d002a 0x96c061805d044e 0x744033806b04b2 0x8dc1e68009005e) (w 0xbec1ef827719d6 0xe842a7402f87be 0x3b741fd405d8e3e 0x22401183631c3e))) (q (q (w 0x13344ee420d80fe 0xf8c0da427785f6 0x29d2004c0090072 0x86c45b40399622) (w 0xf7c0348cd6836b 0x1d0a10dc25b09ee 0x992181c16302ca 0x315a1d0c8b10866)) (q (w 0xd5c3748675045e 0x201c09f82651e26 0x58c2d387e1113a 0x8c0ad88b70372) (w 0xe842ae41b98866 0xe8649c8633099a 0x29d21dec01514e9 0x3241de81b91442)))) (q (q (q (w 0x15045cc41b98742 0xfbe1ef84268743 0x103c2668af30a36 0xb3a209c1b9001e) (w 0x18d447a84850cfa 0x3c44083a10826 0x2bcc1f742cf8372 0x103c2a082fb085a)) (q (w 0xb3c31e863711ea 0x11ba167c1b9001e 0x6e46778cf90e2a 0xe6c10c80c08373) (w 0x30637e8677073a 0x16a20dcc2cf0371 0x3e418942cf8a82 0xe8621180ce8627))) (q (q (w 0x19b211dc2bf0475 0xafc33743ef857e 0xf1615f83c4881f 0x289a209c2bf0e11) (w 0xafc3854427857e 0x11a615f86b4889f 0x199a23ec2bf0cc5 0xafc17a44a5857e)) (q (w 0x130615f8c5885eb 0x1552263c2bf0aad 0xafc74c44f5857e 0x105e15f84168a03) (w 0x84a281c2bf15d5 0xafc21c4213857e 0x144615f89948873 0x8221ac2bf0869))))) (q (q (q (q (w 0xafc42b4021857e 0x6615f80188aa3 0x13722aac2bf0e51 0xafc08844dd857e) (w 0x3b615f80ec8223 0x281a110c2bf0441 0xafc1484557857e 0xafe15f83808523)) (q (w 0x8dc006c00d06c5 0x38424b8bbd0722 0x5540fa81e903ce 0xc8c5c4831916ce) (w 0x22dc0d781710046 0x233476c4155802a 0xe060708103092e 0xe041cd8be70755))) (q (q (w 0x2744028819e8abf 0x1bf435686950032 0x1ee42a58aa70e8a 0x40c07e851d1102) (w 0x249c1e9851501c2 0x136418e80311076 0x253200cc1b3093e 0x5843f0832905de)) (q (w 0x245c1de88b70032 0x2b341b7849f09b2 0x664038031063a 0xc0c3a184bf06c5) (w 0x22c200cc1b90032 0x334c40340398072 0x227c4a0822f133a 0xeac0178023027e)))) (q (q (q (w 0xe453a88b102e2 0x245c00c890711c2 0x1ada00cc3bd036a 0x55419a86b30ae6) (w 0x157c10c82ab065a 0x8bc1b281af13b2 0x125c01187b9100e 0xc1c0b8810301fe)) (q (w 0x6407088e114ea 0x20ec49383bd116e 0xd3c05c40198962 0x14601885748073) (w 0x166a0aac3b50171 0x3c03a41718a82 0x4d6183813480eb 0x34ea0d7c10106e1))) (q (q (w 0x6c427041438286 0x8be00a84de8373 0x12ea01cc1070071 0xd4414941078a82) (w 0x18dc4364303873a 0xd462a088308653 0x254a1b7c31d0a29 0x353477d43718c56)) (q (w 0x11c418e866a876b 0x27342878834877b 0x22f41c088308977 0x41c48644df802a) (w 0x163c3f388311c46 0x137c19083ab0416 0x18b449f83df128e 0x224191848d12a6)))))) (q (q (q (q (q (w 0x137e32d88a30786 0x1a451c84f70dd5 0x254c500853f02ca 0x296c1b1800d085e) (w 0x3b645de86a5046e 0xc645c480e103ea 0xf0c04484df0636 0x1a648e865b1146)) (q (w 0x197226fc0150a31 0x7b60f381ed1106 0x1a40f680ff1061 0x92c1cb41ed8046) (w 0x157400a877703da 0x7b6451880d091a 0x95410383cf1061 0xf0a270c55d072e))) (q (q (w 0x88c01883210702 0x1dfc17c88491062 0x20340f684e10046 0x12341918015117a) (w 0xf7c54a40319146 0xd441db41ed891a 0xc60f680308703 0x8c03483810cb9)) (q (w 0x2e2455a4069869e 0x273447b83b083db 0xe7415486050aba 0x256c4868a5b0de6) (w 0x67c34d80610d4a 0xd8c217813f1402 0x299c070831506ca 0x22f45c4831b03da)))) (q (q (q (w 0xd3c0188069002a 0x2032018c80d11ce 0x38aa018c03109be 0x10541214069811a) (w 0x90e1ef848c811b 0xc5640681b31179 0x24a1c0c62b041d 0x119402044159bf6)) (q (w 0x148c4f789ac885f 0x150471983b689bf 0x2b6056802289c3 0x36dc17683f300a5) (w 0x1bcc39c839d073e 0x81c12c83ce80a7 0xb2c01142599412 0x150429383b687e7))) (q (q (w 0x157e0a6847c8a33 0x10ee6ef82d70875 0x15862a08371076d 0x148c2b0456b96ae) (w 0x11ce04384728ac3 0xd8a2b6c147194a 0x4fc4508607185a 0x10446bd86cf190a)) (q (w 0x22822b7c62b128a 0x15c609f815317b2 0x10ea239c4730341 0x15bc17884730ae2) (w 0x210c2b0856d0fca 0x18ac28c84e10cb6 0x540038541076e 0x150421983b685e3))))) (q (q (q (q (w 0x2a2420c82f10877 0x1d1439c86ad13ea 0xedc22d84610ad6 0x8a178c5190a82) (w 0x15ae07085619442 0x1ab458b819f0112 0xf022b7c54f0e8a 0x251460284150b2e)) (q (w 0x11546a383d50816 0x15c4450820d08ae 0x13840a9813f0a32 0x15041db862b0832) (w 0x8342b7824e841b 0x1ce452a851909c2 0x51c3f243c18a9e 0x146420c862b0ade))) (q (q (w 0xf042a083b709c2 0x15ba178c2f10876 0x80a1e0c465028e 0x30141f2831b0402) (w 0xf544a288a117b2 0x115c6a380e10816 0xedc31581a31912 0x1ce452a84650a82)) (q (w 0x14646db87450d5a 0x80e2708153027e 0x81c152857104f9 0x80c03f80890046) (w 0xedc31584e10ade 0x1f9428c84650a82 0xedc270862b0782 0xbc412785190a82)))) (q (q (q (w 0x1bbc0eb837c8407 0x148c2908551057e 0x1bfc21341d781ca 0x115c22a83db081a) (w 0x75c2a6873914aa 0x43c1cf839b056a 0x13c4d681a301ca 0x13ac27386fd0d5a)) (q (w 0x2ca20ebc46512e2 0xadc15a85930872 0x1794139805284fb 0x1bcc13e839d0bce) (w 0x6841ed895b000a 0x148c27d86ff0e9e 0x1c842a6842708d2 0x1dc422b84551a8e))) (q (q (w 0x139c0eb871f0e8a 0x1792002c46509d6 0x1c7c3b884530872 0x43c4b3837c83af) (w 0x1ab41ce839f065a 0x67a087c1d70dfa 0x164c0a685e70d46 0x7540ec80e3081e)) (q (w 0x1bbc3a783db021e 0xa442a884690dfe 0x139c29185250a42 0x21c041846509d6) (w 0x210c3a6410f800a 0xe741cf832d0662 0x1d1439f86fd14fe 0x1194275810f0a9a))))))) (q (q (q (q (q (q (w 0xa941038418821f 0x224011810f0552 0x18ac319800500fe 0x43e1918a66800b) (w 0x81c15282a9073e 0x67c4ad86f3127e 0x2240418023057e 0x756290852300fe)) (q (w 0x7560ea881f08ad 0xf6c0ea81510abd 0x75627582910dfe 0x75e14a899702f5) (w 0xedc2c3825907e1 0x31ac12441d98a82 0x8c155829718da 0x24fc0eb82a903b2))) (q (q (w 0x351c1ea802909f6 0x1c6c379845708aa 0x68c354895b0da2 0x754000808701ca) (w 0x146400a80070c66 0x12c42a083b709c2 0xa4436184130a46 0x80c27384eb0a42)) (q (w 0x1f92014c523108e 0x11cc2b6843b041a 0x80c00284eb0c56 0x138428c8015000e) (w 0x1ab42588541076e 0x1ce44fa8a550e8a 0x18ac42180290a9a 0x67a014c541076e)))) (q (q (q (w 0x3c2a0eac04f01c6 0x13fc6bd8601086a 0x7543528a5b1446 0xa42a2845d0aa2) (w 0x12c400a8007000a 0x146410184e709d6 0x7562a083b709c2 0x9241cf82970571)) (q (w 0x75e0ee81db065a 0x20f40ef8c5113b1 0x288c4ad86f318be 0x44a0ecc1a30d4a) (w 0x3540ec8331007e 0x1a94511868718be 0x256c37986a70d26 0x10440eb403f8346))) (q (q (w 0x44c00e801b08b2 0xe6c136837d05e6 0x31b44c6401b873e 0x9a4149898c803b) (w 0xcc40ef801d073a 0xfc00d8323065a 0x1a4c368871b0de6 0x68c35386a912b6)) (q (w 0x51c071840f010e 0x7540a98151029a 0x5400380050832 0x12c42a083b709c2) (w 0x13ac27384130a8a 0x154437786d70d8e 0x80c28c802908ba 0x15041db862b1086))))) (q (q (q (q (w 0x242c2a083b719ce 0x24bc2a083b70c56 0x162a083b70c56 0x1e45581531111) (w 0xedc2f5804b049d 0x1a2a002c0050a82 0x259c043801b894a 0x339a014c04f135a)) (q (w 0x162a083b7000a 0x142a08b4f076d 0xfe31b8032800b 0x148c18a404b802a) (w 0x5431b807c81ab 0x18c4107407d8056 0xedc03e83808227 0x339a03ec0050a82))) (q (q (w 0x15041db8147802a 0x1603e80050bfe 0x5401981b1145d 0xbf41ec407d8376) (w 0x1f40028902829b 0x5461ef8b9a80fb 0x6c607e807503c1 0x22842a483af0e75)) (q (w 0x202c75b89531216 0x62c31b86311236 0x13cc084845b087a 0x37c0c4833709b2) (w 0x6c4099817f0276 0xd140c2836502fa 0x1416984c5008a 0x69c00a803300fa)))) (q (q (q (w 0x1ec4e4816c81bf 0x2a405882350952 0x36c094811d180e 0x4761d6800502d6) (w 0x4ce1c4838b1091 0x78c0cc812d0e45 0xbea0b6c00500f2 0xcc0bfcdfb0c6e)) (q (w 0xe2c0bf4185802a 0x37c00a80330712 0x5fc74d83ac82ff 0x5b20c4c07d034e) (w 0x10c1e58c07024e 0x2ca0c5c00503c6 0x63c09381291392 0x62c03a815f032a))) (q (q (w 0x1f4002818900f2 0x4a60d3817f075a 0x35c28384f31aed 0x1f40bf812901f2) (w 0x4c42684129834e 0x5bc3ce821f019a 0x3e406b801300f2 0x50a009c005001e)) (q (w 0x5ac00284d10946 0x4c40918cfa82df 0x4c60b5816f0212 0x123c4af849b1bf5) (w 0x13441fc8143023a 0x1409880db025a 0x4761d683430026 0xeb41a1801300ee)))))) (q (q (q (q (q (w 0x4a406f81a700fa 0x318c30b83a28027 0x27d433b878905c2 0x54c6fd8e450e6a) (w 0xe2c74b40779a2e 0x5401980130712 0xfec1ae401381be 0x10c29d8c068253)) (q (w 0x141ae825103a2 0xb40b6412d8706 0x4b40f18043180e 0x62c1c1825d08ce) (w 0x4a403c825d032e 0x4c23383830686 0x4e06f81a700fa 0x4a600a8e970065))) (q (q (w 0xb2096c0fd1691 0x31c098c3050af6 0x4dc023809d0a0e 0x27606c80f902fa) (w 0x63c0cc815f0261 0x79403a8073026e 0xd0c06c812d013a 0x37c0d3807d0252)) (q (w 0xec203ac013059a 0x148c025807708e2 0x37ec73181851772 0xe0c1c48da30266) (w 0x4c166807506ca 0x4e00a803301be 0x12e00281ad1205 0x28bc02580130671)))) (q (q (q (w 0x282009c0150066 0x10741ff404b87ba 0x1de084817080eb 0x123a03ec42307b1) (w 0x15741d8409d83a6 0x37e4888912818f 0xa941538229094d 0x37c316820e8253)) (q (w 0x4c63188032825b 0x83c31680df1622 0x56c28941338026 0xdca0a1c005090a) (w 0x4cc00281431ac2 0x89a0a1c0130fda 0x4cc1b9815f0702 0x5b60a180130fda))) (q (q (w 0x35c09381091255 0x50c29b816d01f2 0x50e00987ed0bfe 0x29a0b6c3151239) (w 0x1cc1c6819501b2 0x5bc28284ce82df 0x11c05580a907ea 0x10744bc81090142)) (q (w 0x69c002807300ca 0x2a600987ed0bfe 0xdcc06b8485019d 0x1fb42ff81330152) (w 0x56c1b940a98026 0x1fb40a180a902be 0x13f2054c1330026 0x1c6452d88dd1346))))) (q (q (q (q (w 0xfe2067c4530822 0xf3422284490e2e 0x3aac1c0802e8287 0x3b3c311845b019e) (w 0xf9c1ea88f10152 0x17fc07f83f50266 0x2eea067c4710026 0xdb40da85bd0caa)) (q (w 0x288c3b3820f02da 0x116c229871914aa 0x23c40548ecf0c46 0x1344278848707aa) (w 0x17fc07f8005019e 0x18ac01740cf8026 0x3fc10780cf1d56 0x4cc1f380130bfe))) (q (q (w 0x4c08940cf87ea 0x50c06683f88227 0x4c0678b1e8287 0x56e00284d6819f) (w 0x268c0a98ab90ac1 0x3aac20885bd0cf2 0x5b42388ecf005e 0x37c08980330026)) (q (w 0x5b41b681b50c5a 0x56c0a18013041e 0x13c424387ed034e 0x44e00985ff0212) (w 0x2a408980ff0261 0x83c06788f10c46 0x133a089c0130bfe 0x107a0a1c005080e)))) (q (q (q (w 0xa74755417d800a 0x17fc0be8b1e82ff 0x33e06780130226 0x11140c880cd09a1) (w 0x24dc495809f0142 0x35c07c81a7000a 0x3aac06a8764813f 0xf9c212826501ab)) (q (w 0x188c22d813307aa 0x2a445688f11d9e 0x64427980cf0fe6 0x69c08484490246) (w 0x4c3f685ff01ae 0x11240c880cd09ae 0x35c04f81090246 0x17fc0d3800501f2))) (q (q (w 0x109204fc0130fda 0x5fc06f41138026 0x8c687862d111e 0x19c50682a9095a) (w 0x275406c812b12be 0x188c2ff81a702d6 0x1fb403988f11d9e 0x291411f80ca82ff)) (q (w 0x29f439a867706ae 0x26da09ec13d1d56 0x2e0452241858dba 0xd940c2813d08e2) (w 0x116c002811302fe 0x1fcc05480070c46 0x27c1b980cf090e 0x83c09184f30266)))))))) (q (q (q (q (q (q (w 0x4c2ff8109088e 0x32c33b8a8a827b 0x3aac2298a450e3e 0x188c0bf80c306ca) (w 0x1fcc00388f11d9e 0xf541f38425041e 0x4240918447027a 0x17fc22d84f3014a)) (q (w 0x27c1b980cf0152 0xca2052c0130266 0x141fc84d101fe 0x352091c0130152) (w 0x10f422381230186 0xf541fa83e70142 0x3b3c31185ff08b6 0x1fcc05488ad11e2))) (q (q (w 0x4c099809f019e 0x33c522409f814a 0x29400985ff02fa 0x3fc522409f813e) (w 0x33c04f811304ea 0x4b204fc0130bfe 0x257c0b740a58026 0x2ba061c0b30156)) (q (w 0x5ac1c680a712be 0x1cc06140cf80e6 0x4c1c0802c8187 0x13cc49540d58152) (w 0x8c12381308227 0x104422885bb1572 0x3c1328eab0852 0x18ac4788ecf027e)))) (q (q (q (w 0x6641b28623041e 0x28406a807b0322 0x2a400981a70226 0x29423f80f9013e) (w 0x4c3f680d7000a 0x5ac17c80ce801f 0x13441fc80db026e 0x2a40d3800501fe)) (q (w 0x3c1b987ed013e 0xfc06a80130266 0x30e08d80c2807f 0xfca067c4af0285) (w 0x16ec1eb80f99572 0x4dc06780a108a2 0x44208830105f2 0x11402382811d56))) (q (q (w 0xd9405580af09ee 0x5ac09f895f00ce 0x27c0d3819100be 0x23c40548ecf0c46) (w 0x3c1b98073014a 0x35400987ed0266 0x69c061403f807e 0x3c1b980a9013e)) (q (w 0x1fb401f80d50266 0x8a409d40678026 0x2ba061c0450166 0x44053828703e2) (w 0x13541ee80a10186 0x1404f81a700ce 0x3c1b98073014a 0x36c06c80d50266))))) (q (q (q (q (w 0x19e00987ed007e 0x44050828308d9 0x2ac0578045008e 0x36c03389d512be) (w 0x1cc06a803f01b2 0x4c0d387ed06e6 0x3c04f80a90266 0x6644af85c4807f)) (q (w 0x2443f681a713aa 0x1cc10780a9013e 0x1fb4099800f06e6 0x14e2033c013007e) (w 0xe5475585bb0552 0x18ac01684f708a2 0x22c4af88f10046 0x27c03f806500c6))) (q (q (w 0x2a47678623014a 0x83c27884f30142 0x4cc007837300e6 0x22e009803f0fda) (w 0x10442dd80f90ba9 0x17c755813f08a2 0x3b3c016802f071a 0x4c47887ed00e6)) (q (w 0x49409582810c56 0xd9404580ab015e 0x284107807300ce 0x13cc3f6862306e6) (w 0x69c007803f09e2 0x27c05481330026 0x3e00985ff014a 0x11c1fe80650731)))) (q (q (q (w 0x2bcc189812706e6 0x58418e836f085a 0x17fc09981a7000a 0xfe00780130fda) (w 0xe8202fc02d0329 0x4cc1b9815901ae 0x4c3f685ff001e 0x19c0ae8b2c80cf)) (q (w 0x22e00780130fda 0x18ec20483dd01bd 0x114411681090142 0x3401981a70166) (w 0x4402289f101b6 0xb44ea8387070a 0x19c039815d007e 0x4c2ff800f0fda))) (q (q (w 0x288c3a088ac8123 0x351c01a87190566 0x6d42ea809108b6 0x8c0458eab1d9e) (w 0xd94478807f050a 0xb44ea816d070e 0x1cc0ae803f00da 0x4c3f6800f00ce)) (q (w 0x121c16b80b2806b 0x36c0088045006a 0x27544f88387070a 0xfc2ff81a7005a) (w 0x19c039800f02ba 0x63a01ac0130fda 0x5b2036c0d9070a 0x2241b289a30eaa)))))) (q (q (w 0xb420889eb13aa 0xb5c22d81b511e2 0x11454880ab0552 0x95403180230022) (w 0xfc767823704a2 0x1cc036808b1d56 0x17fc3f6806702ba 0x2460d3800f0026)) (q (w 0x116022825f0155 0x114008838700bd 0x1b4048803500ca 0x19c0ae80730116) (w 0x17fc00781a7007e 0xe02007c0130fda 0xb6a007c00f0026 0x11868a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,4036862325767564787853464871448049601174822926),(2,1827031),(3,8043645209524696244251),(4,1058472920454586482),(5,1035946121862733938),(6,842273747042017394),(7,1761313),(8,140750441750681),(10,1581239),(11,17248731222),(12,1080982120619196528),(13,212942008510136900825406062598),(14,8194665463790764357961313002332194),(16,8782530966035846037480816169443342),(17,1425454),(20,389298149470488493894053819065873750753298),(21,14966702233),(22,121510666362994),(23,1058472920454709362),(24,102816619135090),(25,12214255649),(28,1035947775424421920),(30,13356163207),(32,4503237213220062389126429973667854),(36,53198934889711962890010758),(37,1040449725651321031),(38,8117490733720444027033),(39,10551947481160811274251),(40,1017936123883069554),(41,4594116865210905763658227894359473756846702624),(42,67103500542408130997485714),(43,153825078034754829045910159355506726273055),(46,1069686582993754852333218693134),(52,132502896558215),(55,18136064199188913963900942),(58,67103463585864089290883211),(59,8080642290365123182706),(62,134154848198770),(66,102816082419832),(70,13355924648407215857675),(73,1058470170803470504),(74,986406528108871734),(76,62871485216827957417459852),(77,14630715485),(78,810728206537638002),(80,14228750536),(81,105565599793213),(86,72846340961464289342849070),(91,1072111387911702669827462397966),(92,14362820694),(96,71946777714161043026866710741162213408),(98,579425459553109986235600298016),(99,128658297208946),(101,127005874454574),(104,8892389116448727556210),(110,7084112724291507142688),(113,15089589791725851959306),(118,1010265462141132823407404638240),(120,96768164479022),(131,8634062633023172690034),(132,119311441690777),(134,83567246254110),(135,127005875363897),(136,3166841946426044148029137236295895989476368410),(139,19647221536763092773609498),(140,100617461899414),(142,296761950872415634935235264987339735376022),(143,8191322754810400415879),(144,11745435783),(147,121510733349021),(148,833264898855452814),(151,1085494516071604377),(154,16174759991),(156,7084234337974791905344),(160,1288112508703596558),(163,1581171),(164,968374529561141278),(166,115461137539186),(168,71032952232041246404968562),(170,963874235381686358),(173,118211594469526),(179,102265051635847),(184,986407080079573106),(185,102816081518622),(186,2535585955985303166299219354181646),(187,52591188072104872689000474),(189,19647110820264355939172366),(192,4766938252259756026205347163357319),(193,8006855318471485612167),(195,842269349062525062),(198,63774416067403188022100000),(205,1884353),(206,8892267487368991449224),(210,16173719607),(212,981886983817388059),(213,124257364500594),(215,9482666903610414227570),(219,14362001441),(220,29319661219454987001913369),(224,119853277749326),(229,296757131589196120772567925162057333473311),(230,579421831926979286975669067790),(231,1085494515534733454),(232,94018043199622),(233,124804368777350),(236,4561052310175672571901300630257953891300851726),(242,99515601338502),(245,864776895597092923),(246,103366643876023),(247,309519165923789306921090285597),(249,194621209362531),(251,10847144912192706764806),(252,8043618185727237677083),(253,117661167575223),(255,13024266107226715193376),(263,12885884961),(264,127006882062505),(265,14351832620417824284678),(266,12550774925),(269,8855495628299160346738),(270,1585350637892403230),(272,47688082829932397421023843468236267546),(277,36574175444396339576037408),(279,549708852911251646710138282073),(280,1080990919330046118),(281,16108036233),(284,1753203),(285,264949393471234821048244518918),(286,1080993118353318063),(289,129208119926898),(290,127008157278374),(291,1040432130981847187),(294,58337127927033514234593419),(295,1884383),(300,8671010164367194194095),(304,1053944578930204810),(305,6899915548466227757198),(309,129206978830456),(311,86446239747655514446372886),(312,117659825176744),(314,968391028141899890),(315,8338914685510407307350),(316,106696226800973937059004448),(319,37783211921946417352228890),(324,8670956108524597166144),(325,17248256028),(327,986406525491798130),(328,14315123814493904920648),(332,8080642274973436698738),(333,309519165923789306921090277405),(335,19647258430245742634549270),(342,129204428857483),(349,106115422920858),(351,16617317561419300461217300369379508230),(352,581900130225930512271197724686),(356,1058472920589369458),(359,8634062633022300176498),(360,8296297847301297351307029624668192),(362,11584848044704326213661),(364,7121294495597609738408),(366,309512515282083774287235506198),(369,11289920813158069854226),(372,8633913992795529773222),(373,792352958149339777467081490464),(375,4612122915974116999197),(378,63140865398124028221031242144504447048),(379,128150416794022560659816468),(381,124259512541298),(383,55315034689386229911437448),(385,6491118808599484406086204083363854),(388,765697708895248445),(389,34155069282441135797829663),(390,83569393999902),(391,132504104689821),(392,1072108970650359255324858507286),(398,120410953375858),(402,9482711948405666865287),(405,105565331324985),(414,85771235631165),(415,1058448728514551943),(419,105565532897432),(420,127008760848519),(421,1080990919329964167),(424,14967070844),(425,1058470170803527819),(439,8191345281056015335538),(440,1015923),(442,11621714496409299034126),(448,12885844001),(455,8191178623677325320289),(458,544759209186050283942687490201),(459,8523418181985845502122),(465,16376414322),(467,1080993112984207494),(469,842273745968218226),(471,1032479775902164654429017956383),(472,15168323698),(473,579412160262289608932135616646),(474,118209245143164),(476,986406530055766216),(477,18136064199188913963876374),(478,579420925933725991784423882766),(479,1017933376915955826),(481,999901933895303246),(482,1805998431794724936),(487,7932924206645660401802),(488,837755300651352096),(489,986406526230118514),(492,16376283250),(495,129208120270962),(496,37783396411922745173442592),(500,98967590600871),(502,12987489678587499053088),(503,1823976541990764550),(504,15705333875),(505,16174686254),(507,777497074727710497187314499610),(509,98967590625448),(511,8191340768109532520602),(512,309519165923793816569373777949),(513,1049459124130234482),(514,104580127014836859682045983),(519,1841990940500246534),(521,1824012830304206920),(523,2535581007247792759326507889188896),(524,1884275),(529,118211661160562),(530,12885844032),(531,1747451636638908488),(534,986406529451376754),(535,4503237213220652761497982344617998),(536,15436898419),(537,16107069552),(539,8892267487368991449230),(540,37480722275694266527842348),(543,8043618185728982695958),(545,37783211944482009621430304),(549,8338928240844812271730),(550,129208120131698),(551,1837523629186318408),(553,12322906976431257542726),(559,1058473471284658290),(561,15168348274),(565,8892253978219376779400),(567,8080642278820318175346),(570,69823546729544850863652978),(571,579423041886100378984556101747),(572,12470512451469814947858),(574,1751918947952836614),(575,999917329071677587),(576,8634076146574324047986),(577,56524108173030384145260559),(579,16174973137),(580,8191345281052122964082),(582,15168118898),(583,15168077938),(584,8043622688235273388188),(586,12282093703),(587,103366643605638),(588,52780920709179),(591,986407080079450226),(594,1769933346462318598),(597,72846451511323793389117610),(601,34458075608697675058839570),(602,1053943480156758130),(603,42885316059195),(605,4746623645331245065436905028706318),(607,986406527370879090),(608,15089702383366206349318),(609,1017916332270895218),(611,14942425704640249831496),(612,9482684920208215400562),(613,96768432914478),(614,124259511984242),(617,134150553231474),(622,15052993577442018517068),(623,309514329630138465305336471566),(625,1085496717511073962),(631,14631485530),(634,36573953939340721308172335),(640,15053106169082507141192),(641,14351814606019314769930),(644,1058472920723677298),(647,981886981669904411),(648,15052993577442286829597),(659,942158),(660,990912328974811250),(670,80273610948722),(671,8486502173637977514081),(675,119857237680263),(680,15052993577442018426905),(682,297135835857889432578000748568),(683,2535548817784198423395765091368994),(684,124257095966834),(685,824239005419749490),(686,15705358563),(688,127005875159086),(689,990912328974688403),(692,124255217016946),(693,127005874307095),(700,1058473471284396146),(702,69521425847001647348981824),(704,1044962122311319761),(705,124259243548786),(707,1040455772025577647),(710,309519467786282299260091490318),(711,1022419930287661190),(713,13282196222757367775272),(718,131957033337000),(722,8671010163816297185394),(728,104579868404599722252656671),(729,34155733468823776722993184),(735,2292177233700854658721241505202207),(737,14564303000),(739,16107946176),(740,13429788193594314162220),(747,130307833036989),(751,12215091228),(753,12987034802380415344672),(767,12886147105),(773,15772074014),(780,1080990919330029743),(784,1004420377198420115),(799,15053083658781287170102),(800,279803768724178321057532600345),(804,127008761110663),(806,1044962121572802695),(807,1020099166546597742856454406176),(824,15089887040847405711394),(827,3547451),(831,3318029),(832,1080983763846643793),(833,24181431311140196295327758),(834,3318037),(836,1288114707726852110),(839,3318039),(843,86446239720557494717898774),(844,3318043),(845,120409074032779),(846,3416349),(847,792721504743784529),(853,36269877760486248263516184),(854,3547423),(856,14647165183078376472610),(859,14757935753601934344246),(860,129205167055002),(861,3186983),(863,15436611648),(864,3350823),(868,14905509706191610757174),(872,3481903),(874,3547439),(878,16107946167),(879,3187043),(881,3383611),(894,3547457),(897,1753166),(899,1085496717980950733),(909,3481935),(912,12986944727088460570656),(919,579421831705618354792619565070),(932,80273610948728),(939,55501070142877549440903508809371344910),(953,3383667),(955,105565532823704),(956,4746623645331245223080485649244192),(957,11806208973589243494429),(958,846779546028187782),(960,23878683261842879380979743),(961,1053945128820097162),(962,8634076146022420430995),(963,132503030833198),(967,240188176272882659873069162527),(970,37783211921949166198521888),(984,1085496715363328157),(985,837753097937174585),(989,106115422871725),(995,13023964301730452537376),(1005,1581152),(1014,12886179873),(1031,8523395679382683443335),(1034,819735405792378934),(1043,106390084321065885076414496),(1045,475403131077349805912721063968),(1047,80273610948704),(1050,23879015370781403396653070),(1058,15436562490),(1069,127008761258150),(1071,16443408573),(1072,1053937981793214605),(1074,96722109214379864847237176),(1075,29319845686869884500394006),(1099,12550619197),(1111,1040449723704926361),(1133,14631223386),(1134,104576031409769848825667615),(1141,1012669107979486760398422941730),(1144,12885540897),(1153,14899748960),(1170,86446239720617418101612558),(1174,871566008315838952282819870752),(1178,118209782390937),(1192,8191340769209178357914),(1195,12322934001327489499206),(1197,3383583),(1202,131951596798041),(1203,10551947470165694996502),(1207,837722313356206107),(1211,3383599),(1212,66196547657538609962229900),(1214,8080381054647694049400),(1216,19647258394225192691040270),(1218,309512515282083774287235506190),(1220,3481963),(1222,127005942538286),(1229,96722588789153246367678496),(1233,14630494238),(1234,23879015370789649801011222),(1237,1884374),(1238,10551947470165694996494),(1241,1491031),(1242,1753270),(1243,1884342),(1244,8191345281055142830219),(1245,279806791223248854758038175773),(1246,1044962120431952007),(1249,16443408569),(1255,684613670256779321),(1256,10551974489564368805902),(1260,19647258394216945615552526),(1264,3514721),(1273,707150362641645626),(1274,3383643),(1275,119857236893723),(1277,3416379),(1278,2580767),(1282,539769061058762446553242501160),(1284,1040432131049119914),(1289,1491022),(1295,37783396411907901430693917),(1296,127005875363990),(1297,3416445),(1298,1753184),(1300,14362820666),(1302,1753118),(1303,450590),(1304,1490974),(1309,12617998475),(1311,824241204979908742),(1314,12886392896),(1316,1491040),(1320,19647258394225192422604814),(1322,3383631),(1324,29319698112943135964528654),(1325,3416411),(1329,1085494517078286505),(1331,127005942538415),(1333,1040432130981970062),(1335,19647110820264355939139598),(1338,16107618416),(1341,106115422920874),(1343,3481969),(1345,14631010397),(1348,3383659),(1350,94905289007684416478355482),(1351,19647110820272602746191886),(1353,34156139382775536758947882),(1354,1884284),(1356,102816753819802),(1359,11142315338119445266446),(1367,94904624852840169098043423),(1369,129207784136843),(1371,129207784038539),(1376,3416427),(1386,15436529788),(1388,126456052252696),(1393,106114751733806),(1396,999917328870744214),(1398,986374640459890766),(1399,1292586425544015904),(1403,1035929081647267887),(1405,8634076146574324023500),(1406,11806479192865420607517),(1410,120409073991837),(1416,127008022913159),(1422,12765709902292852490266),(1424,8855477611151603654824),(1427,29319698112917294823981078),(1428,13577312604388730871887),(1433,1085494518957400233),(1434,12987052816778052313120),(1437,8523395679932774555783),(1439,4503229787092939360284676012457998),(1441,103366643654790),(1442,100616656593031),(1445,119861063278730),(1447,942176),(1451,12987070831177367224352),(1453,999917878962176135),(1455,127005405601927),(1456,126458467917914),(1458,1053944579064004651),(1461,106692315775975039995224123),(1474,106115422724250),(1476,12349530247),(1484,16107880560),(1485,8560329705972183711912),(1486,8523395679932774801543),(1491,85769960824925),(1493,309514329630138465305336471574),(1495,792729753094414482),(1499,11806479192865622130720),(1502,14206428078128464511811598),(1503,1053962166686457949),(1504,999917324843294803),(1505,34155991687204313848217632),(1507,999917328870326343),(1512,11806479192865622065184),(1516,102816485187738),(1518,11806353092076122865689),(1524,1085494518957662409),(1525,14362869824),(1527,37783396411922745173434400),(1532,1040455773166428295),(1537,111225787599529900205940815),(1539,6494033124652764741768),(1547,123616834470152191827386402),(1551,129207314636939),(1554,14564376781),(1560,34156139369260888915304480),(1570,68613440138143526198296711),(1571,819708464737247286),(1572,9482711950601267404939),(1575,100059182391311),(1578,4464548965583463874585),(1579,10551803340134145040398),(1581,11806479192865420779552),(1582,11806479223652350337056),(1583,114859759342597481028821024),(1584,117269494144196338226946082),(1589,11806208973589042167833),(1590,122105197422654854925770786),(1592,15436030048),(1596,132502896590990),(1601,1585388571379564576),(1607,9445602263833613959321),(1609,864776896872423488),(1612,1080963972637270070),(1614,981886981401468955),(1615,1855536378965327904),(1617,16175055041),(1619,37783396411922195417628704),(1623,19647258443765338347929626),(1626,8486502191235264069766),(1631,7895900086615551778877),(1634,8523413684433464967302),(1641,264946977058585738679398121486),(1644,127008760782983),(1649,12483739706),(1651,1491059),(1658,15436529742),(1659,15436529760),(1663,15436791990),(1665,102265051004955),(1667,12987070831177165439005),(1669,837753100084912186),(1670,12322934001327489499150),(1671,105557411618831),(1678,98967590600734),(1683,100617059246215),(1687,1040455773099180166),(1690,102816753819818),(1696,981868288160776281),(1701,8634076146023963771018),(1702,118209782341767),(1706,8670987648018593210506),(1711,96768768532615),(1713,8670969634721742692491),(1718,12987016787981905813536),(1720,1053944579802652841),(1721,132503232192542),(1728,131957033476264),(1731,13355929156955920621615),(1732,119853277749278),(1734,131957033410728),(1735,14362542169),(1737,37783211921949165929889821),(1743,96768768655499),(1746,129208119345182),(1747,309517351944682983435171766286),(1749,128104850071694),(1750,70730536080009972552138919),(1755,12987016787981637378080),(1767,13356005721448725102634),(1775,98967590600824),(1778,981870491076845706),(1784,118209849516185),(1788,18943669410329915909079727572120764447),(1789,124806650757288),(1795,309519165923789313519502458912),(1797,8191345281055143190685),(1801,96218408640561),(1806,8634076146574324023435),(1809,32342344752912628957028366),(1813,132502896558222),(1814,118209849516179),(1816,1884190),(1817,942110),(1818,1040437628540108969),(1819,8080516174183870578843),(1820,1711498158918041660),(1823,127001244287006),(1831,1884238),(1832,122601586999374),(1844,14630674522),(1846,12322780866295170981919),(1847,128658296979562),(1849,6442835983),(1854,126458468417626),(1855,23878056036510077672480790),(1856,15704965226),(1857,95662813470735),(1864,11806461196059701379097),(1866,111234162421339913628229664),(1876,86441553765684210439553055),(1889,95664692748331),(1895,119859653066785),(1899,1000285777286411089550051131417),(1900,10551893420373096783894),(1901,86441406191725022686732313),(1911,828762946549137542),(1914,104576695564622343550132250),(1917,1491068),(1924,117660630597696),(1927,83571206004825),(1928,1153027620029702304),(1933,102258474082319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570493 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150a009c0151d01 0x1eec0114035800a 0x1161258022807f 0x8a02fc0051b1d) (w 0x8e2033c6ad1db2 0xda41ce406d800a 0x7424e84128117 0xe7c08a854b0e42)) (q (w 0x1bcc348873918d6 0x27e3e38b568123 0xba2052c34b0045 0x81c53387770596) (w 0x23e431c893d002a 0x90c53340a7800a 0x31ac33880ec8153 0xaac15786f30e72))) (q (q (w 0x22476d89d912b6 0x36da055c36d01d2 0x2a4053894b04f2 0x18e449e80ab0046) (w 0x17c450835106da 0x22ec421892f00da 0xd440588e5002a 0x2f72053c00511f2)) (q (w 0x532057c9d91dae 0x299c1318a990a1a 0x2ba059c085040e 0x2e9c2638161112e) (w 0x118437987390a96 0x22476d81b912b6 0x18e449e80b30046 0x202c07480a706a2)))) (q (q (q (w 0x24bc42188bb11ca 0x1b402f800511f2 0x9da053c035002a 0x2e460f83df0c92) (w 0x1b401a89ab000a 0x256c0d140af800a 0x80425a86f30906 0x2f6407081551d22)) (q (w 0x5841d5835f197e 0x17c1a882ef0fa6 0xd427c8e510ff2 0x29c00a88a9066a) (w 0x1b400280b9015e 0x1574028848e80bf 0x1405c80af00be 0x146053862f00da))) (q (q (w 0x17fc02880051449 0x1ae40114051802a 0x1402889b480bf 0x29e03f8e2a80a3) (w 0x143d5862f0f79 0x1284050405180a2 0x2ce4b788fc815f 0x30e0e481c7052d)) (q (w 0x144103833b0631 0x144d980b8819f 0x14401580cf01ab 0x24c28583b0819f) (w 0x24e01a806d07be 0x282406dc3b31441 0x299c16580691b3e 0x2d7c06d40df840e))))) (q (q (q (q (w 0xaf46cf83191412 0x81c06f8b211bf6 0x144015809301aa 0x16941744093819e) (w 0x79c0fe82c30242 0x144015806d000a 0x11c34f40938126 0x6f428e81270a9a)) (q (w 0x24e049824e819f 0x7441d8850d06c5 0xeaa06ac06d03a6 0x349c06a80f70c42) (w 0xac03680050d36 0x24c4da803500a2 0x12f452c4005800a 0x18f4019402b8972))) (q (q (w 0x9bc754856a8067 0x22843f285250442 0x24bc421890b1236 0x1fb4315842519ce) (w 0x38451040358352 0x299c191829f00a3 0x1b614681a90196 0x291444383e11109)) (q (w 0x2a0c051806d1492 0x882036c1350fda 0x248c3ef89150a4a 0x6a439781cd0006) (w 0x30c3528ac113f6 0x1fb449286a90da2 0x1014238844c8007 0x296c01185730006)))) (q (q (q (w 0xe3f689250d4a 0x14c4209801d0739 0xdac16a832305ce 0x21941108b350a5a) (w 0x22ac48588750faa 0xc47f88fd1122 0x1b4437987390186 0x1a94354895b13f6)) (q (w 0x1b40118089124a 0xd40d487ed026a 0x760ba89528007 0x7201ac207014e) (w 0x228401a80230112 0x339c485891b041e 0xa8200ec62b084a 0x81c1658d9f079e))) (q (q (w 0x4d40a981f91452 0x1b60538cd2806b 0x299c29182431136 0x224c67188a3040e) (w 0xdb46538a488127 0x35652288851df6 0x1b64a2809b00d9 0x367c15083b3178d)) (q (w 0xaa41da83bd0976 0x14191817b130a 0x1b431780b9014e 0x81c0658a670152) (w 0xa3401a809301aa 0x42201ac135003a 0x226c2088b3f009a 0xb41b280ff005e)))))) (q (q (q (q (q (w 0x28a429183e10396 0x54c0fc850f1142 0x22409f80b3000e 0x3fc0e54007800a) (w 0x28a467188a3005e 0x13644988891142 0x1b645d858d12a5 0x3c3c3df83350121)) (q (w 0x1ce459a858d1266 0x22f42768b568123 0x38407f80910f4a 0x18bc05c802f0486) (w 0x273a048c73900da 0x2474017898501fe 0x2444568a251236 0x136044804d01aa))) (q (q (w 0x2464498ef51135 0x22d44a28bbf17dd 0x1de40488df9122a 0x296c36880c3009a) (w 0x68435286a912b6 0xd40118089000e 0x740018573026a 0x6dc317820e8007)) (q (w 0xe0018007801e 0xd604380510345 0x11f41aa80bd053d 0x7cc04680350982) (w 0x2cd421385010dbe 0x256c3718a8913c2 0x24141cd86f30df6 0x15cc53380a90646)))) (q (q (q (w 0xdb448588ff1052 0x2434297852b1122 0x256c3798e90806b 0x38407f86970f5a) (w 0x941098356809b 0x25dc3718697153e 0x281462e86f312b6 0x3043a28b35084e)) (q (w 0x8fc4c082af0556 0x224026802f120a 0x14ac29780350046 0x236c486836d07c2) (w 0x23fc41484ef026a 0x3b3c455890b1122 0xe00e800311fa 0x4044ec8e130e91))) (q (q (w 0x288405380e10206 0x43c16e401d840e 0xbc05c403580a2 0x36a026c0e101e6) (w 0x367c5af82a10152 0x21e165820714ce 0x235c47381c107c1 0x229c473836d11ca)) (q (w 0xc4788003111a 0x23631588a08007 0x137a048c03506e1 0x18ac219895308ca) (w 0x24401140938112 0x2d3c00185270126 0x246673808d1cd2 0x244049c00f0471))))) (q (q (q (q (w 0x27c4a64091884a 0x22744b287b9066a 0xc4a58917120e 0x29e6fc8560813f) (w 0x27c07f802f1282 0x15cc53a8b990c62 0x252c483889d11c2 0x1d1204fc0910006)) (q (w 0x1ecc49680b38622 0x81c51080e101fe 0x28a4232822b0046 0x35644688a11126) (w 0x14e23280530bcd 0x14c60b84dd0c7d 0x1bcc4cd836906ce 0x1aa44ad852114fe))) (q (q (w 0x15cc4b38867164e 0x36e2328153060e 0x37e1838573014d 0x2e401580890ac1) (w 0x38406f8945005e 0x239448d846501b6 0x37a015c92f1086 0xa846cf859f0766)) (q (w 0x2ca41038a670872 0x8c15482b5173a 0x193c28f84d90c8e 0x36dc59a822b1756) (w 0x18bc05c84651ada 0x256c39c86a914fe 0x266a06dc00512ce 0x256c37980db0932)))) (q (q (q (w 0x36e06a802b12ce 0x37c0118035128d 0x2e401784650456 0x29c48a40358c5e) (w 0x36c070802f006a 0x18bc05c83070ae6 0x266a01ac0d50056 0x1b6a053c6f3096e)) (q (w 0x13d405e82e307de 0x8c1598081155e 0x38401788df1442 0x1b8c4d68967003e) (w 0xd441080a712b6 0x354015862f0172 0x26c433402b860e 0x338c0a98a49006b))) (q (q (w 0x114c1f58db68103 0x1cc44fa871b0e72 0xa44393847911ba 0x147c0418503081e) (w 0x2514208878f0d06 0x20402680ef01d6 0x26cc4978843110a 0x54c5098a4908ca)) (q (w 0x23ac227408199c6 0x192c274864f053e 0x2c9c4ad851f0a42 0x20e0a9896710ce) (w 0x36dc59a80bf0965 0x256c52d873911ba 0x1c6c17b40a78d4a 0x2d460b895706ce))))))) (q (q (q (q (q (q (w 0xa422783d5017a 0x13b427484d51786 0x136432386430c96 0x147c04180e10c62) (w 0x14232878f0a42 0x27d42d884d68053 0x36dc2d9873907aa 0x1e3c29080a70052)) (q (w 0x384017887f0822 0x18c443c88130106 0x26cc67184650102 0xac5248a13136a) (w 0xf7c30c4029800a 0xcd40598db68057 0x22bc48587ad1a82 0x8ac0118051040e))) (q (q (w 0x23f427788db0d02 0xc01488d51216 0x4e2014c09f0122 0xbc4568db701fe) (w 0x22d44ad80b90e72 0x32c6fc8ea90c5e 0x22244558573060e 0x22ec04888a7148a)) (q (w 0xe0018029116e 0xa60d9800f1449 0x3c4da40818006 0x3c31781b68107) (w 0x20404fc8bb0123 0xb2c12c40038006 0x147471c85b68103 0x23c0318d630842)))) (q (q (q (w 0x14bc2a64063800a 0x154407640a788ba 0x29c19686710167 0x10dc4bc8486816b) (w 0x377c03cc1bd00f2 0x1ef4355812f05ca 0xdb45db8063016a 0xc0c15782ab12a6)) (q (w 0x288c36886f30e72 0xc1c35286a912b6 0x4fc0118843125e 0x7dc6368a50817f) (w 0x3b206ac331065a 0x1bec4f080a7057e 0xfbc35e80d5176e 0xdb407280e3094a))) (q (q (w 0x1e444f080ce81ab 0x23c02c80631ac6 0x106c0844059800a 0x364023813707fe) (w 0x1e46ef82ff0676 0x9452882a900b2 0x1ef400d812f037a 0x3844a9836d01aa)) (q (w 0x1f940c080bf0346 0x4fc0a2814f0296 0x18d429383070ae6 0x2040118843125e) (w 0x6e002862b0472 0xb7c012c0b50d55 0x2edc1aa82af0556 0x1ce44a9836d17a2))))) (q (q (q (q (w 0x1a944ad89fb0de6 0x149c183801b0342 0x2040118843125e 0x8c044862b0472) (w 0x149c450891b0102 0x339c001862b0472 0x11e3b380528037 0x171a029c4850e91)) (q (w 0x6e00d8059800a 0x6c00180d11451 0x102c38f8d0c80c7 0x3c6c15982c10042) (w 0x862328817112a 0x8c01585091369 0x224c031889d0042 0x8600d83df0006))) (q (q (w 0x2adc4a880730131 0x294429e82a90842 0x117c2c081f50416 0x112c050859510b6) (w 0xf7c59984cd0e0e 0x224135800501a2 0x2a44a9802306da 0x2e4010862f01a2)) (q (w 0x26d400d800301a2 0x8600d800301a2 0x171a015c62f0171 0x11a010c0050042) (w 0x1c0a023c6f30116 0x6c01080030a12 0x3c22010c4250037 0x8400d80030a12)))) (q (q (q (w 0x6c04f80290037 0x745b2827e8037 0x1f941e881450c06 0x76315823912a6) (w 0x147400d808d0146 0x11940f789528043 0x10cc48d89450fca 0x84046862b0a4e)) (q (w 0x8e2010cce70036 0x18e00d83f117d2 0x105c040c5870045 0x246c4a2895307ba) (w 0x18ac11c8433125e 0x18c673808d07e2 0x6c0018021024e 0x2e9c48d40218702))) (q (q (w 0x234051862b003a 0x1d41dc401d8036 0x18e002815f0a2a 0x14407897d0a29) (w 0x8e45fc806300a6 0x8400e83f10c56 0x11da00ec0030036 0x741e383c917d2)) (q (w 0x8400d83f10006 0xa4a00ecce7000a 0x224159804712ee 0x228448d894b16ca) (w 0x18ac011884311ca 0x6c1f885730c32 0x159c594401d803a 0x7467340218aca)))))) (q (q (q (q (q (w 0x1394076401d8126 0x11e0538b35089e 0xf1200ec01d0849 0x1b2426386570bc6) (w 0x3043a287930d6e 0x2604230845d0556 0x8c5b280890082 0xc744a9836d010e)) (q (w 0x228449785730172 0x1447283071236 0x315c4fe83f680a7 0x18e450814506d6) (w 0x1204050807b08a1 0x102c2fb8595024e 0x361c2d5845b0b76 0x3043a2875d00ba))) (q (q (w 0x26043f282a90556 0x8c5b2808900c6 0x24bc4a9836d010e 0xc1c4a2891b1142) (w 0x154c02984b111ca 0x6c00e820f000a 0x104c0ec408b8006 0x12e426d854509ba)) (q (w 0x10c4dc808e811b 0x16ac0ce84370816 0x1d2c17281f304e2 0x14742638671037a) (w 0x2ac2a580ed0f7a 0x29c22d8461011a 0x3043a2875d00ba 0x26043f282ab055e)))) (q (q (q (w 0x8c5b2808900c6 0x15cc4a9808706da 0x25144508843125e 0x2ccc25888e5060e) (w 0x74029808b000a 0x6c48d820f0006 0x2212029c0050b8e 0x3bea031c053026a)) (q (w 0x119445087e503de 0x2d6c0c184d68117 0x38743a483c707c6 0xc74240848915f6) (w 0x2dac4a94099800a 0x22c04c851d1ada 0x251448d88a1136a 0xc031894b11ca))) (q (q (w 0x14c00d820f003a 0x228c0518a1e80a7 0x18e44980530f96 0x152c53580670e89) (w 0x147425f80651a16 0xdbc16780e101fe 0x203c4f9842d07a6 0x1444684f9063a)) (q (w 0xc00e80631452 0xa7a031c01b1126 0x1974191828b028a 0x17e2033c00514ce) (w 0x15457d8441035e 0x192c2a5851d0a52 0xaa437987390736 0x1044ec895b08b6))))) (q (q (q (q (w 0x19c01180891db2 0x18c029801b0146 0x14001801d063a 0xeec0338ec280ab) (w 0x15446f8d0303d6 0x14a202ac0630036 0x256c20587391906 0x8c04481a1106a)) (q (w 0x4fc029822f1442 0x38426b83d507a6 0x74001831d00aa 0x17246c3408b800a) (w 0x1d7c68381f30856 0x26244f086df0212 0xaac63087a90d62 0xcd419786e70dd2))) (q (q (w 0x45c1ab8caf0666 0x7ac5108023047e 0x236441088df0fa2 0xf4c117813f0116) (w 0x15cc02a80e102e2 0x176c03180530036 0x1400e8003063a 0x2740af83d280ab)) (q (w 0x5341a681af01fe 0x203c533865d1ae2 0xec2045c005063a 0x142448e1d03a6) (w 0x13645778ed88133 0x14dc574847501c2 0x26428e81270a6a 0x276002831d101e)))) (q (q (q (w 0xdbc28e8bef11cd 0x22c011809d15da 0x18c029801b00aa 0x74001831d101e) (w 0x1440334055800a 0x39cc1ba8a8c80a3 0x1f5c0a280510046 0x7d45de405186da)) (q (w 0xf74574858501c2 0x49c739823f0b2a 0x14404580990046 0x203c02a8915123a) (w 0x74001801b063a 0x8a028c00500c6 0x1440154055810e 0x1432e405180a6))) (q (q (w 0xa4028805880c7 0x14631880948053 0xc02880291369 0xa60148053003a) (w 0x1f32028c0511369 0x7404e80a300de 0x222411f88ad0006 0x343c453801b116a)) (q (w 0x22ec01580290196 0xa445d80910052 0x1064001c029148a 0x760018a948037) (w 0xa600281030a7d 0x1436e405387a6 0x1be002842e80cf 0xf54294840b1069)))))))) (q (q (q (q (q (q (q (w 0x59c57484d7024e 0xc7429f80530052 0x1bc48d4029800a 0xab40e840879296) (w 0x35341918c791c5a 0x1bd401182cb176e 0x1b41d7807f0112 0x19c1b6890b1236)) (q (w 0x239400d88a1003a 0x228401c8003136e 0x329c63840398006 0x2114036cb6106da) (w 0xe6001801d0072 0x312045c0031089 0x74001808b00da 0xc4d5801b0072))) (q (q (w 0x31a01cc003136e 0x31c2036c7490842 0x10b4081806d00a6 0x4fc18e846f07a6) (w 0xe400d80031356 0x864133802480a7 0x1ce41aa8bd105ce 0x1a944ad89fb0de6)) (q (w 0xdb40cf829f0776 0x5da036c843125e 0xf542948d4d0816 0x2ba426b8167024e) (w 0x1b407083d3196a 0x2394002831d060e 0x3534741406d9236 0x1429f8e4f0052)))) (q (q (q (w 0x26ac036862d1226 0x6c001808b00a6 0xc4db8039003a 0x13fc5e08b568037) (w 0x1a944ad8a5b0e72 0x1afa00ec0050a46 0x26aa00dc0030036 0xe001801b001e)) (q (w 0x1d5a005c1010015 0x1ce452a87450d5a 0x57c03a401b800a 0x2342a54029800a) (w 0x240c23280348073 0x9ec08e4035800a 0xa8c0fe824d04c2 0x6fc01182c7054a))) (q (q (w 0x1a0c2ef807f0112 0x25143de84111376 0xd4070804d01ce 0x236c53a8c9d08ca) (w 0x18c450989b519c6 0x1400a8903026a 0x10fc6518c98806b 0x136002801510ee)) (q (w 0x8dc20780bd06b1 0x19dc39c82a3008e 0x27d403f801f058e 0x2c74669804f0e6a) (w 0x8c4438523003a 0xbc43f8df90822 0x1340708885136a 0x21c443a88770ae6))))) (q (q (q (q (w 0x204c435887903f2 0x7e0a38015006a 0x134426a847b0095 0x25f41674035800a) (w 0xa6c14c8b5f0bbe 0x14242328013058e 0x1444da8a751df6 0x7c3ed8ca3002a)) (q (w 0x11e00a8ce3000a 0x6944da831d010d 0x8c044805119c6 0x7c31b8015008e) (w 0x26d2023c0151426 0x11c0a3804b812a 0xd200fc015003e 0x309416440358212))) (q (q (w 0x6dc00a8032808f 0x26dc00f8033801e 0x138c03b401f802a 0x13e0028b3a809b) (w 0x543f7801f145d 0x1426a401f803e 0x1b6002851680a7 0x134203ac0050a35)) (q (w 0x1423f4077800a 0x22e002811e810f 0x2e72046c005101d 0x146a54091800a) (w 0x27e00283fe813b 0x2cfa050c0050a7d 0x1470540a3800a 0x2ae002857c8153)))) (q (q (q (w 0xf0a05cc0050f09 0x1465140bd800a 0x1060028040817f 0xdba060c005071d) (w 0x95c0114005800a 0x31e1028022818b 0x8a067c2090045 0xa8401140d1937a)) (q (w 0x366162802281ab 0x8a06dc2550045 0xa3404740df840e 0x3a61468b9a811f) (w 0x8a075ca630045 0xa3466240ef988a 0x3e65d7802281e7 0x8a087cd550045))) (q (q (w 0x357c01141139a9a 0x45e6d58022822b 0x8a08dc2d90045 0x38dc011411d9b5a) (w 0x4866248022823f 0x1e0a091c77d0045 0xa344304125851a 0x4ae3268022824f)) (q (w 0x2e2096c3cf0045 0x5cc01140b9851a 0x4ce71580228263 0x8a09ac2470045) (w 0xc940114137847a 0x4f619f80228273 0x8a0a1c3970045 0x3040114085810a)))))) (q (q (q (q (q (w 0x5160c380228183 0x8a0a3c4ab0045 0x4a4011414b839e 0x53e71a80228253) (w 0x542011c0690045 0x8940744069851a 0x3a61ef82330af2 0x28ba0a8c22307d1)) (q (w 0x152a0a9c01f0006 0x7c02c415585ea 0x1be18e806e82bf 0x38c202bc0571861) (w 0x28b20b3c01f0006 0x304011400f801e 0x7c0018e328183 0x268c18e809882d7))) (q (q (w 0xdb451683e10a3a 0x1fcc3f8880b101a 0x369400f80030ffa 0x7c001816702d6) (w 0xdc045802a8133 0x35cc68e846b180e 0x26407d804305fe 0x202c0af8167025e)) (q (w 0x7c00181530fde 0x10e31580548057 0x82c2e18245015d 0x28b404c8091011a) (w 0x1fbc015805582ce 0xae00f800302a6 0x1fbc01581bd00a9 0xae00f800302a6)))) (q (q (q (w 0x1fbc3fe80c10141 0xc0af880b02a6 0x10c0af4055803e 0x1540a987ef1016) (w 0x27da021c01f0006 0x144202ac13f07a6 0x192c197854b0ce2 0x27843798b350736)) (q (w 0x1ba437182ab055e 0x1ff402a8357195e 0x28b471f80ff047e 0x54c3f7880b0c56) (w 0xdac3fb87ff0fd2 0xc3f887f30f82 0x147410e4055803e 0xd5c09f89f7000a))) (q (q (w 0x1b8c4f08e3f047e 0x1bcc37d862b145a 0x59c02a810d0ef6 0xac3e0836b0086) (w 0xc3f987f11016 0x7c001800f003e 0x3e05380b28007 0xa00fc0a1105d)) (q (w 0x10c409b402b869e 0x47c02f40438006 0xfc53d8dfb15c6 0xfe0018137018a) (w 0xaa43f68c931055 0x162c02f84cb02c2 0x22ec45688b30512 0x314021803f116e))))) (q (q (q (q (w 0xe4c02c403f8006 0x6b4098403f807e 0xdfc00140438006 0x22e1c2800280ab) (w 0xa046c2530005 0x314001409184b6 0x2860b280028133 0xa057c1630005)) (q (w 0x57400140b382c2 0x3161c180028183 0xa086c1590005 0xd84001413186ba) (w 0x54e1af8002826f 0x55a0acc3630005 0x11400141578056 0x36e06d8002808b))) (q (q (w 0xa0aec2510005 0xd6c001415f870e 0x3be077800282c3 0xa087c10f0005) (w 0x34d400141639532 0x46e08d800282cb 0xa0b3c4c30005 0x47c001416b8992)) (q (w 0x5b63d88002823f 0xa0b7cf110005 0x163c00141238246 0x5ce51d800282e3) (w 0xa0bacb430005 0x2a40014125824a 0x5de1a980028153 0xa0bdc4910005)))) (q (q (q (w 0x2c14001405f80be 0x5fe5c2800282fb 0x37205cc0b90005 0x158c001402b8056) (w 0x2f605e800281bb 0xa0c0c3ab0005 0x8540014183892e 0x61e1878002830b)) (q (w 0xa0c4c2bb0005 0x4f4001418b983e 0x63e0d58002827b 0xa0a1c1430005) (w 0x5140014085810a 0x360068002828b 0xa0c8c21b0005 0x6400140318062))) (q (q (w 0xe0f680028033 0x157420c82fb1355 0x31c18b403f807e 0xe440b281e5027a) (w 0x2bc08f87870262 0x2640be805f0142 0x59c247411f802a 0xfc08f855d0832)) (q (w 0x454190411f936e 0x2bc07c8145018e 0x1d22063c9b7023e 0xfcc063401f803e) (w 0x8446c403f807e 0x17c559810e8043 0x51a063c03f0862 0xf6417c89c31696))))))) (q (q (q (q (q (q (w 0x14f46f280cd0636 0x342a386610242 0x31c0ac80630262 0x26dc00a803f0132) (w 0x7c42f8172818f 0xe8c23181130016 0x31c2ae8419077e 0x381a005c9b7007e)) (q (w 0x3bec46d8a13188e 0x214318805114ea 0x4c08e804301e2 0xe94247828b0fb6) (w 0x18c02f818902fe 0x339c02c815306ca 0x22c1f4401f808a 0x7c0ac403f82be))) (q (q (w 0x53c1d2811a803f 0x8e067802280bf 0xde0a5803701d5 0x108c011c0230289) (w 0x216005830107b2 0xd1c2fb80970159 0x217c1e680870bae 0xdc0a2842307b2)) (q (w 0xfec0a5859701b2 0x7c00580bf010a 0x2646738153008a 0x8a00fc159136a) (w 0x45c6c04023815e 0x51424f828f0256 0x3ba01bc00b015e 0x1ab415481a100fe)))) (q (q (q (w 0x373c2de875d1526 0x16245188efb1d02 0x8dc052812b0aa6 0x100446d40858132) (w 0x4c5188efb1426 0x15a414585530cc2 0xdc04281450246 0x7c0b0813f0032)) (q (w 0x339c00580630132 0x8c00f4037936a 0x682011c00b006e 0x3bec46d8a49003a) (w 0x3bc08a807f1462 0x48c09c812b0bde 0xdc00f8161027e 0x216011800b00c6))) (q (q (w 0x284c46d8e231491 0x4cc03f8a311d02 0x15a4066815b0afe 0x2140b48de50516) (w 0xdc04c801f01b6 0x8c0058ce700c6 0xde2918c9e8047 0x1f6a011c0231369)) (q (w 0x2cc3f6828b0086 0x20c011404380c6 0x1fe2f780d08047 0x4c2042c3f301a9) (w 0x164005806300be 0x56c4da405f8046 0x15a406480cd0afe 0x339c00580d501f2))))) (q (q (q (q (w 0x17c1f9801f0046 0x37c118898c803f 0xfc404c81428047 0x17e005801f0046) (w 0x7441e4885f09a5 0x4a4108849503f6 0xc840a9816307f6 0x37c09680450632)) (q (w 0xa7c516404581b6 0x10c018828b06f6 0x16741e4848b0166 0x4a41088585029a) (w 0x4d40e88495007a 0x36c0968045027e 0xc640a180e10646 0x8c031805f0642))) (q (q (w 0x2c00f80df0196 0xec0968d2e8047 0x36c1f880810642 0x2c00f80df0132) (w 0x7c01180df010a 0x1fc08a403b8016 0x11409a81d1007a 0xc84246814301b6)) (q (w 0x8c01d8063131a 0x2e005801f01be 0x28a00fc23b052d 0x6c413402389b2) (w 0xf60338ce68077 0x58c100808d07d1 0x10e18d832102b2 0x38b40fa8323151d)))) (q (q (q (w 0x2da022c1010642 0x23a02fc6ad0282 0x2d4168406580ca 0x19e00782ab055e) (w 0xa5a03fc6f30e72 0x1b0407181f70482 0x7dc00f408181ca 0x7e1578c610d76)) (q (w 0x1bf400f832d18b5 0xabc040800f0e8a 0x68476c80bb01ca 0x25dc044807f12b6) (w 0x11842aa400f80fe 0x317c3558afc803f 0x5b4040cba70fca 0x4bc07f81191bbe))) (q (q (w 0xaac157807f0f7a 0x542128239060e 0x18ac4a9892f1086 0x256c37986a51446) (w 0xde410b8024810b 0xe7414a802585da 0x1bcc39c8085073e 0xc1c354895b0da2)) (q (w 0x24bc4218015084a 0x10a042c62b12a6 0x3b640d080e1027e 0x246c0058089010a) (w 0x27c48540438c56 0xf544d2840b0822 0x2bf426c87e500a6 0x210c33886ab01da)))))) (q (q (q (q (q (w 0x256c39c86f3125e 0x1b2042c0890346 0x2e9c04d807900ca 0xb9462f8ddf0a3a) (w 0x288c4a9891b010a 0x68c4ad86f30d4a 0x1963de800b0112 0x242c05c80a1147d)) (q (w 0x3fc032813f003a 0xaac157800f0f7a 0x542128573060e 0x254c48d892f1086) (w 0x2fa4599862b128a 0xf402183f117f2 0x2240d18ce70472 0x9453740658016))) (q (q (w 0x1ce40328e7f13b2 0x22418381a312b6 0x210c00a84250016 0x18ac4a9891b125e) (w 0x14cc0ab402599ce 0x34c0bc40658a46 0x1c437a861b0d3a 0x10ac1848afd1b26)) (q (w 0x13e401a817d02ae 0x136401b4071827e 0x104473680a314aa 0x5741fd40378112) (w 0x2e403887490232 0x9c03280371216 0x1a3c34c80f50002 0x31b4355867f0d0a)))) (q (q (q (w 0xaac07083f117f2 0x15cc00787bd055e 0x2514497884312a6 0x605d800b060e) (w 0x1b40be806b0e91 0x14745d3809b01ba 0x168c73640279236 0x11c41ea82970c1a)) (q (w 0xc7c03b805303ea 0x136436a8a550ee6 0x1e4c3c4832305ce 0x9c32b87950886) (w 0x4fc000861d06ee 0x254c48d800b0112 0x3841f88bf9128a 0x1d2401480808003))) (q (q (w 0x288c37980b9006a 0x74352895b1216 0x3c3de80010342 0x15cc18382ab055e) (w 0x24bc421800b0112 0x2fe44a289531236 0x1962000c0e107e2 0x1f941bd89810b42)) (q (w 0x39b4485840b013e 0x136402983d5006e 0x254c48d80270a96 0x17c3c987450e3e) (w 0x7448540278112 0x9c09f80a10342 0x38400080450e92 0x2ccc5f48bf9004a))))) (q (q (q (q (w 0x254c02183f1128a 0x18d411c84251236 0x339c01e80150c56 0x1064293800b0112) (w 0x1ac0ac40019c66 0x246a00ec09d00ea 0x2ac456402587da 0x24c0004027802a)) (q (w 0xa600b80628003 0xf7c01785830209 0x4fc0c040358012 0x2c76c81a101c2) (w 0x2c0448001017a 0x26d201ec001017a 0x1201ac001006a 0x19c44340438166))) (q (q (w 0x11643c88770f42 0x33dc56c891f00fd 0x30c022863b15aa 0x256c36886f30e72) (w 0x2245378ed90d52 0x14e01a89b6808b 0x1234231885f0005 0x17e00083df0746)) (q (w 0x32032c0530d7e 0x7d41c88297046e 0xc6400181e903ce 0xe005800115ee) (w 0xc840c181031355 0x4c411b829703ea 0xc191839b06ca 0x1aa44ad86d10de6)))) (q (q (q (w 0x405e8089007a 0x38c2033c05f0016 0x17fc032806700be 0x256c4e8405380a6) (w 0x24bc3de884300fe 0x19604486310f02 0x21d427681ff16ad 0x1e8404a8885001e)) (q (w 0x3bec032881310f2 0x41958a491d02 0x14c50985730016 0x3e4da8a450bfe) (w 0x11619380e70089 0x256c2bb807f1cfd 0x56a032ced9134a 0x28c1ea84d9031a))) (q (q (w 0x104403280e1006e 0x25443e8e7d0a46 0x2b64022881310f2 0x2247378ad519ee) (w 0x14c67a80010016 0x33fc0078a450bfe 0x10a007ca31001e 0x152c3e688ab0a3a)) (q (w 0x22ec2768d0716ae 0x401888ad0f4a 0x17fc01e895b0e72 0x1840244037801e) (w 0x71411b815900b6 0x12d40fa803f052e 0xe7419182a90632 0x156c0b983650736))))))))) (q (q (q (q (q (q (w 0x1bcc5888063035e 0xf435486d112b6 0x405e800b0112 0x1234001403f8bfe) (w 0x14c01b803f0aba 0x405e800b0112 0x17fc01e86a90da2 0x1ac0924037801e)) (q (w 0x147400680b30152 0x152c031828b09de 0x363c5128d0716ae 0xf44ad8739006e) (w 0xc42ff800b00a6 0x315201bc001001e 0x5d425f83651346 0x6bc3e0855b001a))) (q (q (w 0xc34588806305de 0xc40a48e311016 0x28b43fe87990002 0x3e00780370fe6) (w 0xdec58881750f81 0x5401a403786ca 0x66c0074035801e 0xac42c94035806a)) (q (w 0x3a5426385e50ea2 0x190401084651806 0x256c39c86a914fe 0x862de80e71db2) (w 0x6c413806f0f59 0x4258805709b2 0x119400580890f36 0x136401d88748037)))) (q (q (q (w 0x6e44da8057012a 0x204c000800b08ca 0x21fc44085bd10ee 0x313c43887a1110e) (w 0x3bec31880208077 0x6a010c0150fb6 0x843df87af0b7a 0x405f85730032)) (q (w 0x26d4005800f0026 0x284c0078035002a 0x5401d800f002a 0x2fc2b9800b006a) (w 0x3c00a8a31001e 0xcc0078015136e 0x4284400f801e 0x864db89b50037))) (q (q (w 0x37ec046804d1355 0x3ec5a285590676 0x198429e805f1712 0x18c010816b0316) (w 0xe9a010c00f0002 0x41ef80090b06 0x5dc20589a48067 0x384079853d07aa)) (q (w 0x284c01780090b06 0x41ef800b136a 0x9a004c60b136e 0xbac0ac800d0a8e) (w 0x37ec0c2808d0b9a 0xc8c1a0833b091a 0x256c36886f30006 0x2c01e80890d52))))) (q (q (q (q (w 0x17c05e8021001e 0x38c400480590002 0x20c001c00900be 0x3dc07d81d08013) (w 0x4640a84021801e 0x23401083210636 0x3c000800d0122 0xe00187ed0012)) (q (w 0x2607083d31369 0x291453a830b1425 0x3264115400d8016 0x21b443b88851102) (w 0x22006c00b001a 0x16ec0aa40098d12 0x100c00285f70a3a 0x256c39c86a51446))) (q (q (w 0x341c0888afc800b 0x2cc2ef8ba706f6 0x1bcc39c8005027e 0x3bec352895b0d3a) (w 0xaa40288843125e 0x2476c400588b6 0x10422e8461000a 0x292450987810112)) (q (w 0xc74006800b148a 0x402589b50002 0x29c249801e800b 0x1ce427e8455004a) (w 0x1aa44ad8a5b0e36 0x2649785230d4a 0x28c24383950211 0x2476c80e104ea)))) (q (q (q (w 0x334c15487e5027e 0x2243c084111c46 0x3c08580010016 0x284c29186310962) (w 0x292474088db1df6 0x34000802d148a 0x264da8003000a 0x35c40a8109009d)) (q (w 0x6540c9807300f6 0x21c4669813f037a 0x148c007800b189e 0x26d443a8001005a) (w 0xf841b2837b0f92 0x221444388750a46 0x24436887710fe 0x28c44db8003000a))) (q (q (w 0x8dc0508158800b 0x3fc08383208013 0xe2006c001001e 0xe7c1cd82af0aae) (w 0x3bbc0048296803f 0xc8c18c8b8903ea 0x1744978461003e 0x2fac03180170c5e)) (q (w 0x2e40068a25014e 0x256c39c86f30d5a 0xf435486d10186 0x2c00080bd0112) (w 0x148c07f80228013 0x22ac5f58b570822 0x28fa00bc8ad116a 0x5c403e839b067a)))))) (q (q (q (q (w 0xc8c4e1855d0416 0x123c190818104ea 0x3c49a80ff1be2 0xac014401f8002) (w 0x2400b801f09de 0x256c37987390062 0xc007803d0112 0x2c0008005017a)) (q (w 0x360068a2c8013 0x38c4516803707c1 0x202c00680311b12 0x1400487f30ffa) (w 0xe00380030002 0x1607e83e302b5 0xea40348d8d0161 0x3c0e1813b068a))) (q (q (w 0x405f80e900c6 0x336400180150016 0x1e29e80470692 0xf7c0c8801b099a) (w 0x260008003017e 0x140e980a10039 0x2e4000831d05f6 0x544da800f0016)) (q (w 0x544db80030012 0x15464740058006 0x63c01980068013 0x405f83df0322) (w 0x240bd40078006 0xc0e1801102de 0x1c4db4009801e 0x22003c003002a)))) (q (q (q (w 0x236a006c65f030e 0x4677d8a131b4e 0x5400880891425 0x1c00180130016) (w 0x28c4004828b000a 0x260018015000a 0x2c09b81270329 0xc062800f0386)) (q (w 0x284c2df88da8023 0x43429e804f09b2 0x6401680110182 0x2c0018015001e) (w 0x28c400989b50002 0xc00a8005000e 0x26dc00187db0012 0xa000c003002a))) (w 0x20c0004007801a 0x140018015000e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h59 h72 h79 h89 h95 h97 h103 h112 h119 h124 h125 h126
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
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
  have good : Claims4 f s2570493 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3974 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,Z952,(R u98 Z1838 98),(R u59 Z2915 59)⟩,⟨⟨Z314,Z4046,Z314,Z314⟩,(R u82 Z1113 82),Z2096,Z3412⟩,⟨⟨Z554,Z4126,Z554,Z554⟩,(R u82 Z1332 82),(R (R Z2300 u47 47) u61 61),Z3632⟩,⟨Z705,Z1528,(R (R Z2641 u119 119) u123 123),Z3860⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3993 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z997 82),Z1898,Z2978⟩,⟨⟨(R u72 Z395 72),(R Z4063 u124 124),(R u72 Z395 72),(R u72 Z395 72)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),Z3458⟩,⟨⟨Z597,Z4142,Z597,Z597⟩,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2331,Z3697⟩,⟨(R (R Z748 u31 31) u47 47),Z1643,Z2710,Z3923⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z4012,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,Z1039,(R u98 Z1937 98),(R u59 Z3073 59)⟩,⟨⟨(R u1 Z423 1),Z4081,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1213,Z2200,Z3506⟩,⟨⟨Z619,Z4158,Z619,Z619⟩,Z1428,(R u127 Z2420 127),Z3762⟩,⟨(R u72 Z817 72),(R u34 Z1720 34),Z2762,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4029,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1074,Z2016,(R (R (R Z3316 u112 112) u124 124) u126 126)⟩,⟨⟨Z512,(R Z4110 u103 103),Z512,Z512⟩,Z1248,Z2230,Z3582⟩,⟨Z654,(R (R Z1497 u95 95) u125 125),(R Z2539 u97 97),Z3816⟩,⟨(R u82 Z901 82),Z1782,(R (R Z2880 u55 55) u64 64),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3978 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,Z962,Z1850,(R u59 Z2927 59)⟩,⟨⟨Z320,Z4050,Z320,Z320⟩,(R u82 Z1121 82),Z2109,Z3422⟩,⟨⟨(R Z564 u79 79),Z4130,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u59 Z1345 59),Z2311,Z3639⟩,⟨Z714,Z1538,Z2647,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3997,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1007 82),(R (R Z1904 u97 97) u103 103),(R (R Z3017 u124 124) u126 126)⟩,⟨⟨(R u72 Z400 72),Z4068,(R u72 Z400 72),(R u72 Z400 72)⟩,Z1182,(R u98 Z2157 98),Z3464⟩,⟨⟨Z605,Z4146,Z605,Z605⟩,Z1401,Z2339,Z3726⟩,⟨Z778,Z1650,(R (R Z2724 u55 55) u61 61),(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4016 u126 126),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1048,(R u98 Z1944 98),(R u59 Z3080 59)⟩,⟨⟨(R u65 Z443 65),Z4093,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1217,Z2209,Z3528⟩,⟨⟨Z628,Z4162,Z628,Z628⟩,(R Z1444 u124 124),(R (R Z2456 u47 47) u64 64),Z3769⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z2779,Z3944⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4033 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),Z2028,Z3321⟩,⟨⟨Z519,Z4114,Z519,Z519⟩,(R u18 Z1293 18),Z2240,Z3595⟩,⟨(R Z666 u79 79),Z1502,(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨(R u82 Z907 82),Z1799,Z2896,(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3982,(R u65 Z29 65),(R u65 Z29 65)⟩,Z967,Z1866,(R (R (R Z2960 u89 89) u123 123) u125 125)⟩,⟨⟨(R u72 Z380 72),Z4055,(R u72 Z380 72),(R u72 Z380 72)⟩,(R (R Z1151 u31 31) u55 55),Z2117,Z3432⟩,⟨⟨Z581,(R Z4134 u112 112),Z581,Z581⟩,(R u59 Z1357 59),(R Z2323 u125 125),Z3651⟩,⟨Z719,(R Z1552 u126 126),Z2670,Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1011 82),(R u34 Z1912 34),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u72 Z404 72),Z4072,(R u72 Z404 72),(R u72 Z404 72)⟩,Z1189,Z2170,Z3489⟩,⟨⟨Z611,(R Z4150 u124 124),Z611,Z611⟩,Z1411,Z2344,Z3738⟩,⟨Z784,(R Z1655 u95 95),Z2745,Z3932⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4020,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1057,Z1955,(R Z3097 u64 64)⟩,⟨⟨Z459,(R Z4101 u126 126),Z459,Z459⟩,(R u72 Z1224 72),(R Z2219 u123 123),Z3540⟩,⟨⟨Z633,(R Z4166 u126 126),Z633,Z633⟩,Z1455,(R Z2461 u64 64),Z3799⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),Z2795,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),(R Z4038 u103 103),(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,(R u18 Z1089 18),Z2064,Z3328⟩,⟨⟨Z530,Z4118,Z530,Z530⟩,(R u18 Z1303 18),Z2253,Z3613⟩,⟨Z671,Z1509,(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨(R u82 Z914 82),(R u34 Z1810 34),Z2904,(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3986,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z981 18),Z1877,Z2966⟩,⟨⟨(R u72 Z388 72),Z4059,(R u72 Z388 72),(R u72 Z388 72)⟩,Z1156,(R u34 Z2131 34),Z3447⟩,⟨⟨Z591,(R Z4138 u112 112),Z591,Z591⟩,(R (R (R Z1389 u89 89) u95 95) u123 123),(R Z2327 u125 125),Z3682⟩,⟨Z723,(R (R Z1628 u31 31) u64 64),(R Z2694 u124 124),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1025,(R u34 Z1922 34),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R u1 Z415 1),Z4076,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1205 u8 8),(R u59 Z2180 59),Z3496⟩,⟨⟨Z615,Z4154,Z615,Z615⟩,Z1421,(R (R Z2376 u112 112) u126 126),Z3758⟩,⟨Z793,(R u34 (R u1 Z1666 1) 34),(R (R Z2752 u119 119) u125 125),Z3936⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4025 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1065,(R (R Z1984 u47 47) u55 55),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z497,(R Z4106 u103 103),Z497,Z497⟩,(R u72 Z1228 72),Z2223,Z3553⟩,⟨Z650,(R (R Z1473 u31 31) u61 61),Z2513,Z3806⟩,⟨(R u18 Z890 18),Z1763,(R Z2805 u126 126),Z3953⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4042,(R u72 Z287 72),(R u72 Z287 72)⟩,(R u82 Z1103 82),Z2088,Z3341⟩,⟨⟨Z542,(R Z4122 u124 124),Z542,Z542⟩,(R u82 Z1325 82),Z2276,Z3617⟩,⟨Z697,Z1515,Z2623,Z3854⟩,⟨Z948,(R u98 Z1828 98),(R Z2909 u119 119),(R Z3970 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3975 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z953,(R u98 Z1839 98),(R u59 Z2916 59)⟩,⟨⟨Z315,Z4047,Z315,Z315⟩,(R u82 Z1115 82),Z2102,Z3417⟩,⟨⟨Z558,Z4127,Z558,Z558⟩,(R u82 Z1334 82),(R (R Z2302 u47 47) u61 61),Z3633⟩,⟨Z706,Z1529,(R (R Z2642 u119 119) u123 123),Z3861⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3994 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z998 82),(R (R Z1899 u97 97) u103 103),Z2989⟩,⟨⟨(R u72 Z396 72),(R Z4064 u126 126),(R u72 Z396 72),(R u72 Z396 72)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3460⟩,⟨⟨Z599,Z4143,Z599,Z599⟩,Z1394,Z2332,Z3703⟩,⟨(R (R Z749 u31 31) u47 47),Z1645,Z2719,Z3924⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4013 u124 124),(R u72 Z172 72),(R u72 Z172 72)⟩,Z1043,(R u98 Z1938 98),(R u59 Z3074 59)⟩,⟨⟨(R u1 Z424 1),Z4083,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u72 Z1214 72),Z2203,Z3517⟩,⟨⟨Z620,Z4159,Z620,Z620⟩,Z1432,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3763⟩,⟨(R u72 Z820 72),(R u34 Z1723 34),Z2767,Z3941⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4030,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1075,Z2017,Z3317⟩,⟨⟨Z513,(R Z4111 u103 103),Z513,Z513⟩,Z1259,Z2233,Z3589⟩,⟨Z663,(R (R (R Z1499 u89 89) u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3817⟩,⟨(R u82 Z902 82),Z1792,(R (R Z2881 u55 55) u64 64),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3979 u79 79) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z963,Z1852,(R u59 Z2928 59)⟩,⟨⟨(R u72 Z329 72),Z4051,(R u72 Z329 72),(R u72 Z329 72)⟩,Z1126,(R Z2112 u97 97),Z3424⟩,⟨⟨Z565,(R Z4131 u124 124),Z565,Z565⟩,(R u59 Z1350 59),Z2313,Z3641⟩,⟨Z716,Z1540,Z2652,Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3998,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1008 82),Z1905,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R u72 Z401 72),Z4069,(R u72 Z401 72),(R u72 Z401 72)⟩,Z1184,(R u98 Z2160 98),Z3465⟩,⟨⟨Z606,Z4147,Z606,Z606⟩,Z1404,Z2341,Z3729⟩,⟨Z780,Z1651,(R (R Z2726 u55 55) u61 61),Z3929⟩⟩,⟨⟨⟨Z194,Z4017,Z194,Z194⟩,Z1051,(R u98 Z1948 98),(R u59 Z3081 59)⟩,⟨⟨(R u65 Z447 65),Z4095,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u72 Z1218 72),Z2211,Z3536⟩,⟨⟨Z630,(R Z4163 u124 124),Z630,Z630⟩,(R Z1445 u124 124),(R (R Z2458 u47 47) u64 64),Z3773⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),Z2782,Z3945⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4034,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),(R u72 Z2053 72),Z3323⟩,⟨⟨Z524,(R Z4115 u112 112),Z524,Z524⟩,(R u18 Z1297 18),Z2241,Z3596⟩,⟨(R Z667 u79 79),Z1503,(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨(R u82 Z909 82),(R u34 Z1801 34),Z2897,(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,Z1867,(R (R (R Z2961 u89 89) u123 123) u125 125)⟩,⟨⟨(R u72 Z384 72),(R Z4056 u112 112),(R u72 Z384 72),(R u72 Z384 72)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2119 34),Z3434⟩,⟨⟨Z586,(R Z4135 u112 112),Z586,Z586⟩,(R u59 Z1361 59),Z2324,Z3661⟩,⟨Z720,Z1606,Z2671,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4005,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1012 82),(R u34 Z1916 34),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R u72 Z405 72),Z4073,(R u72 Z405 72),(R u72 Z405 72)⟩,Z1191,(R u59 Z2173 59),Z3491⟩,⟨⟨Z612,(R Z4151 u126 126),Z612,Z612⟩,Z1412,Z2345,Z3739⟩,⟨Z787,(R Z1656 u95 95),(R (R Z2747 u119 119) u125 125),Z3933⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4022 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1058,(R (R Z1979 u47 47) u55 55),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z483 u2 2),(R Z4103 u103 103),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u72 Z1225 72),(R Z2220 u123 123),Z3542⟩,⟨⟨Z634,(R (R Z4167 u124 124) u126 126),Z634,Z634⟩,(R (R Z1469 u31 31) u61 61),Z2488,Z3800⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2800 u126 126),Z3950⟩⟩,⟨⟨⟨(R u72 Z275 72),Z4039,(R u72 Z275 72),(R u72 Z275 72)⟩,(R u18 Z1094 18),Z2070,Z3335⟩,⟨⟨Z531,Z4119,Z531,Z531⟩,(R u18 Z1305 18),Z2258,Z3614⟩,⟨Z693,Z1510,Z2594,Z3833⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1813 34),(R Z2906 u119 119),(R Z3966 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3987,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z982 18),Z1886,Z2971⟩,⟨⟨(R u72 Z389 72),Z4060,(R u72 Z389 72),(R u72 Z389 72)⟩,Z1158,(R u34 Z2132 34),Z3451⟩,⟨⟨Z593,(R (R Z4139 u112 112) u124 124),Z593,Z593⟩,(R (R (R Z1390 u89 89) u95 95) u123 123),(R Z2328 u125 125),Z3684⟩,⟨Z726,(R (R Z1629 u31 31) u64 64),(R Z2697 u124 124),Z3920⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4009,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1027,(R u34 Z1924 34),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R u1 Z417 1),(R Z4077 u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1210,(R u59 Z2186 59),Z3498⟩,⟨⟨Z616,Z4155,Z616,Z616⟩,Z1423,(R (R Z2378 u112 112) u126 126),Z3759⟩,⟨Z796,(R u34 (R u1 Z1668 1) 34),Z2753,Z3937⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4026,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1069,Z2011,(R u127 Z3251 127)⟩,⟨⟨Z498,(R Z4107 u103 103),Z498,Z498⟩,Z1230,Z2224,Z3560⟩,⟨Z651,Z1481,Z2525,Z3808⟩,⟨(R u18 Z891 18),Z1770,Z2859,Z3954⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4043,(R u72 Z288 72),(R u72 Z288 72)⟩,(R u82 Z1107 82),Z2091,Z3351⟩,⟨⟨Z546,(R Z4123 u126 126),Z546,Z546⟩,(R u82 Z1328 82),Z2285,Z3618⟩,⟨Z700,Z1516,Z2624,Z3855⟩,⟨Z949,(R u98 Z1829 98),(R Z2910 u119 119),(R Z3971 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3976 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,Z960,(R u98 Z1840 98),Z2922⟩,⟨⟨Z317,(R Z4048 u124 124),Z317,Z317⟩,(R u82 Z1119 82),Z2103,Z3418⟩,⟨⟨(R Z559 u79 79),Z4128,(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1337 u89 89),Z2307,Z3635⟩,⟨Z707,Z1532,(R (R Z2645 u119 119) u123 123),Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3995,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z999 82),(R (R Z1900 u97 97) u103 103),Z3001⟩,⟨⟨(R u72 Z398 72),Z4065,(R u72 Z398 72),(R u72 Z398 72)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),Z3462⟩,⟨⟨Z600,Z4144,Z600,Z600⟩,Z1395,Z2333,Z3704⟩,⟨(R (R Z750 u31 31) u47 47),Z1647,(R (R Z2721 u55 55) u61 61),Z3925⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4014 u124 124),(R u72 Z184 72),(R u72 Z184 72)⟩,Z1044,(R u98 Z1942 98),(R u59 Z3075 59)⟩,⟨⟨(R u1 Z426 1),(R Z4085 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1215,Z2205,Z3521⟩,⟨⟨Z621,(R Z4160 u124 124),Z621,Z621⟩,Z1437,Z2446,Z3764⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 (R Z1729 u2 2) 34),Z2776,Z3942⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4031,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1076,Z2019,Z3318⟩,⟨⟨Z517,(R (R Z4112 u103 103) u124 124),Z517,Z517⟩,Z1288,Z2235,Z3591⟩,⟨Z664,Z1500,(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R u82 Z903 82),(R (R Z1794 u97 97) u103 103),(R (R Z2883 u55 55) u64 64),(R Z3959 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3980 u79 79) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,Z1854,(R Z2937 u61 61)⟩,⟨⟨(R u72 Z332 72),(R Z4053 u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,Z1129,(R Z2114 u97 97),Z3427⟩,⟨⟨Z569,(R Z4132 u126 126),Z569,Z569⟩,(R u59 Z1351 59),Z2315,Z3642⟩,⟨Z717,(R Z1548 u126 126),Z2664,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3999 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1009 82),(R u34 Z1906 34),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R u72 Z402 72),(R Z4070 u112 112),(R u72 Z402 72),(R u72 Z402 72)⟩,Z1186,(R u98 Z2161 98),Z3467⟩,⟨⟨Z607,Z4148,Z607,Z607⟩,Z1406,Z2342,Z3733⟩,⟨Z781,(R Z1653 u95 95),Z2733,Z3930⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4018,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1052,(R u98 Z1949 98),Z3085⟩,⟨⟨(R u65 Z450 65),Z4097,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u72 Z1222 72),Z2214,Z3538⟩,⟨⟨Z631,(R Z4164 u126 126),Z631,Z631⟩,(R Z1446 u124 124),(R (R Z2459 u47 47) u64 64),Z3774⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),Z2783,Z3946⟩⟩,⟨⟨⟨Z244,Z4035,Z244,Z244⟩,(R u18 Z1087 18),(R u72 Z2056 72),Z3325⟩,⟨⟨Z525,Z4116,Z525,Z525⟩,(R u18 Z1299 18),Z2242,Z3602⟩,⟨(R Z668 u79 79),Z1504,(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),Z2900,(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3984,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z971 18),Z1868,(R (R (R Z2964 u89 89) u123 123) u125 125)⟩,⟨⟨(R u72 Z385 72),Z4057,(R u72 Z385 72),(R u72 Z385 72)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3439⟩,⟨⟨Z588,(R Z4136 u112 112),Z588,Z588⟩,Z1375,(R Z2325 u125 125),Z3670⟩,⟨Z721,Z1617,Z2679,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1021,(R u34 Z1917 34),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u1 Z408 1),Z4074,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1197,(R u59 Z2178 59),Z3493⟩,⟨⟨Z613,(R Z4152 u126 126),Z613,Z613⟩,Z1413,Z2362,Z3741⟩,⟨Z789,(R Z1657 u95 95),(R (R Z2748 u119 119) u125 125),Z3934⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4023,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1063,(R (R Z1982 u47 47) u55 55),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z484 u2 2),(R Z4104 u103 103),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1226,(R Z2221 u123 123),Z3543⟩,⟨Z637,(R (R Z1470 u31 31) u61 61),Z2511,Z3801⟩,⟨(R u18 Z886 18),Z1746,(R Z2801 u126 126),Z3951⟩⟩,⟨⟨⟨Z281,Z4040,Z281,Z281⟩,(R u18 Z1095 18),Z2076,Z3337⟩,⟨⟨Z536,Z4120,Z536,Z536⟩,(R u18 Z1306 18),(R (R Z2270 u112 112) u124 124),Z3615⟩,⟨Z694,Z1512,(R u59 Z2602 59),Z3848⟩,⟨Z917,(R u98 Z1826 98),(R Z2907 u119 119),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3988,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z983 18),Z1887,Z2972⟩,⟨⟨(R u72 Z391 72),Z4061,(R u72 Z391 72),(R u72 Z391 72)⟩,Z1167,(R u34 Z2135 34),Z3452⟩,⟨⟨Z594,(R (R Z4140 u112 112) u126 126),Z594,Z594⟩,(R (R Z1391 u89 89) u123 123),Z2329,Z3686⟩,⟨Z735,(R (R Z1630 u31 31) u64 64),(R Z2699 u124 124),Z3921⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4010,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1032,(R u98 Z1932 98),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u1 Z420 1),(R Z4078 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u72 Z1211 72),(R u59 Z2190 59),Z3500⟩,⟨⟨Z617,(R Z4156 u124 124),Z617,Z617⟩,Z1425,(R (R Z2379 u112 112) u126 126),Z3760⟩,⟨(R u72 Z814 72),(R u34 (R u1 Z1669 1) 34),Z2755,(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4027,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1070,Z2013,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨⟨(R Z509 u66 66),(R Z4108 u103 103),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1236,Z2228,Z3561⟩,⟨Z652,(R (R (R Z1495 u89 89) u95 95) u125 125),(R Z2537 u97 97),Z3809⟩,⟨(R u18 Z894 18),Z1780,Z2871,Z3955⟩⟩,⟨⟨⟨Z293,Z4044,Z293,Z293⟩,(R u82 Z1108 82),Z2093,Z3375⟩,⟨⟨Z547,(R Z4124 u112 112),Z547,Z547⟩,(R u82 Z1329 82),(R (R Z2297 u47 47) u61 61),Z3619⟩,⟨Z701,Z1525,Z2630,Z3856⟩,⟨Z950,(R u98 Z1836 98),Z2912,(R (R Z3972 u79 79) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3977 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z961,(R u98 Z1841 98),(R u59 Z2926 59)⟩,⟨⟨Z318,(R Z4049 u126 126),Z318,Z318⟩,(R u82 Z1120 82),Z2106,Z3420⟩,⟨⟨(R Z560 u79 79),Z4129,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1341,Z2309,Z3637⟩,⟨Z713,Z1534,(R (R Z2646 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3996,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1000 82),(R (R Z1901 u97 97) u103 103),(R (R Z3012 u124 124) u126 126)⟩,⟨⟨(R u72 Z399 72),(R Z4067 u103 103),(R u72 Z399 72),(R u72 Z399 72)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3463⟩,⟨⟨Z601,Z4145,Z601,Z601⟩,Z1400,Z2335,Z3706⟩,⟨Z777,Z1648,(R (R Z2722 u55 55) u61 61),Z3926⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4015 u126 126),(R u72 Z185 72),(R u72 Z185 72)⟩,Z1046,(R u98 Z1943 98),(R u59 Z3079 59)⟩,⟨⟨(R u65 Z437 65),Z4091,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u72 Z1216 72),Z2207,Z3525⟩,⟨⟨Z622,(R Z4161 u126 126),Z622,Z622⟩,(R Z1443 u124 124),Z2453,Z3765⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),Z2778,Z3943⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4032 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),Z2025,Z3319⟩,⟨⟨Z518,(R (R Z4113 u103 103) u126 126),Z518,Z518⟩,(R u18 Z1290 18),Z2236,Z3594⟩,⟨(R Z665 u79 79),Z1501,(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨(R u82 Z906 82),(R (R Z1795 u97 97) u103 103),(R (R Z2884 u55 55) u64 64),(R Z3960 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3981,(R u65 Z28 65),(R u65 Z28 65)⟩,Z966,Z1855,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4054,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1132,(R Z2115 u97 97),Z3428⟩,⟨⟨Z575,(R Z4133 u112 112),Z575,Z575⟩,(R u59 Z1356 59),Z2317,Z3644⟩,⟨Z718,(R Z1551 u126 126),Z2665,Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4000 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1010 82),(R u34 Z1910 34),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u72 Z403 72),Z4071,(R u72 Z403 72),(R u72 Z403 72)⟩,Z1187,Z2166,Z3488⟩,⟨⟨Z610,(R Z4149 u124 124),Z610,Z610⟩,Z1407,Z2343,Z3735⟩,⟨Z783,(R Z1654 u95 95),Z2736,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4019,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1053,(R u98 Z1950 98),Z3091⟩,⟨⟨(R Z455 u89 89),(R Z4099 u124 124),(R Z455 u89 89),(R Z455 u89 89)⟩,Z1223,(R Z2217 u123 123),Z3539⟩,⟨⟨Z632,(R Z4165 u124 124),Z632,Z632⟩,Z1447,(R (R Z2460 u47 47) u64 64),Z3794⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),Z2789,Z3947⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),Z4036,(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,(R u18 Z1088 18),(R (R Z2058 u103 103) u112 112),Z3327⟩,⟨⟨Z529,Z4117,Z529,Z529⟩,(R u18 Z1302 18),Z2247,Z3604⟩,⟨(R Z670 u79 79),Z1507,(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨(R u82 Z912 82),(R u34 Z1803 34),Z2903,(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3985,Z88,Z88⟩,(R u18 Z972 18),Z1874,Z2965⟩,⟨⟨(R u72 Z386 72),Z4058,(R u72 Z386 72),(R u72 Z386 72)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2126 34),Z3445⟩,⟨⟨Z590,(R Z4137 u112 112),Z590,Z590⟩,(R (R Z1388 u89 89) u95 95),(R Z2326 u125 125),Z3680⟩,⟨Z722,Z1620,Z2680,Z3918⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4007,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,(R u34 Z1918 34),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u1 Z411 1),Z4075,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1200,Z2179,Z3495⟩,⟨⟨Z614,Z4153,Z614,Z614⟩,Z1418,Z2364,Z3756⟩,⟨Z790,(R u34 (R u1 Z1663 1) 34),(R (R Z2750 u119 119) u125 125),Z3935⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4024,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1064,(R (R Z1983 u47 47) u55 55),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z486,(R (R Z4105 u103 103) u112 112),Z486,Z486⟩,(R u72 Z1227 72),(R Z2222 u123 123),Z3551⟩,⟨Z643,(R (R Z1471 u31 31) u61 61),Z2512,Z3803⟩,⟨(R u18 Z887 18),Z1751,(R Z2804 u126 126),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z282,(R Z4041 u112 112),Z282,Z282⟩,Z1100,Z2083,Z3339⟩,⟨⟨Z541,Z4121,Z541,Z541⟩,Z1311,(R (R Z2275 u112 112) u124 124),Z3616⟩,⟨Z695,Z1513,(R u59 Z2614 59),Z3849⟩,⟨Z941,(R u98 Z1827 98),(R Z2908 u119 119),(R (R Z3969 u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3991,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z985 18),Z1888,Z2977⟩,⟨⟨(R u72 Z392 72),Z4062,(R u72 Z392 72),(R u72 Z392 72)⟩,(R Z1176 u95 95),(R u34 Z2137 34),Z3456⟩,⟨⟨Z595,Z4141,Z595,Z595⟩,(R (R Z1392 u95 95) u123 123),Z2330,Z3688⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),Z2700,Z3922⟩⟩,⟨⟨⟨Z149,Z4011,Z149,Z149⟩,Z1038,(R u98 Z1936 98),(R u59 Z3042 59)⟩,⟨⟨(R u1 Z421 1),(R Z4079 u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1212,Z2197,Z3505⟩,⟨⟨Z618,(R Z4157 u126 126),Z618,Z618⟩,Z1426,(R (R Z2381 u112 112) u126 126),Z3761⟩,⟨Z815,(R u34 Z1719 34),Z2761,(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4028,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1072,Z2014,(R u127 Z3299 127)⟩,⟨⟨(R Z510 u66 66),(R Z4109 u103 103),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1242,Z2229,Z3568⟩,⟨Z653,(R (R (R Z1496 u89 89) u95 95) u125 125),(R Z2538 u97 97),Z3813⟩,⟨(R u18 (R Z900 u2 2) 18),Z1781,Z2878,Z3956⟩⟩,⟨⟨⟨Z300,Z4045,Z300,Z300⟩,(R u82 Z1109 82),Z2094,Z3378⟩,⟨⟨Z548,Z4125,Z548,Z548⟩,(R u82 Z1331 82),(R (R Z2299 u47 47) u61 61),Z3620⟩,⟨Z703,Z1527,Z2636,Z3857⟩,⟨Z951,(R u98 Z1837 98),(R u59 Z2914 59),(R Z3973 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
