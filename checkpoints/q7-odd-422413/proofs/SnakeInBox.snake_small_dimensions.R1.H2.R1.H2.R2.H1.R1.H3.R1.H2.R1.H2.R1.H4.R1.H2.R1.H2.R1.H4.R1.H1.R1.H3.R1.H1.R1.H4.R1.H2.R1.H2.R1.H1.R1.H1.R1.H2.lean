import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2401217 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 9664503824) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831861259) (lf 12175202411205714526218) (lf 1666395641519685682)) (node (node (lf 96216999387275) (lf 12482723875) (lf 96216999387275) (lf 96216999387275)) (lf 92484965266054652776169490) (lf 1744981) (lf 139104060407996)) (node (node (lf 31338296188951) (lf 15369502784) (lf 31338296188951) (lf 31338296188951)) (lf 101717107875993) (lf 139103053652125) (lf 3326259)) (node (lf 4362346527) (lf 1532087) (lf 8855486620552901755048) (lf 3539297))) (node (node (node (lf 9597689991) (lf 117657945423896) (lf 9597689991) (lf 9597689991)) (lf 3288702989) (lf 15906480331) (lf 68727597867061)) (node (node (lf 1812127763) (lf 16241680498) (lf 1812127763) (lf 1812127763)) (lf 4094107701) (lf 1761367) (lf 3187075)) (node (node (lf 17044376608779) (lf 16912449603) (lf 17044376608779) (lf 17044376608779)) (lf 32439015923739) (lf 106994141352965631956762658) (lf 3244349)) (node (lf 352291) (lf 680003) (lf 129758144315562) (lf 3178861))) (node (node (node (lf 1006739467) (lf 10469531676) (lf 1006739467) (lf 1006739467)) (lf 11745452199) (lf 12322848423038629232654) (lf 9298276040563618513076)) (node (node (lf 7748434236364146507923) (lf 16241770610) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 136903762043081) (lf 3522841)) (node (node (lf 85837127663781805736280076) (lf 136353804124246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738222026781) (lf 57731273482311) (lf 3293511)) (node (lf 1876149) (lf 56630687899719) (lf 139104127639725) (lf 3539315))) (node (node (node (lf 13624500363) (lf 12885426206) (lf 13624500363) (lf 13624500363)) (lf 106114751766673) (lf 114912656949392) (lf 136904768684216)) (node (node (lf 47830836371475) (lf 105565599039546) (lf 47830836371475) (lf 47830836371475)) (lf 35737953558569) (lf 14765605018) (lf 3309861)) (node (node (lf 18144022454287) (lf 136354877866086) (lf 18144022454287) (lf 18144022454287)) (lf 139100906021037) (lf 66527500755017) (lf 3359063)) (node (lf 3825541159) (lf 7047094345) (lf 13577380161131920359472) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 133050571571216) (lf 1204363) (lf 1204363)) (lf 102815948431499) (lf 129206375243915) (lf 134706483585203)) (node (node (lf 82209907429036952849072140) (lf 639011) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 133603213615283) (lf 6241820693) (lf 25636634718)) (node (node (lf 119307280507017) (lf 133053792796736) (lf 119307280507017) (lf 119307280507017)) (lf 136902151184565) (lf 778271) (lf 3424567)) (node (lf 2214830097) (lf 1581121) (lf 59930565173323) (lf 3359079))) (node (node (node (lf 11208351879) (lf 128653061865496) (lf 11208351879) (lf 11208351879)) (lf 12684992683) (lf 14027432077) (lf 112434676557187076642734132)) (node (node (lf 5570256915) (lf 16912769148) (lf 5570256915) (lf 5570256915)) (lf 93091568025198314593337364) (lf 1540282755446259734) (lf 3293443)) (node (node (lf 10404098780955983101962) (lf 15435874382) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 1414163272302936090) (lf 1089997568963535010) (lf 3440961)) (node (lf 1400995) (lf 696397) (lf 68727060930667) (lf 3285391))) (node (node (node (lf 2885902347) (lf 15369207836) (lf 2885902347) (lf 2885902347)) (lf 35737416605713) (lf 5436465225) (lf 2039929)) (node (node (lf 99516339658901) (lf 105565330604086) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828646) (lf 136903761928345) (lf 3490077)) (node (node (lf 121506572230797) (lf 15705350250) (lf 121506572230797) (lf 121506572230797)) (lf 68723570860077) (lf 1612345298024710182) (lf 3342667)) (node (lf 56628540137479) (lf 56630151012359) (lf 132507057627309) (lf 3342709))) (node (node (node (lf 95118293082253) (lf 827422) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607913) (lf 12470386349580669698066) (lf 68727329235005)) (node (node (lf 47832447049751) (lf 12483076154) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136281) (lf 8389369941) (lf 3260711)) (node (node (lf 10551960966121102983182) (lf 136355146301546) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 106115557073053) (lf 108807456308923179341512744) (lf 3490135)) (node (lf 7046832169) (lf 15638012103) (lf 132506990739664) (lf 3506559)))) (node (node (node (node (lf 1105927) (lf 10200793112) (lf 1105927) (lf 1105927)) (lf 6862972516324592599178) (lf 5436448843) (lf 133605831098546)) (node (node (lf 6493974569610265067656) (lf 1876003) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133603213598867) (lf 14295916693) (lf 8658067521)) (node (node (lf 119309428007049) (lf 14362001475) (lf 119309428007049) (lf 119309428007049)) (lf 136902151184537) (lf 6241787937) (lf 3211577)) (node (lf 4362346513) (lf 35737953509409) (lf 1630362445917274154) (lf 3178857))) (node (node (node (lf 13356032135) (lf 138548666662936) (lf 13356032135) (lf 13356032135)) (lf 11879686285) (lf 8707854109071898132620) (lf 139104664576213)) (node (node (lf 12013707411) (lf 1425475) (lf 12013707411) (lf 12013707411)) (lf 16443154611) (lf 118211661586583) (lf 3482023)) (node (node (lf 102814874558603) (lf 16643981390) (lf 102814874558603) (lf 102814874558603)) (lf 12550824107) (lf 860261) (lf 3547567)) (node (lf 10773348927599370633250) (lf 1876169) (lf 68727060930605) (lf 3457393))) (node (node (node (lf 10403029131) (lf 133051376877596) (lf 10403029131) (lf 10403029131)) (lf 62126769446929) (lf 7583965261) (lf 1693423836756607032)) (node (node (lf 1237015) (lf 12214640694) (lf 1237015) (lf 1237015)) (lf 12416639155) (lf 1117012018962432152) (lf 3440927)) (node (node (lf 121508719730829) (lf 16242221170) (lf 121508719730829) (lf 121508719730829)) (lf 68723839311917) (lf 127558852821158) (lf 3490127)) (node (lf 127005875314855) (lf 118210990497927) (lf 9298240007367613317292) (lf 3449251))) (node (node (node (lf 918828892453707914) (lf 16107044894) (lf 918828892453707914) (lf 918828892453707914)) (lf 1466419) (lf 118211795902611) (lf 14020102025498287898684)) (node (node (lf 118207768879239) (lf 131953878499386) (lf 118207768879239) (lf 118207768879239)) (lf 66524816023593) (lf 8389369885) (lf 3244331)) (node (node (lf 18144022470681) (lf 138554572243056) (lf 18144022470681) (lf 18144022470681)) (lf 139100905906333) (lf 132506789404873) (lf 3293533)) (node (lf 15637749927) (lf 14027399305) (lf 132506722107568) (lf 9663963152)))) (node (node (node (node (lf 4764852231) (lf 102264782405656) (lf 4764852231) (lf 4764852231)) (lf 4094009387) (lf 7315529805) (lf 66528306159669)) (node (node (lf 7674638256168252850312) (lf 15704809578) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8929061900174174208146) (lf 16443482325) (lf 1056881)) (node (node (lf 7969822186296669536392) (lf 15704342595) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 1585337443887480864) (lf 3391803)) (node (lf 106113677861009) (lf 11806492703664302850080) (lf 130307900137643) (lf 3359083))) (node (node (node (lf 110512261177481) (lf 11678220316) (lf 110512261177481) (lf 110512261177481)) (lf 15906218125) (lf 43435743043599) (lf 139104933028021)) (node (node (lf 14161207443) (lf 1876142) (lf 14161207443) (lf 14161207443)) (lf 12685058197) (lf 118761685827734) (lf 3178765)) (node (node (lf 12550627467) (lf 126458199326806) (lf 12550627467) (lf 12550627467)) (lf 846779546229620890) (lf 1908965) (lf 3260741)) (node (lf 1482921) (lf 125358554317000) (lf 139104396091627) (lf 3359091))) (node (node (node (lf 11476787339) (lf 1335326) (lf 11476787339) (lf 11476787339)) (lf 97318524493969) (lf 101553901283135817486237712) (lf 136905574121688)) (node (node (lf 30238650343447) (lf 131953610063926) (lf 30238650343447) (lf 30238650343447)) (lf 100617327796375) (lf 14832722075) (lf 3178789)) (node (node (lf 8117414157133615939724) (lf 16913309820) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472891) (lf 1908841) (lf 3162451)) (node (lf 127005875298439) (lf 126457260597382) (lf 62129454063665) (lf 3375485))) (node (node (node (lf 43432789811215) (lf 1425443) (lf 43432789811215) (lf 43432789811215)) (lf 32439284424723) (lf 14430134419) (lf 139104127525053)) (node (node (lf 819738705199775878) (lf 12885450816) (lf 819738705199775878) (lf 819738705199775878)) (lf 94300641436780481642561560) (lf 16980353229) (lf 3244337)) (node (lf 35736342749209) (lf 9298023808194401632412) (lf 136905372803273) (lf 3408225)) (node (lf 15637749897) (lf 8560262142083443769480) (lf 64329148555315) (lf 105562780467216))))) (node (node (node (node (node (lf 1138823) (lf 126453501706256) (lf 1138823) (lf 1138823)) (lf 10994520700901422022666) (lf 12175328511995280900106) (lf 1666395090623021106)) (node (node (lf 96216999387271) (lf 12483584058) (lf 96216999387271) (lf 96216999387271)) (lf 92487031301390908245950482) (lf 6241820755) (lf 1139544861982818492)) (node (node (lf 10330428900450345598996) (lf 126456722931776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 136901614297257) (lf 1135028616360984732) (lf 3391797)) (node (lf 35736342732825) (lf 1532079) (lf 9150634525732254580904) (lf 3162467))) (node (node (node (lf 10134560903) (lf 10201374744) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 13758980237) (lf 66528305913909)) (node (node (lf 3422740499) (lf 16643981347) (lf 3422740499) (lf 3422740499)) (lf 7852204085) (lf 47834326425623) (lf 3195139)) (node (node (lf 32437673631771) (lf 14362001486) (lf 32437673631771) (lf 32437673631771)) (lf 11584825526706189451290) (lf 106994141370980030466244642) (lf 3350935)) (node (lf 417827) (lf 811075) (lf 1062978719843958954) (lf 3244397))) (node (node (node (lf 1812062219) (lf 10469621788) (lf 1812062219) (lf 1812062219)) (lf 11745452175) (lf 1712209) (lf 9150688575524852891828)) (node (node (lf 46732801122323) (lf 16644423800) (lf 46732801122323) (lf 46732801122323)) (lf 31339772796967) (lf 119311441666201) (lf 3244315)) (node (node (lf 86322065875085) (lf 138552827412566) (lf 86322065875085) (lf 86322065875085)) (lf 68723839311931) (lf 1612345848116297798) (lf 3424585)) (node (lf 1026919682631073954) (lf 56629748359175) (lf 130307900154029) (lf 3178869))) (node (node (node (lf 7453250302387237781643) (lf 548894) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132504104607917) (lf 1728595) (lf 1121530463204868280)) (node (node (lf 47832446984211) (lf 12482797626) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558553) (lf 120960373571738) (lf 3326245)) (node (node (lf 18144022421519) (lf 138553901154406) (lf 18144022421519) (lf 18144022421519)) (lf 139100906021021) (lf 66527500754985) (lf 3408215)) (node (lf 2751782921) (lf 12101532530700077023240) (lf 132507057856721) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 136349106503696) (lf 1335435) (lf 1335435)) (lf 129204227498123) (lf 15772246155) (lf 134156727894226)) (node (node (lf 97316511015053) (lf 1335374) (lf 97316511015053) (lf 97316511015053)) (lf 133602810945683) (lf 14564368595) (lf 8658067577)) (node (node (lf 119309428007063) (lf 136352327729216) (lf 119309428007063) (lf 119309428007063)) (lf 136901614280857) (lf 6376054863) (lf 3473719)) (node (lf 4362346525) (lf 35738222010417) (lf 58830516477995) (lf 3424615))) (node (node (node (lf 13355835527) (lf 131951596797976) (lf 13355835527) (lf 13355835527)) (lf 11611234445) (lf 15906611405) (lf 139104933028083)) (node (node (lf 5570453523) (lf 12215238710) (lf 5570453523) (lf 5570453523)) (lf 12416622771) (lf 12617996332616565440534) (lf 3326211)) (node (node (lf 10404224881745549475850) (lf 15704342606) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 1414162721943142426) (lf 1089999767986790562) (lf 3473729)) (node (lf 1466531) (lf 11953940565911115726914) (lf 68726792478797) (lf 3375473))) (node (node (node (lf 5033385995) (lf 126454307012636) (lf 5033385995) (lf 5033385995)) (lf 62126769446957) (lf 7583965263) (lf 66528306077753)) (node (node (lf 117108525703317) (lf 12214362166) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501828630) (lf 1117012018962530504) (lf 3522845)) (node (node (lf 103914654638221) (lf 16107044965) (lf 103914654638221) (lf 103914654638221)) (lf 68723570860061) (lf 128108608643271) (lf 3359055)) (node (lf 10846928731713944436742) (lf 98531217785703672605851654) (lf 139104127393965) (lf 3252619))) (node (node (node (lf 112710479126669) (lf 1875998) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 12470512450370236071954) (lf 14020102025498824900700)) (node (node (lf 47832446984199) (lf 15369453626) (lf 47832446984199) (lf 47832446984199)) (lf 35737953542169) (lf 6241820701) (lf 3309863)) (node (node (lf 10551960966121102950414) (lf 138554169589866) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 139101174472877) (lf 108807751456828358694338600) (lf 3539287)) (node (lf 7046897705) (lf 13490512009) (lf 132506990739632) (lf 3539327)))) (node (node (node (node (lf 1006706695) (lf 10200834072) (lf 1006706695) (lf 1006706695)) (lf 8633913990596238000266) (lf 6241755211) (lf 2007157)) (node (node (lf 7674566190327676371080) (lf 1876131) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 6863008549520194945170) (lf 14832836821) (lf 8658034801)) (node (node (lf 6789122479188201341064) (lf 827459) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 1585337443887579216) (lf 3277113)) (node (lf 88521223381137) (lf 11806492703664571351088) (lf 1630361895557480490) (lf 3211625))) (node (node (node (lf 84122371432583) (lf 10469228572) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 44535523139655) (lf 139104664576181)) (node (node (lf 14161191059) (lf 1425486) (lf 14161191059) (lf 14161191059)) (lf 12685090997) (lf 118761685926086) (lf 3514795)) (node (node (lf 10537361547) (lf 16912449614) (lf 10537361547) (lf 10537361547)) (lf 12550824091) (lf 893029) (lf 3178821)) (node (lf 1417379) (lf 1745101) (lf 68726792233005) (lf 3482023))) (node (node (node (lf 11476770955) (lf 136349911810076) (lf 11476770955) (lf 11476770955)) (lf 11216124826914660876304) (lf 7583965257) (lf 1693423836756508728)) (node (node (lf 17044108140563) (lf 15369420854) (lf 17044108140563) (lf 17044108140563)) (lf 101717107957911) (lf 1117012018828214424) (lf 3473695)) (node (node (lf 6936696433977169445004) (lf 16643981413) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311901) (lf 1044962122311188646) (lf 3539279)) (node (lf 127004935774343) (lf 127007083520135) (lf 1974385) (lf 3539321))) (node (node (node (lf 1171471) (lf 16241279006) (lf 1171471) (lf 1171471)) (lf 32439284441139) (lf 16309199059) (lf 139104664527069)) (node (node (lf 118209782161559) (lf 133053390143546) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023577) (lf 12839492372788570325020) (lf 3309867)) (node (node (lf 18144022470673) (lf 136355683172466) (lf 18144022470673) (lf 18144022470673)) (lf 7084401006900703232156) (lf 132506789404841) (lf 3342685)) (node (lf 12416589993) (lf 15638143177) (lf 1085497268139327664) (lf 11678122000)))) (node (node (node (node (lf 2617434119) (lf 105563317338136) (lf 2617434119) (lf 2617434119)) (lf 3020251149) (lf 7315628109) (lf 68727329415253)) (node (node (lf 7674638256168252833928) (lf 16107044899) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8929061901273685835922) (lf 14832803989) (lf 8657969217)) (node (node (lf 7969822190145161576584) (lf 16107044931) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064487979) (lf 1859683) (lf 3440955)) (node (lf 105563922071704) (lf 869298094524989600) (lf 129207851638955) (lf 3391851))) (node (node (node (lf 900812294115631238) (lf 100066027552796) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879702699) (lf 12322848423588720623686) (lf 136905641074869)) (node (node (lf 12013756563) (lf 15436464230) (lf 12013756563) (lf 12013756563)) (lf 16443220149) (lf 118211594469526) (lf 3244303)) (node (node (lf 837755303000948874) (lf 128657222615126) (lf 837755303000948874) (lf 837755303000948874)) (lf 1548349) (lf 1941733) (lf 3293509)) (node (lf 1876137) (lf 1630279) (lf 132507057873101) (lf 3391859))) (node (node (node (lf 13624270987) (lf 1425438) (lf 13624270987) (lf 13624270987)) (lf 132503030849705) (lf 132505178579089) (lf 136905574121656)) (node (node (lf 47830836387863) (lf 133053121708086) (lf 47830836387863) (lf 47830836387863)) (lf 1515577) (lf 14765670602) (lf 3195173)) (node (node (lf 8117414155484147122316) (lf 128658296356966) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399665309) (lf 66528037642343) (lf 3277139)) (node (lf 6715398561535624495238) (lf 1646665) (lf 13577380161132188991568) (lf 3391869))) (node (node (node (lf 43432789794827) (lf 1425571) (lf 43432789794827) (lf 43432789794827)) (lf 63225878470707) (lf 133605092909203) (lf 139104597410012)) (node (node (lf 963870385950048390) (lf 12885540928) (lf 963870385950048390) (lf 963870385950048390)) (lf 101717107974297) (lf 14832738461) (lf 3162419)) (node (lf 2214846489) (lf 1581243) (lf 136905372803241) (lf 3440993)) (node (lf 8560118009301034123400) (lf 1663051) (lf 64329148424243) (lf 9664225296))))) (node (node (node (node (node (lf 1204359) (lf 128652524994576) (lf 1204359) (lf 1204359)) (lf 10994736873683535806474) (lf 15772262603) (lf 134706483716307)) (node (node (lf 1187857) (lf 12885426211) (lf 1187857) (lf 1187857)) (lf 133602945179827) (lf 7852433491) (lf 1139544861982818492)) (node (node (lf 84122774184073) (lf 128655746220096) (lf 84122774184073) (lf 84122774184073)) (lf 136901614297241) (lf 778327) (lf 3359031)) (node (lf 2214830105) (lf 1499311) (lf 9150666052578913616040) (lf 3309923))) (node (node (node (lf 13355786375) (lf 15369175064) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 14832771277) (lf 112434528969722038816768052)) (node (node (lf 5570224147) (lf 16644333688) (lf 5570224147) (lf 5570224147)) (lf 4094074901) (lf 1540282755446358086) (lf 3227907)) (node (node (lf 32437673615379) (lf 827470) (lf 32437673615379) (lf 32437673615379)) (lf 1414163272303001642) (lf 133606435250403) (lf 3375425)) (node (lf 811043) (lf 630857) (lf 129207784521898) (lf 3309933))) (node (node (node (lf 2885804043) (lf 117658213859356) (lf 2885804043) (lf 2885804043)) (lf 792729753094504590) (lf 5436465229) (lf 9298262528114529304756)) (node (node (lf 86321931657363) (lf 16912859260) (lf 86321931657363) (lf 86321931657363)) (lf 31339772796951) (lf 136903762043033) (lf 3277083)) (node (node (lf 103914386186389) (lf 15435874405) (lf 103914386186389) (lf 103914386186389)) (lf 33539064504349) (lf 1612345848116297766) (lf 3162443)) (node (lf 1368103) (lf 56630687948871) (lf 139104396091597) (lf 3277173))) (node (node (node (lf 9887797121271134789642) (lf 639006) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 132503030833297) (lf 63227757764691) (lf 2072701)) (node (node (lf 30238650327047) (lf 12482887738) (lf 30238650327047) (lf 30238650327047)) (lf 66524816023607) (lf 14094516378) (lf 3162407)) (node (node (lf 17044242358287) (lf 131957099724906) (lf 17044242358287) (lf 17044242358287)) (lf 106115557138589) (lf 66528037642313) (lf 3424599)) (node (lf 7046766631) (lf 14027399367) (lf 132507057856689) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 138548129792016) (lf 1335443) (lf 1335443)) (lf 129204361715851) (lf 128656552321162) (lf 134156727894194)) (node (node (lf 114908697059465) (lf 14362001443) (lf 114908697059465) (lf 114908697059465)) (lf 133603213631667) (lf 14832804051) (lf 8658067569)) (node (node (lf 101715094446217) (lf 138551351017536) (lf 101715094446217) (lf 101715094446217)) (lf 106115288604825) (lf 6376054815) (lf 3506487)) (node (lf 2214797329) (lf 35738222010401) (lf 1630362445917470794) (lf 3457383))) (node (node (node (lf 11208417415) (lf 133051108442136) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 14832738445) (lf 136905641320661)) (node (node (lf 10134659219) (lf 12483674170) (lf 10134659219) (lf 10134659219)) (lf 12685058227) (lf 119311441748167) (lf 3350935)) (node (node (lf 102814874558611) (lf 16107044942) (lf 102814874558611) (lf 102814874558611)) (lf 12685107379) (lf 1876069) (lf 3506497)) (node (lf 1859747) (lf 1679561) (lf 68726792478765) (lf 3408241))) (node (node (node (lf 5033517067) (lf 128653330300956) (lf 5033517067) (lf 5033517067)) (lf 35737416572945) (lf 5436465169) (lf 1693423836756607080)) (node (node (lf 954862087250813074) (lf 12214452278) (lf 954862087250813074) (lf 954862087250813074)) (lf 1396146674501730326) (lf 977398781112287384) (lf 3359007)) (node (node (lf 103914386137229) (lf 16108003440) (lf 103914386137229) (lf 103914386137229)) (lf 68723839311925) (lf 128108608643239) (lf 3440975)) (node (lf 10847144904496058220550) (lf 98531217821732469624815622) (lf 8855504637150434525356) (lf 3375481))) (node (node (node (lf 112711552966797) (lf 15435874334) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607889) (lf 14430150867) (lf 14020102025498824900668)) (node (node (lf 118207768879251) (lf 126456320278586) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023605) (lf 8389369933) (lf 3326247)) (node (node (lf 10551960965571011592206) (lf 133057014022256) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 139101174472861) (lf 108807751488355205353373736) (lf 3244381)) (node (lf 11879653543) (lf 14564335817) (lf 1085497268139327664) (lf 85771570872336)))) (node (node (node (node (lf 1543626759) (lf 11678187544) (lf 1543626759) (lf 1543626759)) (lf 1417261) (lf 7315497035) (lf 68727597867123)) (node (node (lf 7674638247921714299016) (lf 15435874339) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8929061901273753084066) (lf 16443449557) (lf 1056889)) (node (node (lf 7969714099905612644488) (lf 1876035) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7084382990303170461848) (lf 1585337443887579168) (lf 3309881)) (node (lf 106113677893785) (lf 11806492703664571351072) (lf 130307900334283) (lf 3309929))) (node (node (node (lf 92919001391241) (lf 10469269532) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 44535523139599) (lf 134706483601589)) (node (node (lf 10403111059) (lf 14362722390) (lf 10403111059) (lf 10403111059)) (lf 12416622741) (lf 118761685926038) (lf 3547567)) (node (node (lf 12550643867) (lf 14362124374) (lf 12550643867) (lf 12550643867)) (lf 12550758555) (lf 958565) (lf 3195205)) (node (lf 1482915) (lf 1876173) (lf 110016382146554406048989228) (lf 3506545))) (node (node (node (lf 13624254603) (lf 138548935098396) (lf 13624254603) (lf 13624254603)) (lf 97318524526737) (lf 5436416017) (lf 136905641238745)) (node (node (lf 47830433718291) (lf 126456051843126) (lf 47830433718291) (lf 47830433718291)) (lf 12416639143) (lf 14832787659) (lf 3490079)) (node (node (lf 8117288054694580748428) (lf 16644874360) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 95507501207548606221221916) (lf 127558852591782) (lf 3178833)) (node (lf 127005875364007) (lf 127008023044231) (lf 62129722695729) (lf 3187075))) (node (node (node (lf 17043571204103) (lf 16643981342) (lf 17043571204103) (lf 17043571204103)) (lf 32439150206995) (lf 14295916691) (lf 139104664527037)) (node (node (lf 118209782145171) (lf 136351925076026) (lf 118209782145171) (lf 118209782145171)) (lf 94298575369917379513745432) (lf 16980353237) (lf 3326251)) (node (node (lf 35736342749213) (lf 138554706460786) (lf 35736342749213) (lf 35736342749213)) (lf 9298023808194401697964) (lf 136904835915977) (lf 3318163)) (node (lf 15637815465) (lf 14564270217) (lf 1990771) (lf 100065222246416)))) (node (node (node (node (lf 4764917767) (lf 10201096216) (lf 4764917767) (lf 4764917767)) (lf 7315234859) (lf 14027432139) (lf 68727329415221)) (node (node (lf 1204243) (lf 16107462768) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 16443416725) (lf 1056833)) (node (node (lf 7969822190145161560200) (lf 16241279043) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064487963) (lf 63229100089443) (lf 3506491)) (node (lf 105563922038928) (lf 581699) (lf 129758144512202) (lf 3441003))) (node (node (node (lf 900812294652502150) (lf 102265050841116) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879702695) (lf 12322848423588720623630) (lf 139104664330421)) (node (node (lf 14161240211) (lf 15704899690) (lf 14161240211) (lf 14161240211)) (lf 16443154581) (lf 136903762043093) (lf 3457297)) (node (node (lf 1286173) (lf 131955757547606) (lf 1286173) (lf 1286173)) (lf 35738222026805) (lf 2007269) (lf 3342661)) (node (lf 1482925) (lf 47834058006599) (lf 132507057873069) (lf 3424627))) (node (node (node (lf 11476885643) (lf 12214255646) (lf 11476885643) (lf 11476885643)) (lf 106114751783057) (lf 132505178546321) (lf 136905573990584)) (node (node (lf 47832447000599) (lf 136351656640566) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558581) (lf 120960373571738) (lf 3227941)) (node (node (lf 8117414157133615890572) (lf 131956831289446) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021045) (lf 62129454243913) (lf 3293523)) (node (lf 1384489) (lf 5436416071) (lf 13577380161132188991536) (lf 3416479))) (node (node (node (lf 43432789794823) (lf 12214255651) (lf 43432789794823) (lf 43432789794823)) (lf 63225610002451) (lf 16309182611) (lf 139104597409980)) (node (node (lf 1253401) (lf 117660629778496) (lf 1253401) (lf 1253401)) (lf 136901614297269) (lf 16980353181) (lf 3277107)) (node (lf 35736342749201) (lf 1581239) (lf 132506789159081) (lf 3490145)) (node (lf 1400875) (lf 58829174317131) (lf 1666395641519816786) (lf 9664315408))))) (node (node (node (node (node (lf 1335431) (lf 131951059927056) (lf 1335431) (lf 1335431)) (lf 129204361732267) (lf 13758980235) (lf 134706483716275)) (node (node (lf 26940249612303) (lf 12886237248) (lf 26940249612303) (lf 26940249612303)) (lf 102816485367955) (lf 7852499029) (lf 1056863)) (node (node (lf 101715094462613) (lf 131954281152576) (lf 101715094462613) (lf 101715094462613)) (lf 106115288703129) (lf 778319) (lf 3408183)) (node (lf 35736342732817) (lf 105565600006318) (lf 1925227) (lf 3342691))) (node (node (node (lf 10134610055) (lf 126454038577176) (lf 10134610055) (lf 10134610055)) (lf 11879686315) (lf 15906513101) (lf 112434676543674628493180980)) (node (node (lf 3422773267) (lf 16912449571) (lf 3422773267) (lf 3422773267)) (lf 7852236853) (lf 1540282755446358038) (lf 3260675)) (node (node (lf 32437673615371) (lf 1876046) (lf 32437673615371) (lf 32437673615371)) (lf 1414163272303001626) (lf 1053968771944571042) (lf 3408193)) (node (lf 1368227) (lf 696393) (lf 1941613) (lf 3342701))) (node (node (node (lf 5033287691) (lf 10469810204) (lf 5033287691) (lf 5033287691)) (lf 1450033) (lf 62127843434573) (lf 9298276040562678857908)) (node (node (lf 117108257235091) (lf 102266795671606) (lf 117108257235091) (lf 117108257235091)) (lf 31339772698647) (lf 136903762026649) (lf 3293467)) (node (node (lf 103914386186381) (lf 15704342629) (lf 103914386186381) (lf 103914386186381)) (lf 68723570860085) (lf 1612345848116068390) (lf 3244363)) (node (lf 56628540153895) (lf 47834057990151) (lf 139104396091565) (lf 3309941))) (node (node (node (lf 86321394720907) (lf 14362001438) (lf 86321394720907) (lf 86321394720907)) (lf 106114751733905) (lf 63227757748243) (lf 68727329366109)) (node (node (lf 47830836371463) (lf 117660227125306) (lf 47830836371463) (lf 47830836371463)) (lf 66524279136297) (lf 1810525) (lf 3211559)) (node (node (lf 10551960966121102983190) (lf 133056611369066) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 139101174472885) (lf 66528037642281) (lf 3473751)) (node (lf 3825606697) (lf 14564270279) (lf 132507057660081) (lf 3473791)))) (node (node (node (node (lf 89070240874630) (lf 85772107743256) (lf 89070240874630) (lf 89070240874630)) (lf 129205167022219) (lf 1679437) (lf 134156727763122)) (node (node (lf 97316510998665) (lf 14362632278) (lf 97316510998665) (lf 97316510998665)) (lf 133602945163411) (lf 16443416787) (lf 1056893)) (node (node (lf 119307280490633) (lf 639043) (lf 119307280490633) (lf 119307280490633)) (lf 136902151184553) (lf 6375989279) (lf 3522871)) (node (lf 4362346521) (lf 35738221944865) (lf 1630362445917470762) (lf 3539303))) (node (node (node (lf 13355901063) (lf 136349643374616) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 15906480269) (lf 136905641320629)) (node (node (lf 10403094675) (lf 12886327360) (lf 10403094675) (lf 10403094675)) (lf 12148170901) (lf 119311441649815) (lf 3449251)) (node (node (lf 10537361555) (lf 16241279054) (lf 10537361555) (lf 10537361555)) (lf 103916399648939) (lf 827491) (lf 3522881)) (node (lf 434217) (lf 1745097) (lf 68727060930637) (lf 3441009))) (node (node (node (lf 9597722763) (lf 131951865233436) (lf 9597722763) (lf 9597722763)) (lf 62126769446953) (lf 62127843434513) (lf 13872528070710125199416)) (node (node (lf 954862087519248530) (lf 117659958689846) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146124410372118) (lf 1117012018962530456) (lf 3408159)) (node (node (lf 121508719730837) (lf 16241279077) (lf 121508719730837) (lf 121508719730837)) (lf 35738221912093) (lf 127558852821190) (lf 3457359)) (node (lf 127005338443943) (lf 127008023060679) (lf 9298226494919463764140) (lf 3424633))) (node (node (node (lf 918828891648401546) (lf 15704342558) (lf 918828891648401546) (lf 918828891648401546)) (lf 7084346957107568115856) (lf 133605092925651) (lf 14020102025498824769596)) (node (node (lf 100615582834823) (lf 128655343566906) (lf 100615582834823) (lf 100615582834823)) (lf 35737953443865) (lf 6241755165) (lf 3162411)) (node (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 136905372803303) (lf 3277149)) (node (lf 12416524455) (lf 15638077641) (lf 132506990543024) (lf 9663922192)))) (node (node (node (node (lf 2617368583) (lf 100065759117336) (lf 2617368583) (lf 2617368583)) (lf 3288703019) (lf 6241787981) (lf 66528306159701)) (node (node (lf 7674638256168252850316) (lf 15704342563) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8929043885775664726162) (lf 14564368533) (lf 8658034753)) (node (node (lf 7969822190145161576596) (lf 15435874371) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9150449853405433594024) (lf 12987084340327048937504) (lf 3359035)) (node (lf 106113677893777) (lf 11806492703664571285536) (lf 130307900334251) (lf 3342697))) (node (node (node (lf 110511187435657) (lf 10940022812) (lf 110511187435657) (lf 110511187435657)) (lf 15906349229) (lf 44535523106831) (lf 139104933028053)) (node (node (lf 12013723795) (lf 1425509) (lf 12013723795) (lf 12013723795)) (lf 16443187381) (lf 972895731106496662) (lf 3383707)) (node (node (lf 12550627475) (lf 15369683030) (lf 12550627475) (lf 12550627475)) (lf 102816351084699) (lf 1876195) (lf 3227973)) (node (lf 1417385) (lf 1876181) (lf 110016824881924623227781164) (lf 3539313))) (node (node (node (lf 10403045515) (lf 286750) (lf 10403045515) (lf 10403045515)) (lf 132503030849709) (lf 7583965201) (lf 136905641238713)) (node (node (lf 17044108140551) (lf 128655075131446) (lf 17044108140551) (lf 17044108140551)) (lf 101717107859607) (lf 14832787611) (lf 3522847)) (node (node (lf 8117414157133615939732) (lf 16912449637) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 127008761233574) (lf 3260753)) (node (lf 127005338427527) (lf 117661167575174) (lf 62129722499121) (lf 3219847))) (node (node (node (lf 43431850270727) (lf 16912449566) (lf 43431850270727) (lf 43431850270727)) (lf 63225878454323) (lf 16309215443) (lf 139104664395965)) (node (node (lf 118209782145159) (lf 138550948364346) (lf 118209782145159) (lf 118209782145159)) (lf 94300641405253634983526424) (lf 14832803997) (lf 3211569)) (node (node (lf 2214846493) (lf 138555109113976) (lf 2214846493) (lf 2214846493)) (lf 9298023808194401697948) (lf 136904835915945) (lf 3375457)) (node (lf 15637881001) (lf 15638012041) (lf 64329148555347) (lf 102264245534736)))) (node (node (node (node (lf 4765048839) (lf 10201186328) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 14832738507) (lf 68727597867093)) (node (node (lf 1812111379) (lf 16241279011) (lf 1812111379) (lf 1812111379)) (lf 3825639475) (lf 9003002018649834406036) (lf 3162371)) (node (node (lf 1269787) (lf 16643981379) (lf 1269787) (lf 1269787)) (lf 33539064422427) (lf 106993846205060452603936802) (lf 3522875)) (node (lf 319523) (lf 614467) (lf 129758144512170) (lf 3457387))) (node (node (node (lf 1138699) (lf 105563585773596) (lf 1138699) (lf 1138699)) (lf 11879702671) (lf 12322848423588720590862) (lf 9298276040563618513108)) (node (node (lf 14161436819) (lf 16107552880) (lf 14161436819) (lf 14161436819)) (lf 9002857885867424759956) (lf 119311441764505) (lf 3375385)) (node (node (lf 85837127663781805736280084) (lf 133055269191766) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026797) (lf 1892455) (lf 3162439)) (node (lf 1876141) (lf 56630151028807) (lf 139104127639757) (lf 3473779))) (node (node (node (lf 13624369291) (lf 12482723870) (lf 13624369291) (lf 13624369291)) (lf 132503030849681) (lf 131955422757064) (lf 1121530463204868280)) (node (node (lf 30238650327059) (lf 138550679928886) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136309) (lf 14765670554) (lf 3260709)) (node (node (lf 18144022454295) (lf 133056342933606) (lf 18144022454295) (lf 18144022454295)) (lf 103916399599773) (lf 62129454243881) (lf 3342675)) (node (lf 3288670247) (lf 7047028807) (lf 13577380161132188794928) (lf 3359103))) (node (node (node (lf 9961593089371192508422) (lf 12215148598) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 63225878437907) (lf 1089988771796639890) (lf 139104597278908)) (node (node (lf 31337759301653) (lf 12885729344) (lf 31337759301653) (lf 31337759301653)) (lf 136902151184567) (lf 139103053717661) (lf 3309875)) (node (lf 2214846481) (lf 1581231) (lf 136904835670185) (lf 3514795)) (node (lf 58827831877675) (lf 58829174300683) (lf 1666395641519816754) (lf 117657408552976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112c4bcc5070875 0x67c0d2854492f7 0x25fe1f683b892fb 0x1b323c4c7e10f11) (w 0x260639286cd8fc2 0x1f84392498382ce 0x1cbe35a872e930b 0x1f443e749878732)) (q (w 0x193c4c5c7291313 0x1f3c3e887ae931b 0x263e292854e8f5f 0x1dea4c8c4c30771) (w 0x14624c9c7cf0fa2 0x19324cac1810a12 0x1b343bb49978ab6 0x1adc3ef86889333))) (q (q (w 0x266e3f087cc8d6f 0x1f7a4cec7e10eed 0x1a243bb899f8fc2 0x1c5a4d1c5191343) (w 0x115c3f747178fc2 0x1ac43c649a590e2 0x1f324d4c549134f 0x7c42c2499f933e)) (q (w 0x26b620e897e9357 0x26be3ef87e10f55 0x1a224d8c6b50dad 0x1ad43f549b38fd2) (w 0x213a36bc6d70d12 0xeec25249b58682 0x26e607884b8936f 0x26ee0d58291001d)))) (q (q (q (w 0x1b6437dc7d50df5 0xb22141c1b10506 0xd0c1c949bd85ca 0x270615b8646937f) (w 0x1a2c31083470cd9 0xf941f684b89387 0x5ec06c816a938b 0x27261558292938f)) (q (w 0x272e114822d0cf9 0xc944e6c7170e49 0x1a3c0c08343072a 0x27462dc85e8939f) (w 0x183a4e9c4c50cc1 0x16e42ce49d58c56 0x24341ab88f693af 0xdb41b188e093b3))) (q (q (w 0x1f743bc49d993b2 0x15e432c49db8fb6 0x277e1bf885a93bb 0x1df24f0c88f001d) (w 0x279639689e38efe 0x21824f3c7b30e9d 0x1dfc3a849e98d3a 0x27ae34e883e8ea3)) (q (w 0x145a357c6af0e11 0x4cc00747099332 0x1f7438c49ed825e 0x23824f7c6cf0e33) (w 0x1a3c48649f18d3a 0x27b24f9c69d032a 0x3a4fac1351106 0x221c00749f79152))))) (q (q (q (q (w 0x220e441800e910f 0x1b8c1d586ad0e79 0x27ee3f2868893f3 0x12ca4c8c4bf1321) (w 0x27941cb49fd88ee 0x280628288b493ff 0x141c432850d1245 0xee4449800e9407)) (q (w 0x1c163f087049127 0x1c92502c98b0ca1 0x14f433d4a078e0a 0x1f443b24a098a76) (w 0x1d82506c6d11417 0x1abc3684a0f8fc2 0x284e05a80fa9423 0x1f9a43fc87f001d))) (q (q (w 0x282c3a64a158f66 0x233c1728940942f 0x13e41dc4a1991fa 0x287650787769437) (w 0x47250fc7dd0fb5 0x1acc36a4a218622 0x288e262865c8dab 0x6c438887d70db5)) (q (w 0x1acc3be8516944b 0x24dc44781c28d67 0x289e39983aa911f 0x28a629d853d0cf9) (w 0x22a64ac88a90385 0x1ab60d886ad0dc5 0x1972371c0b909bd 0x14f43064a2b8c56)))) (q (q (q (w 0x2ec0074a2d8a6e 0x28c6315860c945f 0x1d2a519c5250b3d 0x28de3bb8a358fc2) (w 0x1b4a51cc62b0cb1 0x28f621f8a3b93ce 0x28fe49e856f1271 0x242a520c5c50bdd)) (q (w 0x33a521c69d0d2a 0x33e15c849b029e 0x216a0a7c7d10e99 0x2152522c8b30a1e) (w 0x1f7a523c3430682 0x26163448397130a 0x2926428834111e5 0xbde4a98a2505ed))) (q (q (w 0x3a525c87b001d 0x1474437488b9116 0x182a527c873149b 0x12d2528c5370a7a) (w 0x17c2529c4bf08e2 0x160a52ac1ed03e2 0x295e2f785eb07de 0x23b443681231095)) (q (w 0x1fa63bf87e894b3 0x196a36bc6d702d5 0x17c252dc5390a7a 0x1ec252ec3ed07e6) (w 0x8dc2d04a5f8d62 0x1f843cc4a618452 0x298e23184e48f33 0x1c6c532c7d10f79)))))) (q (q (q (q (q (w 0x14c02c809094cf 0x1ee63f087b880a7 0x29a6284850710c9 0xee2535c1f304dd) (w 0x1f743834a6d88da 0x7dc1fc4a6f8f76 0x29ce29d85ce94e3 0xe5453ac9cd064d)) (q (w 0x29e63ea869e94ef 0x29ee0d880010db2 0x194253ec5590c9d 0x185443a4a7f8c2e) (w 0x1eee3ee87ba9503 0x2412541c3f50075 0x21da542c96905ca 0x1a7c0004a819502))) (q (q (w 0x287c3d6469f8d42 0xb8c172882e8d43 0x2a264e68328950f 0x194235ac6b50e3d) (w 0x14dc294471f85d2 0x1c5c3ec4529835a 0x17402f85a49517 0x17bc1f78460951b)) (q (w 0x16c2d24a8f8bd6 0xb941cc4a9180b2 0x2a562ad86529527 0x1caa54bc5b90b3d) (w 0x184c33d46b18d62 0x1a1c1a08a769533 0x1ac635887b08d0f 0x1ec6309833b0cfd)))) (q (q (q (w 0x218253bc5b90cf5 0x9ec3014a9b85ca 0x286e27a8a1a953b 0x12543214a9f89b6) (w 0x1d643ea86d89543 0x169c54c4aa38362 0x4dc26f4a998bfa 0x1e7e3d9879e954b)) (q (w 0x2a9e34082bb0cf5 0x1e6a554c27b064d 0x123c23f479b8fba 0x2ab613380909557) (w 0x16343de87d10f39 0x1ad4192479d8bfa 0x2abe2b885e88f7b 0x1a02558c2470be1))) (q (q (w 0x1f543ac4ab38932 0x150a55ac7330eb3 0x1f543a24ab78ab2 0x2ae62d486708e8b) (w 0x242a55dca0f0f55 0x11dc2724abd85d2 0x2b063e8878a957f 0x12ea561c34b107d)) (q (w 0xee2562c02d0062 0x266c3a54ac78926 0x17bc0fa85829337 0x12541dc45838bd2) (w 0x2b2e02f840c9593 0xee2566c3e70771 0xadc3224acf891a 0xdca568c6590cc2))))) (q (q (q (q (w 0x14744824ad3855a 0x2a642c64ad59206 0x2b5e30986589533 0x15643304ad98ab2) (w 0xaac18a4adb85b6 0x19740fb858095bb 0x29e43994adf8cb2 0x29ea399c3ab0002)) (q (w 0x191a53cc27304f2 0x2b42570c6770576 0x6c2571c6590a7a 0x125433d49f993f2) (w 0x149e29b852695cb 0xe60dd80390771 0x2b9e347869d1219 0x1452574c3e707ad))) (q (q (w 0x1dfc3da4aeb93fe 0x2bbe23b84b495db 0x2bc627c840509c1 0x182a4dcc9911371) (w 0x11cc26f8af38932 0x19640fb865c95eb 0x12ec1f384b495ef 0x139420f84de95f3)) (q (w 0x143406d816695f7 0x2bfe1a5832895fb 0x5f419389ef02d1 0x267c3284b018686) (w 0x2c0e30a899f8d12 0x182a582c9a10a29 0x2b2c26d4b078a4a 0x28440b54acb89be)))) (q (q (q (w 0x8dc0e14b098596 0x197457b867b0566 0x1a441a983949617 0x1a5c5028394961b) (w 0x173e21585ce940b 0x2c3e2c983210c05 0x12be25884af093d 0x182c2ac86130c99)) (q (w 0x9a42f544b18a9e 0x2c4e2d4858c9623 0x146258ac56f0be1 0x17c258bc4a9143a) (w 0x8cc2e74b198ab2 0x19422e7c5f10bd2 0x146258dc515071a 0x11340b48b1d9332))) (q (q (w 0x48c0b34b1f80f2 0x185458d866e9643 0x2c8e2df859c9637 0x176a576caed0ef9) (w 0x16922aec55d08a6 0x28dc21d4b258816 0x32c41c4b278a32 0x2cae50882ca9653)) (q (w 0x2cb645f85b91189 0x2cb2597c6930d16 0x59a596c6990d1e 0x112c2ed4b1d963a) (w 0x2cce074885a9663 0x1542031c06700c5 0x112428c4b358ae6 0x146422588be966f))))))) (q (q (q (q (q (q (w 0x2cee0bb88389673 0x1da259ec17b1029 0x12a43f4c6890fd2 0x2d063f18688967f) (w 0x20e25a1c4f11609 0x1f743f14b4586c6 0x19ac3edc6890fb6 0x1cf639e83aa8fc7)) (q (w 0x59a5a3c1171029 0x2cee08f81351676 0x1f845a4c7d90cd9 0x17440e98b349697) (w 0x28543c64b358386 0x22fc2ad85430d12 0x2d362f18658942b 0x2d3e06e818f162d))) (q (q (w 0x26763ef899d0a25 0x2cfa3b4c77f0ed1 0x83c4dd4b3f81d2 0x1f7c1a18b4a96a3) (w 0x127a5a5c689115e 0x1ad43f54b299652 0x2d56344832b16a7 0x19c25abc3d90965)) (q (w 0x22b41a583271516 0x9c405d800f0272 0x21ec4f68839023e 0x13d424c88c50c1e) (w 0x169c27284db09ce 0x102c51784de93db 0x21ec30586110932 0x2c324f6c9ed0b2a)))) (q (q (q (w 0x1c3a517c7810e5e 0xb2c3f5870f8e62 0x3741748a8b8d12 0x12cc01784b4961b) (w 0x2d6e0c78b0496b3 0x1400183330275 0x2d7e59982ca96bb 0x13dc24c8b5d0c1d)) (q (w 0x2d764f684e509b6 0x22b4149837d1695 0x2314500887b0666 0x18d424a863116b2) (w 0x182c3088af50c26 0x142d38b5d0b2a 0x2bb428949ed93da 0xcdc1084b4b8bb6))) (q (q (w 0x2d8638782ce96bb 0x27b25b1c68f1189 0x2d645ab49ed965a 0x91c04b87f2965b) (w 0x21e039808702de 0x136a5abc05d16b9 0xee45aec42b0842 0x20524f6c8b913da)) (q (w 0x2aec2524b65860a 0x4045a34abb8bb6 0x177c043843e968f 0x1ddc3d5874d0a32) (w 0x1d843b287e10fa2 0x21e2258505094a 0x21a3a6c0e902cd 0x231434788b3078a))))) (q (q (q (q (w 0x109c21788bf0b7e 0x118c23b88b51176 0x11cc1dc85bb0b4e 0x1a223b0c8b913da) (w 0x11cc1dc49af935e 0x2da62ad854296cf 0x19825b3c5bb16cd 0x2dae2bb855103de)) (q (w 0x18bc1dc85c30385 0x7442a84b6d891e 0x2c2c33f4b6f8aee 0x18ac1dc848b091a) (w 0x2d944554b0b8b7e 0x16945ab84e096cb 0xee4210842b0b86 0xeaa2e1c52508e6))) (q (q (w 0x74c00747378e6e 0x13842bb805d0aa2 0x10842158b6d0b4a 0x11f42e183b90c1a) (w 0x27b445c887b08e6 0x19aa2e1c7610a4a 0xf5a350c5db0d42 0x153c5abc5510062)) (q (w 0x153c4d5855696db 0x2dc62ac85da9357 0x109c21780871165 0x11dc23988b50772) (w 0x22fc4f684630b4e 0x14942e189ab0776 0x1962043c8b90ec2 0x2d9c04345c38ade)))) (q (q (q (w 0x2d8a043c9ed1172 0x21c59788c31616 0x21e4f688b910f6 0x216a3b0c62b0cf5) (w 0x3c07689ed967a 0xfec2d04b0b90f6 0xcd457f88ac965f 0x1dfc38e85a103fa)) (q (w 0x291422585130efa 0x286c41c88c51166 0x47c26d84e709f6 0xee40438afb080a) (w 0x22ba3bec8bf1172 0x5dc42d4aff93be 0x22fc34c877c967b 0x2d9e50d87608efb))) (q (q (w 0x144a5b9c51b0a85 0xeaa50ec4a9143a 0x101426d473b8e76 0x1844158864696eb) (w 0x264c3264b778c16 0x15240f2856c96f3 0x26743444b7b8a86 0x84411385ee933b)) (q (w 0x136c19a805d084a 0x10142d0887b15f6 0x2ad655a83aa96fb 0x22e41dc8b7d0ef9) (w 0xe5c457477d810e 0x22bc13687f296fb 0x19725bfc18102fe 0x4e42724b81898e)))))) (q (q (q (q (q (w 0x2e1625e8b2c9707 0x12a45c3c0db10b5 0x1a243f287d10eca 0x2d7a3b2c4c7102a) (w 0x22ac3c687b30e16 0x156416d82d10a86 0x9c43b286590cba 0x1d9627a87608e17)) (q (w 0xf14500868f0e15 0x22ec5c288b51166 0x1e365a986888e17 0x47c19b8b551159) (w 0x9c42d084e503fa 0x1d9438588c48fcb 0x182c28d860f010e 0x22ba385c77d0c5a))) (q (q (w 0x3a4165476586d6 0x285650a88ba96a7 0x266e4bd899b132d 0x12a416d80d1168d) (w 0x1ecc3e687670ca2 0x1d2c3a7816f0fc2 0x160c221843b164e 0x22d41e2899b117e)) (q (w 0x136c1fd88b3165a 0x1c2c46180871172 0x127424a86131176 0x28024cdc77d0932) (w 0x1df424a899b165a 0x5ec0c78afe9337 0x112c2c188be9403 0x1f843bb85190886)))) (q (q (q (w 0x22cc50086890fbe 0xecc45c8991102a 0x1f7e043877d0e16 0x1ecc221874f0875) (w 0x1a2450a87e70b06 0x22cc1e284db07f6 0x22e424987df116a 0x1c2c461877d010e)) (q (w 0x266c305851b1176 0x1f7e065849e8e9f 0x144c27384f11651 0x1d2c40a87e10eee) (w 0x110c593843b1402 0x1f941fd8a150b06 0x22ec46188b9078a 0x13d433d474b916a))) (q (q (w 0x2cb43a588c50fc3 0x1df4043874f1166 0x182c28d860f0e16 0x14523a5ca451336) (w 0x1e34193474f945e 0x53e0a7878a8efb 0x22aa3c5c67b1189 0x1a543a5478d81d2)) (q (w 0x25ea385c70b1186 0xcac456474b878a 0x7f457a811f066e 0x1564326433784e2) (w 0xcda3f2c8c316da 0x1f943e787d10e36 0x2bd405d800f16b2 0x1254308861310f6))))) (q (q (q (q (w 0x28cc030860b0c5a 0x1c2c04385250b3a 0x1c6e20283b8866f 0x14942ce88b9066e) (w 0x17a219bc0870e16 0x18ac46247cf8ade 0xcdc34a868f1186 0xcde38585250c16)) (q (w 0x5a2385c07902d1 0x149a43dc079147a 0x6ac14c4527835a 0x76e0d381da8533) (w 0x190a31fc53d0c7d 0x14f432246438a7a 0x14ae0d6852a8c8b 0x84214bc1ab052d))) (q (q (w 0x6a410942118352 0xa6e0d5829a8427 0xa52320c53d0c81 0x6ac14942958356) (w 0x266e29e89c08527 0x1732323c53d0c8d 0x14e42c045cd8a76 0x161629c85848b03)) (q (w 0x27222e8c53b0ba1 0x14f455049c18356 0x28be24c8ae09393 0x265a102c1a10409) (w 0x14c42b449978d26 0x189e29a86268ad3 0xf324cac69d1329 0xe7c20143cd873a)))) (q (q (q (w 0x10061cf84008807 0x15b22b5c5310ad5 0x14d4314456d8a62 0x189629a86248c53) (w 0x72a140c1a30501 0x14cc2db41cb833e 0x16d629985b48b6f 0x11a2235c3a108d5)) (q (w 0x68410144698742 0x7360cf81cc8407 0x14821e5c39d0795 0x69428f4521834a) (w 0x148e0d285228a3f 0x294a4e3c509138d 0x1a5438f4a3d81da 0xa0e0d182828e3f))) (q (q (w 0x2c5a17bc8a305ed 0x1a745754a538a0a 0x2b862838b269543 0x2872575c50f163d) (w 0x142458e4a1d8a0a 0x2c5e34c8b4a95ff 0x2cea43dc50f10f5 0x1c59a4b1d8a12)) (q (w 0x1aa63548000963f 0x2355c6ab0001 0x1a9400046a38d46 0x635380008d4b) (w 0x6c2353c6d90361 0x1b740d846d98db6 0x1b7636f81b08db7 0xaa20d8c6e10361)))))))) (q (q (q (q (q (q (q (w 0x1cd41d542a98e06 0xeae39c83aa8dbf 0x1a221f1c74307c5 0x1f9c34446e18fd6) (w 0xaa63ee82a88d13 0x1af21f1c7d107c5 0x1dfc36446bd8f66 0x1b0639886c08d93)) (q (w 0x1e0a365c7310d95 0x1f5439f47038faa 0x1b963ea86e48e63 0x1a8a377c7d50ddd) (w 0x1f5c36c46a38fae 0x1b7e3eb86de8db3 0x1b6a352c7cb0d49 0x1f2c39b46db8f96))) (q (q (w 0x1ba63d486e88e6b 0x239bc7a90ead 0x1ea436e40018f52 0xeae3d483aa8dbb) (w 0x1d02363c7750d8d 0x1dd43ae47398eea 0x1d063ba87708e7f 0x1cea354c7750d51)) (q (w 0x1c8c376473b8eea 0x1bd639186f48ddb 0x1aaa380c7230e01 0x69c00746ab8e46) (w 0x6d60da800e834f 0x3a0d6c1ad001d 0x6ac00741a98352 0x6ce0d9800e8357)))) (q (q (q (w 0x3a391c859001d 0x227400747439142 0x1d7641b800e8eaf 0x3a3b8c8a5001d) (w 0x1c0e1400f9132 0x2e00581c2800f 0x1482006c00d0385 0xe8c28f41c38746)) (q (w 0x14861d185228a3f 0x147a0e1c52f0385 0x14bc290451f8a5e 0x148e29b852a8a43) (w 0x26fa295c53d145d 0x14343a647758d22 0x1dfe0bf8aea8e9b 0x2c7a3c1c50d167d))) (q (q (w 0xb4c4e047a98a76 0x2c00381aa8f67 0x1f461a083948f97 0x27e23eac42b0bdd) (w 0x1c923ebc5610ac6 0x1cbc1cb47dd8d6e 0x1fae4d785de8fcf 0x184241bc48d15e5)) (q (w 0x5a242cc60d091e 0x29ca44cc4411476 0x22762f485f10466 0x22fc589879f0d11) (w 0x8dc2e648a1917a 0x38435548a58cfe 0x1ab24dfc16b01ce 0x18b42e14a2f86a2))))) (q (q (q (q (w 0xd0c35883969477 0x2bae28d858c8d63 0xe62579c1e90d59 0x118c4db4b1f8fba) (w 0x340038a4a936f 0x118c3074b278016 0x7fc4fc4b2984e2 0x2cee2b785ce966b)) (q (w 0x1e364ef837d0f19 0x129a59fc5a90fd5 0x292a5a3c4db08c6 0x137a5a5c4bb07aa) (w 0x59a5afc11f08c6 0xe525c4c9b30daa 0xc3c5934b8b8e5e 0xe525c6c8b90612))) (q (q (w 0x123c33f47dd8fba 0x2e4611685d0971f 0x26ac45d4b938b4a 0x2e5e06884b8972b) (w 0x2e6633d85a70bb5 0x15942b3821f13f1 0x176c2ef866d1386 0x1e525cdc7ab0fb2)) (q (w 0x1aac3cb4b9d8e76 0x1b643c98568973f 0x2d6405a8a4a9743 0x3bc08a4ba3896a) (w 0x292c13d80331156 0x2e9609a8133115a 0x22e41dd83c51729 0x2d402f8a4a972b)))) (q (q (q (w 0x12d45ac84db09be 0x27e25d4c46d174f 0x176a5d5c5b10b5e 0x16a42ed49af935e) (w 0x17041598b26975b 0x2bdc32e867b0cfe 0x19ea5d7c8b90c6e 0x2ec631b88a5914a)) (q (w 0xfec5d9c11f09c1 0x2d963a68b64976b 0x136a5dbc6370cf5 0x2eee2318bb987f6) (w 0x282c3a884ab0876 0x2db25dec9fb1366 0x118c25a4bbf8ade 0xb6c309865c9783))) (q (q (w 0xb5e16b84b49787 0x1e2a350c6130d41 0x1a023c5c6130c2a 0xaec3214bc58576) (w 0x2f2601584ba978f 0x2f1e33d8bc70d01 0x2a82593c8b9164d 0x2c9c1b388af0316)) (q (w 0x20e42b98247045e 0x140419d85e90bde 0x171433d867d084a 0x22ec2928b949543) (w 0xcdc23184a5078a 0xf3600c83cc972b 0x15a25e5c44b1339 0x2f3e3268bcd83d6)))))) (q (q (q (q (q (w 0x14742fb8bd1933e 0xee25e9c9fb1312 0x1a045eac4ff0a02 0x60441c88af06da) (w 0x1f7a5ebc8b902ee 0x1e9a3efc63108de 0x124c5724bd98d5a 0x2f6e1328b2695cb)) (q (w 0x2b945e34bdd84d6 0x2f860c7881497bf 0x193a5f1c18f0729 0x2f962b385e103ce) (w 0x19ac33782250b69 0x16d63d185b497cf 0xf3c3d1c5710a9d 0x2fae1e7854e97d3))) (q (q (w 0x17a25f6c52517d1 0x17aa5f7c3e907ca 0x22ba5f8c5ef07de 0xf3421d4bf38732) (w 0x9b42f843cd887a 0x19ac2e288c497eb 0x22e424084850772 0x14945bb4bf78b4e)) (q (w 0x12a400a844097f3 0x2dfc42d4bfb878e 0x16725ffc5ef17fb 0xa8c3134c018a4a) (w 0x11bc3054c038ca6 0x300c3264c058c62 0x301e1b6839a9807 0x169c2dc85911179)))) (q (q (q (w 0x302e1e785549813 0x16e4606c5c51595 0x4c16381ca981f 0x10fc2a3865303c6) (w 0xeac224856107c6 0x2b0445888b70dd2 0x2e1c40a40139312 0xb1e3c688ae83c7)) (q (w 0xa8439d81b106a2 0x193433681eb0ac2 0x1d6c23586151606 0x303c46284ed0026) (w 0x21e445888b70b4e 0x2d0450f898909ce 0x120c23189b30ea2 0x282c25284a9014a))) (q (q (w 0x10ea1f1c3c513f6 0x1182374c4170826 0xecc2f485eb17ba 0x19342ac8bc7075e) (w 0x1a0433d86130576 0x1dc3554b879186 0x10fc21d87f3008e 0x22c42f4844308ba)) (q (w 0x110c2c1407790f2 0x1aaa5eec53f1172 0x10fc21d8047002a 0x304403b8bdc9823) (w 0xf1425484a5014a 0x1cf44588879116a 0x185432685590ac2 0x11ac2fa8b87118a))))) (q (q (q (q (w 0xf8c37480130eb6 0x12942548483014a 0x26cc50589890ea2 0x22c445b83c513f6) (w 0x4e45a84e71186 0x6bc0f58627133d 0x1e4c3e38c030ad2 0x27ec4c486df0e76)) (q (w 0x10cc575854e80ef 0x12940d7c5710776 0x1dc24084830772 0x174c45888b71172) (w 0x1e6c4fd8a0b1176 0xbc40d843e39682 0xe5c1cc829d069e 0x9b413588af164e))) (q (q (w 0xd3e43c88b7048e 0x85c19285f90b1d 0x22bc1cb82f104a6 0xcec1ae8367115a) (w 0x194c59386130cfe 0x17c42ac85730c9a 0x1bdc3b684f3069e 0x22dc36f87350e76)) (q (w 0x1fcc2e984e71162 0xeec2a746278cca 0x120c1dc84a50ae2 0x148c3138aeb8902) (w 0x171445e83e30bea 0x22e433285c70b72 0x1b8435a872f1176 0x1e6c4fd89891416)))) (q (q (q (w 0xf8e22185a71682 0x22745fc89b7131d 0x189e1d683af0ae2 0x129425480a508d5) (w 0x22f42c68433136f 0x23040e18627010e 0x110c2d388bb1172 0x18545e78b028c4f)) (q (w 0x1e4c3c287590c4e 0x13a436f873b144e 0x113428883e3118a 0x22c445b8449088a) (w 0x4c2e988b51186 0x1e6c4fd89891416 0x11cc60743e39682 0x22e403b83db0772))) (q (q (w 0x19942e988b1116e 0x216a313c8c10b8a 0xffc3548bcf81c2 0x15a428d87950b1a) (w 0x741dd81eb0a9e 0x12944cf864d0ae2 0x120c24383b9094e 0x22e43138481074e)) (q (w 0x174c27388791162 0x27ec4c48a0b1176 0x17142d38b410f36 0x30421d3c5b9117a) (w 0xef425284a908ce 0x13cc3b687730e6a 0x17d42918aeb0c4f 0x22c445b88b9074e))))))) (q (q (q (q (q (q (w 0x27ec50588bb10f2 0x17142dc86650ea2 0x26cc4f18519167a 0x1f0c2ac8c02874f) (w 0x22ec0e187030a9e 0x2e7c5e947738a36 0x58c42d47c388ce 0x1dcc3e184a715d7)) (q (w 0x30242c683bb008a 0x104c374843d17f6 0x22f41d383a50752 0x21e445886650b72) (w 0x27ec4c48a0b0ba6 0x169c3a88b410f36 0xe9e4d989e30a32 0x2942358c110ebd))) (q (q (w 0x216a3e1c4a50952 0x22f42c6843902da 0x11ac25880a90a4a 0x1b844d884630946) (w 0x2d043cd89fb1312 0x263a21cc3bb1182 0x1632235c0870ae2 0x1aac23588bd07fe)) (q (w 0x70c21c84a7179e 0x1cf451387850eb2 0xeec1de83c70e76 0x22c445b88c10f86) (w 0x27ec50588bb10f2 0x26cc3a88b410f36 0x2ff41cd4b9f8b4e 0xb6c19d838d115e)))) (q (q (q (w 0x2e7c30a8b030cda 0xe9c46284ed09d2 0x230c1f1851902de 0x2d0450f8013116a) (w 0xe9e2d389b313c6 0x10cc235858d1179 0x1d640e189b70776 0x112439d8a270f0a)) (q (w 0x169c45d88b1116e 0x265442d43e39182 0x11241de87c2973f 0x22bc334839697a7) (w 0x1564123826d0c9a 0x14443f985e90bde 0x1b843978443089a 0x2f42334c9fb1312))) (q (q (w 0x1aaa5e8c9fb1312 0x300445e83ff179e 0x129c575843d07f6 0x14645e886670872) (w 0x70c4db83c70cd2 0x1dc3c987850eb2 0x1b7c39d873d144e 0x278c45d85d3116e)) (q (w 0x26cc3a88bd31182 0x22c443c89fb1416 0x10e439f87948cd3 0x1dcc30984a717a2) (w 0x10f41dd867b15d6 0x104c37488c50a32 0x19a4276841b082e 0x139c43c88b117a6))))) (q (q (q (q (w 0x262450588bb0ba6 0x26cc4f1875113f6 0x1b7c3c98bd08873 0x12a4575843e8cd3) (w 0x19a422483bd0a32 0x2e1c46284ed0c2a 0x22c445b84390bea 0x174c45a84e71186)) (q (w 0x27ec4c48a0b0026 0xe9c4d989e30ea2 0x15540f68b268873 0x15642f5837106de) (w 0x129432686810776 0x120c2438839118a 0xe9c21c84eb09d2 0x230c4fd8a0b1312))) (q (q (w 0x4c45d88b509ce 0x15cc5f7898e8027 0x18c42028b270772 0x28cc60082290576) (w 0x22e42dc86810cf6 0x4cc20584e0874f 0x2ad655a89b68873 0x1d6c19b83db0755)) (q (w 0x22dc25289b708c6 0xcda5eec8c11162 0x302645c83b908e6 0x17aa1a7c265069d) (w 0x2f343284c13845e 0x6041634bcd8c9a 0x1e4c5e642c790b6 0x2ff428c4c158dbe)))) (q (q (q (w 0x305e2f485eb0886 0x30662ef821f0cd9 0x17fc14f81b10b62 0x159439d87850a3e) (w 0x18545818be50c9a 0x287c4fd898914ca 0xa7e3448a5f1682 0x16c62ed86670c99)) (q (w 0x23045ee83bb131d 0x22c445b8587053e 0x22ec4fd8a0b10f2 0xa8410f835497cb) (w 0x2c0c3368b9b0722 0x270c10143558c2a 0x163c1ff82170362 0x177c1aa81c31142))) (q (q (w 0x22dc5f288bd0b52 0x1e6c35b88791162 0x1a2452f8b41143e 0x1c842ad8785117e) (w 0x159439a873b0de2 0x13a42d885590ace 0x22c445b84f109da 0x1a2452f89fb1312)) (q (w 0x112c4d989e30a32 0x301c45745b1917e 0x2e6e2ef82470722 0x20e43138be58836) (w 0x22c445b82db167a 0x23140b7844b10f2 0x22dc59e8626980f 0x2c9a313c8791162)))))) (q (q (q (q (q (w 0x1e2c33f85c106de 0x22ac2aa81d10c26 0x2bac25385fb0596 0x1ba441c843d0776) (w 0x189c27384ef0826 0x301c4cf86530ab2 0x262450586e10e1e 0x1a2452f875113f6)) (q (w 0x112c4d989e30a32 0x46c40a45fb918a 0x194c068810105b6 0x15641fb83f3094e) (w 0x2e54258854f08c6 0x23043e185250776 0x282c43c88b10bf6 0x5bc3a889fb1312))) (q (q (w 0x112c4d989e30a32 0x22d400985b1117e 0x17dc25341019186 0x104c21e858d15d6) (w 0x301c4cf86270836 0x2d043cd89fb1416 0x14643448a5f0ea2 0x12c622589b313c6)) (q (w 0x17ee39a876d09e5 0x106c20987730b19 0x22c445b8b3d0bf6 0x12c45e987c30776) (w 0x22c445d8101117a 0x27ec4c48a0b10f2 0x14643a88b410f36 0x22fc22589b313c6)))) (q (q (q (w 0x230c45a80130b62 0x12942fb87c28203 0x14fc1e28997142a 0x230c43c88b10202) (w 0x2624505844b116a 0x22fc4d9875113f6 0x146c2a741018026 0x2e7c45744b18bfa)) (q (w 0x40424184a70f1a 0x27ec4d98a0b13c6 0x22d400988bf0896 0x17f405584688027) (w 0x2fb419b41018bfe 0x26445d145b188ee 0x136c26f840b080a 0x10142ce45f79172))) (q (q (w 0x15523b6c5bb0c4f 0x4bc52583d5158a 0x1dce26d84df0816 0x29dc5e384951751) (w 0x16ec5364a158b72 0x1dce45c8c170ee6 0x138423c81331495 0x153c1ea8aeb89b6)) (q (w 0x10ec1fd87730a46 0xf6c224855907be 0x17d430a86690c9a 0x27ec4c488b1116e) (w 0x174c4d989e30ea2 0x3c425d47738a7e 0x292c26983d5172b 0xecc203812f1746))))) (q (q (q (q (w 0x2b2c26d84df075a 0x1dcc46084770b62 0x13b400984e71186 0x1dce278883909d2) (w 0xd443368223072d 0x22ba5cfc2ed0362 0x14443f98b9f17ea 0x21e445b8443089a)) (q (w 0x10ec0238402973f 0x150428e8047887e 0x1d1c3ac8b9f0202 0x158439a873b144e) (w 0x185432685590ac6 0x1cbc45888b71606 0x27ec4c48a650dc2 0x26cc3a88b41143e))) (q (q (w 0x24a2a0c4e909da 0x64c4c887478846 0x12ec0698025102a 0x1cc03d80d10d56) (w 0x144439e816902ce 0x22dc45c84430892 0x13a427688791162 0x2e7e00884f11072)) (q (w 0x5ec1dd8b951029 0x1fcc5cf85190876 0x216c5258ba30efe 0xfec08f805f025e) (w 0x139c23b84db09be 0x22fa5cfc4f11072 0x112422586690a82 0x13a427688b1116e)))) (q (q (q (w 0x150445d46698c2a 0x230425088c30ee6 0x26cc3a889e3173e 0x150600986e11362) (w 0x16a439083550bbd 0x265c2b2829f0e6a 0x19a428c8541117e 0x2e7c46086150c9a)) (q (w 0x22dc27884ed09d2 0x128446188791162 0x1b844d886b70026 0x2d0450f89fb1312) (w 0x297c4d989e30ea2 0x5a442d429f8d12 0x47c59e8519086a 0xfec1fe84e10bf6))) (q (q (w 0x14742fe858d0c2e 0xee41ed8be91176 0x148c565846308da 0x169c2dc85c5117a) (w 0x22c445b88b9170e 0x26c400984e71186 0x27ec4c48a650dc2 0x26cc4f18b410f36)) (q (w 0xd562fa829f118a 0x2cf441c8be50bf5 0x267c32682db0aca 0x27ec4c488b1116e) (w 0x5bc462868914be 0x10d64d989e30a32 0x6c42ad87390799 0xdb420988af0496))))))))) (q (q (q (q (q (q (q (q (w 0x159459e88390bf6 0x169c2ed85df0ace 0x184c30c878b0cfe 0x21e445888b7086a) (w 0x1a2452f875109ce 0x278c2258519118a 0x169c5cd43cd9366 0x29fc5e3883905b6)) (q (w 0x5bc1e6848109d6 0xd5445f844b0a32 0x128427388c30bea 0x278c4fd89890026) (w 0x23143448a5f1366 0xd3c2f94355853e 0x15644e88acb0b8a 0x17ec39d87c71806))) (q (q (w 0x231427388b1116e 0x940c98092869f 0xeb421184bb09a6 0x59c565807301a2) (w 0x292c42d89d102d2 0x20e4326812f0ab2 0xd3c24084eb090e 0x113428888bf0fe6)) (q (w 0x110c224844b088a 0x17c5d1811f1186 0x231427384df09b6 0x27b21a7c8c108ee) (w 0x12ec1e6cb0b01e2 0xd3c28c843b0776 0x136c26f83fb00be 0xa7c1aa88c108ee)))) (q (q (q (w 0x26c44c4875113c6 0x1b844fd89b30e5e 0xee2009c01309ce 0x2f1c29185c517d2) (w 0x163214fc8b9142a 0x2e9a1a7c41b0826 0x9b41cd435588ee 0xb6c209c33b115e)) (q (w 0x2c0c30a866f1636 0x8041b188ac886b 0x1cf430986ab0cfe 0x21e445888b7182a) (w 0xee42b884b08a83 0x2f3c2a084810c2e 0xf1c21988bb0b22 0x129425383bb078a))) (q (q (w 0x2cf4565883908c6 0x169c2dc85c5117a 0x1fcc21a88c5170e 0x144c2248445089a) (w 0x1e6c50f89e302de 0x2c145058a651312 0x22e44fd8b411366 0x2f2c45f88b51186)) (q (w 0x20e2258c5f50026 0x23142a0c4fd167a 0x144c22687f3086a 0x262450f89e302de) (w 0x27ec5a089b3160a 0x2f2c45f88c30962 0x1ab43cb44358026 0x7ac1ed8ba08963))))) (q (q (q (q (w 0x19443f282250542 0x22dc335866f0c9a 0x19a645d88c310f2 0x3004390c4051811) (w 0x11ae4c7846b0ae2 0x19a41dd861f17b9 0x22d4461852508d6 0x11ae45f88bb1182)) (q (w 0x1e5c2d682a10d59 0x19ac337864d03d6 0x27ec4c4899f17a2 0x22ba334cb41143e) (w 0x1564136865305e2 0x16b40d885e90bde 0x70c4db84330b1a 0x1cec51387850eb2))) (q (q (w 0x19a4310861f07c6 0x22c445b846b117a 0x22fc45a88c310f2 0x262450584351796) (w 0x2d0450f879b13f6 0x1fcc22284490886 0x26cc4f18513089a 0xe34209446b8026)) (q (w 0x287c4cf866f05b6 0x2ad2209c16f1682 0x11ac1e284130c3e 0x22d446188b1116e) (w 0x2c1421a8bcb117e 0x111422489fb1416 0x278c289844d0fe6 0x17c2235c0131366)))) (q (q (q (w 0x2624326855917fa 0x169c0d7466993f6 0x2a8433d84a50772 0x22f43348613090a) (w 0x22ec03b83a70902 0x230445888b71172 0x1e6c4fd8a0b160a 0x111422484431682)) (q (w 0x23144d989e30a26 0x19ea03bcbcb117e 0xb1c25441af981e 0x282c5828077078a) (w 0x11ac462854113f6 0x230c45a8435160a 0xf345a540778026 0x136c26f84070176))) (q (q (w 0x15c04942c79596 0xf340848afb085a 0x152c25984bb1322 0x280440a82c70b9e) (w 0x11dc0b788b90b62 0x2afc09985028213 0x205420585f7074f 0xebc57c8a01079a)) (q (w 0x4242938337075a 0x230423b860b0c1e 0x199420986130c2a 0x278c2898443160a) (w 0x15c450d41099366 0x2ea2209ca7713a2 0x2fa450d829f097e 0x19a430984130a46)))))) (q (q (q (q (q (w 0x280440a88c31172 0x104e6068b86853f 0x14742fe84630a82 0x19342ac89d1117a) (w 0x27ec4c48a651186 0x10d62fa829f1176 0x2e92235c5b917fd 0xfec41c84e1028a)) (q (w 0x163459e89910c06 0x169c2e2846308f2 0x22e45c384130cfe 0x17d4500881502de) (w 0x22f428e8541117a 0x22ec21a861308d6 0x262453285f5053e 0xa7e5a0879b13f6))) (q (q (w 0x12ca209c6730bd1 0x2a8450d8991079e 0x182c3078527058e 0x11dc334861308d6) (w 0x280440a829f1182 0x11343f98109118a 0x2c144f185130886 0x22e45e588bf1366)) (q (w 0x4e03b80131186 0x102c1d683af074d 0x2faa03bc477066e 0x16fc2ed83b90ab2) (w 0x2ee2084c59d0b4e 0xeec1e7897b1436 0x4cc55f429f8966 0xe9e01a81fa858f)))) (q (q (q (w 0x21c11683ad0ba1 0x10d62928c010b4a 0x11ae2ab83e90aa1 0x1cca2a0c4430bd1) (w 0xf5425c45b180f6 0x19a65f784b28bef 0x274239ac70902cd 0x19a439cc3ed07e6)) (q (w 0x1c941cc46698b72 0x138405e847e8ee7 0x1f961a189848f17 0x22ea4f6c4630949) (w 0x16bc2ed4a15931e 0x2272223c4470b5f 0x2f02585c3ad0ae2 0x10342704b1b81a2))) (q (q (w 0x2b2c23f8009017a 0x2e1e2b889d09697 0x1ec64cf87b10729 0x2e6e27d84f70771) (w 0x16742d2842b1721 0x2e9626083b89723 0x2e9e36d86f10409 0x2fc4588824716f9)) (q (w 0x8a41dc8b270af2 0x18dc31c833b080a 0x29dc340859d0b3e 0x8425bec8b90b72) (w 0x102c1148b3d168a 0x16e4340859d0b3e 0x1ace35989b2968b 0x112c45f857913a1))))) (q (q (q (q (w 0x2e742b54bb98886 0x2f064f18518973b 0x19c25e7c6670b19 0x13c41a5851713b6) (w 0x2f4601881da93b7 0x2a625f2c5c50cf5 0x137c270846307f6 0x15445e8854e9533)) (q (w 0x112c59d88be97a3 0x20525ffc8b90886 0x30364578c078622 0x30561e784c10971) (w 0x2b4260bc4e71609 0x292c23c847515d2 0x22e42a785510062 0x170c2478ad09837))) (q (q (w 0x122c4d64c1d8ade 0x306c2ca85e9183a 0x22e426f84e10816 0xb545e84c1b8ade) (w 0xb562a88b6b0cc2 0x12b425e871b09b5 0xc416a8ae907ce 0x1182574c54f0aa2)) (q (w 0x17ac2f481f317b6 0xecc31d84db0b2a 0x2b443308c1d075e 0x22e42b78ae90b86) (w 0x307e16d865a983b 0x26b445784950732 0x17ac2f4824704da 0x17a2610c8b90b2a)))) (q (q (q (w 0x3082611c5bb08b6 0x17ac5bf851913ca 0x2e9423f4c218b2a 0x2e9626d80bd0916) (w 0x2e942ca85411841 0x47c3bf87f31846 0x15bc60d8c1d15d2 0x22aa574c0131172)) (q (w 0x292c30181d904fa 0x1a7c28f809d08ce 0x22d41de8a270e06 0x1ec2408ba90aae) (w 0x10f41dc83bb0032 0xfec202840b12f6 0x176c22385a70b3a 0x22e416a85590aea))) (q (q (w 0x161c43c88b1116e 0x22b213ec44b0a7e 0x3843018b1d04fe 0x1204513869f08ce) (w 0xee41de801900f6 0x101445a897b087a 0x136c26f84b307f6 0x21e445888b71172)) (q (w 0x6046064b1d8896 0x199c32e851702f6 0x2c7423185fd0c26 0x15d42a585db088e) (w 0x27ec53280130ab2 0x1b543448a5f13ce 0x146c22589b313c6 0x2c742768bca888f))))))) (q (q (q (q (q (q (w 0x136c1fd897b0776 0x2b4432c83af091e 0x22e413e851b088e 0x299446288c10026) (w 0x1a2452f89e713f6 0x2d1a13ec9b30daa 0x22d41dc878d080a 0x205426284c9098e)) (q (w 0x265428c88af02f6 0x2ba445f844b04fa 0x27ec50580131172 0x12aa13ec9b313c6) (w 0x2f9a223c46701c2 0x1e9451384e90c36 0x1f422386a90d3e 0x1104224844500f6))) (q (q (w 0x2e8c45a83c50876 0x136c26f83fb0816 0x161c43c88b1116e 0x22d41e284a495d3) (w 0xee258ec4631176 0x2ea45688b478af2 0x230445c8ae9163a 0x1db42e988bb118a)) (q (w 0x11142d84ae98a52 0x10ec22084650892 0xf145fd8447094a 0x130425e83b88b63) (w 0x16c45dd84a49747 0x2ba45d188b5078a 0x22c445b88b90eda 0x14a445d88c110f2)))) (q (q (q (w 0x10fc0b1851895d3 0x1a244f383c5177a 0x58e22589b313c6 0xeec25c83cd0a31) (w 0xfec205897b174b 0x15642ed85a70b3a 0x112c45c8ba915a2 0x20540bd8518977b)) (q (w 0x58c45a8bbd098a 0x14a457488bf0896 0x297c4f1827d1176 0x26cc5058a1f13ce) (w 0x4c4fd8b410d12 0x174108427d90b6 0x2ef62ba8bea95d3 0x292c1e784790965))) (q (q (w 0x22e4202840b0772 0x2fae274851297cf 0x2fee2a783e716d9 0x303626484c70771) (w 0x2dfc5824c1b902a 0x15bc27384430be2 0x12645684c1d8026 0x2fca610c56f0b86)) (q (w 0x196c12382db171a 0x19ac1dc861314ba 0x22e42d3842b0b7a 0x25fa5f9c49309ce) (w 0x2fca4bfc493084a 0x25fc2f485f116fe 0x1e043bc872f143e 0x15bc60e8c210a26))))) (q (q (q (q (w 0x4c27388c51172 0xcd619a8ae88ef3 0x16742d284e50b7a 0x22d458e85b107f6) (w 0x230443c88b1116e 0x2b42574c5291176 0x2cb258ec3af0af2 0x22e45748b1d159e)) (q (w 0x282c00985290eda 0x1de434489e713f6 0xee45bf8a5c959f 0x278c56784930a2a) (w 0x1de4294876d1366 0x22fa3bcc4e71172 0x139c3bc8acf9796 0x2c9a13ec85b04fa))) (q (q (w 0x18e4330822f03e6 0x29dc2b786810bd6 0x1e2c26d47798b72 0x5ec60386608f17) (w 0x265428c8575115e 0x22e43c584050772 0x15d4016855495d3 0x2f9c1dc85f707aa)) (q (w 0x2c9a5f3c8b9080a 0x2bdc5308bf38566 0x17f4309867f0cba 0x118c5f381090a36) (w 0x230445c8ae9053e 0x1de445f844b175e 0x170453086808213 0x297c4f18108853f)))) (q (q (q (w 0x1a244d98a6513ce 0xee2084c01313f6 0x131c34087798b7e 0x20e440a836d0992) (w 0x1464457817702f6 0x112c4d989e3132a 0x22ba530c0131172 0x146458887810fce)) (q (w 0x91c1178443164e 0x17a431c8bd70676 0x15bc39c86810bd6 0x22fa3f3c5b914ee) (w 0x4c08487e714c2 0x1f9e5a28b7c8213 0xfec2058ba50875 0xcd42d24ae98896))) (q (q (w 0x22d457484e1053e 0x278c34489e702c6 0x1cbc3f388bf1366 0x19820b1c0130dc2) (w 0x29840b143358622 0x1b8439787e7117e 0x4c08488bb0a52 0x305a084c27d10b6)) (q (w 0x58e27e883902ee 0x42642d827d0212 0x15445e8846d05ad 0x2dac5688b6d0cc2) (w 0xcd213ec56f163a 0x176c40a88af0ab2 0x268c3d5817b0302 0xd0c1ca42d78d6e)))))) (q (q (q (q (q (w 0x29860f48b9c8fcf 0x9f445f844b05ad 0x137a574c0131172 0x292c23c8b45825e) (w 0x2ba2525caeb080e 0x22e413e88bf0b52 0x20e2574c013118a 0x2c142788a4b9496)) (q (w 0x15bc2a783d5118a 0xe5a575c0130a46 0x5ec5754b7d8686 0x2fec5d184c5102a) (w 0x2ba400988b90ade 0x268a575c8bd0a46 0x15645fd4ba58896 0x131435b87ab0bb6))) (q (q (w 0x112c009817b102a 0x22fc2d48ba5175f 0x22f42918ae915d6 0x123c5654ae9918a) (w 0x2b4432c83b315d7 0x1ec34f4be79172 0x301e36b8b89014e 0xf340bb80031495)) (q (w 0x103c30d8a27180e 0xee406885fd0c06 0x12cc5d484b908c6 0xf141e483bf116a) (w 0x2f9c2ac85430776 0x22c445b88b9163a 0x1474462801310f2 0x22ec4fd8a651582)))) (q (q (q (w 0x292e45e88c115d2 0x80c30e82770bfd 0x21e445b86f50d5a 0x13a430d866a8deb) (w 0x85c2af86f50e7a 0x15742c785db0bbe 0x112c2d483ff07fa 0x22c445b88bf1142)) (q (w 0x1adc3ec87ab0a3a 0x2d043cd89fb14ca 0x2f3c08043fd917a 0x157e5bd83c50866) (w 0x1cec51387950eb2 0x2c14224844509d2 0x1adc3bb851d0a32 0x1e6c4fd8a651582))) (q (q (w 0x1e3425446f59682 0x22bc26288b5078a 0x1bd40bd8181102a 0x1da41fe85d31496) (w 0x231457488bb1366 0x4c32488b1116e 0x42445e885b1182 0xb562b782d48deb)) (q (w 0x16c63b487510b61 0x138c08f8afd16c9 0x17f423185b107f6 0x156433086590c26) (w 0x22c445b83c50a86 0x150a3c6c6d510f2 0x118c1dd85fd15b2 0x2e2406884b50972))))) (q (q (q (q (w 0x1e3445a8a99023e 0x299456089b30026 0x14745a0879b13f6 0xdb4188839a8f1b) (w 0x2dfc41c8815115e 0x5bc0bb817b0302 0x4c16a88bb0f1a 0x148c37a8b390f1b)) (q (w 0x1adc3bb88c110b6 0x2dc2450c109117a 0xc4434086610b4e 0x20e440a88af06da) (w 0x22840bb817b0302 0x112c35b87ab0026 0x148c37a878d117e 0x230442d8109117a))) (q (q (w 0x22864d685e88f1b 0x2e8c25e84db0b8a 0x15bc2a78bfb095a 0x169c1b686809497) (w 0x5dc5d788af1072 0x2b662258519132a 0x2ba62ac86551731 0xbf631c82fd0cb5)) (q (w 0x292c45f89a115b1 0x1baa525c0131172 0x79400d81cb0d52 0x111c3c184a907fe) (w 0xf142d885430a92 0x147443c88b1116e 0x120c39e44478ed2 0x1ec2fe84490d56)))) (q (q (q (w 0x146458280d701a6 0x2f5c5c481690c26 0x21e445888b70cf6 0x26cc36a86b70eee) (w 0x2ce206bc9fb14ca 0x47c06b817b0b8a 0x131454c840f102a 0x111c45a8ba30982)) (q (w 0x1ddc5608a650f36 0x1adc4d989fb1682 0x1e3452588bb0a3a 0x230400988b90dea) (w 0x42445e852310b6 0x22fc2d482d681af 0x4c45c8bff04fa 0x9f646288bd0a46))) (q (q (w 0xf2425c80d1180d 0x11242a18a270776 0x145c30d8559081e 0x17f43018ad10772) (w 0x20e4231848d02ee 0x22d458e8b9b165a 0x1ddc5608a65088e 0xff435b89b313f6)) (q (w 0x22e413e88bb0a3a 0x4c43c88b1116e 0x231427388bd1182 0x4c5ff899c84fb) (w 0x131445a42d789ce 0x2b040bd8447102a 0x22ec4d989fb160a 0x2304009827d05ae)))))))) (q (q (q (q (q (q (q (w 0x35c0b184e7117a 0x2c8a06bc85b0212 0xd7433f4109880a 0x2d3c45541638c72) (w 0xc4c18188af102a 0x2b4213ecb27171a 0x80a16bc3af07de 0x17f2101c6a70dde)) (q (w 0x19121e4c9fb14ca 0x89c59743fd8576 0x16c61b88680888f 0xc0c33046ef8b82) (w 0x17ac0f986608deb 0x2c9a3c6c5b90af6 0xc4c5f0499d8c72 0x292e5c68b27115e))) (q (q (w 0x178254ccbe1115d 0x37445546b18d62 0x2b461818313102a 0x2b661b78371164d) (w 0x17ca57ec4430be1 0x27ea591c7f304da 0x12b419b4b2f94ca 0x263c29283e717f6)) (q (w 0x2d3e22185ee9673 0x2d9619b83e90965 0x11342f782650fe5 0x2dac5e84b718886) (w 0x2d9623b8b6496ff 0x10d62ba87210869 0x2d9a390c47d0c21 0x2c5a5ccc8b9010e)))) (q (q (q (w 0x2c2a5d4c44b0b52 0x8dc33f4b0b87da 0xdac0c588ae975f 0xacc56c8b271072) (w 0x22fc2b78526979f 0x156432a8ba90c16 0x3640b34ba9917a 0x2f8627c876097af)) (q (w 0x2e8a5f3c18f0a31 0x2f02603c47716ba 0x2ba441c87b5167a 0x15dc45f8ad90896) (w 0x16a435047b58ade 0x15bc2a588bf0c16 0x15641f48b2d17fe 0x12cc27388c5117a))) (q (q (w 0x2b6621283b88d43 0x22ba574c3cf1676 0xc1417f881517ce 0x110c59188ae85ff) (w 0x144c5ad88bf031a 0x2e7c5e58b051752 0x26cc3bb86d50ea2 0x301c19b88150d6e)) (q (w 0x22e423b84c1098a 0x16720c6c0d70026 0x1d9c4d385430a36 0x300445d83c5094a) (w 0x21c6048463080a 0x112c5d64087866e 0x27b64f6860a8ecf 0x15bc45d8527078a))))) (q (q (q (q (w 0x1eac3b48767117e 0x21c45e86b71366 0x4c2ac83f30caa 0x21e0c688b501ae) (w 0x1d443b484e90f85 0x112c1e289b31796 0xcdc26481e29647 0x1fa425284a908c6)) (q (w 0x4c59c88bb078a 0x21c0c688b501ae 0x13b45e98a6083c7 0x2c8c5e58beb0bbe) (w 0x1ddc22585a90ece 0x1da43a886b70f56 0x2d7445043379366 0x228656584db0766))) (q (q (w 0x196c1828b331155 0x118c3028815094e 0x146427388a11402 0x1292182c8b90a26) (w 0x1634274843317ee 0x11142f485a707c6 0x2fec28d83050886 0x22d42fa88bb1616)) (q (w 0x1f0a182c8bd118a 0x2ff42f948a197d6 0x1f64582866b0b4e 0x2ad2530c4430d6e) (w 0x11242228a6109d2 0x118c30586131142 0x14fc1e28527094a 0x1e6c19b88bf060a)))) (q (q (q (w 0x1ddc3ec87510ed2 0x22f435b89b31682 0x63445a808703c6 0x21e445888b7118a) (w 0x4c06b85f50c92 0x4c2608b98810f 0x11a0c6c0d7010e 0x30443e187490752)) (q (w 0x1ddc06a8a35141e 0x9f2023c513143a 0x1d8433f85c10566 0x22ec1e2804709ce) (w 0x2ee440a865b1672 0x22d45cc84c907e6 0x21e44588587031a 0x21c009862b0bea))) (q (q (w 0x2a8445f404781ae 0x21c009862b1796 0x301c5f040d581ae 0x280460d418d9746) (w 0x4c45c80d5160a 0xb2c59484a681ab 0xe543928705141e 0xc0c40a88ab031e)) (q (w 0x2c9c457831315a2 0x196c16d82b3171a 0x19fc19d82370f6a 0x18ac06a84e70ec2) (w 0x35c043818d116a 0x129206ac8b90026 0xf1430584630fd2 0x22d406a88bb0a4e)))))) (q (q (q (q (q (w 0x21c3158047031a 0x11e00980d71172 0x21e1698a8b1155 0x2c9c5c6830b1531) (w 0x1fcc0f98bda81ab 0x78e221844d0be6 0x11dc1aa8b650d41 0x1dc1e6851484fb)) (q (w 0x11c23b84b506aa 0x1de06b86b70eee 0x149c3088271010d 0x22f42d488bf15d2) (w 0x18b416d866b00ee 0x9f432c86610c26 0x11dc25984b501a2 0x11c00988b906aa))) (q (q (w 0x1adc3ec80d7118a 0xf145b9876c80ef 0x15bc2bc88bb1812 0x4c56780878ab2) (w 0x22d44fd8ac101ae 0x27b406b427d80ee 0x2dc421d42d3878a 0x19ac59385a70b12)) (q (w 0x150c16986130c5e 0x15ec45d8527078a 0x22f43b388bf0ade 0x35c009855904fa) (w 0x1adc3ec87ab118a 0x2b044d987690ea2 0x9f603b88b513f6 0xc161dd83c51429)))) (q (q (q (w 0x145c21d844701a9 0x17a42f5844303e6 0x1984309866b0b4e 0xc145e588bf0cb2) (w 0x35c46280470026 0x1d4435b87d90eee 0x9f403b88b51366 0x16a456b866a80ef)) (q (w 0x1f6446280470026 0x1dc45e827d0d6e 0x169c0f1851280ef 0x1984309862f0cd6) (w 0x9f403b88bf0cb2 0x35c35b87770fb2 0x1de46280470026 0x22f421a8b231175))) (q (q (w 0x21e445885d30ece 0x1adc3d588c50bea 0x1dc2738355116a 0x156402380d70026) (w 0x1fcc03c885a83c7 0x10fc1fd843108b6 0x13c441c806d0876 0x18bc59385c9118a)) (q (w 0xf14169862d0772 0x27ec56080870a4e 0x22d42bd856f1176 0x1da403b84e706aa) (w 0x35c02389b30ea2 0x4c0f188bf0af2 0x112455a406d9172 0x15bc45d83c500da))))) (q (q (q (q (w 0x22c445b81e3117e 0x13a44d987690bea 0xd5445a88c509da 0x35c009807709ce) (w 0xc145ee406d808e 0xcdc45e40878bea 0x21e445888b7010e 0x26cc3b485f50c92)) (q (w 0x22d446284ed09d2 0x4c03b84e706aa 0x78e036804701ae 0x2b2c5ae841d0bd1) (w 0x6dc5e8860509b6 0x14641e28a4b1176 0x17d443c88b11142 0x1adc3bb82ff0c5e))) (q (q (w 0x78c45f86610cb2 0xd5445a806d010e 0x231427484ed09ce 0x1dc4d987510ed2) (w 0x21e06b8013008e 0x26dc1e283e30bd1 0x110c22483ab0eb6 0x1b40f188bf010e)) (q (w 0x13a42768355116a 0x1dc3b4879b09ce 0x22c445b89b31682 0x35c02388c50bea) (w 0x1de034809080db 0xacc1ca8765164d 0x1cbc33e833b179e 0x144c58b87810b4e)))) (q (q (q (w 0x197457b844b05b6 0x11c31586590ab2 0x21e009806d01ae 0x2f3c0f1c5c70cf9) (w 0x2dc45f940d581aa 0x1d8213ec5b90cfa 0x286c169c3b90b8a 0x149c30582ff88e6)) (q (w 0x3544d0851704fa 0x21c45f856f0af2 0x197432c8af71172 0x35c023806d0c56) (w 0x8dc5f940878026 0x21c27387610cfe 0x1b43158af70cba 0x4e00980d7008e))) (q (q (w 0xee2023c5251779 0x8b4108406d8b76 0x94c36c86f6810f 0xebc31b8ade81ab) (w 0x9f624783b881af 0xee2182c6370771 0x2edc1dc43379762 0xb6c32f43559436)) (q (w 0x4844df43a98c26 0x2e6c270412182d2 0x129400e83ca879b 0x31c060401d894e) (w 0xf2e30a866e818f 0x2c9a1f1c9930a29 0x1ab221ac36b06ce 0x1512223c24b049e))))))) (q (q (q (w 0x5aa350c563038e 0x10d433f46f781d2 0x1cec3e386248ecb 0x1fa620f8ac68f6b) (w 0x182a43cc62d0c15 0x2b941dc48a188e6 0x1e0245bc5b90e72 0x7cc2f848bb930e)) (q (w 0xeb41d984ca917b 0x264e1568292930f 0x14623e3c73b0f8d 0x164a4d0c5db15da) (w 0x11f45a249ed8402 0x153c1f989aa9403 0x28765bc8518942b 0x292e1d985c5178d))) (q (q (w 0x29862bb83130cc1 0x146432985d90731 0x1adc4f189890e4a 0x281254cc9b313f6) (w 0xd940a94aa18c2a 0x4e00988b2956b 0x1d92567c6390cb9 0x19fa3b2c57b0caa)) (w 0x9a459384350c72 0x1d942f485f10b8e 0xecb 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(9,11677991006),(14,846849518089057877544720253000),(28,954875282531164297),(35,9187573052624927908041),(41,6494024117452704669832),(49,61057026490673648194666635),(54,8892398125847609508040),(59,53199119357155448965939336),(67,1067455377946534026),(99,64383048328715367900954771),(103,121508719665298),(106,277328793864097631546246447120),(107,76473745650164372365574357),(128,111838108835827811588161620),(132,139103993348301),(144,67962582286409492337299852447543697422),(167,2941263),(177,1139547609687875765),(198,9335174031210213744855),(211,91819019944070),(212,94018043199622),(213,98416089710726),(214,124804368777350),(215,1139544862318362834),(216,14905419600110310195234),(217,95117554827398),(218,99515601338502),(225,194621209362531),(229,1324087979945549830),(230,1324114368224616454),(237,819750800968704134),(241,1139544862318100653),(257,247605539200120032794440384522),(258,1342130966025822218),(264,837765199746654346),(265,1053944578930204810),(318,1103507267192979656),(320,11289668611578937106450),(321,282280554095039643588122443794),(329,837769598330101906),(330,1089973376620331187),(331,1089971177462849682),(332,1089973376486105234),(333,1089973376620322962),(335,1139539913106604205),(340,126034796609696959604080660),(355,1094492920508293259),(361,626472924476876542457211945160),(362,9187564043226314375342),(363,76171514204266814009647305),(379,614054529363309102598229131288),(382,1139547610493149365),(383,76473745663681218561597640),(386,9335174032309725266120),(410,1121523865061171353),(411,626472924366164552817562976456),(423,1630361895557636173),(426,9335174027361922941128),(467,70124486732194071539032209),(468,1121523865060548665),(469,14794739153262386675778),(484,4722888963654916227154),(485,114852675792889122835365948),(486,1026931779137937562),(497,1697927434571841568),(510,1135041812513849533),(512,1486230763086635018),(513,1486246156249423882),(521,9335156015712461103312),(538,1139516821281816744),(540,129207381500043),(547,123616834470152191827386402),(564,1522263958689046546),(565,127008761258150),(599,73752592532275843088703636),(600,13318999609771288756258),(655,194620672491619),(656,194621209395299),(657,16242262243),(659,15705358563),(660,16242229475),(661,136355885326525),(672,132506990739537),(686,13577380161132188983369),(687,1247046469598402444111371694857565554346160134192789567779444947017800),(692,13282160193960348811304),(693,13282196222757367775272),(694,13282196226605859799080),(704,1080992019110232232),(705,74962293209726508034818248),(706,1117024664621220008),(727,111225898334040836526440525),(728,1139540462862180509),(730,14610325769466728251436),(731,13429788193594314162220),(737,1121530463808970968),(742,1080994218401956012),(743,76171219020335037466517712),(744,1135039063399170220),(763,1040450275608019079),(765,307039356319737415769300418588),(786,13724918087124272185396),(787,129758144512205),(788,13724936103172250435636),(799,1135043461982863572),(800,1135043461982863540),(801,1117027414004367540),(802,1135041812513849524),(803,1135043461982617780),(820,9335137998014275797193),(835,235228254685759019721720832026),(836,28455207006),(847,14351864145614343323654),(848,13208413748962376736809),(849,14499438098204019736582),(850,14647012050793696149510),(851,14315123789751604543522),(852,14942159955973048975366),(853,15089733908562725388294),(854,15089887040847405711394),(855,3449143),(856,2596457948433226846538286995210272),(857,576512435524599840),(858,3547451),(859,27717009502),(862,3481873),(864,3547417),(867,3318043),(868,3514653),(869,3547421),(870,3383583),(874,3514655),(875,4722789838828884639758),(876,14499591230488700059682),(877,14647165183078376472610),(878,14794739135668052885538),(879,14499591248083033849922),(880,28992077918),(881,120956615057555),(882,3186983),(884,12322848430735546228806),(886,3350823),(887,1139539913106366621),(890,1121523865061089449),(891,86441664482175249685929998),(893,3186995),(896,3350835),(897,3187043),(898,3383607),(900,10589007610744807227424),(901,86441664446133808216096785),(903,3547447),(907,3383611),(908,3416379),(909,1058471270986375368),(911,1693419988129865753),(912,133605830836371),(913,80273610948638),(919,3547457),(920,3187015),(921,2028448957264014187361744988487686),(922,316941063208379509286795165718),(923,3285329),(924,1139543212648243401),(925,14942313105852063088706),(926,15052993570294320398402),(927,3318099),(928,3318109),(929,1089951383434608754),(930,3187019),(931,62871706699349633019265160),(933,12322934004626561294410),(934,10551929453568162258970),(935,316950432457322560296885420061),(936,3514703),(939,1080944184179867760),(940,3187027),(942,702641815480746012),(944,1139547611231781084),(946,626472924402994984522079543470),(947,111225898334040836727963727),(948,3514711),(950,132506923581645),(952,1116972981198831736),(953,15200693613226860347424),(954,11806479192865622130736),(956,9335119983616638746824),(958,4722789854223926706202),(959,576504185093308433),(961,576508585757302815),(964,3383655),(965,1089992070465749194),(966,9335174030111171870889),(972,3383659),(973,3416427),(974,35063092006408789468790858),(975,3481963),(977,1085494518957547718),(980,623993417178057513059625566343),(983,3088753),(984,6490997537324055928356929943306272),(985,837771247530205330),(986,2434178864865468816033824912195636),(988,3383667),(989,3416435),(990,1950091627960090666),(993,465561775529095292096502266687066651246626),(995,13761721485134651785282),(997,8412526043962317013138),(999,1121528814205984976),(1000,96718788228419618752167965),(1002,1085489020191482032),(1003,20106703344301110340738612848971055138),(1005,25569525854),(1006,4722789856972772933664),(1007,626471110239484295984830455961),(1008,139104597410005),(1009,4722929496601989464156),(1010,38690238337060664039047200),(1011,96718788498638895130804256),(1012,1026942225639629000),(1013,4722875449007474868272),(1051,133605831188693),(1068,133605831123122),(1084,1121529913046376658),(1085,24181431293125797785845777),(1087,819735405792378934),(1089,837749804301860922),(1091,864771402066083904),(1093,80273610948686),(1095,963869287847886934),(1097,7822338331537795268742),(1100,232756606401022273084432007182),(1102,9298244509318241714380),(1104,134156727894229),(1106,9335151511563212128460),(1108,1135006073687965820),(1115,9335137998015148269772),(1117,13023977812529133256736),(1118,1085495067505270953),(1212,1504246261309063238),(1213,1504264403250921542),(1214,196819561537571),(1215,125359158403281),(1216,2629919),(1217,11843233051280771596310),(1218,4722789856972772868128),(1219,136354006221005),(1220,3449209),(1221,3088705),(1222,11843386222602074521656),(1223,1094503917638443206),(1224,1026940026482163865),(1225,851282596369686674),(1226,193519415730207),(1227,1693419988130340967),(1228,2892063),(1229,1135043461982617785),(1230,9335174032306101125288),(1231,576527280542302264),(1232,38689795678274732618809376),(1233,70375053066272),(1234,131951059673118),(1235,3481959),(1236,1914086473058533414),(1237,74962256293719262832951494),(1238,1026940026280878283),(1239,4722875449008146071632),(1240,3547423),(1241,28723642462),(1242,8855139778499468304443),(1243,103375628089506662500171846),(1244,8412683683694915035271),(1245,1094477525801844870),(1246,11437526296992653131814),(1247,67962582286409492337299852447543574538),(1248,837771247731761298),(1249,14020088512500382261301),(1250,118211527385238),(1251,1288059732078305294),(1252,1117027414004408500),(1253,139104596893867),(1254,2629947),(1255,37781330205429911647502367),(1256,1139543212648366288),(1257,1121523864993988761),(1258,1139547611231568050),(1259,1139543212648317130),(1260,851266649557827642),(1261,316950432973840409806546141213),(1262,1121530463808848073),(1263,1581086),(1264,963850593868234838),(1265,3514721),(1266,2892097),(1267,3481935),(1268,12885958686),(1269,105563586306076),(1270,13355924648406880313355),(1271,2580767),(1272,105565599572026),(1273,1134995627320746113),(1274,86322065752122),(1275,1134987379708313724),(1276,2028448957264014187371642338213922),(1277,28186771550),(1278,133605160050886),(1279,13023977812529401692192),(1280,133605428011155),(1281,1753183),(1282,4464634519132641361952),(1283,2629943),(1284,16980418780),(1285,3449175),(1286,2810143),(1287,3383639),(1288,2547999),(1289,963870386218524806),(1290,74962256293719262833090758),(1291,2810191),(1292,9150548936445525671993),(1293,139103523545288),(1294,38690090862208708990599200),(1295,3416445),(1296,75263602133733207933354120),(1297,1121530462063755417),(1298,11548112178695171801122),(1299,14315123807345938333762),(1300,16980418748),(1301,1139547611231617208),(1302,16309330098),(1303,1012672734756945604285477224482),(1304,1139547611231699122),(1305,1094504467595583658),(1306,3383631),(1307,2892111),(1308,1139547611231748312),(1309,9187573055923462799573),(1310,118211795427475),(1311,9187528005075795230806),(1312,1139543210836205744),(1313,16644571265),(1314,1425503),(1315,1134992872366907451),(1316,8929061886975671803965),(1317,9335169527061703000269),(1318,1053905541636317214),(1319,1089999759597133854),(1320,16309330130),(1321,4722758340022389440534),(1322,132505111175335),(1323,74962293209726508034556072),(1324,1035930179346415643),(1325,16711983288),(1326,132505715417264),(1327,3481969),(1328,1121523315305160857),(1329,13557252179),(1330,3449203),(1331,3039547),(1332,95),(1333,7084382987553988771984),(1334,1026938926702100680),(1335,3039543),(1336,65289669010057027776749704),(1337,1135037413930401964),(1338,1445688469694595098),(1339,1139544862318485724),(1340,16616688732438838669006218255830958086),(1341,2028404384168011861222355525255174),(1342,13873000952519625441336),(1343,13872528070710057934904),(1344,1135043453391888414),(1345,977373487780929670),(1346,9150639008432972570679),(1347,1116976274834137143),(1348,1445688469694529562),(1349,4722789852024635015190),(1350,129207784136843),(1351,1085497266260017296),(1352,129207784038539),(1353,96718788480624496352821280),(1354,13872528070709923864632),(1355,1139543212648317098),(1356,38690090848692410603995168),(1357,864757652734271518),(1358,13651108582383788974135),(1359,1139536064144818376),(1360,37783396492972694723559456),(1361,12507342870528068485154),(1362,120960373448851),(1363,139104060407989),(1364,11585073225236054728730),(1365,1103514963975757970),(1366,58336906516558436010918024),(1367,1085497268072218825),(1368,132506722107441),(1369,1139545411738575036),(1370,58337349238422802915295372),(1371,1612416766616289350),(1372,114852675792884724251983932),(1373,2596428236361126785955893902704710),(1374,9150449786876590481433),(1375,133605092835482),(1376,3449191),(1377,7084252354570109820987),(1378,118211594215559),(1379,1026942225639637192),(1380,1103507267595632840),(1381,128657626120396),(1382,1026940026280837319),(1383,1139547609419415733),(1385,7084401006900636123292),(1386,8634112159971199967296),(1388,1026942225304133832),(1389,136903694032953),(1390,7084382990303103352984),(1392,4722726814275510779936),(1393,9298280542513307254996),(1394,139104060383445),(1395,16913006721),(1397,1103510566331916492),(1399,133605160050838),(1400,139103993176218),(1401,123616539322239865447612450),(1402,133605831123098),(1403,136905573990569),(1404,118211594494102),(1405,14094540954),(1406,132506721845329),(1407,4722726788434101485590),(1408,2535533952831065964220534805897230),(1409,4722929499351238295608),(1410,70375053164576),(1411,1099011915513651410),(1412,232749654376493142173167042574),(1413,9298244509318174679241),(1414,38690090763120168722120729),(1415,7505387856700126030729720984199195),(1416,1085497268139204777),(1417,13356005721448725102666),(1418,1121528813870252208),(1420,132505111232617),(1421,118761684885527),(1422,76171514204273961640591561),(1423,4722789856972504432672),(1424,86441664356061815668711446),(1426,129207784259723),(1427,98967724851368),(1429,1292563883072307222),(1430,1035946675981140168),(1431,24898437214),(1432,13577380161132188991567),(1434,145657470096019569166547312004427082432546),(1435,12987084340326176464928),(1439,38690238422652149052342320),(1440,27918336094),(1441,576529478088654877),(1443,9187564044325960188108),(1444,15200693646216236204092),(1445,8929278094948869767372),(1446,9187577559523492823249),(1447,132506990280785),(1448,8966176068551625236614),(1449,11437373169657520209951),(1450,4722789853673566847002),(1451,8560329705974331408583),(1452,118761685926023),(1454,15906521293),(1455,14764630043),(1456,1950088878576943126),(1457,16912859265),(1459,9335174031210750705864),(1460,13208413754460270772294),(1461,1121523315976634537),(1462,1044962122311319752),(1463,1121523315976364201),(1466,129207381934285),(1467,76171477315282266889027794),(1469,7302553858654636807934968194465862),(1470,96718788498638895130738720),(1471,75264192600716640590938286),(1472,1121530461929537689),(1473,115462278439051),(1474,9187514494833447813320),(1475,9335137998015349522633),(1476,4722789838828884672534),(1477,15975456864322930016288),(1478,1121502422503899308),(1479,1139531666299707580),(1480,9298240006267967611082),(1481,76171182140359338062610634),(1482,968389381894381703),(1483,118761685827607),(1485,125359158263965),(1486,2434149150677748508063339809095720),(1488,2271889873848535090615370251567138),(1489,1121521666105204940),(1490,576522881019273248),(1491,262473513392650549699564290058),(1493,20771479616325677961960456857401491490),(1495,1139544862049927341),(1497,14765604891),(1498,14764564507),(1501,14764630091),(1502,1121523315976626377),(1503,9187564043226314358984),(1505,136903694131257),(1506,1139545411738632373),(1507,9335169527061367455956),(1508,968389378673074311),(1509,576522881019379791),(1510,931039717589282765553613455432),(1512,8560329705972183711912),(1514,1139536064882999453),(1515,86441664338047417159204889),(1516,13466573562360965169186),(1519,9335169527061367455961),(1521,11806492703664571351065),(1522,1139544862318362829),(1524,1085494518957662409),(1525,12987084357369613426768),(1526,8966203116541158547657),(1527,132506990485703),(1528,132506990485680),(1530,1085495067505336465),(1532,623996742166823858302160109778),(1533,1044962122311344342),(1536,1094504467595583690),(1537,931043344366755122988932989012),(1538,1139544311555875029),(1541,1044962121573015718),(1542,1121521666105114777),(1543,1139543212782485714),(1545,1085497268139172013),(1546,1121523315238314134),(1548,7708226811946787237148528652976173),(1551,136905574121529),(1552,623997044361412295409798979800),(1553,1085496718383489169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2401217,get4 s2401217 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2401217 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee421a842b0cf9 0x22e41f9857b0caa 0x17141824ad18926 0x15ec21a86810cfe) (w 0x198a182c8b90af2 0x9a45c68b270c72 0x2b5e2f485f10b8e 0x19f44cec2631339)) (q (w 0x197256fc4350bde 0x2b7c33985c7171a 0x2b5e56b857b060a 0x2b7e3408b110869) (w 0x109433e84990771 0x178c2bd8305086a 0x19f2182c8b907de 0x98c21a8b270c72))) (q (q (w 0x196a21ac5eb1622 0x9a45c68b270c72 0x25fc32c4ae984c6 0x2c22588c67b15db) (w 0x22ac460827b01b2 0x22b416d88150c56 0x19641be807902e6 0x277c1bd8661066a)) (q (w 0x22b635a8328902b 0x277e1dc842b0bd1 0x1a744578ae914b9 0x1a3c46286951186) (w 0x286c5688699117e 0x1a7445788b90eca 0x1a6445f86951186 0x2b2a3b2c68f118a)))) (q (q (q (w 0x2ba61dc8ad18916 0xc1421a85c50b72 0x23143b283ed12fe 0x1a3c45788c3117e) (w 0x22e434e86950d32 0x2b5c46244358026 0x1a3c45788c3117e 0x4c34e86950d32)) (q (w 0x2d8c0094765886a 0x2b5e1878660918b 0x2b7c2e38b8d0cc1 0x20544594adf860a) (w 0x1fcc27e8839060a 0x22bc56f8a1b08ba 0x22e446284350d3a 0x4c34c88bf0eca))) (q (q (w 0xc1434a88c2860b 0x19542f440138026 0x1912182c5c50cf6 0x7d42c24435892a) (w 0x187c5d5476587e6 0x14944d547f38c42 0xb405c81a6902b 0x20ec27888de9073)) (q (w 0x22fe0c0885c9173 0x23723a7c4f10e9d 0x14942d242f385e6 0x15942b38baa9187) (w 0x49409386aa918b 0xbb41a683949357 0xe54151866e95bf 0x2a245be4b17869a))))) (q (q (q (q (w 0x116c5204a898686 0x34005887e9483 0x1552591c00711a6 0x122c3054b29847a) (w 0x2ce62928b33892a 0x136a59dc2ad0cfd 0x154259ec4e1017a 0x169c5a74b45839e)) (q (w 0x2d6e24584de969f 0x133e26783af09a1 0x2c8a268c7c71805 0x4b40ab47c791a6) (w 0x1a744d94b2386c6 0x564057815c96c7 0x8bc1198680815f 0x2dc622588cc96cb))) (q (q (w 0x2dce60085251725 0x2fec5bcc3f30771 0x1c825c6c5251672 0x18325c9c87f1376) (w 0x17ba5ccc2890c5e 0x6244194b9f845e 0x2eb61a588329753 0x17fa5d8ca1b09bd)) (q (w 0x29bc1664bb784f6 0x198430982db0bfa 0x95c52b4bb98cb2 0x10742304bc1836e) (w 0xee424984de979f 0x2f6e05b81aa97a7 0x1394270848d15b1 0x182c158829295b3)))) (q (q (q (w 0x16b43364bdd8c22 0x2f9e1f383d897c3 0x18425f9c4bb096a 0xac43084bf788ee) (w 0x18425fec4770c16 0x2ffe23b8bfd0526 0x13725e9cafb17a5 0x7c40ed4c03881a)) (q (w 0xe5a0edc54f0aae 0x1672603c341030e 0x1552043c5a5010e 0x2be45e94c0987e6) (w 0x13f44224c11896a 0xf3c1dc4c178682 0x307628e85fc9837 0x2552533ca670c01))) (q (q (w 0x15642a24c2594b6 0x30a63dd8600984f 0x29ea615c27b0591 0x12e2616c3a30a5e) (w 0xff2617c3f307d2 0xac5f343fd8cee 0x155a33bc4bb096a 0x2f4a5f3c0290056)) (q (w 0x30c625d84b5079e 0x2ec2619c3cf0971 0x154261ac3b908e6 0x110c58c4c378ade) (w 0x9cc1a383249633 0x1b652e806c868f 0x17a255bcab70cb1 0x17043e54c398af2)))))) (q (q (q (q (q (w 0xaac29c83310b3e 0x197457b86591382 0x169426a867e9877 0x182c3068331065a) (w 0x2de432d432d8c56 0x2de614989c10382 0x182c05f8c3b065a 0xa4a196c62b0c1a)) (q (w 0x107c15685a3065e 0xcbe2df867b0cfa 0x1f2c2e083610cf9 0x19644e082ab0a72) (w 0xcb22d1c65d15ee 0x2fc19785a31666 0xcb6315860d0c16 0x6dc0f985f10ba1))) (q (q (w 0x26b41f9865b062a 0x169429d8c0d0772 0xcc45cc837b0b3e 0x182c05f832d16f2) (w 0x1692197cb330c1a 0x2c022d1c59f0842 0x21c4483897100f2 0x2de6496880711e2)) (q (w 0x94443d86b110ed 0x2a2261dc69b089e 0x2a263fe893304a2 0x1fdc42f844f10f5) (w 0x1a345aa487b91ca 0xf542664c3d921a 0x6a410881d70aae 0x2fc1988293037a)))) (q (q (q (w 0x76c25683d6987f 0x1fd2620c003041a 0x30ec3f787ff0f06 0x27cc43d8c3d1512) (w 0x30fc089816f16f2 0xabc4e081fd04e2 0xf54501802f0776 0x2f9c11d8025012a)) (q (w 0x155c270813b023e 0x6f410881a903ae 0xdfc05f83310526 0x16ec2c08c410422) (w 0x10ac2138421085e 0xa4c0de81b9075a 0x156405f85a30662 0xcc44e0865b0c4e))) (q (q (w 0x2fc196832f0b46 0xabe599860d0c16 0x2682197ca450025 0x129a313c6990896) (w 0x5fc3fc487b81d2 0x48c42749a190c2 0x14524f9c8f110e2 0x16f42cf4a4589e2)) (q (w 0x2de60748b089513 0x270461dc383065d 0x1974306860b017e 0x11dc30542af855e) (w 0x30fe225843c987b 0x1b82598c6991661 0x1d0a3dec3430f7a 0x31064a8800b000e))))) (q (q (q (q (w 0x23ac00580071105 0x310e435800a9107 0x1c8a622c86b000d 0x220a621cc451886) (w 0x346214883801a 0x344434c4390d6 0x311648080070016 0x17c4623c42714e5)) (q (w 0xf8c3284c498bd6 0x312e23583d687c7 0x23f2626c5250aad 0x1542627c903078a) (w 0xeec2ab4c518a4a 0x2ace559864298a7 0x167a5d7cbaf0cf5 0x190262ac2070b82))) (q (q (w 0x16e42f546419566 0x2fce23d8bf29567 0x315e2728afb0819 0x233262cc62b0cf9) (w 0x147446a4c5b878a 0x264214807098bb 0x10ac2e64c5f8122 0x3e22e6c67d0cfe)) (q (w 0x310a630c4b516b2 0x95c6214c63845a 0x286c3404c6584b6 0x31a61038a8898cf) (w 0x1182635c13309c1 0x17aa636c3af0766 0xf145bd4c6f83e6 0x31c6225851696f7)))) (q (q (q (w 0x310a639c55b0bb9 0x45263ac26504d6 0x2f1453b4c77806e 0x15bc2f54bc58b72) (w 0x2e7e2e38b9e98f3 0x98c430869d0d65 0x13f4419818917e2 0x110c2e3868109ce)) (q (w 0x62622e87ef14d2 0x171c0c4822f17e1 0x29a434e89a28313 0x20cc3f781870886) (w 0x319c1b5886106e2 0x31ee43585c70312 0x287263ec05f0275 0x184c43a85eb0ab2))) (q (q (w 0x1a741aa84f50cf6 0x116c53483b90316 0xdac419886118f6 0x6246338371045e) (w 0x6262e3886b0886 0xd7631c835d0cf9 0x21ac2f885791435 0x178c5764c7b82c6)) (q (w 0x22ec28a4aed90d6 0x2044430869d031e 0x196c60682db0612 0x18e44358a690cb2) (w 0x91c2f288bb89ce 0xd742158aed18f6 0x31ba0b1c63902c6 0x15ec57b86610ce6))))))) (q (q (q (q (q (q (w 0x25fc2bd88bc86bb 0x104c32d4aed90d6 0x21ac1ae897f15da 0x2bf428c435d8af6) (w 0x63c1ca872d13c6 0xcec43088110d3a 0xb6c187831303e6 0x29a42bd865b0cfe)) (q (w 0xa9420b89f88827 0x146428a821f0912 0x1ddc1ca83990206 0x63c35b87250d7e) (w 0x20441ed82e301ba 0x2e8c60683b910ce 0x218c42b886b0b8a 0x217434e8a6910d2))) (q (q (w 0x278c2a08518854b 0x17aa244ca690e5a 0x62c2448397048e 0x1a0419d83631066) (w 0x17fa152c69d054a 0xe041524489965e 0x104c31b857b03ba 0xdec43042a586ba)) (q (w 0x110c4d142a5854a 0x1a740c785f10827 0x7cc430881114d2 0xa94330830f0626) (w 0x58e0b18c430af6 0x21b413d8a4f0911 0x7bc181855110ba 0x15ec3c686610a46)))) (q (q (q (w 0x217c31588730c26 0x2b5c43042a582c6 0x29a42bd82a50d3a 0x18e432c42a595ee) (w 0x122650d867e8607 0x15e431c886b0566 0x1afe2dc867c8a83 0x18e418185410cb9)) (q (w 0x27e2152c2a51886 0x150c0ff82ef0782 0x1c944d3858f072a 0x1a2458284170f36) (w 0x1a744d18b410d6e 0x293c41988610306 0x2ccc19d836f06ce 0x219c40884810cfe))) (q (q (w 0x17145d18c0d0772 0x215c435867b0b4e 0xa742ac886910c6 0x21bc293857914d2) (w 0x15bc436865514ee 0x15ec2bc8c431436 0xa940b1885f10d6 0x17c412388ba82c7)) (q (w 0x17a4435897f0b8a 0x310a177c86b12fe 0x58c15282ef06ba 0xc0e632885a85df) (w 0x27fc28c435d8be2 0xcec53481910d3a 0xfb4221886b18ce 0x9a42f387ef10c2))))) (q (q (q (q (w 0x15061ae824718ea 0x1e043978c1f0729 0x22ee34e818f0a32 0x22ec430830f0cb5) (w 0x29a431b867f0676 0x171460683b91022 0x110c43585410bd6 0xa94621835d07da)) (q (w 0x19ea152c2ef02c6 0xacc32d435d8c72 0xbbc15286390cfe 0x11741dc416382c6) (w 0xbbe09a84de854b 0x26ba0a7c14f0a85 0x19fa2a0c68d0b52 0xf9c4c748bb86de))) (q (q (w 0x2404349af87e6 0x27fe0e881cf0526 0x18443178b511886 0x154256bc5250c16) (w 0x27fc2a84aed8aee 0x8b45a88c430ae6 0x149460085a516e6 0x2bf661883d693ff)) (q (w 0x310c10881cf08d6 0x2cbe030852510d6 0x81c5e883e915f9 0x2ec05b8b2f036e) (w 0x1405f828b051e 0x842597c52510d6 0x2eb2599c1b7070a 0x47c1928bad82b6)))) (q (q (q (w 0x8a45a08b550e32 0x1a2c5998c430456 0x1274318829310ee 0x20dc239860b0c6a) (w 0xf4c50184050772 0x217c597872307aa 0x7f443a852510d6 0x8ae198827100c2)) (q (w 0xcc61ea847b0e45 0x1c6c1e9847d0e45 0x184115861110b2 0x1c8a115c52510d6) (w 0x216a23dc47d0816 0xac42e08c43039e 0x11ec305861116ee 0x21ac1d783d308d6))) (q (q (w 0x2cbe292822b0b3e 0x1405d80b715f9 0x6dc544858495fb 0x1c8c1ea87a916da) (w 0x182c31a863115fa 0x21642cf840b08e6 0x8ac2d18b2f0772 0x27fa115c52510d6)) (q (w 0x11bc602860b0c6a 0x27fe29283b310b2 0xcc44ff877916ed 0x3004292886b07aa) (w 0x18c43d447798456 0xecc239860b0c6a 0x1fbc2278aba8f53 0x1a4c0fa8463012a)))))) (q (q (q (q (q (w 0x16fc438858516ee 0xee43b6842f084e 0x15645f380250f52 0x219c5018b6d07ae) (w 0x21d443283bb10d6 0x1694600822d0b4e 0x1de20fac5250456 0x16940fa8abf00ba)) (q (w 0x216a0fac5250456 0x8ac2d283d7841a 0x19cc271444f8a4a 0x182c3088b770176) (w 0xf4c227872308fa 0x8ac60081f5075e 0x310a0fac52510d6 0x1694116822b96d6))) (q (q (w 0xf9c1e9847b1802 0x113e0fa862f0a4a 0x168c600857718c5 0x113c1dc871b16da) (w 0x18b4292886b0662 0x2b5a198c1f50c5e 0x310c2bb85510062 0x7d42928c01045a)) (q (w 0xc41478722889f 0x113a3bcc55117a2 0x21ac1dc85a3080a 0x14940fa862f0c5a) (w 0x19b42738bac889f 0x8e411b87d90cd6 0x167c34686b70b4e 0x1de4634820710e2)))) (q (q (q (w 0x217c1158525036e 0x1c8c4dd80bb0162 0x15d41e783d31406 0xcc4308844f07ce) (w 0x7d429286130c5e 0xa14157422b90ee 0x113e29283318c1a 0x19740438b390e35)) (q (w 0x2fc14982d1070a 0x19ae292860b0c1a 0x113c335828d055d 0x183405f872307a6) (w 0x1494435822b0c16 0x272c519422b83ea 0xa145b78c430b82 0x1494315832d0c1a))) (q (q (w 0x8ac1058b24851b 0x310c29281f5051a 0x14940fa828516de 0x15d41c18b7e87a7) (w 0x2d442d183b907ce 0x21ac316862f0526 0x8ac00480030a4a 0xabc1e981f5051a)) (q (w 0xf4e0fa852507a6 0x8ac001847b0b49 0xf4c30881f5051a 0xa3411583d70a4a) (w 0x15c41dc41f583ea 0xeb45b9422b8b76 0xa36319822b0b0a 0xa1430688590c5e))))) (q (q (q (q (w 0x82c60081db1886 0x21ac0018061041a 0x263c292855703e2 0x75c391420b83ea) (w 0x182c3068211017e 0x842142c62f1732 0x2fc144872303ae 0xa32144c60b0c1a)) (q (w 0x310c14282890c6a 0x7c4435822d0b32 0x7d44c785250aae 0x75c23d428d8416) (w 0x18cc5bb83d390b6 0x6f414282890c6a 0x7d4292855710d6 0x82e1468c010416))) (q (q (w 0x17ba142c4e70d01 0x81c42d41898312 0x155c0f8820b1886 0x82e0fa898f0a4a) (w 0x310c31983d30c15 0x263c2ab81f10b82 0x82c2cf85a503ea 0xe0c14942898a4a)) (q (w 0x183442d81bd03aa 0x7c42c283af0c8e 0x6f40fa898f0aae 0x167c14485a30ba2) (w 0x22820eac5250416 0x7542ba83b90c5a 0x168c0fa898f10d6 0x22820eac5250416)))) (q (q (q (w 0x2a241158c430c6a 0x155c0f8886b03aa 0x82c2cf81f5131e 0xa2c42c41d58a4a) (w 0x21ac544822b1886 0x7d44c7855703e2 0x754292820b0b3e 0xebc31688148513)) (q (w 0x2ddc2ba83b8851b 0x182c62185c1051a 0x7c443580bf0516 0x167c0fa898f0aae) (w 0x754292820b0b46 0x170432341d58512 0x18cc2e8428b9886 0xee42ba828b037a))) (q (q (w 0xa240ea860d10b2 0x7c4105859f0b46 0x14940fa898f0aae 0x6f41bc41d590d6) (w 0xdc434241f586ee 0xb8c58f420b97aa 0x1a22144c18f0d3a 0x1612145c51d1352)) (q (w 0x2fc14c428d87de 0x176a14cc2b10c12 0xfa459643778f56 0x10bc03743798966) (w 0xf5e0ea887287a7 0x312432d849500d9 0x15ec624406d8cc2 0x1a6c12887ea889f)))))))) (q (q (q (q (q (q (q (w 0x16660b88bd688f7 0x18d625983e90cc1 0x2e72335c4e709bd 0x1c6e298839d077a) (w 0x1de60c081910fdd 0x1ea64cb86b70f99 0x23323f5c6331175 0x16fc3404815889a)) (q (w 0x22861bf88aa90b7 0x26a62dd84050b41 0x1f1a4ddcb7111b1 0x4724e5c26104ce) (w 0x18f41dc49ff8192 0x19fc2138ac88c7b 0x2a261f6897f18ce 0x2aee606830b13fd))) (q (q (w 0x22821fec49907f9 0x1de44d048a186fa 0x18c631887e09343 0x1f2a3f0c69116f9) (w 0x1a2c1e547cb801a 0x2ae63468ab88797 0x1f7a43dc50d10f5 0x143c38547df897e)) (q (w 0x14162828bea8e17 0x2b7a564c3b11639 0x143437b4ad78d16 0x2b7e2848b628def) (w 0x30b2313c5070c4d 0x1a646384afd834a 0x8ae29d822a963b 0x18d2597c69d17c5)))) (q (q (q (w 0x29445bb46358982 0x35e1db80d69667 0x1d9a3dac5350f69 0x6fc10547678d32) (w 0x113e0db844e8417 0x1ea238dc3c50e35 0x70455d47a98d26 0x2c0e3458b029577)) (q (w 0x1ac25a8c6991795 0x14cc5d546b18d1a 0x231629888c496c7 0x1fca58bc691162d) (w 0x14c43eb47f38a66 0x287634a8a1c8faf 0x15724dfc50d137d 0x13fc3ef455d8d32))) (q (q (w 0x141634785048fbf 0x2c725b7c507187d 0x6fc5e04b1d8a0e 0x2d462838b5096e3) (w 0x1f924edc68f13b5 0x1a443de47e58d22 0x2dde1a089848f7b 0x1fe35286bb00fd)) (q (w 0x220a35dc17710a9 0x191c306488391d6 0x9c5e44b7d90b2 0xc002813a96ff) (w 0x263c2928b569733 0x2e762ad88d896af 0x17aa5d5c51d0a89 0x21925d6c5390a76))))) (q (q (q (q (w 0x11ac2c24bc1878a 0x1c4417a4bc98aa2 0x112c43247118db2 0x167403082109797) (w 0x12c42b542118b3e 0x15ae15d865a8963 0x2f5e2cf85a30ba1 0x1c005800d0ee1)) (q (w 0x312c2ab4be392aa 0x2fae27e867e97cf 0x17aa0c4c5c70311 0x19040f14c058b2e) (w 0x18544ac46418b8e 0x6b24acc95512a2 0x14dc003800b001a 0x307e00681a68a6f))) (q (q (w 0x80a616c48f0c89 0x1e44664c318432 0x312e30a88dc987f 0x1382631c47716b1) (w 0x102c5c14c6f826a 0x31c6223873c9707 0x12d425d83e7158d 0x18dc249865c98f7)) (q (w 0xfbc1f6866098ff 0x320e02d84e09903 0xf2a335c4630cd5 0x1f0a3edc68b0fb6) (w 0x75443747c3878a 0x10d433041d590e6 0x321613d82ca886b 0x321e02e8061157d)))) (q (q (q (w 0x47c2318a670655 0x3a533c4e109b6 0x2524006800b000e 0x3400381a89293) (w 0x2c003888a9913 0x17aa445c927001a 0x17c2645c65b0cea 0x15ec544c6611512)) (q (w 0x2a22646c1bb04d2 0x319a544c649184a 0x323e31b83b90b8a 0x19fc2e28c7f0771) (w 0x2a242bc8c8f0cfa 0x196a544c649184a 0x1796544867d0bca 0x17925e8c56f17a1))) (q (q (w 0x2a24646837f133a 0x26761bf8b268bcb 0x2a262f2836706d6 0x2eb42f4826d08c1) (w 0xec41da85390a76 0x2c9e315865a876b 0x2a24134857b1915 0x171c4ce45e58bca)) (q (w 0x2a262f2830f0612 0x26721acc3590cf9 0xc262f2830f0612 0xc3e07480d91041) (w 0x179433e86570bd5 0x2a24184836b04c6 0xc2634a86b284c7 0x5740ab805100dd)))))) (q (q (q (q (q (w 0x1be34a89a280a3 0xc3c40b80db119d 0x17960068c40861f 0x27f24cec4771821) (w 0x27f21f4c3e907e6 0xde2544c3e507da 0x1fa441b89fd0a96 0x2bec55f83e90772)) (q (w 0x22621f4c47709be 0x1a34344450f8a1e 0x226607482cc8fd3 0xe522ccc1230b31) (w 0x812612c2e302f2 0x310619283270092 0x6c2217c42f0ba1 0x31fe29a81e10546))) (q (q (w 0x322e57386391485 0x2fae4a18beb1089 0x219c50181230ef9 0xfc4046803a991b) (w 0x14f429c86588077 0xfc61728b1e811b 0x2c7e18583131115 0x1ada647c3c5087d)) (q (w 0x112c4914c9194d2 0x32560c088669927 0x28ba64bc4e90e75 0x32545c54a2f869a) (w 0x16ba64cca690dc2 0x111c3e445af88a2 0x13a415187b49937 0x2ae4336839509da)))) (q (q (q (w 0x13a439e4c9d8b52 0x111c5828c9f89da 0x1f642ae8c9d069a 0x16a435b87250f56) (w 0xa8c64d8624869b 0x325e2768c969937 0x73264eca190729 0xb7c3564ca18036)) (q (w 0x184c4c64ca385ce 0x27ec4c48652931b 0x732653c55b194b 0x163a654c6a70dca) (w 0x2a8c2344cab8f3e 0x17ac1618c269547 0x1c944d38247072a 0x1adc34487e50f7a))) (q (q (w 0x146c2cb85251272 0x7f41a186910c1a 0x142449d88cf127a 0x1a7a613c8fd0302) (w 0xca43538cad824e 0x1ad4125824f04f2 0x244437087e50f7a 0xd0c348888d126a)) (q (w 0x23f446781810a12 0x309e00881fd184e 0x196a657c691194d 0x28643ee4cb18ade) (w 0x32d60c085091967 0x189c4914cb791fa 0x295c657893c9973 0x23f449b89411432))))) (q (q (q (q (w 0x17ba657c9390372 0x19741f985810826 0x14240c08caf0cb6 0x14940dc88fd0d22) (w 0x104e433893b0b2e 0x24dc32d85750799 0x149c030805d196e 0x183420985870426)) (q (w 0x23f41a186910476 0xaec0fa886711ce 0x8a433283750566 0x23f428487bc80bb) (w 0x174467893f04f6 0x1760fe886711ce 0x14241a186910fb9 0x309c4f041f58302))) (q (q (w 0x7d416d82bf0166 0x183c10688fd053a 0x324c4d142139276 0x196c2bd893d0827) (w 0x223c0fa82db1432 0x24ec10386910426 0x84e47e81810a12 0x16064a08a191409)) (q (w 0x165e47e81810686 0x14944f0c1cf15d9 0x49c03e8a7a95db 0x19b4194816b0446) (w 0x1f6435a8279058a 0x1b843de87e50daa 0x24444918adf0d6e 0xd0c348888d126a)))) (q (q (q (w 0x309e16e81810a12 0x223c0ee81fd03ea 0x84c30985970c5e 0x24ec10388fd119e) (w 0x81e36d85b483bb 0x77449f827b0f79 0x7f447e88cf0a12 0x84e2ac855083bb)) (q (w 0x32ca0eec1dd10cd 0x60428483430d22 0x8b4624459791fa 0x14fc49e8a3f18f2) (w 0x16a465587e88b6b 0x1334185888e947f 0x96c12b8b0b0916 0x24f42da8cb10b86))) (q (q (w 0x19942848597147e 0x1b822dac58703fa 0x16d443348ad915a 0x183c2c385270a36) (w 0x239c02e81dd0c1a 0xe541708c2680bb 0xd0c34886b70e4a 0x233c0eec1810a12)) (q (w 0x219c30981fd11fa 0x1f7202ec05d11ce 0x32622dac5090302 0x1ef2613c6910686) (w 0x9ec0fe8c9394d2 0x23f4467805d127e 0x165c433405d91ce 0x24dc4d48c0c8b2f))))))) (q (q (q (q (q (q (w 0x168420e85ee9933 0x223c1dc85bd04ae 0x18bc316857b0af2 0x208464c865d0cc2) (w 0x24dc61382db05c6 0x29a40c084129933 0x219c64c893d0d22 0x23f446785971276)) (q (w 0x219c0fa88fc8827 0x1b6c3788c4083eb 0x60435a87e5042e 0x24d453486e10f7a) (w 0x165e1a18691111a 0x23f40fa82e105ba 0x233c49f827b10ce 0x11544d144138826))) (q (q (w 0x1ab437c8c9f04a6 0x7fc337834d0db6 0x6040ee87d90fca 0x24d44888a690d6e) (w 0x24e41a18691111a 0xb8416e860d0c26 0x233c2938c2705ca 0x219c2fa858711fa)) (q (w 0x1ffc226899483bb 0x1bc62b785f104be 0x1bc637884431329 0x1bc449e844b1329) (w 0x1bc656f89e31246 0x2862620c5591971 0x23f40ee8c270de2 0x11a20eec41310ce)))) (q (q (q (w 0x180c36e861b0eb6 0x1eec0ff81250bfe 0x1a445a087bd0efa 0x57c1ca4c278686) (w 0x1adc3be8a8b0e4a 0xb3c00b86d69933 0x7fc0928afd01ca 0x309c0c0870f0402)) (q (w 0x29a437087bd0efa 0xd0c348888d126a 0xb8416e8c2784f6 0x104c0ee893f03ea) (w 0x239c47e88cf00ba 0x10cc2a1405d90ce 0x1761bf805c83bb 0x1a7a209cc970361))) (q (q (w 0x1d436b4caf81ca 0xb74353869f01ca 0x1f942da824d0492 0x912659c3430d22) (w 0x1cc0e28cb783fa 0x24e41a682529973 0x1b6c65986f10df2 0xb7409281270b2e)) (q (w 0x85c50c82e505c2 0x1f943de85b50efa 0x233c44689351222 0x17d447e83430d22) (w 0xdc5cd42538a12 0x1741388252869b 0x23f40c088e710ce 0x309c2cb425390ce))))) (q (q (q (q (w 0x24fc0fa82e105ba 0x9c4467886704a6 0x17647388fd00ba 0x1c740fac9e30a29) (w 0xd2c09184f1064e 0x172129c68f0a12 0xdc4447405d86fe 0x15cc559459786de)) (q (w 0x1a045f88bd48db7 0x184c53e46f18b8e 0x19ec2f589411432 0x1a6c65a46f98ec2) (w 0x31407d47bd91fa 0x309e2288c7094fb 0x31c633c8bf11435 0x1744a1862b1969))) (q (q (w 0x1a6c47388450682 0x18ac64e469b91fa 0x29a4370867f0e5e 0x17ba64ec8fd0d3a) (w 0x30342dc8a77084a 0x28c42b7865d0a4e 0xb6c50c8b270c56 0x1c7c4a04cb3926e)) (q (w 0x250238fc6130c56 0x29a4309862b133e 0x2e2418e8a8a996b 0x16644c08b2e9977) (w 0x32f61a082e314d2 0x24ea65fc073196d 0x146c1fd85950b1a 0x1a743ee493b8b4e)))) (q (q (q (w 0x23f419d8cc194d2 0x33162df85269987 0x19743b08577181a 0x28643158a31164e) (w 0x165c49b8cc305b6 0x7a43274cc389fa 0xfc435b86a70f9a 0xcf419f81270d3e)) (q (w 0x1a5c65d80e501be 0x1a7c03d8922998f 0x193c0b481e90d4e 0x1adc37087cd1362) (w 0x223449a891107e2 0x37c0728cc70d2e 0x24d44888a691976 0xcf419f8697111a))) (q (q (w 0x18ac4a08a19193a 0x23f4467867f0c26 0x239c66184fd10ce 0x19ea65dc05d1286) (w 0x2ecc38f860d1276 0x1b343cc898902ce 0x1c7e53487250e52 0x309419d8cb50cfd)) (q (w 0xb8c187869d0e3e 0x219c4a188cf1042 0x23f465d84fd00ba 0x261238fc05d1286) (w 0xd043ccca690d3a 0x91c473884511fa 0x32cc3ee493b8e3e 0x261647e869d14d2)))))) (q (q (q (q (q (w 0x24f43de8c41164d 0x8dc1b982b3130a 0xd0464e867b0b4e 0x1744a1884511fa) (w 0x262c37c47bd91ce 0x19d450c893d072a 0x1a743de862b0d36 0x211447e8341193a)) (q (w 0x24ec473805d1286 0x1cb233ac8670e3e 0x132432e41f583ea 0x7d41ca82db1432) (w 0x24dc534869d1436 0x7d627388fd0682 0x7d4309862b0b01 0xd0402e89430cea))) (q (q (w 0x23f4473871f108a 0x7d465e882083eb 0x233c473871f108a 0x23f20fac86711fa) (w 0x18a22c0c2470f32 0x1b943534629890a 0x1ffc22b847a8ceb 0x223c12d8259127a)) (q (w 0x18e434085a70466 0x1a741f8894117d6 0x4f4467894314d2 0x160447e833b048e) (w 0x11ee5af860088af 0x2ecc32e84211819 0x32643be82db1432 0x24fc13d88fd126e)))) (q (q (q (w 0x23f433d869d119e 0x1df43dd847a8b03 0x1604309869d1682 0x24fc13d886711fa) (w 0x250c53488e7119e 0xb84615447b80ba 0x1141228afd038a 0x37c07281fd00e6)) (q (w 0x47c5c48b5502d2 0x17fc300846309be 0x1b843dd86d50e1e 0x24fc13d8b411366) (w 0xcf433f86130d3a 0x115c23d833b067e 0x250c46788e714d2 0x7d443388fd00ba))) (q (q (w 0x24fc13d8c8c8b03 0x1a6e47e8341119e 0x23f42c088450d3a 0xc9a2c0c8e703ea) (w 0x115c42286e58246 0x23f41cb87250e2e 0x23f434e824710ce 0x286464c445784e2)) (q (w 0x9c447e88cf11ce 0x182c2bb8cc48df3 0x2bdc05f8b27181a 0xdbc2cb82930626) (w 0x1be431587610cfe 0x250c49b8a6908f6 0x11ee02e858110ce 0x5a44de8cb90645))))) (q (q (q (q (w 0x1c9436687050e2e 0x250450c83950d0e 0xc8e09188fd119e 0x1d8433f823715a5) (w 0x211434d83230c56 0x9c4433894308f6 0x239c02e858108ae 0xf4a191c8fd0d3a)) (q (w 0x55c0ad86850326 0x2ec05881bd0562 0x115e14d82950012 0x56c0c9823907a5) (w 0x2405d80b102ae 0x1a04303829917ba 0xd0442284570cfe 0x239c2c083230676))) (q (q (w 0x56e47e805d1286 0x9c413d81f5127d 0x2a2a0fac8cf11ce 0xc3c1718a030d3a) (w 0x23f4467815b1042 0x29d20adc1f510ce 0x10434f42998246 0x2c840b480df01ca)) (q (w 0x50411086a70246 0xc9c38e86c90daa 0xe5c1ca82e105ba 0x233c44689351222) (w 0x1a7409184e711fa 0x23f427e88450532 0x23f460b8a6910ce 0x250c47381f502b6)))) (q (q (q (w 0x23f4433818100ba 0x1763098a768083 0x19620a0c62b0cfd 0x29745f8815b8ce6) (w 0xdfc02041f58af2 0xf7c2b64041916a 0xee2110c5450a92 0xa662f78a5d0856)) (q (w 0x1a9c191c1251959 0x115e06f8cae87a7 0x180a23dc5210a89 0x147c2b6c5ff0c52) (w 0x1a9c35687030f92 0xcb6292832c8b03 0x6c428f86190bfd 0x121455145978f0a))) (q (q (w 0x18a605f82928c0f 0x219a343c5b90bdd 0x124c14c469b861e 0x16d634e85b48533) (w 0x17bc2f885c9168d 0xa9622d82a48b93 0x112421d45c98b92 0x1d2439e8403077e)) (q (w 0x1041c288b4877f 0x1b2653487e48877 0x1be615b82b30cf9 0x2f52381c76d06a9) (w 0x28ac593814107e6 0x1ef601b81188e3f 0x16da3f2c45d155d 0x10542db47ff97b2))))))))) (q (q (q (q (q (q (q (q (w 0x15c422e85f0882b 0x211622d83549043 0xe5c433cc910e49 0x223e3cb8220911b) (w 0x27fa147c28f0e41 0x1b42f542fb85f6 0x1c86172883a80db 0x24c2467c0790ded)) (q (w 0x1b0c09548e780f2 0x118c43d412b8d4a 0x1f1c2bd88d88d4b 0x205640a87f48d87) (w 0x24d61ce83a10955 0x1d3249bc24d0731 0x1a9a49dc0e91656 0x1f4095494185ba))) (q (q (w 0x15fc330494380f6 0x8bc63c49858772 0x11245294a03846e 0xfcc2664a19877a) (w 0x294e32e865b0926 0xbce54382f3102d 0x29d65438abd1035 0x128418780dd1021)) (q (w 0x2a8e0058c88950f 0x2abe31c830b0cb9 0x2af6132826b0f95 0x1792528ca5112a1) (w 0xb943fa45e592a2 0x102c2d04ad39016 0x1e8634f87a095fb 0x2cae27784eb0e79)))) (q (q (q (w 0x19325a3c69d11f9 0x1f725ecc5350a62 0x1f7643a885d05ca 0x14da5f5c56f0cc1) (w 0x1a40ac4c178616 0x322601a80909883 0x327a646c4430135 0xac43e54c99945e)) (q (w 0x32b601380fa993b 0x552620c3711881 0x44a657c4f70196 0x139c5e24cb38192) (w 0x32e62b985f0996b 0x32ee2e0837118b1 0x32f61ce839f0a1d 0x24a3dac3e10f69))) (q (q (w 0x9ec3be4cc380ce 0x331e01a8112998b 0x3326185862f0cb9 0x332e34e82e50ca5) (w 0x3336249849b0229 0x1aa2667c3c50a91 0x1c844294cd1808a 0x233417289308e43)) (q (w 0x1f1c1728be299a7 0xc4c2bb865a99ab 0x180c054812899af 0x1c006875699b3) (w 0x62c4214cdb8016 0x1a740c58b7699bb 0x252c48d89f896ef 0x8d40aa49f99136))))) (q (q (q (q (w 0x2f3c3e7423586ea 0x3386189853699bf 0xbe206bc0d71309 0x118c2714985944a) (w 0x1196232873289c7 0x1f3a512c177107d 0x89c5514ce38b8a 0x339e1b5864099cb)) (q (w 0x33a60bb817f0fd9 0x1fba35dc6bb10ed 0x2c825d4cce91752 0x5ec40d4ce982ee) (w 0x63c4084ceb8302 0xdbc622418f8302 0x5ec0bb880e99db 0x20440c2883299df))) (q (q (w 0x253466d4cef99de 0x230c1168c0099b7 0x9841368cda99e3 0x65c130839a99e7) (w 0x33de1b285e499eb 0x134267cc7cb1461 0x6f467344d1890e 0x33ee2dc821099cf)) (q (w 0x17ba67ac36919e9 0xecc2694cfd8842 0x33fe29c854e89a7 0x307e0058007183d) (w 0xdda680c19702ad 0x1ea45a886b70cce 0x21c21bbc44b0ab6 0x114c2684bcb9796)))) (q (q (q (w 0x2c143d487cd08a2 0x1be2ad86b700de 0xecc2028b910f15 0x86010803a88a3) (w 0xfa201dc239085d 0x67c63f42398a72 0x10be1608a8687d3 0x323a268c26719e5)) (q (w 0x14246744a878a16 0x323e1318ce698ff 0x2cda2d7c68d0b5d 0x1a4c6394b378a0e) (w 0x295e5d68a5698e7 0x12c216bc3b105ad 0x6f432044b18a62 0x80e0d082028c83))) (q (q (w 0x2de2618c1a11861 0x14cc1034b798a1a 0x1ffe29987fe840f 0x94a284c5090e69) (w 0x68c53c425382ee 0x17260df85c88e6b 0x1bc23a7c68f0e9d 0x143409046f1837e)) (q (w 0x1b65d6806c8243 0xb5a286c695166d 0x1a5c1f842d787da 0x29e63468b3e87e3) (w 0x172214ccbad0531 0x62c3a745c984ca 0x1bc61b886f08e9f 0xefa228c76d08a1)))))) (q (q (q (q (q (w 0x142c3e143bf8a0e 0x142e2268a868a0f 0x21b2116c22d1545 0xd941cd47c39782) (w 0x2cfe11b8bd6966f 0x1ebe63987af132d 0x136a5e0c3bb172d 0xd2c3724c7388ee)) (q (w 0x33a6133839a99cf 0x2a1a679c1a917ad 0x63c4304d038896 0x52c04a4ceb99d6) (w 0x313c47d414b8132 0x341e0c088709a0b 0x2d8e44b891916c5 0x44a684c44b11f5))) (q (q (w 0x2182685c0c50326 0xd40054a25944a 0x2c961068b249a1b 0x4a687c19302a5) (w 0x6044194013870a 0x28965128d118316 0x2192689c1810e45 0x137a68ac8fb0302)) (q (w 0x6044364d1789fa 0x344c4434d199206 0x45c54181129a27 0x6c400a8cd09507) (w 0x346e19f86ac99a3 0x24da68ec18110e9 0x8a4320493785e2 0x2dc268fccfb152e)))) (q (q (q (w 0x1c943d84b718b7a 0x8a467d46b78d6e 0xac459d47b1952e 0x15f401c83f89677) (w 0xa0e10b82828073 0x1421fcc2f101a9 0xacc1b94051833a 0x2ec05e8610833b)) (q (w 0x33ee2498b2c817b 0xee2690c1811889 0x6044804d238916 0x119c2324d2590d6) (w 0x349e20384da88cb 0x34a61d984210f15 0x34ae29c853b0bd1 0x2b2a50accff1429))) (q (q (w 0x102c26d4cff9a4e 0x2d46014d279596 0x47c5544c038012 0x10be217869a9a5b) (w 0x155234dc5a916c5 0x11cc5654b638052 0x6cc6794d2f8766 0x8c403841b3835a)) (q (w 0x27f2118c0930132 0x2b743064cf39836 0x2fea56ec65d15ee 0x7b42274d318ade) (w 0x7b65e8856f0aa2 0x231a227c0b30199 0x1ac646f88d90d62 0x12e2699ca751191))))) (q (q (q (q (w 0x25ba69ac02b004e 0x1fb269bc68b0d1a 0x20323f6c17d02ea 0x6044824d3980f2) (w 0x23ec0c887fc9a77 0x34ee69d886e8ffb 0x20fc40d817110c1 0x34f60bc880e82e3)) (q (w 0x29a461280d91305 0x34fe31785c29307 0x1c2a582ca691609 0x1c26534844d0e12) (w 0x1bd23eac4250fa9 0x2dc3d946f58af6 0x19642a5860a8f67 0x34f60ba8d3c9a83))) (q (q (w 0x26a2a4c2c30a91 0xf444dc4d43806a 0x208612f88209a8b 0x351e06280ed0229) (w 0x1a9a6a4c5b917e1 0x6e41b94d4b85da 0x353e0408d129a9b 0x354634c869d120d)) (q (w 0x241a66eccdd11f5 0x60c41949b5936a 0x5c60b88d3d1022 0x60e132826b1105) (w 0x34f61ea81d70aad 0x54a67dc48d19f5 0x61c3f74d53820e 0x62c42741879066)))) (q (q (q (w 0x35562dc8c668fdf 0x14dc67c4d579452 0x35662bd85e899f3 0xf8a0c3c7ed030d) (w 0x29a40b343e394d2 0x5ae534816a82cf 0x1462252ca690949 0x29a428a451994d2)) (q (w 0x5a653481688a2b 0x145a0b6ca6902d9 0x29a4289451794d2 0x12a653484a88a27) (w 0x129a255ca690955 0x29a421e44a794d2 0x10fe534843e887b 0x1b5a220ca690881))) (q (q (w 0x29a458446d794d2 0x2c065348b008fdb 0x2c82581ca691605 0x29a45454b0994d2) (w 0x2c365348b0c9517 0x1b824cfca69133d 0x29a44fd46e194d2 0x2c865348b4093f7)) (q (w 0x1a224d9ca691365 0x29a45aa468994d2 0x26de53489b69683 0x1ba25aaca691711) (w 0x29a44ed46e994d2 0x76534801c93b7 0x15024d1ca691345 0x29a4145454194d2))))))) (q (q (q (q (q (q (w 0xf2653483c88517 0xa2250eca691439 0x29a4359428994d2 0x1ea653487a88d67) (w 0x1f6a3f1ca690fc5 0x29a43be47db94d2 0x166653485988efb 0xc221f8ca6907e1)) (q (w 0x29a43f4430994d2 0x28fe5348a3e8fd3 0x1f7253cca6914f1 0x29a43a747dd94d2) (w 0x22b653488ac8e9f 0x2dda49aca691269 0x29a46624b7794d2 0x1be534806e9713))) (q (q (w 0xdda653ca69194d 0x29a4522437794d2 0x32965348ca4948b 0x4a5a1ca691685) (w 0x29a45d2401394d2 0x2a665348a98974b 0x10d235bca690d6d 0x31e4658856f0b8e)) (q (w 0xb4e50482d2886b 0x2172534c7690951 0x2702217c30f085e 0x277416942d185a2) (w 0x53c2204cc58c56 0x2834255414f878a 0x21b45bc88d49ab7 0x1e40b549399272)))) (q (q (q (w 0x35761bf832e96f3 0x145a5e0cbc1087d 0xadc61649999332 0x5526afc5c317d6) (w 0x26040b44d6180ce 0x9f2603c123180e 0x9f6330865d0af2 0x358e1dc863b0bc9)) (q (w 0x5a26b2c41d08bd 0x6044394d678246 0x35ae12f88089ad3 0x1cce24180a90e65) (w 0x17c22c8cbb50b21 0xc041d34d6d8af2 0x170a0e8c1d10ae6 0x28dc28b43018c6e))) (q (q (w 0x1f3c1198b14874f 0x28de2de8c788467 0x34c081809f02cd 0x26cc4f18512813f) (w 0x2ab42f241038d2a 0x2ab61b48365028e 0x24467a82670bc9 0x41e08281070192)) (q (w 0x4746b7c3070bc9 0x5744bf826104ce 0x254408380930122 0x15543d7895e9ae3) (w 0x125431f8bdf0b4e 0x4d414d82bf0c26 0x2aec08e89730eca 0x99c4b685e5060e))))) (q (q (q (q (w 0x1a4556824704da 0x21440a1814900d6 0x1d961868d6e8293 0x35c403481490736) (w 0xb4011802f155a 0x4cc3a1802701de 0x20244168909016a 0x2d6c26540ef90a2)) (q (w 0x26408e8c0d07da 0x8e4a8802301e2 0x8c0a4c6e30e85 0x19c1cd814d02a2) (w 0x8e034876500d6 0xafc05b837b0535 0x340424984fd0c7e 0xd9455d89ff06fa))) (q (q (w 0x99c04785e50192 0x1a403587650046 0x99c644402390a2 0x54c1b483650bca) (w 0x8e4288023020e 0x41e0aa897f0239 0x2b40678c830e85 0x9c4a8809b020e)) (q (w 0x13c0a881488537 0xd942f280350536 0x5263b280270736 0x99c2f280c91569) (w 0x33d2045c1490116 0x22c03483691aa6 0x202442880ef0046 0x5ec0bf8177105a)))) (q (q (q (w 0x35a4484816f10e6 0x22e22181028047 0x139c08689730136 0x33d40ac81530622) (w 0x3be130806906d2 0x26c1f689ad15b1 0x179413380350236 0x1d944a880cb0192)) (q (w 0xd467b414981de 0x1d940a4811302a6 0x33a42f2414981de 0xa6e3b280c9029a) (w 0xd40478b370bc9 0x1d940a4829b0226 0x5dc404885101de 0x24240b7887302fe))) (q (q (w 0x44a077c0231ad2 0x51c0a1839b011e 0x1d0c04188c0811f 0x434062809100ae) (w 0x4544bf809a8293 0x25440ae834d0537 0x1a41b48cf50292 0x331c2f2414984c2)) (q (w 0xafe3b28365028a 0x324089834d02b9 0xafc1cd82670bca 0x21440a48765011e) (w 0x25440bf81771012 0x8c6b4890902de 0x21ca011c87301de 0x8e011882d02f6)))))) (q (q (q (q (q (w 0x5b4047c9b10dc1 0x52621385a081df 0x26a15fca1f1641 0x43e0358155021e) (w 0xaf432184c90199 0xd3650b8440857b 0x211231fcd5b02d9 0x9ec49d474388ba)) (q (w 0x1ebe159867e8ecb 0x21d2422c6390cba 0x1e842db49ff82c6 0x1d4c4d881688f43) (w 0x285e34e8c448ea7 0x2ab60e081bb037e 0x241255ac69d1205 0x1d944644abb8d3a))) (q (q (w 0x285a3b2c69d1212 0x2cde5738b9f0566 0x285a641c69d1191 0x2b9c3408aa7173e) (w 0x331e13d88f09913 0x27a2674c69d1211 0x23ea67bc9a102d2 0x7fc3d04d018d3a)) (q (w 0xfcc32d47a18402 0x182c17f80bf05a2 0x27aa168c62b1462 0x26844f487650246) (w 0x19fc27e832f04be 0x2e8c59b82fd168e 0x171416d81f3142e 0x17a42f8865b0b8e)))) (q (q (q (w 0x2ab418c852705a2 0x1d965738a431aa2 0x27ae50d830515d1 0x13045a586730ec9) (w 0xeb41d783f31872 0x2b9c29382d113d6 0xc645568d511486 0x22dc50d830485a3)) (q (w 0x290c57382d10e72 0x2d2a168caad1aa2 0x27c23b2c62b0ce6 0xcba168c2d11876) (w 0xee41f38555047a 0x7cc59b867f0926 0x2fec291862b164e 0x1f3c4e885c51746))) (q (q (w 0x2b9c168856f162a 0xb465568d511486 0x136a4f5c49315a1 0x22dc5654ad188c6) (w 0x2b9c152845b0916 0x2ab4168897f1aa2 0x1f044d88cf695d3 0x47c309851d0bfa)) (q (w 0x2b6433d8abb08c6 0x2f3c556876d09b6 0xb4c6748461084e 0x290c5738d5118da) (w 0x96c1ae8a1685a7 0x35445218ae704ae 0x17ac32a8be486bb 0x2ba4230842706ba))))) (q (q (q (q (w 0xb444bf83ed065e 0x2b9c5218d51155a 0x89410e832885a3 0x19561798d3286bb) (w 0x196256cc27b059d 0x1be43314ae986f2 0x2cde1688ae71916 0x2ad4309851d0f39)) (q (w 0xebc23f8be90cb2 0x148c6748abb0b4e 0xfec52182d11472 0x16e42e2840d0012) (w 0x304c340479d95ce 0x10f25fdcae709f2 0xfec08f87538ea6 0x1fe2609c4db1762))) (q (q (w 0x1ebc13e4cf78d3a 0x303c1dc8a17091e 0x17bc2bc857b0b8e 0x97c5208aad0be2) (w 0x27a4197807919ee 0x2b9c6a882d11486 0xa9431b8b4c8f5f 0x33dc55687af0e86)) (q (w 0x354452189e900f2 0x35b23d7cae705a2 0x1ebc27a8a1b054a 0x1e41978cf704be) (w 0x35445738aad13d2 0x56c61c47af9486 0x13e427a83b90af2 0x290c1688d51155a)))) (q (q (q (w 0x2cdc50b415b95ce 0x35442f3825b04ae 0x15e42f545e79486 0xcba59bca431aa2) (w 0x19643398b370bce 0x2ab41dc857902b6 0x354416884f909ea 0x35220adcae71486)) (q (w 0xbf45a58a1716ca 0xeb41d78579198a 0x290c37a815b15ce 0xee22f3cd5105a2) (w 0x285c31b85c717f6 0x56c50482fd0cb2 0xb4452186f515ce 0x1d0c16946739aa2))) (q (q (w 0x15bc2f18ab50a52 0x179c60982ff0ce6 0x28243d78a431aa2 0x110c4f48ae702b6) (w 0x170c3158aaa8bc7 0xfec55a8b3d09b6 0x1b4c4f3843d150e 0x110c2f18c830dee)) (q (w 0x1ebc5218d5105a2 0x12844f4815b15ce 0x27442e287648bc7 0x170c180856f0f9e) (w 0x12ac5dd84408ecb 0x1b443698a0b13ce 0x143a555c6f701d2 0x136c5d883fb023e)))))))) (q (q (q (q (q (q (q (w 0x1c0e2dc8702955b 0x13844d8811f02d1 0x53c2a183fb0f1e 0x14a43818abb0a3a) (w 0x156455682ff19d2 0x2aac64185e70ce6 0x178c3b28ab5078a 0x290c6a882d10942)) (q (w 0x2b9c0ad8a090f5e 0xb4c644414f93d2 0x2a9c50b822f1482 0xee429485c50d02) (w 0xde455a846d05fe 0x28243d786730ade 0x354416886f502b6 0x2cda169cae71486))) (q (q (w 0x285c2e38681045e 0x1bd4169857905fa 0x2b9c5218d5105a2 0xb4e0a78b4702b6) (w 0x13841dd83fb0881 0x5a4068811f0972 0x1efc4d889e702d6 0x2bdc50b45e38f82)) (q (w 0x179e1688ae7175e 0x2ad428e89d71575 0x9ec4f8838305aa 0x2b9c2fe86010a36) (w 0x19ce5218d5105a2 0x19fc32e82b30bcd 0x2aea2f3c2d115ce 0x285c55a878d0a3a)))) (q (q (q (w 0x2b9c1c1836105aa 0x146c5218d5105a2 0x1fb458d860085ab 0x118c5528c608ecb) (w 0xb5450b85fd0626 0x1d9413d89f106c2 0x178c1698c8305b6 0x184c16887af13d2)) (q (w 0x179c3158ce90c72 0x2b9c0ad814f168e 0x307455d42d59486 0x2ad4294870308c6) (w 0x19845f5857906f2 0x27a42f18a091aa2 0x33a430982d10f5e 0x53c5a385e70c56))) (q (q (w 0x1d965218ae702b6 0xee4231879d0ce5 0xb5434085c5181e 0x18ac67487650cae) (w 0x178c2f386130c6e 0x53c5a382d31906 0x1ebc5218d5105a2 0x27a4573815b1412)) (q (w 0xb4e2e385b0829f 0x47408d802d14f9 0xc4c01a89d303f6 0x7ee2bd86f504d6) (w 0x7ec50b8c8b1175 0x268451282d319d6 0x3544168814f02de 0x53e0ad8ae71486))))) (q (q (q (q (w 0x28e45b5878d0a45 0x53c680415b8af6 0x31e412b88b2829f 0x18e40ad888b0b8e) (w 0x32443b9415b8b86 0xb464f7832883f7 0xae40da8475093d 0xb561c288b28573)) (q (w 0x11d62ff8a6513f5 0x34425184b71245 0xb6c2a18a8b0776 0x2b0432c865d0ab2) (w 0x180c309846313f6 0x2994494827b0bfe 0x56c16a88cd13f6 0x2ac40fd44b7829e))) (q (q (w 0x198c35982db0886 0x139c50d857919ba 0x16c647d8927029e 0x30e466e84430d65) (w 0xe0c45945e389fa 0x12de49784b711ca 0x2fc0f183610525 0x182c3068aaf163e)) (q (w 0xb54515862b15ba 0x24bc28e84b683c7 0x24a42c3852703c6 0x13f42d841e382b6) (w 0xb560f1892b14ee 0x139c20f85e30771 0x223225bc927029e 0x2acc15282470ffa)))) (q (q (q (w 0x8a4445857b1ab2 0x18dc25b86810676 0x2a5c2ce82d50c72 0x16e40a788fb124e) (w 0x337216ac1e31256 0xcec1ca85370416 0x316416d86f90af2 0x1e345158a390c56)) (q (w 0x24ac2dc82d50a52 0x23ec648872503c6 0x145a0adc14f02b6 0x5e44c141e389ce) (w 0x2db41f2854e8417 0x12de52f868885ab 0x12aa2d8ccd311f5 0x128c22044ab8ed2))) (q (q (w 0x2c820b6c75102da 0x2e2c37044a39852 0x20c01980988bc7 0xdec1be80408bcf) (w 0x452306cc9511fa 0x2640a18657804e 0x26a0a1c0330136 0x552331c06b08b6)) (q (w 0xacc2b54673818a 0x19662a586588ad7 0x2d2237ac79f0d11 0x1be62d4868d1922) (w 0x1d965158c0d14a5 0x17323b9c44b0a31 0x2e822e6c1bd0c72 0xb0c110478d83d2)))))) (q (q (q (q (q (w 0x1e763a889b28f1f 0x137a3d7c2e50bc5 0x22d2199c6090666 0x19c2020c0410706) (w 0x104420042bf857e 0x540ff8a7a8c13 0x2d540b48329008a 0x2c8438c89b30daa)) (q (w 0x10c00c86a88f7f 0x23523fec97b16de 0x22ce46e8693152a 0x22d634784f10d65) (w 0xf14491ca691365 0xafe1a182be9307 0x352a3f1c6150fc5 0xe5c1ca8249049a))) (q (q (w 0x136c63e84de93af 0x1f460ba87d093d3 0x3d607a80f70ead 0x164a07bc14f1641) (w 0xb9447045938dea 0x8c37b46f591ea 0x81a4f8c8db10e6 0x2d843704a178836)) (q (w 0x17fc3dd80f69487 0x29a630a85fe94a7 0x29ee0db85c714ad 0x339a53ec27b1681) (w 0x1a344d949ef93de 0x321450387e68d1b 0xe8c2c68918940f 0xb8c2da4a95873e)))) (q (q (q (w 0x236c43984c5105a 0xdfc4848343070a 0x2c544b64aa59182 0x91c28c84430896) (w 0x324439287770fc2 0x24fc074898312be 0xe1448488db154a 0x8c43988c106fe)) (q (w 0x19b4243862492bf 0x32443ec8343057e 0xd0c27e89748c4b 0x8c44688f31492) (w 0x177a552c389029e 0xcec34085a70896 0x324444689750f56 0x23cc011892f0d92))) (q (q (w 0x2a965528389029e 0x1cd435382dd16a5 0x1d3403d807d0646 0x227c4a7891d13e2) (w 0x27c646d88730046 0x247416e87fd0361 0x2a2a3fec89f129e 0xcf418e86a708ae)) (q (w 0x13841fd87fd072a 0x247408f8127024a 0x21cc011889f129e 0x26cc3a88c910e4a) (w 0x6c23fec389029e 0x1cd43548327067a 0x5a406f80e500f6 0x1b8435a89b116aa))))) (q (q (q (q (w 0x2c72555c389029e 0x24bc55587fd09ce 0x253c48e8c910eee 0x53c4398023113e) (w 0x23041c288db0712 0x23cc552824f0496 0xcfc1e981688ffb 0x26c407282dd05c2)) (q (w 0x1b8436b81fb111a 0x2faa1e9c389029e 0xb944168973181a 0x20b64a882db05c6) (w 0x115c193833d0d4d 0xc8c4a04aa582ca 0x1cd45528b551516 0xe240a786e10d6a))) (q (q (w 0x31a42d18d629283 0x198432e85290af6 0x25cc4af8ac917d6 0x53c4a882db05ca) (w 0x25d41c288db0712 0x2a9443387e6954b 0xe240a7802312ea 0x263453b48678486)) (q (w 0x31e427a839512e6 0x14a41dc833b105a 0x16842ac841d1aaa 0x35245598687152e) (w 0x8fc12188670b72 0xe240a7802312a2 0x8fe1c288db125e 0x47c559870b1ad5)))) (q (q (q (w 0x123c3278bb10ab2 0x254450d8a770c26 0x1c9436688730046 0xc044b987291312) (w 0x53c1d98ae5105a 0x14a41c288db0712 0x2f1a121c5b9152e 0xee420e841f0f9e)) (q (w 0x16e42d089510486 0x2ca2121ca970a52 0x16e45f78d490ae2 0x10744168398883f) (w 0x8c55989d1048e 0x2a4a416c389029e 0x15bc1228973048e 0x107c121882d0a9a))) (q (q (w 0x8c54b85a10a52 0xe1446d8389029e 0x14a438142438b72 0x35242dc895118f2) (w 0x184c50d8a76883f 0xe5439489890c9e 0xcec20f897305ca 0x352455985591aaa)) (q (w 0x8c4a882430476 0x236c4978389029e 0x285a11fc23f070a 0x184c336866f0446) (w 0xb944b9895f0cba 0x1f9c16d81e705ba 0x227c39287d90fc2 0xd0c1c4814f0046))))))) (q (q (q (q (q (w 0x236c11f89751922 0x25b41c4814f070a 0x8fe1978587125e 0x27c449f846d1595) (w 0x1b8438789b1125e 0x90e1d98389029e 0x85c11185910651 0x1e6c37086b5043e)) (q (w 0x2e3c25a441f9642 0x3444ba833b127e 0xb343f383951132 0x107c12181df03ce) (w 0x1c944b388730046 0x53c370870f1922 0x2502121c8db0712 0xcfc170807b00fa))) (q (q (w 0x1c941cb839907a6 0xf4e1c4814f1922 0x164609184f710a1 0x1d3406884b5127d) (w 0x90c246859102ce 0xe240a786e11362 0x21cc49788db07a6 0x24744a7889f0046)) (q (w 0x1f9c52089748487 0x2aac38581e71012 0x1b844d88c910e4a 0xf4c1238389029e) (w 0x253c44f802310e6 0x107467e448d923a 0x107c246811f09c2 0x91c1c4814f0faa)))) (q (q (q (w 0x227c011887307a6 0x90a20fc91d129e 0x9f44b9424393d6 0x12364a882db05ca) (w 0x16461c4814f0d6d 0x117418980cd00a1 0x9f431c85f10bca 0x19fc2c889730af2)) (q (w 0x25d419d8a490de2 0x11e424687e7072a 0x32443928acb1696 0x254412183b914ba) (w 0xf4c123896d083e 0x21cc460838511b6 0x24744a7889f0046 0x8fc4b38389029e))) (q (q (w 0x146479892f0ffa 0x25cc42882e50fa1 0xafc4ba81f509fa 0x2fc42d3805109ce) (w 0x91c20f82430772 0x23041c288db07a6 0x8fc4b38c910e4a 0x53c3fe896d125e)) (q (w 0x227c4a7891d0712 0x23cc439802312a2 0x8c6ae89088047 0x13e02780708047) (w 0x1464d880d102cd 0x1b8a0fac41d0e8d 0x64c63b423f816a 0x107e1d68d448487))))) (q (q (q (q (w 0x44c08b83f5158d 0x17960968152891b 0x196c31b8acd0cc1 0x1bc60cc809a8d6f) (w 0x1c0e0748d5b0ded 0x11d214cc97f0531 0x112c53c44758a3a 0x2c1433584a68e8f)) (q (w 0x522335c9fb1416 0x53c4d94149883a 0x102620485a08fab 0x28944d081311ac1) (w 0xfbc6b247fd82de 0x21b45278a5287df 0x131c18a480990e6 0x17243168a3b1962))) (q (q (w 0x6a218ac1b7037a 0x27bc584482d8176 0xe54328890a90a3 0x1b4436689890e4a) (w 0x11d448446d1829e 0x11d60a789051206 0x1222433c4f91495 0x17c2439c3af0c6e)) (q (w 0x1194252489f84be 0x48403d807d086e 0x11b45d841219656 0x15ec2f848db875e) (w 0x8b629d822c91e7 0xe6a484cd171449 0x1fe248ec267061a 0x61c41f886102e6)))) (q (q (q (w 0x182e315860a830f 0x33aa0adc26302b5 0x66448e492f81fa 0x24fe3478a44923b) (w 0x7423f3c6910fcd 0x125c15e41d184d6 0x125e1db8872857b 0x34a23b9c6990ee5)) (q (w 0x1a5c49b48738856 0xa665d682988d2f 0x173a1dbc3b711b5 0x34ac2c145cf9a56) (w 0x24de5148c6691b7 0x300a228c10908a1 0x5fc384494f8172 0xf8e34a83e28e13))) (q (q (w 0x2e9a4a8c3af19f5 0x5d4603495f8342 0x1e36298878c82eb 0x281a0a1c1930285) (w 0x1a3c5a149678d22 0xe61d780388d1f 0x1cca15cc2bb0571 0x64c08747338742)) (w 0x11961d08464821f 0x2a621bbc69906ed 0x96d8d3a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(9,183),(14,103375185313601849316196424),(16,114910240563337),(17,16241868914),(28,596752388604576861978176594065),(29,138554573168781),(32,14362787926),(35,9187573052624927908041),(39,918828892453724301),(40,1950141653927059482),(41,6494024117452704669832),(46,1139543212648267893),(49,61057026490673648194666635),(54,76171514199765411257778348),(55,2596455474971368998528150913171488),(59,53199119357155448965939336),(63,193138594659002634868287946758),(67,8670987639222433071242),(69,14026743900),(70,16711983320),(71,2351232),(79,86448526531346436739768339),(87,8117414157133615882380),(94,133605830647955),(99,64383048328715367900954771),(103,121508719665298),(106,277328793864097631546246447120),(107,5132066196407472442726687203328169),(119,576477796478664718),(122,8855405529915917942896),(123,3408064),(128,111838108835827811588161620),(129,8120926288),(131,37887237359087562859652910133361606792),(132,139103993348301),(135,4462667441652123926058495919726737),(144,2096667921017951779185625882979173557740264368911100928029),(149,163425615864559321056148537350),(160,1139547611231649980),(161,534852967607865303783185719431),(164,129206643695786),(165,62871116281940435107168392),(167,1572993),(173,1139547611097399374),(177,1139547611097038878),(179,1288047087694594070),(180,1288047087694594062),(181,1288047087694561294),(182,8701861847966236941350088009269262),(184,105563586494497),(186,316932297278558078622482178062),(193,8892168412026620747834),(195,105563586428961),(196,1139543208688459806),(198,9335174031210213744855),(199,10201079841),(206,7084401006901038776476),(211,91819019944070),(212,94018043199622),(213,98416089710726),(214,124804368777350),(215,1139544862318362834),(216,14905419600110310195234),(217,9298240006262598221958),(218,99515601338502),(225,194621209362531),(229,1324087979945549830),(230,1324114368224616454),(232,8892371075658583056529),(234,127001244287006),(237,8523413684433464967302),(238,108202698242201285848326219),(241,1585388573459873824),(246,623997044324487282064853745838),(250,7564079388915934544008),(253,576496490189815840),(257,30225285546889652440727562),(258,1342130966025822218),(259,277331515939561726010775109666),(261,38688024574643932124889113),(264,8707921672960638042284),(265,127008760971369),(272,891425031574052344718489354278),(277,8892398125847945208020),(278,130304208887976),(280,515044717463179285298995609736),(281,1121528813870252205),(282,41875144472763757057525538908229812372),(284,133606300901530),(287,14765187219),(289,65289410557456870878118033),(297,562982392370028573),(305,139104932995265),(318,75264524628593670587252920),(320,11289668611578937106450),(321,2312442299146564760276648040136722),(322,139104060145757),(324,35737819283481),(325,4722884455657577693222),(326,1117024664621293736),(327,133605830877331),(329,837769598330101906),(330,1089973376620331187),(331,1089971177462849682),(332,132505983983792),(333,37887480728195765903539943364824760456),(335,1139539913106604205),(338,1085492868750647441),(340,126034796609696959604080660),(343,9187577560622870315190),(348,66498890031615083761713286),(350,9039994586538005667986),(351,4722929492202868973627),(355,1094492920508293259),(360,1292566082363932698),(361,1139543211641249949),(362,1044962122311319761),(363,1135044011537080521),(375,120960373448861),(377,1116992773347090489),(379,614054529363309102598229131288),(381,65288746582760457151651976),(382,1139547610493149365),(383,76473745663681218561597640),(384,9335174030110903435477),(385,132503232192542),(386,76473745654662473696542925),(388,66526628151328),(391,963870386016215063),(394,616567590700032046229385224337),(401,117570471193471488694116358),(406,9335174031210683621558),(407,174),(408,9187577560622870315189),(409,1103515514134028467),(410,1121523865061171353),(411,626472924366164552817562976456),(419,11585118260682304167978),(422,1544778107864006670),(423,1630361895557636173),(426,9335174027361922941128),(428,1139544861982597307),(430,1414190210337841178),(443,563016481458937935),(444,1049465171511795922),(467,1508776250087964704),(468,1121523865060548665),(469,14794739153262386675778),(474,16175112385),(475,139102651064474),(479,67797402372312751034098613982509678602),(484,576524531696156754),(485,14020088512500852293692),(486,1026931779137937562),(489,16616952421097869300463539164922773535),(491,129208119345182),(497,544999332760715296),(500,1819518574713471015),(503,131957033410763),(504,544971292731113504),(508,20106845313730116569565395107298164752),(510,134706416558269),(512,1486230763086635018),(513,1486246156249423882),(516,1062978718434410635),(521,2535548816574497813501294384840738),(522,13429788193594314154028),(527,1026938926030594183),(535,117659959230487),(538,616567288468577138173910843565),(540,129207381500043),(541,14362820694),(542,1504246261309063182),(543,1504246261309030414),(544,1504245711217672206),(547,123616834470152191827386402),(551,954879131560116373),(552,1090000317608280269),(555,117570471175457090184601610),(562,2332724718724998253256490438705158),(564,1522263958689046546),(565,127008761258150),(570,73148646198845036336513074),(573,108211921663782136115421222),(580,1139544861445783740),(582,564567458592767445992035500180),(587,139104932765884),(593,576524531696025650),(594,188022327492678),(595,188022327492630),(596,188022327394326),(597,1932092074401251350),(599,73752592532275843088703636),(600,297137347494716228791800496162),(603,3022976),(615,136354006220952),(616,869293696008462448),(617,1117012018358452376),(625,120959836307539),(642,1585335794150318160),(643,56831271426894235231592944767091621922),(644,38689020788883260604366870),(645,12322888959833657188366),(646,1585333594590093344),(647,23879015370781403396653070),(649,193522637176912),(650,193522637176864),(651,1585337443753263136),(652,193522637078560),(655,194620672491619),(656,194621209395299),(657,16242262243),(659,15705358563),(660,16242229475),(661,136355885326525),(667,124806650757288),(672,563012083009781840),(676,108202661326179745518772275),(686,1657386792527913033),(687,1247046469598402444111371694857565554346160134192789567779444947017800),(692,13282160193960348811304),(693,136904768463029),(694,921139219441970303187357696050),(704,4125806661722910743014263376384913609589063714),(705,74962293209726508034818248),(706,1117024664621220008),(712,9335043359739870642208),(713,576519582752784426),(715,549957784193497929607120731413282958934050),(716,10551803352778528759833),(721,129207784546474),(727,1657393389933232205),(728,1116998272918601785),(730,35738154893343),(731,13429788193594314162220),(737,1121530463808970968),(740,1121528812594897041),(742,9335174029561348718773),(743,9298244509318241820880),(744,1135039063399170220),(753,576496490458316832),(754,56826413324833400558870668),(755,62870636662092568835793031),(763,1040450275608019079),(765,307039356319737415769300418588),(771,2373289537630070031098943830769682),(772,1486232412488294410),(773,1139547611231699154),(774,14362001441),(786,7545373322991838050063339166851124),(787,508966138500735008),(788,950361788171845811),(792,139104530301141),(794,1121514518809747640),(798,9335156008563756302517),(799,26297162157915291007500302),(800,9335169527061702738093),(801,1117027414004367540),(802,1135041812513849524),(803,1135043461982617780),(810,1116998272919207993),(811,65287897906425678936473735),(812,9187577554025263595719),(817,72845344589573134576918664),(820,9335137998014275797193),(821,693624717197967382),(825,66496823744058005826723980),(826,10884029392041627942946),(827,1035946125889290383),(835,1139543212648169648),(836,3473536),(838,28723617905),(839,8388870173),(843,11806461178465904492561),(845,579393721486876025016562384936),(847,14351864145614343323654),(848,13208413748962376736809),(849,14499438098204019736582),(850,1540347076876361759),(851,14315123789751604543522),(852,14942159955973048975366),(853,15089733908562725388294),(854,15089887040847405711394),(855,3449143),(856,41875550106098430973608688668591390752),(857,70374918848544),(858,3547451),(859,76473745614134474224230584),(861,138548935098401),(862,3481873),(863,1139544862318485692),(864,3547417),(865,75264229273503114548084790),(867,3318043),(868,562985691509030944),(869,3547421),(870,3383583),(872,86749578007165107379306528),(874,3514655),(875,576478346570022926),(876,14499591230488700059682),(877,9335137998015349260457),(878,14794739135668052885538),(879,14499591248083033849922),(880,3539072),(881,120956615057555),(882,11584825526706189361181),(884,1504253408134668358),(886,3350823),(887,1139539913106366621),(888,62871263855890825760309384),(890,9150449853946866901047),(891,10551929453568162258958),(892,563013732679901244),(893,3186995),(896,3350835),(897,26297162157928485549760526),(898,3383607),(900,4722780857468153184273),(901,10551893412126692425745),(903,3547447),(904,2028399433919380983149711151349784),(907,3383611),(908,3416379),(909,297137346941367964621597106216),(911,76473745663674069051441309),(912,9150404801458388541468),(913,80273610948638),(919,3547457),(920,3187015),(921,2028471242300489109506482273075206),(922,2028404386284037923462673126735878),(923,3285329),(924,1139543212648243401),(925,14942313105852063088706),(926,15052993570294320398402),(927,3318099),(928,3318109),(929,76473745654671270527770769),(930,3187019),(931,563012083009577008),(933,12322934004626561294410),(934,10551929453568162258970),(935,68723839270941),(936,3514703),(937,24181431311140196295327758),(939,1080944184179867760),(940,3187027),(942,702641815480746012),(944,1139547611231781084),(946,5132066197616877877689982276698296),(947,13577366650333239771215),(948,3514711),(950,132506923581645),(952,1116972981198831736),(953,193521630437408),(954,11806479192865622130736),(956,9664208929),(958,576493741612089370),(959,576504185093308433),(961,576508585757302815),(964,3383655),(965,1089992070465749194),(966,277330306866150144393750085666),(967,59822521210098784730594229708680224808),(972,35738154827808),(973,3416427),(974,2744448),(975,3481963),(976,168798665395774055638519414805783537401862),(977,1085494518957547718),(980,66528239034471),(983,4722911454162711928864),(984,76473450479738993235148974),(985,102266997989527),(986,2434178864865653283477311055216692),(988,3383667),(989,3416435),(990,65289410679054060817121425),(991,11693206324639258850398830625206598190873434079250),(993,126449676247070),(995,819754099772031030),(997,1026919683100868776),(999,1121528814205984976),(1000,96718788228419618752159773),(1002,3506368),(1003,2454431560583041301546289728946210),(1005,563016481593065532),(1006,74960116007446329566691358),(1007,9335146994218279608473),(1008,11806479192865622065184),(1009,4722929499351238410332),(1010,1085497268072161425),(1011,11806479192865622130720),(1012,28455182449),(1013,1139544311152943261),(1014,16926990841650492131688462),(1015,1080949679992610849),(1017,2535600817311215543840439949131810),(1022,8117432186374928293921),(1023,307042983687456028022492430370),(1028,73148646198845036336398366),(1034,100065222467638),(1040,1085494517279613073),(1046,806238351946498182),(1051,133605831188693),(1052,116009685147786),(1058,1139547609688113333),(1064,37781108803955435071840278),(1068,133605831123122),(1069,1139539913106628796),(1075,1139547061408899277),(1081,133056813514957),(1084,1121529913046376658),(1085,1540278906819895327),(1087,819735405792378934),(1089,837768498281513018),(1091,864771402066083904),(1093,98967590600782),(1094,576496490458251296),(1095,1010267275345448851108805279782),(1097,7822338331537795268742),(1100,11437373169657520111647),(1102,9298244509318241714380),(1103,1085495067505189009),(1104,1581110),(1106,9335151511563212128460),(1108,1135006073687965820),(1110,576493741612023834),(1113,113648177664763679797084214),(1114,68724845707293),(1115,9335137998015148269772),(1116,1135007172125237302),(1117,1139544860908757149),(1118,1085495067505270953),(1119,100059920646177),(1121,1094503917571096746),(1122,2535600816102142132265419658395682),(1127,86441406191729420733243409),(1133,9150670557827942711496),(1139,1116958680366063631),(1145,1121528812326486185),(1156,1139526167331815457),(1166,869298093518168209),(1169,70374583222294),(1175,12885172249),(1178,188022327369750),(1179,139104060244156),(1180,569517102317698549896393785358),(1181,26296202859679909463449626),(1183,193522435358749),(1184,9135121246392914320891094153031535434934031302662),(1185,1602473784304346536324238242103311),(1188,1053941280395296874),(1191,1053963272775196819),(1192,126458670014677),(1196,1135043461781430389),(1199,32040223802813787805122570),(1203,309519768837001462063827255318),(1206,544997681681334304),(1212,1504246261309063238),(1213,1504264403250921542),(1214,196819561537571),(1215,125359158403281),(1216,2629919),(1217,576517382991372310),(1218,2434136759790973803798492227059736),(1219,136354006221005),(1220,3449209),(1221,3088705),(1223,1094503917638443206),(1224,1026940026482163865),(1225,851282596369686674),(1226,193519415730207),(1227,1693419988130340967),(1228,1292603467974180896),(1229,1135043461982617785),(1230,1094500068206264470),(1231,70376865300536),(1232,12886081569),(1233,8590589984),(1234,131951059673118),(1235,3481959),(1236,132506923409578),(1237,123615100291544634567647238),(1238,1026940026280878283),(1239,1094503917571219657),(1240,3547423),(1241,3506304),(1242,8855301932278463569979),(1243,12619095225769386475590),(1244,8412683683694915035271),(1245,131953609809974),(1246,11437526296992653131814),(1247,8296213655892576140887563882840074),(1248,837771247731761298),(1249,14020088512500382261301),(1250,118211527385238),(1251,1288059732078305294),(1252,1117027414004408500),(1253,7121262966551994310710),(1254,2629947),(1255,37781330205429911647502367),(1256,1139543212648366288),(1257,1121523864993988761),(1258,1139547611231568050),(1259,64474048483590812123112580156039102481),(1260,851266649557827642),(1261,4612172451171568713757),(1262,1121530463808848073),(1263,72846340947973834312122568),(1264,1121523315976298665),(1265,3514721),(1266,2892097),(1267,3481935),(1268,990907379225952402),(1270,13355924648406880313355),(1273,1080966175620202523),(1274,86322065752122),(1275,1134987379708313724),(1276,594245071879327059109264850984),(1277,3440768),(1278,133605160050886),(1279,1139543208419590174),(1280,133605428011155),(1281,1121528813870096557),(1282,4464634519132641361952),(1284,16980418780),(1285,3449175),(1286,2810143),(1287,3383639),(1288,2547999),(1289,963870386218524806),(1290,9150666051479267909830),(1291,277331515939638287204440408098),(1292,4722758339472834953238),(1293,139103523545288),(1294,544999333566218272),(1295,3416445),(1296,75263602133733207933354120),(1297,1121530462063755417),(1298,12886179873),(1299,14315123807345938333762),(1300,16980418748),(1301,1139547611231617208),(1302,16309330098),(1303,123617277192009961460531234),(1304,1139547611231699122),(1305,1094504467595583658),(1306,3383631),(1307,9187564045425672847533),(1308,1139547611231748312),(1309,9187573055923462799573),(1310,118211795427475),(1311,563012083009732650),(1312,1139543210634641553),(1313,576490992228941846),(1315,1134992872366907451),(1318,1053905541636317214),(1320,15369650290),(1322,132505111175335),(1323,9150670557827942449320),(1324,1035930179346415643),(1325,16711983288),(1327,3481969),(1328,1121523315305160857),(1329,13557252179),(1330,3449203),(1331,66498373085891165921099818),(1332,13651153631026661310514),(1333,7084382987553988771984),(1334,1026938926702100680),(1335,3039543),(1336,65289669010057027776749704),(1337,1135037413930401964),(1338,1116998270905163831),(1339,1139544862318485724),(1340,563012083009585200),(1341,9335169526511208628397),(1342,4722884429266077171738),(1343,13872528070710057934904),(1344,1135043453391888414),(1345,455612715245090992391564951686),(1346,9150639008432972570679),(1347,12322888959833724805134),(1348,133605092892873),(1349,576491542320398358),(1350,129207784136843),(1351,1085497266260017296),(1352,129207784038539),(1354,199027308986435),(1355,1139543212648317098),(1357,864757652734271518),(1358,13651108582383788974135),(1359,1139536064144818376),(1360,37783396492972694723559456),(1361,1026919682631098536),(1363,139104060407989),(1364,11585073225236054728730),(1367,1139547609419391129),(1368,132506722107441),(1369,1139543212648366256),(1371,108208048433055081740124230),(1372,14020088508102268911676),(1374,8892357563211104788625),(1375,133605092835482),(1376,3449191),(1377,7084252354570109820987),(1378,118211594215559),(1380,9298280542513911234761),(1381,128657626120396),(1383,1139547609419415733),(1384,14765604947),(1385,9150404794861318774800),(1386,8634112159971199967296),(1387,11806479223652350337056),(1388,11437499272096353927190),(1389,136903694032953),(1391,28723126303),(1392,4722726814275510779936),(1393,9298280542513307254996),(1396,9187577553474769576146),(1397,1103510566331916492),(1398,9187573052624927580329),(1399,133605160050838),(1400,139103993176218),(1401,123616539322239865447612450),(1402,133605831123098),(1403,136905573990569),(1404,118211594494102),(1405,14094540954),(1406,129758144053387),(1407,4722726788434101485590),(1408,309504657042854804172140847118),(1409,68727597850680),(1410,8590688288),(1411,1099011915513651410),(1412,10551803340134145040406),(1413,9298244509318174679241),(1414,4722911466257004249113),(1415,7505387856700126030729720984199195),(1416,76473745668182069678473425),(1417,13356005721448725102666),(1418,1121528813870252208),(1419,114859759342597481028821024),(1420,132502963167313),(1422,1585329197416046624),(1424,3408000),(1425,76472675500278829288685715),(1426,129207784300683),(1427,1139547611231748280),(1430,1035946675981140168),(1431,1441187618913452057),(1432,1657386792527921231),(1433,9298276039463033012434),(1434,145657470096019569166547312004427082432546),(1436,1094503917571219669),(1437,139102986346675),(1438,14765605011),(1439,76171182140359338062487722),(1440,576493191252230170),(1442,1044962122311000233),(1445,8929278094948869767372),(1447,132502963200081),(1448,7584055375),(1449,11437373169657520209951),(1450,576478346570055702),(1451,8966176093294126874824),(1452,118761685926023),(1453,120960843423898),(1454,15906521293),(1455,14764630043),(1457,1044962120431689863),(1459,9335174031210750705864),(1460,13208413754460270772294),(1463,1504264403250921486),(1464,9150670557278186627245),(1465,76171292834334579537576138),(1466,129207381934285),(1467,35738087718941),(1468,10551893412126692392977),(1469,59822521210098784730603259450071048264),(1470,9298276039463032750258),(1471,118211594018951),(1472,1121530461929537689),(1473,129206710657163),(1474,9187514494833447813320),(1475,9335137998015349522633),(1476,4722884429816101527578),(1478,73450914551760238665187532),(1480,9298240006267967611082),(1481,73450582312183234219262006),(1482,968389381894381703),(1483,118761685827607),(1484,102265051635847),(1485,125359158263965),(1486,8855256877040266960950),(1487,1139543210836074669),(1489,1121521666105204940),(1490,70376328126496),(1492,10470162465),(1493,13208386729564038815782),(1494,16175112368),(1495,139104597278893),(1496,1139536064144801946),(1497,14765604891),(1498,14764564507),(1499,13651113095330338922551),(1500,5050894460773731803735194545209366),(1502,1121523315976626377),(1503,9187564043226314358984),(1504,100953275899579284265820174),(1505,136903694131257),(1506,1139543212648267957),(1507,9335169527061367455956),(1508,9150666051479267508390),(1509,16106790942),(1510,931039717589282765553613455432),(1511,114912589840528),(1512,75264524642109965081100456),(1513,1026940026146586778),(1514,1139536064882999453),(1515,9298240006267967209642),(1516,206716776947813),(1517,98416425255046),(1518,8966135548799832473746),(1519,9335169527061367455961),(1520,114852675792886373519163437),(1521,1116991675178483832),(1522,1139544862318362829),(1523,1040455773099180166),(1524,1085494518957662409),(1525,1121528813870317752),(1526,8966203116541158547657),(1527,132506990485703),(1528,132506990485680),(1529,8966153565944704819334),(1530,1085495067505336465),(1531,133605831139506),(1532,623996742166823858302160109778),(1534,133605831139509),(1535,8966135551548611543186),(1536,1094504467595583690),(1538,8892389116999019921579),(1540,1040450824424702118),(1541,1044962121573015718),(1542,1121521666105114777),(1543,1139543212782485714),(1544,1026938926634582166),(1546,1121523315238314134),(1547,9187500967539139477657),(1548,7708226811946787237148528652976173),(1549,8523422700980582056135),(1551,1026919682631073959),(1552,623997044361412295409798979800),(1553,1085496718383489169),(1554,96718788228420168440864793),(1555,18777373889420711876228171802628988962),(1557,11437499272096421175334),(1558,1135041812513841332),(1559,128107534688406),(1560,30225396254380090508771338),(1561,1040450275608436886),(1562,9335147001364501561498),(1563,1121528813870399654),(1565,187),(1566,134156727894231),(1567,819684821075894287),(1568,76472675437228434505547921),(1569,98967590600734),(1570,864790096045736000),(1571,1135037413930442924),(1572,9298244509318241452204),(1573,9150404784419448447030),(1574,1094503917571063974),(1575,8486466149785069477952),(1576,1094503917638443174),(1577,127008760971335),(1578,1139539913509036205),(1579,128656954572938),(1580,1139547611231781052),(1581,819711762869313590),(1582,8486321992267675230262),(1583,435806883542358030672054009992),(1585,133605160050823),(1586,1085466478122491934),(1588,1085496717980590253),(1589,120959836332171),(1590,14295900304),(1591,120959836577949),(1592,9335137994166387581104),(1593,133605428486346),(1594,1085466478122246174),(1596,1121528814205984944),(1597,8412710711340798935190),(1599,1288061931101593622),(1600,136903225057464),(1602,11437499272096421175318),(1603,133605092581515),(1606,6493974569610130817105),(1607,1139543762806513837),(1608,3383424),(1609,562985691509047338),(1611,14942425704639981224002),(1612,2535548816574497813508442351271970),(1613,19940793260981850140194676532354359330),(1614,1103507265045233832),(1615,15053106169082238533698),(1616,1324114368224616471),(1617,123617129618052973334986786),(1618,70376865202232),(1619,576527280341049400),(1620,252569993078367505851036745734),(1621,1914089222441812010),(1622,963870385950048399),(1623,7859033637662647066764),(1624,1121530463808970936),(1625,55617266144289887205113992),(1626,1139543212647948381),(1627,792729752825872427),(1628,1085494517749383337),(1629,9335174031210683146397),(1630,2914887322415409610766),(1631,792729752825061391),(1632,35738154893344),(1633,62870046285209169762017416),(1635,8855274888140710928435),(1636,1121529912375025817),(1637,1693419987324641335),(1638,8154420235271450837128),(1639,13208332681419566997542),(1640,16616688715104353277841031299877453839),(1642,74960116241692341310070841),(1643,1121530463137374361),(1644,7505189786293508112291037849018378),(1645,1080962878159519856),(1647,75264524664630713406521488),(1648,9187500967539676381337),(1649,9335174030110903369933),(1650,1026919682966642856),(1653,12886147105),(1654,76471642491624498616574016),(1655,10470228001),(1656,1094503917571096749),(1657,73450766964290252902662348),(1658,869295894763380881),(1660,76473745663674068514472104),(1663,128657626120331),(1665,12322934004626561294350),(1666,1035945574924869696),(1667,131948912058401),(1668,105560700231744),(1669,55616380669045303061651592),(1670,68915413320603656676008073),(1671,56825306493165181198278796),(1672,10469515297),(1673,864771402066083873),(1674,12885540897),(1675,139102315061402),(1676,126456722931745),(1677,1012665177679282912195445588002),(1678,136347495440417),(1679,626472622208528154501192302766),(1680,7084360466806669058079),(1681,1026940026213728456),(1682,15369502753),(1683,120960373588107),(1686,11585253399457786454071),(1687,133606368051413),(1688,9187564043226314383574),(1690,118761685377159),(1691,136355549028477),(1692,9297807599670978142223),(1693,128655746220065),(1694,1040455773166362759),(1695,9187573055923462799541),(1696,75264635376620353927921863),(1697,62870636635070971071570060),(1699,65289927079803932852248712),(1700,1139543212648112304),(1702,7084401006900166336668),(1703,58034896359533268515733537),(1706,9335137998015148130492),(1707,1139543212648104124),(1710,193),(1711,76171514204273961841918163),(1712,66496823744058005491163275),(1715,10551803340134145040398),(1718,1121528812326690992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2401217 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c123d0c1a10f41 0x53c1cb469d8d3a 0x1b3439289738712 0xec420f498d82d6) (w 0x107e3498ca68763 0x1f8a21ac1bd0869 0x1a4415f468b8d16 0x1a4634c8ba4857f)) (q (w 0x318a01cc45d0071 0xc1c003445d898a 0xc546234693861a 0x316218acc79162a) (w 0x2172215c67f0856 0x181425946999536 0x27ae1a48be08fc7 0x276a4f7cd3910ed))) (q (q (w 0x1ecc30749db8b52 0x27c63168d408f67 0x55a07fc0ff027d 0x1134359413f846a) (w 0x564512423582fe 0x34744854a0782de 0x292634c8874948b 0x25ba37ac6f5118d)) (q (w 0x292e46c890705ca 0x191a527c69112dd 0x8dc3b04647892a 0xb943f342378282) (w 0x29760768d0a94a7 0x302549c9911a8d 0xd4c47b40c181da 0x1292523ca47107a)))) (q (q (q (w 0x8b42d24a99878a 0x9ec4ba422d8b3a 0xca6194832b0686 0xcae46a80e910d9) (w 0x277a19acc0d0669 0xdca4bac49312fe 0x3a421d49df89fa 0x2a9668489069537)) (q (w 0x12d2163c40b058d 0x112c4784aab898a 0x23ce12d88f2955b 0x1842198c62f0661) (w 0x137c5ed80b5035a 0x11dc5ac840b096a 0x348c3074ab598e6 0x224a55dc6331676))) (q (q (w 0x1c29b800d10b2 0x1f2e55d800b0f96 0x129443d8c5b0655 0x224e25287c3094e) (w 0x145428c8449193d 0x2c5c11186a69577 0xe5c1ca81e70ce2 0x12410b895e872f)) (q (w 0x310a563c327064a 0x1292566c25504b2 0x3142f24add8776 0x20c01980768bcb) (w 0x15bc4ba8c2095cb 0x1a244f3844095cf 0x46c15a8114962f 0x13e0278098856b))))) (q (q (q (q (w 0x5b258dc62b15ed 0x9a465c416d8daa 0x2c7e58d8cf884d3 0x24c2594c25b0db5) (w 0x145f94a4f949e 0x2b262fa8ac89657 0x106620884190b19 0x2cde0f581e10a89)) (q (w 0x2d0e63c84271629 0x2c6c04682b319f1 0x2f2046c1411456 0x29d459741418a4a) (w 0x23b2159c82f1216 0x235a515c8ef0a3a 0x219c45b4a7598ba 0x2cbe1c188e09637))) (q (q (w 0x321400b80430255 0x271c0b3809f059a 0x1f4c4d886c10e1e 0x243430a893f0ca2) (w 0x53c28c844313a2 0x364497888511f2 0x1c3c6428b2e813f 0x27c55246c181b2)) (q (w 0x1f4c28c86530ab2 0x242c0a786c10f02 0x206c49786551192 0x3c4443409f865e) (w 0x1d4422046c181da 0x53c6278b168fa7 0x271e23b8b7e925f 0x1cc0b486d50fa9)))) (q (q (q (w 0xd3454c47d590c2 0x2a1a1a6c7490806 0x49c1a684450f3a 0x23241c088e11356) (w 0x221447c814f0e06 0x28d43bb8514869b 0x137c1fd84e70882 0x47c1a6846309ca)) (q (w 0x53c2c380730faa 0x240c47e88610022 0x31344e38d0511f6 0x24ba014c0290056) (w 0x20c197402b87f6 0xa601489a1069b 0x1e7602b812f110d 0xfec47d8073125d))) (q (q (w 0x1e76014879d09ca 0x23ec4d987691531 0x12843ce8463029e 0x1044543479d8a7e) (w 0x143c369840313ce 0x1d2451281231ace 0x18fc07080e70d56 0x218444288f90246)) (q (w 0x28943814403907e 0x100c47083811192 0x139423188fb1a0a 0x161c039803f00b6) (w 0x1e7429f84a110c2 0x139401588fa807f 0x1cc01f888708fa 0xae29f84a10052)))))) (q (q (q (q (q (w 0x23840a7808f1acd 0x20fc4308073144a 0xac02b8887026e 0x290a015c0290f3a) (w 0x2f9c13880e9038a 0x11f414786111192 0x240c2928a91110e 0xa40a784a10056)) (q (w 0x5044ce402b90c2 0x2a445fb8887016e 0x23f401489010a4a 0x33ac36b403f8056) (w 0x2afc068805b0d82 0x24040a78073133a 0x23e01588fd10c2 0x15c44380b50ced))) (q (q (w 0x23f423b8029011e 0x232014c03f0056 0x18ac3b2402b846e 0x2ce44d783b8807f) (w 0x23e25b85e0811b 0xafa201c62b0855 0x104636486b30bae 0x2d42215cb1d1085)) (q (w 0x7e42c244b789d2 0x306465143f787ee 0x2d4425b8c9f118a 0x1f643d582df0896) (w 0x32443e6864d0aca 0x143e59f859e896f 0x14ae4c9852b0c1d 0xee41f287e317d1)))) (q (q (q (w 0x28e41dc8047113a 0x2d0c5d18a3b0b86 0x30da023c56f175a 0x19722f0cc1f0a6e) (w 0x11bc31684b50f66 0x15ec45e86608c7f 0x12f42378b2c8af7 0x28d44bc4677875e)) (q (w 0x196425946d38eee 0x1d963d9865e8cb3 0x323cec47713d1 0x12ca3d9c36506d2) (w 0x1f565d183b913e2 0x17e4312c7c90c49 0xd1c2c78c93088e 0x1ad43f4879f0b52))) (q (q (w 0x1f8e1a186f90dc2 0xb2a312c4470c49 0x9cc3f3877d02be 0x1b84387872f05ba) (w 0x114c39e415f8686 0x57c15f8417088e 0x17e43da85dc913b 0xd1c2c78c930fc6)) (q (w 0x1ad43f4879f14be 0xd0c37c84870dc2 0xd1e2d482bf082e 0x105c1a383e11669) (w 0x1dd453c85dd05c2 0x1b8439787e914be 0xafc1a186f9090e 0x25e449843478b52))))) (q (q (q (q (w 0x12a22c5c7510b16 0x11a4354843f002a 0x180c58980a90802 0x228c39e83df0b16) (w 0x1da43a88953123e 0x1eec3f4879f1366 0x121c2e98d371642 0x16a415f83430df2)) (q (w 0x1d7c3a488f50402 0xd3c28e84b08153 0x1e7c2ec80a9074a 0x189422382bf0fd2) (w 0x23d42e98d370b52 0x93c451824b0362 0x227443a40a992a6 0x9ec55480a90a82))) (q (q (w 0x228c1a387e30c4a 0x1b8435a8953123e 0x1be424385d31a6e 0x25a42d482bf0686) (w 0x57c43a40a991ea 0x23d42e98d370152 0x59c03a83228153 0x6942c7407582d6)) (q (w 0x175c50e415f8342 0xe0c01143a58baa 0xf7e27e8c6e8047 0x10061b085c70d01) (w 0xfec27383a70879 0x136a1d3c4e509be 0x1b341fd877703c6 0xe9c08f81690ea6)))) (q (q (q (w 0x8e01188c083c7 0x3645aa831d0595 0x29da1d3c6e10e1e 0x35246aa443d98e2) (w 0x12c65f889368953 0x1396119856f05a9 0x28bc37c82a30bc5 0x28bc3d7458b888e)) (q (w 0x6c464b8b048bb3 0x2b5c34b824908aa 0x2a2a22acc910e4a 0x53c5aa85e3063a) (w 0x192c2f147498712 0x22ba2f1c389029e 0x2c3a3a9c37d070a 0x13f423184e107f6))) (q (q (w 0x1ebe08f875f9a2e 0x1be21a5c34b0fb5 0x5f436447b58c2a 0x2f045bc417d84a2) (w 0x1db45c6425180f2 0x313401147e38a4a 0x100e2018022913b 0x18fe5d1863f0771)) (q (w 0x33ca457c5a7057d 0x22f627d84f71746 0x128a460cbf70045 0x231613d8a7d16be) (w 0x1fd247ec08d1569 0x239c4054901987e 0x1a5634a851891cf 0x3272110c7910441))))))) (q (q (q (q (q (q (w 0x184401147918a7a 0x1cd639a83248c23 0xd161a28277064d 0x35a497c9d50045) (w 0x2b3a06bca5b1746 0x35740a749379746 0x264e5958022829f 0x241c4da87ef1119)) (q (w 0x1782446c14f11e2 0x4724d7c2331a7e 0xfdc2c281f783ee 0x63e0c7881a87ef) (w 0x95412c8d211599 0x21dc3ba885e938f 0x53c04749d590c2 0x81e1118206811f))) (q (q (w 0x79c13d82dd158d 0x11344cc8b7893e3 0x2040314999829e 0x276e0bb89da80c7) (w 0x8a517ca330045 0x18bc011447788ee 0x18ce31980228c5f 0x8a307c60f0045)) (q (w 0x17d432145258a4a 0x19162fa86448c87 0x8a291c5f50a45 0x53c1cc46058c0a) (w 0xe4e0a783928733 0x146214bc5f5052d 0x53c28a4519829e 0x18ae31580228a2b)))) (q (q (q (w 0x194a328c14f0ca1 0x53c3264653829e 0x193e0a7864e8c9b 0x8a237c46f0045) (w 0x17d423f447388e6 0x11f623e802288ff 0x176a2efc14f0bbd 0x53c33845db829e)) (q (w 0x17760a785dc8ce3 0x145a336c14f0cd9 0x53c2894517829e 0x19be0a7866e8a27) (w 0x8a14ac5f50529 0xa44011462d8c5a 0xe560a783948523 0x8a36bc14f0dad))) (q (q (w 0x17d42944a33957e 0x27262fa89c88a53 0x2b8a51dc14f14fd 0x53c5824a438bea) (w 0x29fe57a802294bf 0x2b82543cb330045 0x53c3bf4a91829e 0x2a2e0a78a8a8eff)) (q (w 0x2c323b0c7610045 0x53c57f4abf829e 0x1e0e0a78782959f 0x2f1a570cbf90045) (w 0x2fb40114ae38bea 0x263e4c7802295eb 0x267a57fc14f1921 0x53c5e6499f829e))))) (q (q (q (q (w 0x1f7e3ef8022960b 0x27ea370c14f0dc1 0x53c59049fb829e 0x26ce0a789b2961b) (w 0x2d02344c14f0d11 0x20dc0114b0f829e 0x216642c8022906f 0x2d52318c6310045)) (q (w 0x17d46104b17829e 0x2cae60080229643 0x2d2a4fec9fd0045 0x6340114b2d8bea) (w 0x1e2e2fa878a831b 0x8a16bc5f505ad 0x17d45ef42ff85fe 0x28065008022965f))) (q (q (w 0x8a599cbff0045 0xabc0114b3597fa 0x268e0a789a2855f 0x8a59ccb730045) (w 0x2e4c0114b3f986a 0xff62fa83fc9683 0xa2a5a3cb8d0045 0x53c1e4428b829e)) (q (w 0x28c651880228793 0x8a5a4cb7d0045 0x318c0114b4b96ae 0x2d5661e8022969b) (w 0x1422359c14f0d65 0x17d44ac4509829e 0x19062fa864092b3 0x8a593cb270045)))) (q (q (q (w 0x321c0114b5797ba 0x2d865b3802296bf 0x30923bec14f0ef9 0x8e40114b65829e) (w 0x2a2654480228473 0x8a4cec99d0045 0xcb4011471f8e3e 0x230e4618022865b)) (q (w 0x1f72576caed0045 0x53c5ec47dd829e 0x22b60a788ac96cf 0x8a50cc14f1431) (w 0x53c5c44b6b99e2 0x1be0a7806e96db 0x323a583cb070045 0x53c6524b738bea))) (q (q (w 0x11462fa845096fb 0x347a147c28f0045 0x17d44394b898bea 0x219e2fa886690e7) (w 0x82a05ec0bd0045 0x53c384420b829e 0x2e2e69780228e13 0x8a5c6cc730045)) (q (w 0x34fc0114b8f9976 0x2e8667980229727 0x10d25d2c5f51abd 0x17d415e44358bea) (w 0x7ee0a781fa857b 0x8a305c60b0045 0x17d46164a399472 0x1f460a787d0974f)))))) (q (q (q (q (q (w 0x29f20bac14f02e9 0x53c3df4a7d829e 0x2eee62880228f7f 0x260a4ebc14f13ad) (w 0x53c2c94983829e 0xcce19980228b27 0x3ba335c14f0cd5 0x53c49140ef829e)) (q (w 0xc5618a80229247 0x8a23ac5f508e9 0x17d4404445d88ba 0x128e0a784a29013) (w 0x27aa516ca2d0045 0x21e401149eb829e 0x8de11b802290f3 0x8a5e0ccf90045))) (q (q (w 0x2ad40114b1f963e 0x1fae3f58022956b 0xca2198c3310045 0x53c55d43298bea) (w 0xb1e16380229577 0xe5a3e5c7cb0045 0x1e740114397829e 0xfe01f80228f3b)) (q (w 0x8a573c5f515cd 0x23401141418282 0xa60148022811b 0x1042295c52b0045) (w 0x53c11a4411829e 0x1f563ea8022846b 0x8a1a3c14f068d 0xac01147658eca)))) (q (q (q (w 0x2bbe57780228057 0x8a25bc14f096d 0x53c3124047808e 0x19de33b80228c4b) (w 0xe9a2fac5f51635 0x53c0f143a7829e 0x162e0a7858a83c7 0x11522ecc14f0bb1)) (q (w 0x1f8c0114455829e 0x18fe31f80228fc7 0x231245ec8bd0045 0x23f4011414f829e) (w 0x23f64d78022918b 0x1fe2011ccc90045 0x26d447849af95a6 0x1ef626487bc95a7))) (q (q (w 0x330258dc47718ad 0x9540054bc785c6 0x1134359425584b2 0x171431e425991f6) (w 0x18f60e086810cfe 0x2f36344851d1955 0x309a5ecc55b1755 0x9ec23a4bdd88a6)) (q (w 0x112c5484bdf9192 0x23c434888e497c3 0x2fce13d8a8a97db 0x2fde426817710dd) (w 0x297c5fcc17710b9 0x2ff61bd88c897f7 0x1a3a5ffc4e714bd 0x1a3c41d4c01830a))))) (q (q (q (q (w 0x301e34888cc9807 0x74c2aa4c1391b2 0x219c46c41d387aa 0x30763b988cc9833) (w 0xbb42758bdd1831 0x33045bb8a5f1346 0x232c43e88d111ba 0x20ec0c588c70682)) (q (w 0x110c18288d89833 0x2ddc4d182eb17ba 0x232c43e88d11982 0x13ac273818b0682) (w 0x131440b883b118e 0x31fa60fcc3b1832 0xe5442e812301fe 0x1e0439789b10d96))) (q (q (w 0x131440b8c1f0a2a 0x20ec1a0818b1832 0x3fe46f8c3b118e 0x264432a818b1981) (w 0xd041c488d31746 0xe2661d88c71076 0x3fc41d818b1805 0xeb426940ff8712)) (q (w 0x18243eb81dc8713 0x163410081ff0c32 0x235453a8bcd0202 0x27ec5328ac110fa) (w 0xeac3ad86890f3e 0x232c4688a270e8a 0x2fa460941dd8b0e 0x12842c3852303ba)))) (q (q (q (w 0x304a0eec3db1346 0x77446b83db916e 0x234c1ed41dd91a6 0x16341348a7487b7) (w 0x1f1c1ed88d7114a 0x2ebc54f836707f6 0xee424a846d0cfe 0x2cbc2d3838903ba)) (q (w 0x139c27784eb0886 0x297c4d1879f11be 0x234c46e86891802 0x3fc4648c3b118e) (w 0x77641d818501fa 0x300446f82631825 0x20ec0c280ff1192 0x13c41a540ff83ba))) (q (q (w 0x23645fc8c06830b 0x23740c288df10ce 0x3fc40b8991098a 0x20ec4698c3b118e) (w 0x2334286812081ff 0x232c43e88d110ba 0x2cb2090c51909de 0x4820c2cacb0916)) (q (w 0x1b844d989b10ed2 0x20ec07f804111ba 0x235453a8b7a8243 0x27ec4398ac10f9e) (w 0x3fc02088d1030a 0x3fe466864911b2 0x3fa0eec305116d 0x2334224873b0f2a)))))))) (q (q (q (q (q (q (q (w 0x13ac27788cb11a2 0x110c46c812103ba 0x234c273883b0a32 0x2354217898281ff) (w 0x3fe60e80fe8243 0x7761d984050f15 0x2fe407f8aff0eed 0x2fec41d40ff9076)) (q (w 0x13e43c540ff81fe 0x1a3a131c3b3080a 0x3fc46f883b17f2 0x9a650589fa81ff) (w 0x22ec32a8b0311bd 0x3345d188dd06f6 0x2cc1dc82bd08fe 0x234c0ac81570846))) (q (q (w 0x33624580ff026a 0xaf646e86551605 0xc3e020830f0cd5 0x55415e84231745) (w 0xd5c1ad88df089e 0xbbc24580cd06c6 0x3fc09a88d318de 0x205c0bd830f17fe)) (q (w 0x17ca066c0ff026a 0x193446c82470ab2 0x312c3da81810f32 0xd8c1ab88df1192) (w 0x235c0ac87cd0676 0x1014210842315fe 0x13ec1e688dd083a 0x234c4c884c3098a)))) (q (q (q (w 0xc3e06680ff026a 0x44c46f82db1605 0x132c06283f51646 0x344177848b08fe) (w 0x4d452f866b09ce 0xbbe46e804101fe 0x334177818117f9 0x108c33942ef861e)) (q (w 0x2bec27d83cd08fe 0xbbc60684c9098e 0x234c09a80cd061e 0x2322066c85d01fe) (w 0x2ffc0c082ef9142 0x346c4b9430f90ba 0xd2e2298bdd0e7a 0x22b419285f90f5d))) (q (q (w 0x13ca1abc1ff067e 0x235c1ab86dd0ede 0x237c1a588d914ee 0xbc430986170c2a) (w 0x2344329864d05da 0x3fc09e88cb10fa 0x1f3439288dd118e 0x1b8435a89fb14ca)) (q (w 0x297c20b86890f3e 0x60457f8777132a 0x2bcc0fd434b90ba 0x178c325873d067e) (w 0x29d21abc6170c32 0x237c29f83c913a2 0x1cf464f8b050906 0x234436c86ad0f26))))) (q (q (q (q (w 0x2bfc3e688cb10fa 0x2ac44b943db8ba6 0xbc460983db067e 0xf841ab899f05da) (w 0x110c20b834b0ab2 0xbbc0c0899514be 0x237457f87250eee 0x2174465887d11a2)) (q (w 0x33618780cd118e 0x110c34885ef11b1 0x22dc22f434b9346 0x11dc20e8acb156a) (w 0xbba1abcb8d1512 0x8bc1ba42ef917e 0xfd612f8d6c87b7 0xbbc46f83431981))) (q (q (w 0x10145c64423918e 0x1b3451a8250889f 0x1c9c50f866c84a3 0x132657f872488ff) (w 0x2fc4269c257065d 0x13ae0df8a1b0b8e 0x29ea277c4430be5 0x1d340c445e3845e)) (q (w 0xb4c0c384e1023e 0x2f3c5c6804106d6 0x6fc1608b9f054a 0x13ac340822f17e2) (w 0x1b844d885c70c62 0x330416185fe86d7 0x23844778a2b1756 0x27ec5328ac111da)))) (q (q (q (w 0x180408f84e28be7 0x17ca271c27b16da 0x172420e84e3030e 0x299430982d3173e) (w 0xd542ac8b7313f6 0x8a42948a970af2 0x171c340833b1406 0x6fc31b836b0802)) (q (w 0x8bc2f584eb175e 0x61e2e384eb0d02 0xdac0c385e30c81 0x2ebc5758ae28803) (w 0x2fc443381bf1436 0x61c320822f0b8e 0x1954368441d86d6 0x284c02086f70232))) (q (q (w 0x62403980211732 0x28941228bb10966 0x6dc16081bd062e 0xdc41b0833b16e6) (w 0x15342a585f5173e 0x184c2f582290b3e 0x219c1dc848f093a 0x10042e3843d17e2)) (q (w 0x190411781bf083a 0xe1a010c36b030e 0x840c3864106c2 0x861b58b730582) (w 0x217a08ccbef0f45 0x33020c3c8991856 0x23ec42188e50682 0x1e5c3c7856c8313)))))) (q (q (q (q (q (w 0xb8436e86ad0f8a 0x262c1ca422985ba 0x19c218bc2e50c9e 0x328416443618b66) (w 0x5dc42442c98596 0xdc378436b90d6 0x100613682a50772 0x1076004807109ea)) (q (w 0x33ba24ec26d1481 0x2ea424e836b083a 0x28941be82ef0042 0xcc08e441d89fa) (w 0xc3400544e38d26 0xd9c68644eb860e 0x1c8c275839b023a 0x124e249849b09c6))) (q (q (w 0xee42008037009d 0x10746778493054a 0x2ea424e826d06d6 0xdf4177802102de) (w 0x7e408e404f944a 0xd9c14c85eb0016 0x13ac1cd8679019e 0xa660bb875c83f3)) (q (w 0x1004666802718bd 0x7e403882990066 0xbbc010804f19de 0xdac1be826d093a) (w 0x10740b78a251752 0x306c0ed402789fa 0xf9c604404f8006 0x7e627e8cee80e3)))) (q (q (q (w 0x2d5214ccd5d1449 0x2da44cb851b0c26 0x27f45d083bb11aa 0x2dc295436791a6) (w 0x169c30783590cfa 0x156c4cb86270c26 0x235445988cd0caa 0x23641b3808d1322)) (q (w 0x13e423b8c7b0cd2 0x1e244698a1b09ea 0x14543bd89890eee 0xd6646e82ef09ce) (w 0x230405e80b71339 0xdec32a40bd9666 0x26445d188dd07c6 0x2f45aa861305de))) (q (q (w 0x139c57d852711a6 0x2521b3c47709be 0x113446c87f5157a 0x145a1b5c8d30896) (w 0x154177836b0da6 0xeec1f588cd00b6 0xd9c5a689fd10fe 0xee427383fb1512)) (q (w 0x29fc26f8a3315f6 0x23041488b3508ee 0xd9e4698527017a 0x2f4460833316a9) (w 0x2e0c1b3433391a6 0x2e8c5a68ba110fe 0x2304148847715f6 0x66a1b5c8d3017a))))) (q (q (q (q (w 0x240404980951396 0x34403984bb004a 0x2174177816702d2 0x117428a87770d9a) (w 0x140c5a08425085a 0xdac08f81350272 0x2cd423b82ef150e 0x20dc27388d3017a)) (q (w 0x1e040288c7a812b 0x217404a851509f2 0x139c469847705de 0x154c1ac836680a3) (w 0x267411c8ac5005e 0x20dc1b58a8711a6 0x13c1b3402f88ee 0xbc43f83831706))) (q (q (w 0x2304148847715f6 0xbe41b88d3017a 0xccc017811f00a1 0x112c2c188d8805f) (w 0x16545d18a910886 0xf544668527080a 0xbbc25d83bb07a2 0xfec017847711a6)) (q (w 0x2172027cb4d171a 0x13c06882ef162e 0x13e23b84df023e 0x152c2f48be111b1) (w 0xee45ae88cd07b2 0xeec1f38495135a 0x2ec25d8aef0c1e 0x17c027887f016a)))) (q (q (q (w 0xbbc5c684df07f6 0xc3c017847711a6 0x1b343bb8514805f 0x112c17789a2809f) (w 0x2fac0f787c680a3 0x2565c98c3709ca 0x1ec4db8a0d02d1 0x289c4d586ab0eb2)) (q (w 0x2ee07080e70e7a 0x13a41dc8b8711bd 0x105c22180bb0902 0x234428a850d0a32) (w 0x234c17788cb10fa 0x14943b6802f0082 0x18c408c83b88273 0x466292876d0b72))) (q (q (w 0x2a1c2ac83af1695 0x2c1c30981190c9a 0x283c4c484a508c6 0x237409c87770ef6) (w 0x234c29287e3012a 0x2ea04ac02f0082 0x23744d1850d088a 0xbbc465887d11a2)) (q (w 0x26cc4f1802f0082 0x18b428d8ab68177 0x11cc05d84c710f2 0x2b04017842f0902) (w 0x240421f413993f6 0x15642f4844308b6 0x1db42dd851b0a86 0x14542418a988523))))))) (q (q (q (q (q (q (w 0xbc02082ef0176 0x2ee4d989e30ed2 0x198446482db0fcd 0x234c60682ef066a) (w 0xa441dc80bb0af2 0x1d443978ac10272 0x237c4d986e113f6 0x25446a842f11a6)) (q (w 0x231c017805111b2 0x18ac39c89dc8273 0x2ec148c5b916c2 0x236404a88d50272) (w 0x25646388d300a2 0x76a028c05111b1 0x2d5c3c8800518d2 0xee42398859160e))) (q (q (w 0x7c4028876d0ae2 0x2354292889d131e 0x234c04a83bb078a 0x2c12028c02f0082) (w 0xf8439d80958f2a 0x105c27489890c9a 0x312c52f89fb1346 0x234429f81ed11ba)) (q (w 0x236433282ef1196 0x110c4d140bb8a46 0x484020413985de 0x7b60fd88c883b7) (w 0x32c4123826d05b6 0xee424a81db162a 0x234c6068ba30272 0x11343fa844b11b2)))) (q (q (q (w 0x4e617789a3119a 0x4e409088211155 0x112c22688d90fea 0x10417789a3119a) (w 0x4864698c0d1746 0x1ed464c82a105e9 0x1cec38a8795160a 0x2c0c32683e103d6)) (q (w 0x21f446884e91896 0x4e646e84171196 0x7a40f58bf503d9 0x113446c85690fea) (w 0x110c29f82ef0896 0xc1443341db8ab2 0x2374625864c83d7 0x1e5412f81db1686))) (q (q (w 0x7ac46f8c970176 0x297c27388cb11a2 0x1fd422189fb1312 0x1a4446c89a3089a) (w 0x312c04a41db85de 0x237446588d1192e 0xee45f48184812b 0x48404a85fb0902)) (q (w 0x234429f852303b6 0x3fc09e88d31196 0x105c4fd898909ce 0x268c34888d914be) (w 0xf842fd418585de 0xaf432a8a3b16fa 0x3fc09e88cb11a2 0x268c20b89fb1312))))) (q (q (q (q (w 0x76e46e82ef14be 0x3340ed81971029 0x48407f88d31322 0x3320edc2ef1346) (w 0x64c40a40cd8242 0x3fc0ed84cf019a 0x33609082ef1346 0x42453a81851199)) (q (w 0x121c24185fd0a36 0x4f446588d10bf6 0x237c06680ff081e 0x27ec53282ef14be) (w 0x48422488cc8243 0xd2a090c2ef1346 0x1a041b787c704d6 0x112c46c82d30b8a))) (q (q (w 0x33407f850105de 0x3f428e8138830b 0xeac3ad81010712 0x23744c4864d07c2) (w 0x232c20788d11346 0x297c27489fb14ca 0x261c25082ef1896 0x1db45ce4139819a)) (q (w 0x146c09c88d70a3e 0xeac3c2875b0202 0x299432683e1192e 0x27ec4d184e91312) (w 0x261c62584a114be 0xbbc46588d111ba 0x40609080cd081e 0x29d209cc2ef180d)))) (q (q (q (w 0x33428d876d0176 0x76e09c88d90242 0x235c05d855f11a9 0x299456081010c92) (w 0x76c586879b13f6 0xeac3ad8c970f2a 0x268c09c88cd0892 0xbbc52f84e911a2)) (q (w 0x232c066840f0242 0x10142dd84308177 0x11343fa806b0176 0x110c09c88d9119a) (w 0xbbc52f89a309ce 0x2d0a05dc0cd01fe 0x4cc43f412184be 0x43c2f38139825e))) (q (q (w 0x23643fa825f0326 0x297c2738691089a 0x233417789a30886 0xeb426680bb01fe) (w 0x237a087c0cd0766 0x1ec0c286ab1576 0x4406988cd1202 0x47c09c816902ce)) (q (w 0x3fc465887d11a2 0x43c262881710ba 0x2bfc3bb82ef1346 0xf32069c9b30daa) (w 0xeb412f85ef0842 0x205446982ef1826 0xbbc4d1844301a6 0x40405d80cd01fe)))))) (q (q (q (q (q (w 0x33615682948177 0x27ea069c2ef1825 0x1c3c37040ff94ca 0x132c5a183b88203) (w 0x170c15b85e0821f 0x61612d825717d6 0xe4a0edc2e50729 0x2b220f5c6e10e5e)) (q (w 0x24320f6cbbf1a62 0x2c320f8ca471586 0xbd655c82bd943e 0xc3e5b6812310d5) (w 0xcce0ed89e50a29 0x294219ac5630c9d 0xd2e0e08a2d0c52 0x22a46228d250d91))) (q (q (w 0x91c0e081bf0376 0xd6661d88eb175a 0xc6433d89df1451 0x14ec0df853d0382) (w 0x91c277431986b2 0x14ec29c87990d66 0x62c50484e70676 0x23ac51483631092)) (q (w 0x6ec62283590632 0x25b218cc1bf0382 0x1a444a6435985ca 0xc6669289270632) (w 0xdf4469830f0695 0x212419d837b11d6 0xc3e18c8a2906da 0x296a1b3c17b10d5)))) (q (q (q (w 0xc621b5c3190622 0xd9c348436d86f6 0x249c1b58825129a 0x14b425b8b0286cf) (w 0x22a446989151122 0x25540dd81c1037e 0xd2c187836712b2 0x249c18c837d06da)) (q (w 0x6ee18c83b5129a 0x17e02a805f02a9 0x35820dfc4ab1365 0x291c47041c18326) (w 0x6540aa41f183e2 0x5bc02f8a24861f 0xc6659d829280bf 0x26b21a5c1bb0771))) (q (q (w 0x6ec4c843678376 0xdb60dd8a1a86d7 0x29b21bdc1bb1371 0x6ec57043898376) (w 0x360dd800c8727 0x1a005c1bb0015 0x6ec59040078376 0xd560dd8354876b)) (q (w 0xcda1dcc1bb1745 0x6ec45b43378376 0x6360dd818c87b3 0xbfa1f1c1bb12fd) (w 0x6ec5cd42ff8376 0x10060dd8b1087d7 0x304220ec1bb1819 0x6ec5ea44218376))))) (q (q (q (q (w 0x10be0dd8b3e885b 0x2a7a218c1bb17a5 0x6ec5d8445b8376 0x126e0dd8b468927) (w 0x267224ec1bb18f5 0x6ec38f44a18376 0x12de0dd8aa28957 0x2af21e6c1bb0799)) (q (w 0x6ec5d044c78376 0x13360dd87428997 0x1222152c1bb0549 0x6ec14d44898376) (w 0x41e0dd81068537 0x339213ec1bb04f9 0x6ec24644cf8376 0x138e0dd86b6891b))) (q (q (w 0x2f02275c1bb0d25 0x6ec58f44ef8376 0x14ae0dd897489eb 0xfa296c1bb0f95) (w 0x6ec573403f8376 0x2360dd808c8a73 0x1f52254c1bb0951 0x6ec2f0453b8376)) (q (w 0x154e0dd87b28a7b 0x17d221ec1bb0879 0x6ec462455f8376 0x160e0dd863e8ad3) (w 0x23f22d9c1bb1179 0x6ec3f145c78376 0x178e0dd89368bc3 0xd5a12ac1bb04a9)))) (q (q (q (w 0x6ec54943578376 0x2f60dd80bc8bd3 0xa4208cc1bb0231 0x6ec08742918376) (w 0x6160dd8184821f 0xfa0ddc4250b9d 0x121c64d45cf89f2 0x1be417a8cc10f32)) (q (w 0x129c231892e8be7 0x26cc545876904e2 0x319434340dd81ba 0x110c4d284e7178a) (w 0x24fc28c851510ee 0x25e45a78a948a33 0x26cc58687510f36 0x17d62c3839f073a))) (q (q (w 0x218c4d980790fa5 0x97c3fd839f073a 0x17d6487832f0bea 0x17e61f5812f02ad) (w 0x26c4584838311c5 0x182607489350ed6 0xe0c47181231979 0x2c1a0b9c07902e6)) (q (w 0xc5c23686130c2a 0x247c2ac822b1242 0x2c542f885ef0d0e 0x142230bc5f51232) (w 0x12d44f480d109ce 0xa9425f846d147a 0x82c40e86170886 0x5dc1bf88f90682))))))))) (q (q (q (q (q (q (q (q (w 0xe0c471812304be 0x21040b987fb1082 0x21040bb86091222 0xe0c29280bc82e7) (w 0x18261bf88f88417 0xd0c3f389f10fc1 0x1ad41bf88f90c2f 0x9ec30187c10e5e)) (q (w 0xe8448983a30416 0x24641c188e30582 0x1c423046278bea 0x8ec11e81850292) (w 0x16e463c87cf04be 0x91c19d84a88c53 0x18fe172839903b6 0xcec216805d062d))) (q (q (w 0x17ac2548d490ab2 0x2a74517405d8b72 0x1c943dc805d0476 0x23e4314891f0c7e) (w 0x189c49085b906fe 0xe841d1838311c6 0x5ce0b985f51232 0x2a7218bc1810c11)) (q (w 0x182647183a10746 0xa945298b15123d 0xdfc53f892111f2 0x238c30485250232) (w 0x1d3412f811f0706 0x1cbc4d887bb0ff6 0x1c0c3b5876300f2 0x5cc48880e9126a)))) (q (q (q (w 0x24641d0839d062e 0x5ce458890f0bea 0x2d541a584990ad1 0xc5e2928af50eda) (w 0x1fea0b9c17310c5 0x25e403c8443113e 0x1a244f3890f0882 0x1564431839f073a)) (q (w 0xe864d3868886ff 0xe8c1ce837f0a86 0x5ce4588173122e 0x25ea14cc4fd0531) (w 0x246c1cf839d0ea2 0x5ce4d9890f02e6 0x1b921bfc47310f1 0xe14458439d8682))) (q (q (w 0x137a0b9c1731196 0x2d2a1cfc4050712 0xe8e2e881b70b0a 0x11062c38ad50b25) (w 0x1a0a2b4c2a50bdd 0xe6224ac49509fe 0x155227fc1691302 0x17dc41c83890ae2)) (q (w 0x137a2c2cb5907aa 0x4ea2fac46d12a2 0x8c209dc4e1167a 0xec41a5419b8336) (w 0x31e23880c68463 0x2d22168c2d102cd 0x5ec43b44718a4a 0xd2c0468c328c13))))) (q (q (q (q (w 0xf5423b84ba8c4f 0x25bc52988f08c53 0x19064b8890711b2 0x234313846f0969) (w 0x128441688c088df 0x18a423785a316be 0x1584326446f8a4a 0x69466788948ac3)) (q (w 0x28440b34627833e 0x30bc60541678596 0xb41ea889c8597 0x974483402d8c52) (w 0x74e2bb81d28c53 0x192e427817710e1 0x19ce4838ad31981 0x85c0f38cd11acd))) (q (q (w 0x19cc44686d504ee 0x26cc58b877d115a 0x23c4438894b1136 0x241c3f78ad3109e) (w 0x2d44c9467982e6 0x19cc162877c8d07 0x19ce56988f1162e 0x2362349c4c515dd)) (q (w 0x357419783850ce6 0x192c4388137023e 0x3d42104137825e 0x1ade683890681eb) (w 0x297c365c17b10e1 0x139c25080ed1056 0x1b4623e813709be 0x11f409b8bff09bd)))) (q (q (q (w 0x1b964cc892c8da7 0x201c48380371441 0x1074062817f0302 0x192c36583eb1056) (w 0x2bec369816f10e2 0x1c0e23e813709be 0x47405b899b0c1d 0xdc06281970486)) (q (w 0x336c034829a8e2b 0xc1c186810b09a2 0x191c307410b832e 0x97612e832e89a3) (w 0x13441b286478736 0x1c54085848d016e 0x2de0cb80c5006e 0x21c407486cb0cd5))) (q (q (w 0x201c0bf86e48217 0xfac085882b016e 0x139c57d8d1709ee 0x3a423e813709be) (w 0x2de368893d10e2 0x213c325804f1611 0x4dc26f84e7016e 0x21c407488f108fa)) (q (w 0x25c2027c6d1127a 0xccc56983431a2e 0x21c402789070302 0x11f409b84df09ce) (w 0x2b4a027c96f11e2 0x241c32083331a2e 0x14543c0872f11b2 0x1c0c02740b792de)))))) (q (q (q (q (q (w 0x341c369404f91b2 0x30ec027837d120e 0x248c21b89a2809f 0x36c0cbc6d70217) (w 0x36e0c0893d1056 0x27cc26f84e70e11 0xcce403892d10e2 0x2664124824d0825)) (q (w 0x1e41a1898d1432 0x21c44b8890701d2 0x5bc1998d17032a 0x226c00288071506) (w 0x24b447881371296 0x213a03cc17311b2 0x6560b7819310a2 0x17e4427864b10a1))) (q (q (w 0x9c40ca8113006e 0x140048bdb0162 0x66405b419590e2 0x1ef432584e7091a) (w 0x124c68b8afb09be 0x21c4074819512e2 0x2f6c058813700f2 0x23c405f80050012)) (q (w 0xa740dc80cd11b2 0x4c02782950556 0xfcc2184079927a 0x2afc4b7865b0cba) (w 0x20ac05f8271026e 0xaac49e807911b2 0xcbc1c2804f052a 0x245ed84208163)))) (q (q (q (w 0x2de09b80bf000a 0x2f6c09b84210161 0x1605f80050012 0xb3c1f481c90d51) (w 0x2c60b980e916a6 0x259a05fc9f30cf1 0xa52066c0d902f2 0x1602780050562)) (q (w 0x1272066c2e30199 0x1e406d417981da 0x141be80b7120e 0x164388c3b125a) (w 0x65c0c08d5d120d 0x21c449e80e9125a 0x1e400988d880f3 0x4dc00480f480f3))) (q (q (w 0x137a05bc07908f2 0xba44b7863507d6 0x1664545884f05b6 0x1b54438882b01b2) (w 0x36e46c827b1366 0x3040628d5d017d 0x4dc04e80b701b6 0x140278c3b11e2)) (q (w 0x2002c07908f2 0x5cc354400182e6 0x1e60b986aa809f 0x17ea04ec173137d) (w 0x5cc1d540b782e6 0x36e0b9873a817f 0x1cf207ac173144d 0x5cc36f413782e6))))) (q (q (q (q (w 0x6660b9869e832b 0x1fca14ac1730d45 0x5cc4d542b182e6 0xeae0b987d68667) (w 0x141a1f9c173192d 0x5cc64f441382e6 0xefe0b983be8843 0xc8a218c17308ad)) (q (w 0x5cc095432382e6 0x115e0b989428257 0x1e82037c17300dd 0x5cc3df448d82e6) (w 0x13460b98940893b 0x1fa1e9c17307a5 0x5cc5ee407f82e6 0x16660b98aba8a0f))) (q (q (w 0x1d21a3c173068d 0x5cc22a407582e6 0x17ee0b98c9888ab 0x140a0b9c1730e69) (w 0x48c456463592a2 0x23845b688c88c83 0x20ec4ed88de8c97 0x25a232dc8d7118e)) (q (w 0x235c48288ef14a6 0x87c3c6467992d6 0x16d40fd8449054e 0x6044d1899f16fa) (w 0x237c17288a7054f 0x1a8e23b84de8d3f 0x1aea354c19901e9 0x15c5bf89f7025e)))) (q (q (q (w 0x7d2355c4770942 0x20345c689f70066 0x1aec0bf83eb025e 0x12845778af906d6) (w 0x21dc0b784770d56 0x32ca0fac6091062 0x99c13088a909d6 0x2434019806b0122)) (q (w 0x1aec0bf8181101a 0x2ba275c87702de 0x2444fb80350aa6 0x604486816f09d6) (w 0x2034035817b1062 0x13ae35d887702fe 0xc3c19d8d2d13b1 0x27dc27d80c5015e))) (q (q (w 0xdf446f806b0106 0x2be48686e10d6a 0x5bc04b842509d5 0x21dc0bf880d00d6) (w 0x2bc197430f8d76 0x20c435d816f061e 0x6040bf880d02f6 0x203412e81f510ee)) (q (w 0x21dc0c0890d02fe 0xd2c1e889f6815f 0x27da059c0cb0166 0x4541a58025147a) (w 0x12e425a80b30486 0x2bc1b5816f0d76 0x2032012c6091062 0x9643b802502fe))))))) (q (q (q (q (q (q (w 0x1cca057c3a11755 0x1a9a059c3dd082e 0x1e640fd835105e2 0x7d657f872515ae) (w 0xaa212ec3ff13d9 0xbb431180c304ea 0xa540ca86d9067a 0x21c2061c1cb0dce)) (q (w 0x23c419e86a70862 0xc9a0cac89b1296 0x2c5a0e5c3250092 0x343a13ac77d058a) (w 0x8a2154c2550192 0x147419f89a714ca 0x1e6434489fb03f6 0x252c4b283f10d92))) (q (q (w 0x664353430f9136 0xd4612f8628864f 0x353a1d0c52516ad 0x60442f44258106) (w 0x60448644eb91c2 0xdc40ae455390ee 0x107408e460980d2 0x19c68946238626)) (q (w 0x5bc04b85e70c53 0x26842128a2519d6 0x8b629b822c8d57 0x2641228c0505a9) (w 0x73e2b981cf04b6 0x215c5248b030825 0x26cc3c187510ed2 0x7dc5594245878a)))) (q (q (q (w 0x91468a41f787b2 0x2641c2844305de 0x154c3118a450902 0x289433180cb03ee) (w 0x5bc67589a1006a 0xe0c1ba43d984b6 0xebc0db81b90bf2 0x198c06581f7084a)) (q (w 0x268412d8a25006a 0x34620dcc16f19d6 0x18340dc81cf07b2 0x33ac4d0803502de) (w 0x3c431480908373 0x12fc2f48115084a 0xd433180cb0372 0x268412d8a2519d6))) (q (q (w 0xa9435541b982de 0x15f42f841cf9342 0x198c0dc82a50696 0x26846758a25006a) (w 0x78a0dcc16f04b6 0x1f4c4d941f78896 0x83457e4375878a 0xe0e5818876841b)) (q (w 0x1dca1ecccc711b1 0xee42e144258eee 0x10d403645739686 0xee45f5406d8ade) (w 0x3640b344359686 0x10d415b85728afb 0x9ec174857c856f 0x2aa44e681da85d3))))) (q (q (q (q (w 0xdbc216863c886b 0x17e627385908afb 0x3d2314c26b1971 0x97c197463d8e62) (w 0xcfc0ef80d48d57 0x76c1f889bd067a 0x3c401982b48d77 0x1b2e065834a856b)) (q (w 0x320e7c25f039d 0x128a304c0c50c12 0xdb45ba46d184f6 0x1b7e1e7834a8da7) (w 0x113a372c4070799 0x2d741b5444f87d6 0x242381caef08ee 0x24a04cc0990852))) (q (q (w 0x5bc1b5806b069a 0x33ac4d08033144a 0xf44538434d9aba 0x1ac034834b000e) (w 0x1c2469a80928e13 0xad408a811b0196 0x26840788033069a 0x35740b78ceb144a)) (q (w 0x1c266ae89a0869b 0x3574384803319d5 0x29e40a48d3a8e13 0x110c0018681004a) (w 0x8bc2678247084e 0xad408d81f3000e 0x34d41d8834b0132 0x45406582a50d6e)))) (q (q (q (w 0x2894675870901e2 0x5bc6ae89a1069a 0x32c1d8834b09f6 0x1c240b780f1022a) (w 0x2666ae8a2519d6 0xd9c1f184ad09b5 0xd346758099097e 0x2e5467541159aba)) (q (w 0xddc01241499aba 0x131452280f10006 0x12fc15286b71a2a 0xd344d08ceb0132) (w 0x146c50a422f9aba 0x34645c686150792 0x118c33d8025045e 0x3c400181150292))) (q (q (w 0xd9c2628a4507c6 0x12fc152836b084e 0xd344d08ceb0132 0x190c5c641159aba) (w 0x13141f181150576 0x33ac04c84bf06ce 0x31ba08acd5d069a 0xd341f184bf06ce)) (q (w 0x35746758099144a 0xbbc36886f4845f 0x15540a481d908c6 0x193468c855907aa) (w 0x1f34581861506ee 0x27243428aff004a 0x574064822f171a 0x109c68a86b7022a)))))) (q (q (q (q (q (w 0x291415283670852 0xf8c26284bf06d6 0x28944d080f10132 0x5bc001834d19d6) (w 0xcec3da40039aba 0x10e40998d3b02b2 0x2684512816f00ce 0x11e409784dc8133)) (q (w 0x4546358d12822b 0x5266ae8a250006 0xaa20e7c1cf065d 0x7f402983250676) (w 0x1b8435a832f00c6 0x19c275816f04f6 0xdc51280031a26 0x18e6ae89a119d6))) (q (q (w 0x27140498081065d 0x5bc03182ef01e6 0x33ac1f5803700ce 0x4cc0a48a331342) (w 0x357451280031a26 0xfac1b5824280c7 0x13ec03180ed018a 0x26845128ceb0292)) (q (w 0x242401240639aba 0x240768479025e 0x966ae8a2519d6 0x244040c255065d) (w 0x324065834b006e 0x19c02f805b080e 0x942a98d1309fa 0x2894675800302de)))) (q (q (q (w 0x960318d5d1342 0x7040ac80c907b5 0x1354259405f80ce 0x24c04883e500be) (w 0x32bc1b5834b006e 0x5bc033805b080e 0x35744d08a2519d6 0xdc2f4405f8cca)) (q (w 0x4fa079c4fb07d6 0x3040798157055a 0x17c68980c508f2 0x2894675800302de) (w 0x17e3328d5d1342 0x17c099812f1a25 0x35745128063004a 0x2be41a540258006))) (q (q (w 0x18e054897680bf 0x2fca054c0cb0381 0x1ab409b40c181a2 0x4de076899281e7) (w 0x32408280810135 0x271c197408180ce 0x26c0f9811a820b 0x16c661413f806a)) (q (w 0xfac68980371512 0x1a8c5198afb02f2 0xc0b7813508ee 0x35744d08a2519d6) (w 0xd6c0a9405b804a 0xa5c19c41358192 0x4c410481498702 0x1a41af85e51a26))))) (q (q (q (q (w 0x94001816f037a 0x35744d08a2519d6 0x4d40a4415380b6 0x198a0a4c16f004a) (w 0x1b941b5415784d6 0x9467581310986 0x19b20bccd5d144a 0x10242d381bd857a)) (q (w 0x70630a87b51a76 0x16c0e08af71489 0x33ac01a81570d6e 0x28944d081530016) (w 0xecc3228d5d02de 0x55e6ae805b0aa6 0xff432280cb0ff9 0x706512836319d6))) (q (q (w 0x188c27387db1489 0x33ac01a816f0ffa 0x20409f42099342 0x824065834b07ca) (w 0xd8c0bc81570aa6 0x54c00581490676 0x4d44d0805b0012 0x946758a250262)) (q (w 0x16a040cd5d02de 0x2666ae86b70132 0x2914189857f0cbd 0xd2c04080390132) (w 0x70410480cb019e 0xd8c2a9817902ae 0x16c4d081490676 0x4c409a800b0012)))) (q (q (q (w 0x946ae8ceb144a 0x154a01cc15302de 0x28940128a7907be 0x9ac35b84431aba) (w 0x14c69d8093048e 0xe4107806100b2 0x4c409a800b006a 0x2894675802502de)) (q (w 0x2e0a98d5d1342 0xd452e81f30535 0x31409a8155001a 0x2c689812d01da) (w 0x33ac012800302de 0x54c6ae89a1144a 0x3414380c68017 0x31412180350696))) (q (q (w 0xdac2f4812d01da 0x2c033806b1a26 0x33ac51289a102a6 0x940018d5d02de) (w 0x207c348882a8007 0x2e16d800313a6 0xd2a006c5bf0ec1 0x87c33840258b8a)) (q (w 0x176c2ee81b10a22 0x187c2d782b101b6 0x40c33385da8073 0xb7c326803908a6) (w 0x287c3d587cd05ce 0xe65868aff16fa 0x14e414817b10dd 0x31468580b5020d)))))))) (q (q (q (q (q (q (q (w 0x5141b384e080b3 0x46c08983e30196 0x24404d8059195a 0x99c01a800306fa) (w 0xda41b28949061a 0xd2a02cc16f1a76 0x32b40a583ed16b6 0x2524133837d0006)) (q (w 0x1b8c69d836906ca 0x51c035811d0226 0xd402c8151029a 0xd941b48949061a) (w 0x24aa01acd3b02de 0xc1c323405996a2 0x24740b780691292 0x16202dcd3b006a))) (q (q (w 0x3244b2815d09ce 0x33d41cd894904da 0x34ec01a891d02de 0x444378405980b6) (w 0x15c007406187c6 0x183a033c0970286 0x23bc4e080e9190a 0xb6c46b813110de)) (q (w 0xcc32b807680d3 0x19443098069001e 0x1e043bd870f1312 0x18403384430a26) (w 0x343c0ae84e709ae 0xb6c02d837d02de 0xc306831112d2 0x164183894904c2)))) (q (q (q (w 0x18669d8035123a 0x15c1dd8b63001d 0x139c3a88159087e 0x107c5a889b312b6) (w 0xa944958965051a 0x1dc04d80730886 0x98403080cb021a 0xc4418389691292)) (q (w 0x24740b7805905b6 0x3e02d8d3b006a 0x3c062812f1a1d 0x3e029803500b6) (w 0x3c402817f10dd 0x1bcc102400f97ee 0x118c2514035809e 0xd241b080be80a7))) (q (q (w 0x15e17c89850e26 0x15c15082a30cdd 0x16603e833280af 0x16e4d18b1916f9) (w 0xac51c857506d9 0x1861a18bc68057 0x2182033c5f914bd 0xd0c5504069813e)) (q (w 0x249444480b28103 0x640cb8a5f1346 0x129c58b86d70086 0x248c021c9b30ed2) (w 0x110c1238b148123 0x26dc3ac80f48127 0x279c37484e90892 0x1a2452f89a31416))))) (q (q (q (q (w 0xd4458a409793f6 0x1f0c4914099920e 0x12c1ba409b8122 0x2a64232807b02d2) (w 0x282c4f386e90892 0x297c4d180e71362 0x260c37089fb0d12 0xe2c4f8409f878a)) (q (w 0x3ba05fcc850167 0x1b9c14a807b024e 0x321416782e7039a 0x316370870f04f6) (w 0x6640d8833f13ad 0x1a5c0b580e7009e 0x49c3c0872f1362 0x11343bf8695024a))) (q (q (w 0x21f446889010fea 0x3a456c40c7919a 0x235446788028193 0x1fd4480850a8197) (w 0x36e0748196819f 0x1b543a880cb019e 0x2fc1e940cb9366 0x91c02d40cf81d2)) (q (w 0x29244b6887080b7 0x2332077c86110ea 0x2344074887d013e 0x1a444ae409f81d2) (w 0x27c04d40f59252 0x26c04f80f48207 0xe3c0b088608137 0x27e13d8a7d064a)))) (q (q (q (w 0x1c6457f87250c2d 0x1c5f340f5961a 0x234403788dc820f 0xd0c2f9410d91aa) (w 0x44e2ad80388223 0x4b6319836f0d7d 0x2372097c25f0ad1 0x10ec46488c7018e)) (q (w 0x3a40218782818f 0x4c61a187dc8087 0x23d443a8b011015 0x4fe22689a2826b) (w 0x32320a1c8fb0ff2 0x139c1f58517006e 0x14446641478326 0x260c498405181d2))) (q (q (w 0x52e33a82c88293 0x536074813f0fe9 0x1e1a098c13110ed 0x254a0a8c52100f2) (w 0x9ec35d415396ce 0x25dc1a18aa882ab 0x10d20abc90b11ba 0x11bc21d41598686)) (q (w 0x3ea0aec0d101d2 0x47408b80330172 0x2334529893281f7 0x45e47d88e51262) (w 0x23d437a8b0311ed 0x58621886a6823b 0x5e647a86f512d9 0x9ec5b6838d1515)))))) (q (q (q (q (q (w 0x11ac36583f682f7 0x5fe04685251776 0x70622284ed0a2d 0x81617586ad0b31) (w 0x124a104c27705ee 0x35241a5843d091e 0x1f6a107c8670952 0x23dc41e81f109e2)) (q (w 0x1f6c50b866c845f 0x1b3450f872515ae 0x139c28b42438d9e 0x1cb444189e3178a) (w 0xcbc31f8b290042 0x231c3fb844d023a 0x95600988e511ea 0x26bc66a8cb50469))) (q (q (w 0x95c11ac1fb0b62 0x2a3c12380131652 0x4c1c388670b72 0x1ae410d806484af) (w 0x10c419280890382 0x49c38b86bd13c6 0x2634392872b0e5a 0x5d41a187e1026a)) (q (w 0x239c4bb827b089a 0x19645188dd1016 0x22636483f111bd 0x224498406580ca) (w 0x10c403a406580ca 0x1c7435386d500eb 0x93412480b305ba 0x273c072803482eb)))) (q (q (q (w 0x49c092817512ce 0x25dc13d8249026a 0x228c46e880b11ce 0x29bc164413592a6) (w 0x1dfa0bac6eb0b2e 0x3940ba804f024e 0x92412687ed01be 0x255c406827b05ca)) (q (w 0x86e29f88df114e 0x11e41f5843910fd 0x12e42fb84b5079e 0x31c1768aa084c3) (w 0x359c068883b04c2 0x924126824316f2 0x161c43e80bb0fea 0x9541a180130ba6))) (q (q (w 0xb9455042438c2a 0x4d410d83430486 0x4c12a825700ca 0x5944b3421b8b0e) (w 0x24044f782e502b2 0x95c03281350436 0x1962c3801304aa 0x249446680f51265)) (q (w 0x954009858700ca 0x1b6c441406584ae 0x1f941b68bc50306 0x231c08e85b90042) (w 0x2f8a09ac0650026 0x2374010832f1652 0x110c2ac8a1c82b3 0xcbc12f86871566))))) (q (q (q (q (w 0x29dc5e2861302b2 0x5662dc87e506da 0x25dc4a9858701e9 0x143404a418391ba) (w 0x287c4c489e30796 0x25639387290e5a 0x79c06a82230379 0x25456b87e10fce)) (q (w 0x21f446f83430c2a 0xf3204ac53f11a2 0x32fc19441bd873e 0xfac0de811f09fe) (w 0x34421d88550596 0x32145a9839d038a 0x1c943828717137a 0x6f6172827b0732))) (q (q (w 0x3540ef81011855 0x2142e9833f067a 0x4064ab88a705ca 0x77c10b804f02e9) (w 0x26f464283250036 0x76c39287050e2e 0x14fc09381250202 0x229c172827b0b0e)) (q (w 0x1ec01a401b92ae 0x1b5438c81690652 0x77c615870d0e0e 0xcf406f80e501aa) (w 0x6c21a8167067e 0x161c4538957037a 0xcbc12f80850ba6 0xb9404082e504f6)))) (q (q (q (w 0x4d40ac8183012a 0x174c0098065010a 0x16c404089328037 0x4d40ac81830036) (w 0x5e200dc01300ca 0x6c032c8f10026 0x160419e8cc0812b 0x93c35a87bb0166)) (q (w 0xf4c37080f70496 0x228c46e896f04f6 0x3fc301410192a6 0x4419987870a3e) (w 0x13f421c84630eae 0x161c08f89f31a2e 0xdea008c0051136 0x10e43ab83d510b6))) (q (q (w 0x26d4415843b09fa 0x10d4174893b0676 0xf6446c8a4b0022 0x161c3328101000a) (w 0x6c00986910a7e 0x16c44b64011812a 0x24c4197838501ff 0x4600d8011125a)) (q (w 0x254c46e80f512ed 0x292c04089708203 0x4c34885870202 0x6e00880950036) (w 0xcbc1c280f51199 0x4400d89251266 0x52a008c0950b0e 0x6e19f833d049e))))))) (q (q (q (q (w 0x65a040c6f5054d 0x1f4268409580a2 0x1b5c125824f00f6 0x25421d413587a6) (w 0x442928013017a 0x105c31e801c82b3 0x1a5428a846307c2 0x26244f18b070ca6)) (q (w 0x1cb4309861f141e 0x1f9c50287250e52 0x16c200ec3430a7e 0x24cc21d801d0026) (w 0x23944928119062e 0x2a3411c401d9262 0x230416c8bdb1776 0xb6292846f005a))) (q (q (w 0x24b400983591199 0x440ac8931003a 0x168411d8bf08023 0x12ca00ec5b906da) (w 0xfac26183cf00a6 0x243430a8253107e 0x2384464827b003a 0x14e2dc8ae2803b)) (q (w 0x10e44d48231110d 0x94c533883f03fa 0x11b4029890d0c2a 0x242c00e8b3d09b6) (w 0x7647088c904f6 0x740acc0430875 0xcbc3a988c900d2 0x11e4443401d8022)))) (w 0xdac3608585096a 0x1d4c464806902b2 0x4400e84050816 0x3b)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,1761313),(2,16107331696),(3,98967590600839),(5,9187559540175703318552),(6,9335174026811630264434),(7,15704342561),(8,614089292400711531255191306271),(9,183),(13,3456769330351780199292207726965581284947402786),(14,5030634339837464981346328277942303),(16,139104395567159),(17,1121515066619011186),(18,1139543212782420168),(19,139104395960353),(20,1058451475145834560),(21,1139547610426310770),(22,1058472920454979698),(23,118209714733110),(26,32038157726939636452900870),(28,309521583996821001256193769505),(29,138554573168781),(31,76473745564587181741637746),(32,14362787926),(33,47832447057951),(35,9187564043225575850098),(39,1823976541990764550),(40,71031254910872694150127639),(41,76473708761182572816007283),(43,34712057846536005809471313895814696332731686862872),(44,123615579906890551015989263),(45,1085434034408267808),(46,5132046387853694033956232042569760),(47,968390482211733654),(48,4611978784842451255321),(49,623996741834561727563032961079),(50,74962256118055776815628320),(51,1139477230540750880),(54,76171514199764861501964403),(55,37481165033591828967620640),(56,127008157278374),(58,7890565455356656166736593024065546),(59,53199119357155448965939336),(60,1841990940500246534),(63,23575307942155871548686342),(64,2765553772383835150452870780040424263791165471),(67,8670987639222433071242),(68,76169041795535761282826272),(69,14026743900),(70,1058472920589369458),(71,62129386946608),(72,47830903545878),(73,1121528813869211697),(74,581888040229869110481066917919),(75,37783138171013764282368032),(76,616563962704912443743230885952),(77,72544035498870016814874655),(78,1012721393541430119660534218762),(79,6369152019280504376591205026504719),(84,66498779098929819039178891),(87,517972787999858726),(88,421969577030705656456758333513648002187274),(89,6368961373795884011951493940174897),(91,37480390175749196260900892),(93,119309226369078),(94,1017931725769457778),(95,52178486666293329288804682820804288534),(96,680106769611423799),(97,312047499297970129331924029042210458677167662586478598),(98,164715775311175016414308909852840652062726),(99,41210408780412770368950240265275441183),(100,93695994163116321102151711),(101,69519949891250188221415455),(102,37783174906860529969782809),(103,28685426404672245099366482017543588042626079916063),(105,16107618358),(106,277328793864097631546246447120),(107,626472924366146531271154008233),(109,391856601981779999),(110,76473745082632192691462169),(119,9150666030035836862494),(121,247613398103517349159771635746),(122,309519770349819128640803627040),(123,3408064),(125,4381530376503201160564180564213905),(127,614076294640049959063182123040),(128,5111781293390259024466610657648672),(129,69519949760654595657564191),(130,864790096381091873),(131,69823804974935439404499110),(132,139103993348301),(133,391856600438194191),(134,614087779435349809391328477216),(135,72846304004942242701181104),(136,20771621605576233774097302412889178144),(137,309521583996816497656566399009),(138,990910129078771859),(139,792357796619728951528634564640),(140,1139543212648358002),(142,76171477085575593195364410),(144,9187564043224904753297),(149,17530678889124769464139782),(150,9335137998011993661554),(151,1085497266796880017),(152,76171477040473068213108766),(154,18777373877036475300431007980816949270),(155,1035946122064060530),(156,819741454247182390),(157,990902981179441290),(159,5301862417),(160,1058472916428152946),(161,105562780467232),(163,871576587302402485000516763680),(164,1116958685198475286),(165,51509653890049997393332488773183012898),(166,55011437846615456238264343),(167,8117089873214856159274),(168,34458297014635613919461382),(169,25234964581),(170,3568541202006787857020476371663808460056952848),(171,6369300612286909530330409959120922),(172,963872578529919007),(173,1139547611097399374),(174,71032915135853724371771415),(175,199018853261347),(176,2028377149487147582856308617043978),(177,1139547611097038878),(180,1288047087694594062),(181,1288047087694561294),(182,1062178850905948235338357096462),(184,105563586494497),(185,52174227224088951577941800193437548550),(189,34759015656392787813941270),(190,4612194960923368349713),(191,41210936229538909918150507829535121522),(194,9187564043225642967215),(195,93698613726890970654892070),(196,7084387479602300649504),(198,1139547609486778482),(199,105563317084184),(202,39880612679051971493057484462653366282),(203,391856600438267926),(204,1751918947952836614),(205,4219246335129771293613252360093832),(206,7084401006901038776476),(211,91819019944070),(212,94018043199622),(213,98416089710726),(214,124804368777350),(215,1139544862318362834),(216,14905419600110310195234),(217,9298240006262598221958),(218,99515601338502),(220,8892389095005297647649),(221,9298244509318241820877),(223,47834259308566),(224,1585335793613381664),(225,194621209362531),(229,1414163272303001611),(230,1324114368224616454),(231,8892285512211921772577),(232,8892371075658583056529),(233,1121523315238051975),(234,127001244287006),(237,11806461178467179749408),(238,1058466873074098291),(241,7747992842361058353166),(245,35738154893360),(246,76171514199764864320847987),(248,1135012671697158205),(250,960679253881880512021227913248),(251,7748141461148761579534),(252,139103053217825),(253,35737886392352),(257,30225285546889652440727562),(258,479138343840552070405467397469908809023513),(259,277331515939561726011110653986),(260,17677838815972499326595818022650245782666443206800452450795552),(261,8671010164367127076978),(262,129758144094347),(263,76473708761182569862742131),(264,8707921672960638042284),(265,127008760971369),(272,960749673774033640112840310822),(276,276899572657911084732245871725231149004965029429477410),(277,8892398125847945208020),(278,1058456975187476648),(279,76169411023201243193303098),(281,1121528813870252205),(282,23112760260770771870199483594281302351596606455839),(283,1139547609687761010),(287,14765187219),(290,337592013149177863184849128649954450595895),(296,1022603762376443580140264611857),(300,864741710285242385),(302,13355924648407215857675),(305,1139539912703975539),(308,343),(314,18136064266755552825303066),(318,9187564034978970435768),(320,11289668611578937106450),(321,2312442299146564760276648040136722),(322,139104060145757),(324,35737819283481),(325,517972787932479526),(327,124257096065138),(328,1139547611097555058),(329,837769598330101906),(330,1769933346462318598),(332,16980353057),(335,1139539913106604205),(338,132505379938449),(343,9187577556224219463794),(345,96723216019005593306497079),(347,9187564043225575891120),(348,66498890031615083761713286),(351,563009333223759931),(355,1058464120469282930),(356,93702598165047054264844328),(360,18136064199188913963876374),(361,1139543211641249949),(362,1044962122311319761),(363,1135044009322422387),(375,12214255649),(377,1116992773347090489),(378,563012083009683516),(379,614054529363309102598229131288),(381,65288746582760457151651976),(382,1139547610493149365),(383,9335174030109561127026),(384,9335174030110903435477),(385,132503232192542),(386,76473745654662473696542925),(388,66526628151328),(391,39881586242154793436902133908132724768),(394,41875732783973988881666786822137716850),(395,1085496718316462194),(396,9335043395481851289746),(401,14351832620417824284678),(403,247603725516224686323537100806),(405,1035927976699158551),(406,9335174026812368273522),(407,174),(408,1121525514999603314),(409,15089702383366206349318),(410,13872496542763081728041),(411,76473745650166570851860680),(418,11585073224685896048666),(419,170161124172583240076370522944585802842146),(421,14228750536),(423,1630361895557636173),(424,797233351043711040),(426,1139547610761756872),(427,1139531666433908850),(428,544997681681326112),(430,1414190210337841178),(437,119311441690777),(438,16980353224),(442,463918595677175822),(444,1049465171511795922),(447,136904366006386),(449,1134973634268823582),(452,118211661627592),(457,76171477279255118197964914),(458,1441187618913452064),(459,64475265903537215234865257122017591328),(460,1441187618644951072),(462,11584848044704326213661),(464,71032915243979706371031154),(465,41875712499089411993539923866178617458),(466,4464634545524208705568),(467,18438295717155610491609113),(468,1121523865060548665),(469,299613227610234533879222730786),(474,76171514199764863985320051),(475,139102651064474),(476,136903762043084),(479,8276050094276458866467115964661770),(484,63779392733266),(486,111064097464474),(489,2028436574538595664740951072702495),(491,129208119345182),(492,8855274924974552252467),(500,1819518574713471015),(501,14832697501),(503,131957033410763),(504,544971292731113504),(505,1824026575273435208),(506,9187564030580252598417),(508,20106845313730116569565395107298164752),(512,9335174031760506552529),(513,1139547608681250930),(520,4612194975767178207264),(521,6937411062853300199169060640514082),(522,13429788193594314154028),(524,1630361895557537869),(526,136903761952921),(527,66528037625912),(528,1837537374155546696),(529,9297996782740225589302),(530,226506979270688),(533,12987210451561975382044),(534,139103053611165),(535,1139522869333803122),(536,14351814606019314769930),(540,129207381500043),(541,14362820694),(544,69520318695538267999698986),(547,123616834470152191827386402),(551,8670938101276738822258),(552,1058470171608981619),(554,2535600812172100020686518409756689),(555,195612056885992719552767737871),(557,139102315430088),(558,1121514514984001650),(564,1522263958689046546),(565,127008761258150),(568,76171477279255116050219122),(569,14295916658),(570,70730646814484620961644594),(571,14430134386),(573,108211921663782136115421222),(574,14161174642),(575,1445724207648178236),(580,139104597115068),(582,2515296122368783587787465577086982),(586,9335115470120399896733),(587,139104932765884),(589,8671010165468786425970),(590,145657469609199642671983077534381105168402),(592,118207835979890),(594,188022327492678),(596,1139543212648005808),(597,9335174000970690699378),(599,73752592532275843088703636),(600,1139543212715114672),(603,98967590625448),(611,1085466478256726161),(612,321),(613,8523368657785053610098),(614,9335174030111238922385),(615,98967926169768),(616,1115125743146102711470055765401584230054576134),(617,16174686381),(625,9335174025161289031864),(626,9187564043226314358957),(629,105565598990369),(631,9335173996571838972018),(634,9335174016363585175666),(642,1585335794150318160),(643,279804675123404139547209375778),(644,3394561215127013769238),(646,1585333594590093344),(647,9298240006267967348906),(649,23623073872),(650,23623073824),(652,106394142884011112638169117),(655,194620672491619),(657,15705333875),(658,129208120270962),(659,15705358563),(660,15436898419),(661,1085495068377948360),(662,626464158805286995980201558130),(667,124806650757288),(668,76171514199764863985188979),(669,75264155635162102235725938),(670,9187564043223227007144),(672,563012083009781840),(676,108202661326179745518772275),(681,138551351017505),(686,1657386792527913033),(687,9335169526511544508531),(688,1693419988130259017),(692,1085497266796888209),(693,136904768463029),(694,921139219441970303187357696050),(697,9187577559523090161840),(701,1121528812863619241),(702,1139543210299138205),(704,4125806661722910743014263376384913609589063714),(705,9187446934790850691186),(709,67959316865511071794822338479277752352),(712,9335043359739870642208),(713,58830449360938),(716,15054128499942016802848),(721,129207784546474),(728,1116998272918601785),(729,9187519001731743850610),(730,35738154893343),(731,13429788193594314162220),(737,1121530463808970968),(739,75264524642104469267742834),(740,1121528812594897041),(742,9335174029561348718773),(743,9335174019114646044786),(744,1135039063399170220),(748,8295815049477050233384640035700768),(751,1657386792527724592),(752,8892389116448593330290),(753,9335174015815440072885),(755,62870636662092568835793031),(761,20771621605576233774097302412956287008),(762,126458267345050),(765,309515236398254127075517857826),(770,134705409843314),(771,2373289537630070031098943830769682),(772,5131994377749018893908951772061841),(773,1139547610090717298),(774,14362001441),(776,124258908258418),(786,170161124192880507379636556270046649131042),(787,1612415116274950179),(788,1085494517749325969),(789,139104933027954),(790,136905641074802),(791,136905640812658),(792,139104060350578),(794,9298194962574374174876),(799,792358098593123057195991621664),(800,270248416054075421),(805,58035302350015978734583834),(806,206716307144808),(807,1693419988130267192),(808,206716307144760),(809,206716307046456),(810,1116998272919207993),(812,75264635322574959376261330),(813,5111746632280372434350116660756511),(820,9335137998014275797193),(821,84668234072086),(822,1711436585663037500),(825,4868253730072292988437552559284250),(827,1121522765482598514),(828,6490995069910369124448569723273248),(833,1035946122198278258),(835,1139543212648169648),(837,563016481593196636),(838,28723617905),(839,8388870173),(840,7583948832),(841,1121514514984124530),(844,864791192133902366),(845,579393721486876025016562384936),(846,6174548000),(847,5111617867775685849833351393320991),(848,13208413748962376736809),(849,120960708722802),(850,1540347076876361759),(851,14315123789751604543522),(852,247613398103517339262421909510),(853,16174686353),(854,15089887040847405711394),(855,3449143),(856,41875550106098430973608688668591390752),(857,6174670880),(858,3547451),(859,131954281152545),(861,3568541202006726980070526151502835983642263568),(863,1139544862318485692),(865,75264229273503114548084790),(867,3318043),(868,562985691509030944),(873,1139539912435540168),(874,3514655),(875,17594266599438),(876,14499591230488700059682),(878,14794739135668052885538),(879,1040449725651321031),(880,432),(882,923347885311082635),(886,3350823),(887,1139539913106366621),(890,9150449853955188408377),(891,10551929453568162258958),(892,563013732679901244),(893,3186995),(896,3350835),(897,1067471319455678578),(901,10551893412126692425745),(903,3547447),(904,2028399433919380983149711151349784),(908,3416379),(909,297137346941367964621597106216),(912,9150404801458388541468),(919,3547457),(923,3285329),(927,3318099),(928,3318109),(931,563012083009577008),(932,19647221536770239666315286),(933,12322934004626561294410),(934,10551929453568162258970),(935,68723839270941),(936,3514703),(937,1499200),(939,1080944184179867760),(943,61484137663773996925431986227134291995),(946,616567892599378012461369319538),(947,13577366650333239771215),(948,3514711),(950,132506923581645),(952,1116972981198831736),(953,193521630437408),(954,11806479192865622130736),(956,9664208929),(958,32989308665882),(961,47833453879327),(966,277330306866150144393750085666),(972,35738154827808),(973,3416427),(974,8117535768617138929778),(975,3481963),(980,66528239034471),(984,76473450479738993235148974),(986,4612231017211802509372),(993,126449676247070),(1000,11806208973589243486237),(1005,563016481593065532),(1007,9335020892325443477618),(1008,11806479192865622065184),(1011,11806479192865622130720),(1012,28455182449),(1013,1139531664151781490),(1023,307042983687456028022492430370),(1028,70730646814484620961529886),(1040,1085494517279613073),(1052,116009685147786),(1058,1139547609688113333),(1075,1139547061341495411),(1081,130306490867827),(1085,1540278906819895327),(1089,837768498281513018),(1093,98967590600782),(1095,1010267275345448851108805279782),(1097,1540357528612429906),(1102,1058472919313989746),(1106,9335151511563212128460),(1108,1135006073687965820),(1110,32989308600346),(1111,1067421837338091579),(1114,68724845707293),(1116,1135007172125237302),(1117,1139544860908757149),(1120,124259243802738),(1121,1058472919582457970),(1133,9150670557827942711496),(1139,1116971880478400527),(1145,1121528812326477993),(1152,819734300642762767),(1180,569517102317698549896393785358),(1191,1053963272775196819),(1199,32040223802813787805122570),(1206,544997681681334304),(1212,1504246261309063238),(1213,1504264403250921542),(1214,196819561537571),(1217,56630687948822),(1218,2434136759790973803798492227059736),(1223,1058473471284658290),(1226,193519415730207),(1231,8121122872),(1232,12886081569),(1233,655392),(1236,132506923409578),(1240,3547423),(1241,428),(1245,131953609809974),(1246,11437526296992653131814),(1249,14020088512500382261301),(1256,1139543212648366288),(1257,1121523864993988761),(1258,96723363592976870385516574),(1259,7870367244415686452791706793541649),(1264,1121523315976298665),(1265,3514721),(1268,990907379225952402),(1269,14020088509751536082989),(1274,86322065752122),(1276,594245071879327059109264850984),(1277,420),(1278,118761685827698),(1279,1139543208419590174),(1280,120956816351346),(1283,8117432186925086769185),(1295,3416445),(1297,1121530462063755417),(1298,12886179873),(1301,8634112156672665083962),(1304,1139547610090455154),(1305,118211057238130),(1307,9187564045425672847533),(1308,1139547610493419634),(1311,563012083009732650),(1312,1139543210634641553),(1313,9298280537014675341427),(1314,136352327729185),(1316,1116998272918429726),(1317,9150666030035837517881),(1318,1053905541636317214),(1319,136355548954656),(1321,96718677800160054364004384),(1322,132505111175335),(1323,9150670557827942449320),(1324,1035930179346415643),(1327,753696),(1328,1121523315305160857),(1329,13557252179),(1330,3449203),(1332,13651153631026661310514),(1333,7084382987553988771984),(1337,1135037413930401964),(1338,8634112154473641828406),(1339,1139544862318485724),(1340,563012083009585200),(1342,517946396431958042),(1343,124259109388402),(1344,1135043453391888414),(1346,9150639008432972570679),(1347,9298276030116244635762),(1349,30790016974870),(1350,129207784136843),(1351,1085497266260017296),(1355,1139543212648317098),(1356,1540287703248683087),(1357,963872578529910807),(1362,131954280898624),(1363,139104060407989),(1364,11585073225236054728730),(1365,1121514518809354390),(1366,1080966170586767418),(1367,1139547609419391129),(1369,1139543212648366256),(1372,14020088508102268911676),(1376,3449191),(1379,6368939089060312379133258705018920),(1380,9298280541962477576307),(1381,128657626120396),(1382,810745251450986526),(1383,360305564456271894),(1384,14765604947),(1386,8634112159971199967296),(1387,11806479223652350337056),(1389,136903694032953),(1390,188029843726418),(1391,28723126303),(1393,9335169523761758765171),(1394,435807790716356108556700885127),(1396,9187577553474769576146),(1398,9187537021625127215218),(1399,118761685434482),(1400,139103993176218),(1404,118211594494102),(1405,14094540954),(1407,413),(1413,9298244509318174679241),(1414,416),(1415,32438948806682),(1417,13356005721448725102666),(1418,1121528813870252208),(1419,17594266632214),(1421,1053960520640577650),(1422,1585329197416046624),(1426,129207784300683),(1427,1139547610493157490),(1428,9335137998015349252265),(1429,1062978720179503218),(1430,8634067136076064587891),(1432,1657386792527921231),(1435,1612345298024603689),(1436,76171182131349938308202610),(1437,139102986346675),(1438,14765605011),(1441,1121528813870227632),(1442,1044962122311000233),(1445,8671014676764995158130),(1446,118761685311602),(1448,7584055375),(1449,11437373169657520209951),(1451,8338874179505261527154),(1452,118761685926023),(1454,15906521293),(1455,118208976740466),(1458,11806208974138932191257),(1460,13208413754460270772294),(1461,1058472919582482546),(1462,517946946456313882),(1463,1504264403250921486),(1464,9150670557278186627245),(1467,35738087718941),(1470,8121024568),(1472,1121530461929537689),(1474,9187514494833447813320),(1476,626472622171607639805522198643),(1477,128657626144882),(1478,120960709116018),(1479,9335174026808475754610),(1480,9298240006267967611082),(1483,118761685827607),(1484,102265051635847),(1490,76171514199764863649734771),(1491,1135041810433212531),(1495,139104597278893),(1497,14765604891),(1498,14764564507),(1499,13651113095330338922551),(1500,5050894460773731803735194545209366),(1502,1121523315976626377),(1505,136903694131257),(1508,9150666051479267508390),(1509,16106790942),(1510,517973337956999210),(1512,75264524642109965081100456),(1515,9298240006267967209642),(1516,108203325485551235583762470),(1519,579425458704555253046377447483),(1522,1139544862318362829),(1523,1040455773099180166),(1524,1085494518957662409),(1525,1121528813870317752),(1526,131953878056992),(1535,1810464),(1543,1139543212782485714),(1545,131953609588768),(1546,1121523315238314134),(1547,9187500967539139477657),(1553,1085496718383489169),(1557,11437499272096421175334),(1560,30225396254380090508771338),(1563,1121528813870399654),(1565,187),(1568,76472675437228434505547921),(1569,98967590600734),(1570,864790096045736000),(1572,9298244509318241452204),(1577,127008760971335),(1578,1139539913509036205),(1588,1085496717980590253),(1590,14295900304),(1594,1085466478122246174),(1596,1121528814205984944),(1600,136903225057464),(1602,11437499272096421175318),(1609,562985691509047338),(1617,123617129618052973334986786),(1620,252569993078367505851036745734),(1624,1121530463808970936),(1627,792729752825872427),(1628,1085494517749383337),(1632,35738154893344),(1637,1693419987324641335),(1642,74960116241692341310070841),(1643,1121530463137374361),(1644,7505189786293508112291037849018378),(1647,75264524664630713406521488),(1648,9187500967539676381337),(1649,9335174030110903369933),(1653,12886147105),(1654,76471642491624498616574016),(1663,128657626120331),(1665,12322934004626561294350),(1666,1035945574924869696),(1672,10469515297),(1673,864771402066083873),(1674,12885540897),(1675,139102315061402),(1676,126456722931745),(1683,120960373588107),(1688,9187564043226314383574),(1693,128655746220065),(1694,1040455773166362759),(1697,62870636635070971071570060),(1700,1139543212648112304),(1702,7084401006900166336668),(1707,1139543212648104124),(1710,193),(1715,10551803340134145040398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2401217 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5c21d87530129 0x7600888fb003a 0x74034c691120d 0x268a008c01111f6) (w 0x6dc108401d954a 0x7642358bc90746 0xb404381b3080a 0xb61c28525051e)) (q (w 0x29fc23981410741 0xb943a440878a4a 0x59e0c08010812b 0xb40ec810902fd) (w 0x119c062402d8a4a 0x3a43c1887b078e 0x1da43a982ef018b 0x221429f88fb1366))) (q (q (w 0x242c001860d11c2 0x263a0bac01102ce 0x26cc115876915ba 0x118c26a8b2b1672) (w 0x13dc27e84fb0726 0x31120bcc0030c1a 0xbec23884c700ee 0x1a941d0407783a2)) (q (w 0x26cc3b4807705de 0x18340b781190bc2 0x344c01980290006 0x28940bc8a010872) (w 0x33ac4d0817502ce 0x9a443d40298022 0xb417783a108c6 0x10e45008d130052)))) (q (q (q (w 0x33ac512816f02f2 0x5d400880030c1a 0x55c3ed88de8023 0x1ad439081231552) (w 0x2372014c6e11982 0x6045ff402d81b6 0x137c37283888067 0x9ec1ce40778266)) (q (w 0x46647a88dd10a6 0x59e43383891595 0x8bc01481db1171 0x46457f872503e2) (w 0x59a014c6e10d6a 0x359a0b3c52317d2 0x16c437a8721086e 0x10ec4d18591094a))) (q (q (w 0x219c565846302ce 0x1b5401981190052 0x1b8435a89b30ed2 0x352014c0110026) (w 0x79c16e81ff027e 0x9ec1e987e71926 0x228c47a88dd12ee 0x19e408b85d312a6)) (q (w 0x4c0088aff0e4a 0x229c4ab815482eb 0x21f41fc415591be 0x1f9c56b89eb11a2) (w 0x4fc0aa861514a6 0x1abc57f87d90e4a 0x5d408e808913f6 0x59c0aac1170cf2))))) (q (q (q (q (w 0x2bfc39285d30066 0x3ea0bac0110026 0x91c65c84610326 0x1e6416d82f319aa) (w 0x15f433f833b1982 0xebc248848b091e 0x219c1698acb165a 0x1c94014817502aa)) (q (w 0x442e9801315fe 0x77c0a540298066 0x76c615833f067a 0x236452583d907e2) (w 0x2bfc392889b1296 0x2cc2019c9fb0d5e 0xca07dc5310a66 0x6a0aac53f0d22))) (q (q (w 0x23342da839904f6 0x55449288890b62 0x27ec3578aff0e4a 0x76a019c53f0066) (w 0xcc5f6401b8036 0x6040148013149e 0xce27385148053 0x59c56586a50875)) (q (w 0x794164415590ce 0x1bb4651864f1856 0x9ec30a89eb0b32 0x1da4019815482cf) (w 0x23240b3890d1366 0x1f644fd86af0ea6 0x23ec57f87770f9a 0x23fc470890b120a)))) (q (q (q (w 0x1a429f8011110a 0x312019c02911f6 0xc30689b30ed2 0x3143a982ee818b) (w 0x238448588fb0066 0xa629f8029110a 0x78a019c1ff0649 0x24c440588e7089a)) (q (w 0xd0413a87d0818b 0x55657f87250246 0x13f460783570bdd 0x1540a3416788ee) (w 0x47c51986a31636 0xd0c3f382750566 0x11dc062816712ee 0x91c57f87770e4a))) (q (q (w 0x24c44a988a307a6 0x10ea02ac15510a6 0x29140148055005a 0x24c400988dd11ea) (w 0xb65228a4f0022 0x33fc0d581ad1181 0x15623b84fd1402 0x2392062c36d1595)) (q (w 0xb429f88810102 0x203a040c5d30026 0xcec0b384b10e06 0x55412380d101b2) (w 0xb941f887490b6a 0x1e345be4147805e 0x278c49988a70a1a 0x2b7c10f8343067a)))))) (q (q (q (q (q (w 0xbc17280890b6a 0x5ae072816a82cf 0x174c29f814702cd 0x2084520834a828f) (w 0xb9417680c704be 0x297c2738b8b0b22 0x440098081028e 0x252063c029005a)) (q (w 0xccc24e409581d2 0x2b5c210887d05e2 0x38407383430fce 0x65c34f844901d2) (w 0x1f3408b867902a6 0x297c4d18aff0e4a 0xb421d80130a7e 0x51c06381758022))) (q (q (w 0x4c01680290102 0x128421d40818ba6 0x4c0408386818f 0x19ca032c0650103) (w 0x47c1ea896d00aa 0x1d2406884a10976 0x15601782e508ee 0x15421d809501a5)) (q (w 0x4c016802900ca 0x23c202ac0110102 0x59a032c6f512da 0x34a04ac02f06b2) (w 0x19404a817506b2 0xb4014853f00aa 0xb60c080810026 0x290406240558ea6)))) (q (q (q (w 0x1961c3825f1042 0x16636b8059162d 0x16407280df00f1 0x243403280688103) (w 0x1fe412e80810b32 0x2f423b813f0a36 0x241447088ff110a 0x23ec07b879b1192)) (q (w 0x10ea034caff0eee 0x23ec464806901b6 0x71419082ce80d3 0x155428d816d0b26) (w 0x15c45438433086e 0x139c1f584f70a26 0x27ec3578aff0eee 0x1da443d846301d2))) (q (q (w 0x2563c183bb1366 0x2545c58a01039d 0x23ec48288e100ca 0x21ec23189a1144a) (w 0x18344d987691192 0xa402a80690006 0x2da04ac02d0022 0x103c1fd851b1626)) (q (w 0x280456584db16ae 0x241c5a884e70906 0x1e0c23183bd012a 0x1834512817710f6) (w 0x1da43cd80690006 0xa447d89b301ee 0x2324008890511fe 0x231a014c02d00aa))))) (q (q (q (q (w 0xe145c4402d870a 0x190202ac0290a52 0x47c45640698682 0x123c19d8d17012b) (w 0x13f40298a770d02 0xb402a80691076 0x16e45c48a9703fa 0x231a016c0290a52)) (q (w 0x1c2c1fc40538026 0x1f441a28069042e 0x1c9441d8b770246 0x1ad44d986d515fe) (w 0x237446888cd0dc2 0xc8424e405590fa 0x169c2da8bcd05e2 0x184c33f867b0676))) (q (q (w 0x180c2fe827f04ee 0x15427e8acb08c6 0x237443e88d714ea 0x14c00988d511a2) (w 0x219c01689fb14ca 0xdca016c5d30052 0xa9426c8b990572 0x1a1c10784a9151e)) (q (w 0x18fa029c55f0b72 0x15601688f50992 0x91c12d825f0469 0x8408482c100a6) (w 0x16745c4820d005a 0x14e01485290b72 0x13f453b8613029d 0x2a5c0fe805500a6)))) (q (q (q (w 0x14e01680290a52 0x23d402ac6f500cd 0x37c19340698582 0xcfc0e381c904ba) (w 0x26f428e8749067a 0x20d4423872103b6 0xb0408c884b109a 0x27ec3578aff0e4a)) (q (w 0x55413d86e10d6a 0x2a1428e8960818b 0x19fc19d8cc103b6 0x118c30186010c26) (w 0x299457f87251596 0x314421411993f6 0x9ec0aa811909fa 0x3dc3cd886700d2))) (q (q (w 0xb6014802d00a6 0x5a2029ccb7065d 0x1a9c218832300f6 0x93c0728cc1067a) (w 0xf4c09a80b30496 0x24c4197838511ba 0x25bc47a88a312a6 0x1b8435a89b30daa)) (q (w 0x2fb2059c58700d3 0x49c0ca40c5805a 0x1aec19f81c70e16 0xf640ed87491856) (w 0x257400988d91496 0x1c94496889b1296 0x1abc4d986d515fe 0x32a208cc02913f6))))))) (q (q (q (q (q (q (w 0x92c12780e5067a 0xfc409a81db137a 0x251444a88d504f6 0x1abc57f87251252) (w 0x1a4407f414793f6 0x2cc08c832f070a 0x652059c0c5005a 0x3304350825d067e)) (q (w 0x292c46c851d0e92 0x2b04496895d12ca 0xa407b879b13f6 0x93c00f80c2818b) (w 0x2da412e834f0496 0x14342258b1d011e 0x23344688a7517b2 0x1e6c57f877711ae))) (q (q (w 0x27ec560855b12fa 0x293c062814706b2 0x2cc07b801317da 0x6a00fc029005a) (w 0x235413d83f105ca 0x1c944ae8945112a 0x6e4fd86af15fe 0x231c37a83350bb1)) (q (w 0x239430a85990026 0x220447a88f711da 0x2bfc3e6877711d2 0x19b2016c029003e) (w 0xc8c385408f840e 0x7240ef80d50d4e 0x76c4de833d067e 0x237c4ab88a704f6)))) (q (q (q (w 0xbc410340b392c6 0x1f9c56b866d10fa 0x185452981c10686 0x45c08080890166) (w 0x1c942e9802d0026 0x1b5457f87d90eee 0x7c4fd86af1366 0x1a9a016c0290b0e)) (q (w 0x18543d440898646 0x23d447888f711da 0x25c434889328167 0x6c3d48a4a8187) (w 0x4c30a83431982 0xa405980c300d2 0x6e0168587003e 0x1acc2d5845508b1))) (q (q (w 0xfcc2cc81f50d16 0x1bfc38086fb0e6e 0xb0408e402d8dfa 0x17fc055802d0502) (w 0x1f345328ad70ac2 0x27ec2e9872f13c6 0x18544d983c915fe 0x23b451580b30dc2)) (q (w 0x220447a88ef11ee 0x37c303402d91d2 0x180c2ff833d067e 0x76c3508a8b16a6) (w 0x4c46f827b05ca 0x1cbc3878ac114ca 0x25ac370851d13f6 0x258c4bb8957114e))))) (q (q (q (q (w 0xa400f801b005a 0x27ac10485fe80d3 0x163a055c8a312a6 0xbda059c1ff0b5a) (w 0x254c05582050c3a 0x299416089311146 0xd0c66081e713f6 0x1d406a40ab8d92)) (q (w 0x55c16e81270d4e 0x79c05980ab11ba 0x278c3ec86b50f36 0x3dc3648cc10daa) (w 0x26cc57f851d0dc2 0x254c451896112d2 0xb403483430ba6 0x2ae014801f0036))) (q (q (w 0x13b417682f1011d 0x1b2434e8cc10fb2 0x23e44b834315fe 0x234443e856101e5) (w 0xbb417889eb11aa 0x1f6427684e905ca 0x1a74660808f0f9a 0x4c30a834315fe)) (q (w 0xb42e980690156 0x1a6014801f0036 0x16a4047c55d0841 0x25bc55c80ab8b16) (w 0x254c451896112d2 0x31657f87d90f56 0x27e2079c3a512c9 0x3cc3da895d0ac2)))) (q (q (q (w 0x19b427684e90446 0x31430a8ad70d3a 0xd0c36487e703ce 0x1c943e687d90186) (w 0xa4016806915fe 0x164a00dc01b003e 0x15b418d858f082a 0xcfc35687a70f92)) (q (w 0x7e4fd8a65067a 0xb60ff82230b1d 0x7c0f481df015d 0x1a628e8cc103f6) (w 0x3162d3847f0729 0xd4427382590ff1 0x16e42e984a90d02 0x20fc12d8cec81e7))) (q (q (w 0x22b408f8123041e 0x2dc40fe80f30676 0x23842948b89152e 0x1952079c0290036) (w 0x58438840ff8026 0x13418f8219162e 0x2b0459b858d179a 0xc22080c2a113f6)) (q (w 0x8943ff84190836 0xa8407f80fd0202 0x242c47088ff110a 0x2b0459b80f70f36) (w 0xa400d890313f6 0x4065da844081ff 0x139c5d983850c95 0x163419783fb14be)))))) (q (q (q (q (q (w 0x241456a80f70f36 0x874080835c822f 0x9dc23a410191c2 0xd3c08087ff0c32) (w 0x3fc08b8a5f09ce 0x3cc56a8905166e 0x240c48588e1110a 0x27ec56085d3121a)) (q (w 0x3dc3cd86e10d6a 0x311207fc0290036 0x158c329411984b6 0x1864052804f0362) (w 0x5a423a8603002a 0xc7c10c831b162e 0x22142c68bcd009a 0x1f3448188e111fe))) (q (q (w 0x29944d986d515fe 0x2b5407b879b13f6 0xa1452f404d920a 0x243419d804d0b4e) (w 0x48c27e883e809b 0x13e470835d0202 0x48c279848115c5 0x296273890d11c2)) (q (w 0x5a400a827f0919 0x29458b88ad0efa 0xd3c2db87a50e82 0x45c2d3804f14be) (w 0x174c48588e1009a 0x1b8435a89b30daa 0x2b5407f80f70f36 0x243407989050052)))) (q (q (q (w 0x1a4447d404d8036 0x6c026801c809f 0x48c3af883e809b 0x27ec53288e1023e) (w 0x14a052c0f70f36 0x4c4644053848e 0x23ec079c5990102 0x238447f8885024e)) (q (w 0x6c57f8777009a 0xd241d5864c81ff 0x19b44e184ed09d2 0x185447088850d16) (w 0x40657f87d90f9a 0x166403d827f00f1 0x167c0fe88fb161e 0x5a400a81010b4e))) (q (q (w 0x221429480ff162e 0x13448188e111fe 0x1b5457f87771216 0x1e6014801b1366) (w 0x185403c801317bd 0x6c470890b009a 0x4c02a401b8052 0x522026c8f711ea)) (q (w 0xe1402ac8dd01d2 0x1a8c21d8961065e 0x47c4bb885309fa 0x59449c40798246) (w 0x13f43a4831d0d46 0x235452c82e503b6 0x3fe57f8725023e 0xbc05e863f0a4d))))) (q (q (q (q (w 0xf044eb84588203 0x1a9c54c84a5067e 0x21f419184630eaa 0x39c17682f109be) (w 0x54c273841701d2 0x268c28a866b00ce 0x4c07f81010876 0x1f343bb8725023e)) (q (w 0x174c4d9876915fe 0x45e074874881ff 0x3fe00d802901fd 0x24ca08ecbff0d45) (w 0x139c26f84631532 0x47c08e843b0a2a 0x26cc3b48aff0eee 0x13403c80ff12c6))) (q (q (w 0x213a07fc0290036 0x1a8c68b84e70856 0x47657f877708ee 0xcbc1c2810d1495) (w 0xf7405b8487133e 0x3a426f8463094a 0x54c33584e7082e 0x47421d89a30a2a)) (q (w 0x2bfc3e687770246 0x13403c89b30ed2 0x3fc014801b023e 0x255c0378962816f) (w 0x5944c1410d92e2 0x2dc086411d86ea 0xa4026807901fe 0x3524217404d8036)))) (q (q (q (w 0x18143d8407995e2 0x2de2dc8a770d02 0x31e06880e9018d 0x1ec127824b09a1) (w 0x1746a640ff87a6 0x16e412f84a914ae 0x19a446d410d8042 0x107c47841478b72)) (q (w 0x1bd4074843b0202 0xa447a88ed118e 0x101429341498036 0x11dc05e8b8d00be) (w 0x10ec41784fd0fbe 0x55407480d910a6 0x1aa20a7c0d111ba 0x224c03d850d0906))) (q (q (w 0x19c20b85150b62 0x234443e89a30a2a 0x40421d874d01c2 0x5a400a87690eee) (w 0x5240a789b30daa 0x13458b8aff0e4a 0x386014801b0026 0x10142ca849500bd)) (q (w 0xdb422d833b13d2 0x2be434181db0a4e 0xbc05e84a115de 0x1bc46c405f88ee) (w 0x10ec3a6832b11a2 0x5240a780e100be 0x34457f87250036 0x4c58b89b30daa)))))))) (q (q (q (q (q (q (q (w 0xdaa02fc04d0052 0x2bbc57c8527089e 0x10ec4188477017a 0x55407480d910aa) (w 0x34402f88f711be 0x6c0148013162e 0x4bc197404d809a 0x1be05e8a9a80bf)) (q (w 0x2be40a3836d06ad 0x14421d40e188ee 0x3302070c0d101c2 0xe5a080c8dd04ea) (w 0x66409584e706a6 0x12c05080e709c2 0x1c9408e898307f6 0x28608f8aff0fb2))) (q (q (w 0x39e29a85330cd9 0x2a2c36b80a708ad 0x1994281813d014f 0x239406888c71102) (w 0x12843518afb0bea 0x6c026802908ee 0x56408f80130dea 0x47658b8013118e)) (q (w 0x1d3c5c684fb1079 0x2bbc40c836b080a 0x149c08e80d101b2 0x13400d8029017a) (w 0x56400986f5118e 0x1dc208ec013118e 0xb1c25080f101da 0x9d42938721023e)))) (q (q (q (w 0xbc05e815514a6 0x2bfc39283431982 0x10ec02a896081e3 0xd0c660865501e2) (w 0xa40268013023a 0xf7425240558036 0x137c04e84630842 0x268c33584e702ca)) (q (w 0x154529887d0a2a 0x1ddc392811f024e 0x39c4d987690daa 0x3c421d8aff0fb2) (w 0x4741a18cc10caa 0xa400d804d0026 0xbb4051828280ab 0x9d43be88ad162e))) (q (q (w 0x1f6407380550202 0x1b2457f8cc103ce 0x134009811d0686 0x26a431a404d8036) (w 0x245af82c713d2 0xb4c08c400988ee 0x1e468b84fd016e 0x3cc4864055825a)) (q (w 0x49c41f805500f3 0x23fc442811f0246 0x15657f877711c2 0x38404085991219) (w 0xcbc03d83851192 0x1b5402a8b1702d2 0x221457f89b30eee 0x13401488e111fe))))) (q (q (q (q (w 0x15602688fb0036 0x15602a804d0039 0x2764c1801300a1 0x1a8c2318a990875) (w 0x20fc03c84fd1a2e 0x221408f8123024e 0x1ddc48188e111fe 0x1e64d9876915fe)) (q (w 0x2322051c3850179 0x28c21d874d070a 0x149c00d8079065e 0x13402a89b30daa) (w 0x6e02688fb0052 0x4c177404d8302 0x3414306878300ab 0x6c02680290006))) (q (q (w 0xcec6408d568037 0x91c0fd879905b6 0xa92026c9d11566 0x16e44e884010c6e) (w 0xee4180834a80f3 0x2fac0c28a6a8147 0xb542728d31162a 0x8f413740b78ade)) (q (w 0x3861198b1514aa 0x14f412f82fd17a1 0x15bc1198b150c52 0xb5425e830081e3) (w 0x3c62b780f1054a 0x7cc038852b0a59 0x8cc58a8ce301c2 0x1c62b78b271472)))) (q (q (q (w 0x31b420083ed0049 0x15bc3158a3900e2 0x3862bd85c6804b 0xe62079c6370695) (w 0x2ab44724101849e 0x40617081008233 0x160a03ec07d02d5 0x17bc2f885bb0af2)) (q (w 0x1f9c2ac83a8823b 0x4ae1a185410df2 0x47612f82a50239 0x239433b813f0fee) (w 0x14e426083b4825f 0x2e9420283b8828f 0x5260a384df09c2 0x15cc1dc8ba70969))) (q (q (w 0x3c405b414f9686 0x2de2b7804d0a46 0x1f9c12382db00d9 0x2e4427041538fc2) (w 0x1a042e5888a82af 0x63401541598b9a 0xebc26084ca8057 0x4cc3724161875a)) (q (w 0x59e2368b8482cb 0x2ba20b5c4c11591 0x5b623b862b031a 0x15bc03c852301e1) (w 0x22d40538b1680f3 0x53c22182db01a2 0x1aac58a806d056e 0x4fc3fb807911ee)))))) (q (q (q (q (q (w 0x1e646388e51102 0x10ec074810b0ded 0x231c4d986d500f2 0x28a03cc01b11ca) (w 0x30dc5f4823d1686 0x15bc1c3804d0a46 0x184c0628c78809b 0x170c0c2834305b6)) (q (w 0x28e05d88df17d6 0xadc0a782db0181 0x4fc406825f00da 0x2bfc39281531266) (w 0x6c02683870146 0x161c067404d80f2 0x237c4ab88a71266 0x1ad40f681530a46))) (q (q (w 0x1b8405b87250d5e 0x13421d8aff13f6 0x1a1a026c01b00f2 0xde203cc5b9099a) (w 0xd2a051c66104fa 0xcec24b82a507ea 0xee405182db1982 0xcbc051c25f1482)) (q (w 0x29e472813f0fee 0x2de2dc8109151d 0x1474034802d0451 0x91c05b8805005b) (w 0x200c40087f107a6 0x14a42e9813f0fea 0x19944fd8a651582 0xdb42218304816f)))) (q (q (q (w 0x56c26083b9132a 0x1ddc32480a3016e 0x28e053832f15fe 0x150a053c10311d9) (w 0x29d41e2806915b6 0x235446880bb11ae 0x27ec56086270c92 0x32c12f807901b6)) (q (w 0x24a205bc6650ba6 0x2dc19740c18206 0x28c21d80a70182 0x4c02680f70f36) (w 0x85c3cc40a38036 0xffc0e38c310406 0xa745e6858d015e 0x17c444185a70ab2))) (q (q (w 0x97c47985690b92 0x28ac19782a511d2 0x4fc3b687f711de 0x23b447288c70696) (w 0x352057c1670a52 0x2cdc2e486c3053a 0x29d452186c90166 0x237c46b84230fea)) (q (w 0x2354468887d0176 0x2de4fd8ac10ba6 0x79c060c2dd01a9 0x1b243f3851d0166) (w 0x200c40087f1100a 0x31657f8725101a 0x32e4a380f512d5 0x147403481ff0451))))) (q (q (q (q (w 0x2b044b18957179a 0x33e0af89fb14ca 0x39c0f382170181 0xd0c36487e71926) (w 0x169c065815f019e 0x9ec062825f0ad2 0x19241a5876d016e 0x2bfc3ec87250ba6)) (q (w 0x2bc09f832f0a52 0x288a05bc16b02ce 0x17fc40f82db0c26 0x147413d80cd0fce) (w 0x24ac49488cd1266 0x2bc1a5876d016e 0x2bfc392816b02ce 0x2be29489fb14ca))) (q (q (w 0x2de06d810311a9 0x324c03981c500a5 0x9ec37b80c90d92 0x29c05b88cd1266) (w 0x1e6c05180af0876 0x27ec07b86d50d5e 0x4c00d804d1366 0x7142318bb8809b)) (q (w 0x30542aa84b301a2 0x2fb2029c575079e 0x94421240a3809a 0x19740a2819c814f) (w 0xedc236849f0b82 0xd2c1aa8637092e 0x4245de80af86da 0x3060918ace816f)))) (q (q (q (w 0x3160d681d30a6d 0x196426086d30771 0x17fc301861308c6 0x2da067c51b0a46) (w 0x252a05bc1090772 0x3c657f83d3084a 0x1442781650ead 0x2ef41b683370d22)) (q (w 0x9ec06781551a7a 0x40e19789fb14ca 0x222c19b837102b1 0x22ea085c9e1177a) (w 0x13f4197810b0c72 0x33c05b81031086 0x2994609815504f6 0x13400980a313f6))) (q (q (w 0x24421d40b78036 0x33e21d80d301d2 0x2de0268013016e 0x1d5c05f83d1172d) (w 0x1abc4a5800507a6 0x1a4437086b513f6 0xb8c2ac800a817f 0x69444a8c2b0a8a)) (q (w 0x27ec56086af033e 0xee405f80ae8017 0x161c00d8b250212 0x2594016830e817f) (w 0x2fc348895d1296 0x2b043328649065e 0x3dc3cd89fb14ca 0x207a016c01b0a52))))))) (q (q (q (q (q (q (w 0xb6c1898cc1074e 0xee4422888b01ae 0x210c27e86ef0212 0x2d7433d40bf82aa) (w 0x180c3098463114a 0x24ac28e80d78bfe 0x24a442184fd017e 0x55413d800b005a)) (q (w 0x299402680d30146 0x2dc294801313f6 0x26c21d400b8036 0x13400980b70016) (w 0x8fc69381ac8017 0x196425a8b590932 0x15d41a5402d88da 0xb42016c02d1486))) (q (q (w 0x6b408f8083196e 0x20ec1f58077079a 0x91c06880b90182 0x152c35884b90966) (w 0x101452185590a9a 0x2ec01683ad0766 0x148c46388df0686 0x23644dd80a70fea)) (q (w 0x66a041c8cd0176 0x2bec01e83eb08be 0x1cc05a80ed09be 0x6cc23c81f7096a) (w 0x2a4206403d964a 0x12d426e894f01f2 0x1ce1f5834b08da 0x287c3f38bc30cd9)))) (q (q (q (w 0x1d9c3db87ad0e5e 0x16a41a18a430ab2 0x196c09c80730766 0x278469e803d11ae) (w 0x1fd41978083177a 0x237c46c89bb014e 0x13446688c70176 0xf600d80130016)) (q (w 0xb7410b8125064d 0x324c5b681cb05c2 0x25c407883430fce 0x2bfc392889b1296) (w 0x1b5403e86e10d6a 0x229a039c27b1366 0x6840d28897147e 0x1ce34880728107))) (q (q (w 0x134005803d0146 0x1314283812a8137 0x1f9c274881f05ba 0x33407a84110d92) (w 0x23944448933125a 0x2bfc392809b124a 0x6c005804d007a 0x26e02180d2807b)) (q (w 0x134009803d019d 0x34c0398bec807b 0x1b2408080aa80e7 0x24cc49680f50822) (w 0x24a449288e51112 0x1eac39280d300e6 0x134005803d15fe 0x48466f403d8026))))) (q (q (q (q (w 0x6ec1c38b5d171a 0xac23b856f0a76 0x1ce05e852502c2 0x2d428484e70f39) (w 0x132c57d811f13ea 0x3442a587650c5a 0x11dc5778b4d13fa 0x47c56740a3817a)) (q (w 0xee440c8afb01b2 0x11dc08c80a3098a 0x11740d640a3805e 0x16cc03b882b014f) (w 0x144b8884f00c2 0x3ec07f407782c2 0x1f403b81f70106 0x26cc0aa87ab0daa))) (q (q (w 0x1494015847715fe 0x24b4088892a80ef 0x1dc49288891266 0xac29280730146) (w 0x4c324802f017a 0xbfa015c01b007a 0xa4401280651042 0x2d2c18a4025870e)) (q (w 0x1962b7825f1042 0x23340a689010dad 0xe1c01280650086 0x10ec00d803d0026) (w 0xb6c3e840258056 0x13f427c803f1076 0x10ec012809a80ef 0xc62012c0130056)))) (q (q (q (w 0x1dc3058a3108fa 0x237a015c02f118e 0x10ec468802b012e 0x149c57f8725005e) (w 0x10ec1e2898300a2 0xae46a88cd005e 0x12d425c846d0dbd 0x10ec349881e805f)) (q (w 0x14606880e901b2 0x46a03bc62d1701 0x9c416d86111072 0xdc0e282cf059a) (w 0x101424d834b08d6 0xa4a01bc5250816 0x26e3058a3108fa 0x180c2ff848508d1))) (q (q (w 0x68410080010eb6 0x299413d8a7d0a3a 0x26cc36a874d13f6 0x28e58b80e501be) (w 0x68402282190069 0x545b68a7d01be 0xd60d28150802b 0x231a022c0bd0875)) (q (w 0x2dba037c52700de 0x12e03d81690096 0x1ee23c823f0969 0x2a6432869110e1) (w 0x21b45268a81176d 0x75c19740ab90be 0x2de12d832e816b 0xcba05cc241065d)))))) (q (q (q (q (q (w 0x31a419740bb8476 0x306576832e817f 0xcba066cb25065d 0x34f419740cf93c2) (w 0x37e2f3832e81a7 0xcba076cc55065d 0x2b9419740f1968a 0x3ee566832e81f3)) (q (w 0xcba07fc3f5065d 0x82c19741038a32 0x26604c832e8217 0xcba08cc20d065d) (w 0x2ca4197411b8372 0x436086832e8243 0xcba032c065065d 0x4741974123825e))) (q (q (w 0x4ae001860c823b 0x21a442b811310ed 0x4be2bc834a8227 0x3ce2ba80f30cb9) (w 0x29a2083c537020d 0x14fc0ea851f04f6 0x27ac54081c28273 0x16a44e181b10166)) (q (w 0x29941f987850272 0x1e7c2b285670fb2 0x1fa401c8aff13f6 0x215c29f886516a2) (w 0x21d443b887110d2 0x21d420f88708073 0x357400d8a4910da 0x1aac4d041398582)))) (q (q (q (w 0x1c9408f863f041e 0x167c0fe8aff14fa 0x218443a885f0a52 0x4e42dc8d5d0036) (w 0x4b4181805c828b 0x4b463a856880bb 0x16e44308d111342 0x278c0868102825b)) (q (w 0x174419863f0e5a 0x5142dc8631025a 0x6c43a88610272 0x44c660405d9aba) (w 0x218442f88770686 0x22bc2f641039aba 0x121412284430a22 0x332c54c8559133e))) (q (q (w 0x1f343b4812b048e 0x2bfc4d98cc103d6 0xd0c081887110ca 0x2184524805d10ee) (w 0xb0442f887510da 0x22a02ecd5d0036 0x156453b89d109ce 0x22e4cf8b7d0c26)) (q (w 0x7200ac01502d1 0x8c27a41039aba 0xa6426d4023971e 0x1d2c0df83fb08c6) (w 0x4ac0748d151a0a 0x26cc3a881030006 0x35744308903120e 0x3574005885e821b))))) (q (q (q (q (w 0x2e6ae800a8227 0x2a2096c69110c9 0x2a20a2c10d0016 0x5140b680410086) (w 0x177a0a6c05d0582 0x16740fe85a7013e 0x1d2c68183fb0b4a 0x14a40c088651796)) (q (w 0x1c64275812b021a 0x1d4457f87ab01ee 0x53468c86b71366 0x1404006409f9aba) (w 0x289404f8023083a 0x1746ae814d19d6 0x14d429785fe801b 0xb6c06e818e8047))) (q (q (w 0x4ac51c8b27083a 0x5c0cf8088813f 0x5e37b80c90e9a 0x3574470803d10bd) (w 0x13a404083be8113 0x23ec0e08b1d0096 0x241c486886101bb 0x161c6ae88851206)) (q (w 0x26c457f8777001a 0x8c4d987510dc2 0x22413d89fb14ca 0x1a9c1918014821b) (w 0x1d2410f833d01ca 0x1b844d885b503f6 0x9ec4fd8a650046 0x3d401e8876802b)))) (q (q (q (w 0x27ec5328023021a 0x9ec00685871aba 0x2e4456840e58112 0x25ec07483fb037e) (w 0x26cc3a8890710c2 0xafc2738a06821b 0x167c28785a70076 0x324c5b681fd023e)) (q (w 0x34541e2810d0686 0x13ac13d85530256 0x14a40068d5d1a32 0x1dcc472403b81ca) (w 0x23dc478868d13c6 0x1d4406e40e5801a 0x1b844d987771362 0x241c486886115fe))) (q (q (w 0x357444288ff1206 0x151a06ec00d0b0e 0x1fc2ea89290032 0x2b040be8625026a) (w 0x1f6407386c913f6 0x9d409386d705ba 0xd0c57f87250fce 0x16401a888e8033)) (q (w 0x644ae892d00fa 0x2b044d88275024e 0xb1416181a313f6 0x1ad416e8ac704f2) (w 0x1f9c36481e70dc2 0x2bfc3ec80e70e4a 0x1dcc43240198686 0x30c00c805990e2))))))))) (q (q (q (q (q (q (q (q (w 0x192457f87770b0e 0x37401d805d001a 0x1414209401981ca 0x2bfc3bb8aa500ff) (w 0x154c4d987690ea2 0x1fa061c12b1a2a 0x30c09581811796 0x1da43a88aff0eee)) (q (w 0x189c68c85531366 0x4ac4fd8ac11a2a 0x6401d800d1aba 0x1dc0978660801b) (w 0x13442f4019883a 0x1afa01dcd5d11c2 0x2dc267833b0c72 0xd540fe8d49064a))) (q (q (w 0x1363b685b9152e 0xee456481670695 0x23ec06d886080ef 0x24cc06d887680ff) (w 0x104061c07f01ea 0x2994011804d00ee 0xb0437089fb0d6a 0x9ec294876d0b0e)) (q (w 0x3402e8d5d0076 0x1de3c18860809b 0x14444bc40dd8256 0x16942d383fb057e) (w 0x37464981fd0b3e 0x1e44d985530ea2 0x34541e2827b0d56 0x4ac68c84eb1342)))) (q (q (q (w 0x3402e8d5d009a 0x3d447d404d8a52 0x27ec53280231266 0x4743fc407984f6) (w 0x1fc0208677027e 0x1341608d5d11f6 0x102072c05d001a 0x239442f8123013a)) (q (w 0x10141e6409d91da 0x210c08f8019075a 0x55458b881f05b6 0x219402880610fce) (w 0xa4457f87251266 0x29a028c05d001a 0xa4405e8009026e 0xc4c3f388a88013))) (q (q (w 0x2fc3b6801905b6 0x260a053c2910662 0x47643b896301d2 0x2b1c43687c30a91) (w 0x39c17082dd01b6 0x4741a186c90fce 0x2402080a70a36 0x2bfc3ec87250b0e)) (q (w 0x27ec56086e10d6a 0xa44072809d00a2 0x13402e800d0582 0x1b2414488308013) (w 0xb8c1d38b64814f 0x2bfc39288771062 0xd4161822081b7 0x2b1c09381250646))))) (q (q (q (q (w 0xb8416e827500fa 0x209c40988231022 0x36c03083430fce 0x19242c38009014e) (w 0x26c457f87250ba6 0x27ec56086e10d6a 0xa44072809d00a2 0x13402e800d0582)) (q (w 0x4ac1e280768013 0x4a400086c4806b 0x1df40e580e301d6 0x637086b51516) (w 0x14619880bf1885 0x17ac00c85bd182d 0x146c2a185591846 0x1aac0c0811b00a2))) (q (q (w 0xf144fd8ac1006a 0x34644d08ceb1a2a 0x357402680090256 0x13aa004c05d001a) (w 0xb04077400d9aba 0x666ae80090022 0xcf40ef819f0295 0x33040fd8c2b067e)) (q (w 0x299401186e10e1e 0x72a01ac27b13f6 0x1b9c14a86d9067e 0x159c30c8187039a) (w 0x1c6438780eb01c6 0x1b845458b7d133e 0x13613d8d5d01ee 0x1a6400c812b0a7e)))) (q (q (q (w 0x217c43882c110ea 0x44434885710c2 0xe0a00ccd5d0012 0xb0443a86990116) (w 0x646ae80090022 0x246ae801107ae 0x666ae804e8023 0x40a027c41d155d)) (q (w 0xd442f40518016 0x24081853f00a2 0x310c027881080bb 0x3b406781090016) (w 0x17417180110012 0x14c057405d8206 0x240088d5d0772 0x45414f80c480a7))) (q (q (w 0x101408c8aa70276 0x2402985bf09f2 0xd52029c51b0022 0xd2030c5750b82) (w 0x18429b40778a7e 0x13c20e8a610cc2 0x1dc16d82e31022 0x14c131805110be)) (q (w 0x17408180110012 0x14e28088ba80a3 0x17620e80f30cc1 0xdbc02785bf0cf9) (w 0x18e420040618c72 0x16e409089d10a7a 0x44028856f0042 0x7bc27140518012)))))) (q (q (q (q (q (w 0x1de2bb85510a9e 0x13c30480071a25 0x26846758a250532 0x1dc0b780ed019a) (w 0x440018d5d08a2 0x3382003c0510012 0x98c14c805d0dde 0x33ac51280610006)) (q (w 0x14400480111aba 0x5c40fc88ba80a3 0x18e40298639009e 0x1e0288006809f) (w 0x1602028c04310bd 0xcfc01a88a705c2 0x8c192807f01ea 0x161c6ae805104f6))) (q (q (w 0x1c32480090a7e 0x27ec53286e10d6a 0x25ec0c440538022 0x12bc16d800507d6) (w 0xbc32e81b3015a 0x14c02083b901a6 0x33400382c11aba 0x1d44004834b0776)) (q (w 0x2f9a002c0111366 0xc4d08ceb01be 0xd2c31d800502de 0x155c235829d07de) (w 0x2ec1fd84b70aa2 0x7f42ce80cf0172 0x446ae8bd70ba2 0x69a002c009000e)))) (q (q (q (w 0xee40a4807b151a 0x153c0f68031028e 0x44002856f186e 0x6a2002c009000e) (w 0x2e4459e8a8d01a6 0x10142d1845102ae 0x1c00480050eda 0x180c08f8a62800b)) (q (w 0x27ec532827b14fa 0x35742758050805f 0x161c6ae80c28063 0xc413d8023000e) (w 0xba028c9fb14ca 0xbe28d81fd0b36 0x1972016c3b90059 0x10743098a61182e))) (q (q (w 0x14413d8ceb0bfe 0x10428d8d5d0062 0x240038005005a 0x444fd8a650582) (w 0x35742758088805b 0xc01780888063 0x13ec5128050805f 0x1684017804103ba)) (q (w 0x101400282c11aba 0x9ec044402f805a 0x118c4fd8a650c06 0xbc4398b5d0006) (w 0x1601680050a36 0x8c07a842512e1 0x2bfc4fd807914ca 0xc2c29e402d84f6))))) (q (q (q (q (w 0xbe20e8beb14c2 0x14657f872502a5 0x1b844d8804b0101 0xb2025c9b30ea2) (w 0x1c044801d0b0e 0x26a4230401d9aba 0x28dc16b8265044e 0x4400e802d8466)) (q (w 0x7600280070012 0x73402b86ed0841 0x2d4c1e383bd03c2 0x218406e80fd0192) (w 0x23fc442812b19d6 0x2bfc3ec827b121a 0x1ddc28286e10e1e 0x243447d8aa515fe))) (q (q (w 0x192429f8d5d11c2 0x7409580070022 0xb844af40538012 0x1df4000804905ba) (w 0x215c43483431926 0x62c09585870aa6 0x14c006827b0302 0x1410a80071aba)) (q (w 0x24008802d003a 0x2382002c005000e 0x102003cd5d004a 0x7647d810b032e) (w 0x754016cd5d0049 0x7400480050b0e 0x142c381d502ba 0x766ae82c10012)))) (q (q (q (w 0x22740a080b50369 0xeec5b58157045a 0x21c066810d006e 0x3040b78525065a) (w 0x57468a8ceb1342 0x1b84387858703aa 0xb0400480050006 0x4400e812b1aba)) (q (w 0x55c0fe80948093 0xcb404380371186 0x14001816f0a4a 0x1b8438782c10012) (w 0x1241a18011003a 0x2684675855302ba 0xcb42c38d5d03aa 0xb040048011000a))) (q (q (w 0x38200ec01d001a 0x18b4046834b07ca 0x15bc157898f0eda 0x440028525003a) (w 0x3ba002c2c10012 0x261608d5d0036 0x241456a80a50145 0x460028d5d1206)) (q (w 0x16a4025808f1639 0x241c47d8861120a 0x1ddc4428903121a 0xf200ecaff0f56) (w 0x7401bc0a91aba 0xc413d8023028a 0x144fd8a651aba 0x2614093817a803b))))))) (q (q (q (q (q (q (w 0x2d4c0cf81e10162 0x1b8438780e90192 0x299413d80230256 0xe44000403193f6) (w 0x21c442b8343068e 0x2cc30e803110c2 0x17fc586879b0c2a 0x147430184670046)) (q (w 0x4ac13d89fb14ca 0x154c14c80d68093 0x9ec09e80fd0092 0x345128ceb0a3a) (w 0x357400e8d3b1a32 0x7600289fb14ca 0x119c0f281c9064d 0x180c30e828b0a86))) (q (q (w 0x2f7c68280b304ba 0x243447d890515aa 0x2b0416088851206 0x9ec0118b0d0f36) (w 0x25ea024c9fb14ca 0xeec06b8b310b12 0x15442ab842d0ab2 0x289406481c508d6)) (q (w 0x1eac13d852310c2 0x1d44370870f15fe 0x24144fd8a651366 0x40c47d812b120e) (w 0x740028d5d11c2 0x21c201bc0370097 0x29145248857009a 0x14fc1608d5d0052)))) (q (q (q (w 0x8c095804b003a 0x299401b800d04f6 0x4cc689402993f6 0x310c07d8c4101f2) (w 0xa6402786090302 0x33ac512877902de 0x148c6ae8029019e 0x1401b804b003a)) (q (w 0x164016801c8053 0xde0818aff0eee 0x3240e28c5301b9 0x4ac2918d5d10c2) (w 0x12e00286e10e1e 0x3c35b87b500c5 0x154c0068343000a 0x1360148d5d006e))) (q (q (w 0xd1c1c88b530001 0x1c3c09586f90c3a 0x27ec53280230dc2 0x6841a18a25027a) (w 0x1adc13d85531926 0x3c025804d0c92 0xa400e80051aba 0x217a00ec037001a)) (q (w 0x1732014cd5d0036 0xb04518809b055a 0x149a01bc01d000a 0x140148037000e) (w 0x114c4d1400790be 0x19242f98a5f0bf6 0x238447488810052 0x2bfc39281011aba))))) (q (q (q (q (w 0x23dc6ae88e1003a 0x1447788f1000e 0x15d404f4007801a 0x2182026c42d0a02) (w 0x4b2027cd5d0036 0x6c4388d5d0036 0x4146a140539aba 0x1fac03584271886)) (q (w 0x5bc4528baf0cf6 0x184c68a8b5109ce 0x33ac5228a49133e 0x741608a251342) (w 0x357400d800500a6 0x14e6ae801b10e2 0x1401b802d0a4d 0x66096801900a6))) (q (q (w 0x241c02bc02d10e1 0xdc2938d5d0032 0x41a00cc053000a 0x12ac2a6837106de) (w 0x13411b4059964e 0x335c02c830b09de 0x640018a2519d6 0x149c00e862b1aba)) (q (w 0x660028053006e 0x6400380390271 0x260048d5d0036 0x1e0c28984ed0e35) (w 0x1d1c3b3850503d2 0x2432488fb154a 0x4ac4868905120e 0x40c57f87ab0eee)))) (q (q (q (w 0x21846ae80050032 0x47402040379aba 0xe61608933017a 0x142938019003a) (w 0x7241e18546809b 0x5cc34d85d512b6 0x189408884e912be 0x1ad404184110496)) (q (w 0x1b244fd8ac10dc2 0xb743ec834301ce 0x2bfc39287e705c2 0xb04021804480a7) (w 0x10e0028527003a 0x1e1c4ad82c308f5 0x111c08881cb0baa 0x1ad404180530c4a))) (q (q (w 0x1b244fd8ac10dc2 0xb743ec834301ce 0x11657f87250fce 0x14e02083c5012d) (w 0x10c026804510e1 0x1400c8007003a 0x10e01b80090c92 0x6443b8037005a)) (q (w 0x18942eb89a2805b 0x39c36486490106 0x15c1a18aff0fb2 0x6400e8cc105ba) (w 0xd0c0218009000a 0xb601b8007005a 0xe4431282730001 0x16a417a851114f2)))))) (q (q (q (q (q (w 0x39c0c581810106 0x4ac57f87d90686 0x192400785530d6e 0x7400380190012) (w 0xb46ae8037000a 0x1c02d83f0800f 0x2401381ae8013 0x184c28e860308c6)) (q (w 0x2924437880910da 0x1c4fd8a650582 0x357400d8875000a 0x26014827b009e) (w 0x1f3429182131995 0x1c3c4de81c515fe 0x6c43a80050dc2 0x13c004827b1aba))) (q (q (w 0x19c43a40098052 0x357400d82c11492 0x2e2c1524019809e 0x1aac5be85590be2) (w 0x292443a89a1004e 0x6c00282c10032 0x2600480071aba 0x3574470802510bd)) (q (w 0x357408988e08033 0x100c2f1803e803b 0x26c15582ad1676 0x149c00e80279462) (w 0x6400480050582 0x268c04981fa8033 0x840088162803b 0x4600380190012)))) (q (q (q (w 0x67c0e380690029 0x1b843878c2b006a 0x9ec0118b0d0f36 0x27fa00ac9fb14ca) (w 0x2432480210016 0xcc114400b800e 0x2e00580108053 0x1ad428e801f0051)) (q (w 0x2c343cd8ac10dc2 0x27ec532827b0046 0x2c013401185c2 0x2400282c10a4e) (w 0x30ac16d8cb08017 0x154429e81c50c72 0x15bc0108523019e 0x110c04c8070803f))) (q (q (w 0x11a013c5d31346 0x45c0fd8041048e 0x2c9c16d89ff004e 0x3574005856f003e) (w 0x192401080050582 0x1c00c86e10e1e 0xf9c244400b8012 0x14f431c856b0b86)) (q (w 0x14291854f01e2 0x1c004856f0042 0x2f3411283248033 0x2cdc3e286dd03fe) (w 0x240c56a82a30ada 0x1ad4442890508ea 0x29940118ac10dc2 0x34005401f93f6))))) (q (q (q (q (w 0x845a98162804f 0x24370870f000e 0x9c13d800b0256 0x6840088d188053) (w 0xa400f838d064a 0x1b8435a802704f6 0x199400385d31aba 0x1400780090c92)) (q (w 0x173c59d401f8016 0x7c518809b0556 0x2400282c10a4e 0x6400fc00b0006) (w 0xeb42958be48033 0x9c0178cea804f 0x15bc00c862b1472 0x84004800b003e))) (q (q (w 0x2aa004c0071aba 0x27ec5328d5d0036 0x1a005c0050012 0x2aac40d40198076) (w 0x2d4c06880d90082 0x7e13d82c1190a 0x1cfc58b812508d1 0x261400b81b101b2)) (q (w 0x180c231801f166e 0x218430d861d0166 0x11d44818ad5121a 0x1c3c4d88885120a) (w 0x2c343cd8ac10dc2 0x299413d80230c92 0x5443b401793f6 0x5657f87250fce)))) (q (q (q (w 0x46453801112c5 0x21b4526868f19b1 0x1a9c06a86c700ea 0x72c0d082170362) (w 0xd0c3648c9316da 0x5416e82e10022 0x26c42e980170196 0x8c32486e10d6a)) (q (w 0x644fd8a6504f6 0x1400480071aba 0x46006800b8016 0x2db41f486c70251) (w 0xd0c01880010516 0x119c313825d078a 0x345402486150c3a 0x3f405985ff0c06))) (q (q (w 0x2894675851d027a 0xc6ae85531a32 0x2b04005800f0256 0x2c343cd89fb14ca) (w 0x4413d80050012 0x2f405080408003 0xb0403788e5162e 0x220400080050a4e)) (q (w 0x23b46ae88e111d2 0x2e42f800911ee 0x2f4008c07f0081 0x429382c11aba) (w 0x6c0984015800a 0x5e00482c11aba 0x1429380090071 0x244020401f8002)))))))) (q (q (q (w 0x149c16080bd018e 0xd0c13a811f0002 0x1457f87250fce 0x2e00a801f0016) (w 0x21a405e805310c9 0xb04005887710da 0x1400480010a4e 0x3a44c18d148017)) (q (w 0x2c481812b10c2 0x3400540159aba 0x16b428882be801b 0x188430f80d5048a) (w 0x1dd468a81e9133e 0x215c43480851996 0x154c68c8a451492 0x1c942e982c11342))) (w 0x3c0958aff0f9a 0x2c0028009000e 0x346ae801b002a 0x1b))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126456320385079),(1,1761313),(2,15772106807),(3,16107651127),(4,16980066359),(5,126456319893536),(6,136354878406711),(8,7896071254735996772384),(9,183),(11,9150422765828716290080),(12,837732756502274080),(13,136352328269855),(14,9187564043215508537376),(18,8523260555441211703327),(21,5050889499949102950858501340266527),(26,34760380742478040651980832),(30,7084387457061439668255),(37,69822328789489400272052257),(39,16644522048),(40,5111783787106088656768248379301920),(42,442401),(47,132506990575761),(50,5111783787106089057630954265387122),(54,76171514199764861501964403),(57,616566985868115299846837420146),(91,16174686377),(106,277328793864097631546246447120),(111,7674638256168789745799),(127,1121528812326690961),(135,72846304004942242701181104),(161,105562780467232),(178,112713364906123),(246,76171514199764864320847987),(338,132505379938449),(421,14228750536),(447,136904366006386),(574,14161174642),(617,16174686381),(657,15705333875),(659,15705358563),(740,1121528812594897041),(790,136905641074802),(791,136905640812658),(808,206716307144760),(853,16174686353),(868,562985691509030944),(880,432),(903,3547447),(1089,837768498281513018),(1108,1135006073687965820),(1232,12886081569),(1257,1121523864993988761),(1258,96723363592976870385516574),(1298,12886179873),(1316,1116998272918429726),(1337,1135037413930401964),(1407,413),(1413,9298244509318174679241),(1441,1121528813870227632),(1454,15906521293),(1525,1121528813870317752),(1557,11437499272096421175334),(1563,1121528813870399654),(1565,187),(1572,9298244509318241452204),(1624,1121530463808970936),(1637,1693419987324641335),(1653,12886147105),(1673,864771402066083873),(1710,193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2401217 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x2d740b2847d1a25 0x172407f80df14e6 0x5bc1bf82a500be 0x26843558ceb144a) (w 0x40038d5d0a4e 0x3400580050012 0x6c00b885e8003 0x3122005c04f1aba)) (q (w 0x194431080d5042a 0x644665855903d2 0x91c57f87cd0ba6 0x215c434887713aa) (w 0x6c1608a4910ea 0x1c57f87251aba 0x13c00580050012 0x1b435581428017))) (q (q (w 0x30dc0e28c2b05b6 0x36370870f0a46 0x238400682c100e5 0x1c00480010016) (w 0xb040088d5d000a 0x12c000400d9aba 0x3e0068d5d11c2 0x3c008c0651341)) (q (w 0xb046ae800d0006 0x2c0008009000e 0x20c44e981ec801b 0x14401a82db05c6) (w 0x15bc29f80090032 0x1c0028523001a 0x7b2007c00b0002 0x14291800f0006)))) (q (q (q (w 0x1c00580010012 0x400e8006801f 0x220a00ac00d0016 0x274c08784d3016e) (w 0x2064585862d0c5e 0xb6c1718beb1962 0x15bc0048005002a 0x3400380010016)) (q (w 0x1b244544017801e 0x2d0c12384d3016e 0x2c2c316862f0696 0x5416d8beb1962) (w 0x2c0048005002e 0x3c0068001000e 0x140018010800b 0x241608d5d001e))) (q (q (w 0x600580070002 0x3574464803d10b9 0xaa001c0130002 0x232442e801b004a) (w 0xc00980011aba 0xc00080548007 0x1876 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h23 h44 h48 h55 h59 h61 h79 h95 h97 h103 h109 h112
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2401217 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3910,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1043,(R Z1874 u45 45),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z329,Z3985,Z329,Z329⟩,Z1256,Z2117,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z571,Z4072,Z571,Z571⟩,Z1428,Z2375,Z3561⟩,⟨(R u48 Z787 48),(R u127 (R u95 Z1592 95) 127),Z2696,Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3929,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1088 18),(R u98 Z1937 98),Z2978⟩,⟨⟨(R u1 Z417 1),Z4012,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1299 18),Z2170,Z3318⟩,⟨⟨Z620,Z4101,Z620,Z620⟩,Z1464,Z2512,Z3601⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),Z3810⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3947,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u95 Z1166 95),(R Z1984 u55 55),Z3013⟩,⟨⟨Z455,(R Z4031 u23 23),Z455,Z455⟩,Z1341,Z2257,Z3439⟩,⟨⟨Z695,Z4122,Z695,Z695⟩,Z1503,Z2597,Z3649⟩,⟨(R u82 Z914 82),Z1754,Z2788,Z3841⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3966 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1222,(R (R Z2059 u103 103) u112 112),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z525,Z4050,Z525,Z525⟩,Z1399,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3495⟩,⟨⟨Z726,Z4156,Z726,Z726⟩,Z1535,Z2655,Z3716⟩,⟨(R u18 Z972 18),(R u34 Z1811 34),(R Z2884 u55 55),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3915,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1057,Z1888,Z2948⟩,⟨⟨Z377,(R Z3993 u103 103),Z377,Z377⟩,Z1268,(R u34 Z2135 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z600,Z4076,Z600,Z600⟩,Z1433,(R u63 (R u48 Z2392 48) 63),Z3575⟩,⟨(R u48 Z792 48),Z1606,Z2706,Z3784⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3935,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1107 82),(R u98 Z1944 98),Z2991⟩,⟨⟨(R u1 Z424 1),Z4016,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1311,(R (R Z2195 u44 44) u59 59),Z3325⟩,⟨⟨(R Z640 u45 45),(R Z4108 u103 103),(R Z640 u45 45),(R Z640 u45 45)⟩,(R (R Z1471 u31 31) u61 61),(R Z2538 u97 97),Z3616⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1723 34),Z2755,Z3823⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3954,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1196,(R u48 Z2016 48),Z3071⟩,⟨⟨Z497,Z4035,Z497,Z497⟩,(R (R Z1363 u31 31) u59 59),Z2269,Z3456⟩,⟨⟨Z706,Z4144,Z706,Z706⟩,Z1509,(R (R Z2620 u55 55) u59 59),Z3670⟩,⟨Z937,Z1765,Z2795,Z3849⟩⟩,⟨⟨⟨Z287,(R Z3973 u79 79),Z287,Z287⟩,Z1226,(R Z2086 u45 45),Z3196⟩,⟨⟨Z531,Z4057,Z531,Z531⟩,Z1404,(R u48 Z2341 48),Z3503⟩,⟨⟨(R Z748 u31 31),Z4160,(R Z748 u31 31),(R Z748 u31 31)⟩,Z1540,Z2670,Z3722⟩,⟨(R u18 Z983 18),(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),Z3885⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3919 u79 79),Z88,Z88⟩,Z1070,(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z400,Z4002,Z400,Z400⟩,Z1280,(R u98 Z2152 98),(R u63 Z3268 63)⟩,⟨⟨Z611,Z4081,Z611,Z611⟩,Z1439,(R u48 Z2450 48),Z3582⟩,⟨(R u48 Z797 48),Z1623,(R (R Z2724 u55 55) u61 61),Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1114 82),Z1955,Z2997⟩,⟨⟨(R u65 Z440 65),(R Z4020 u23 23),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1323 82),Z2211,Z3335⟩,⟨⟨Z652,(R Z4112 u103 103),Z652,Z652⟩,(R u95 Z1484 95),(R u34 (R u18 Z2557 18) 34),Z3620⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1737 98),Z2768,Z3829⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3958,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1202,(R u48 Z2025 48),(R (R Z3094 u44 44) u59 59)⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,(R u95 Z1368 95),(R Z2274 u112 112),Z3463⟩,⟨⟨Z717,Z4148,Z717,Z717⟩,Z1515,(R (R Z2642 u119 119) u123 123),Z3686⟩,⟨Z952,Z1781,Z2805,Z3861⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3977 u79 79),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1235,Z2094,(R Z3201 u61 61)⟩,⟨⟨Z547,Z4061,Z547,Z547⟩,Z1412,(R u48 Z2345 48),Z3521⟩,⟨⟨Z778,Z4164,Z778,Z778⟩,Z1546,Z2679,Z3747⟩,⟨(R u82 Z1000 82),(R u98 Z1838 98),(R (R Z2910 u119 119) u128 128),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3924,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1081 18),(R u34 Z1917 34),Z2969⟩,⟨⟨Z404,Z4008,Z404,Z404⟩,Z1286,(R u98 Z2160 98),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z615,Z4093,Z615,Z615⟩,Z1447,(R u48 (R Z2460 u44 44) 48),Z3591⟩,⟨Z820,(R Z1631 u31 31),Z2736,Z3801⟩⟩,⟨⟨⟨Z186,(R Z3943 u23 23),Z186,Z186⟩,(R u82 Z1121 82),Z1971,Z3004⟩,⟨⟨(R u65 Z447 65),(R Z4027 u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1331 82),(R (R Z2221 u111 111) u123 123),Z3372⟩,⟨⟨(R u109 Z664 109),Z4118,(R u109 Z664 109),(R u109 Z664 109)⟩,(R Z1498 u125 125),(R u98 (R u82 Z2583 82) 98),Z3637⟩,⟨(R u82 Z907 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2781,Z3833⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3962 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1214,Z2034,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z518,Z4046,Z518,Z518⟩,Z1381,(R u109 Z2311 109),Z3488⟩,⟨⟨Z721,Z4152,Z721,Z721⟩,Z1530,Z2647,Z3697⟩,⟨Z963,(R (R Z1795 u97 97) u103 103),Z2878,Z3873⟩⟩,⟨⟨⟨Z309,(R Z3981 u23 23),Z309,Z309⟩,Z1247,(R u109 Z2103 109),Z3223⟩,⟨⟨(R Z559 u79 79),Z4065,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1420,(R u109 Z2363 109),Z3547⟩,⟨Z783,Z1550,Z2690,Z3759⟩,⟨(R u82 Z1012 82),Z1850,Z2921,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3912,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1044 u23 23),(R Z1877 u45 45),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z332,Z3986,Z332,Z332⟩,Z1259,(R u34 Z2122 34),(R Z3228 u125 125)⟩,⟨⟨(R Z588 u44 44),Z4073,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1429,(R Z2381 u112 112),Z3564⟩,⟨Z789,(R u127 (R u95 Z1594 95) 127),Z2697,Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3932,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1089 18),(R u98 Z1938 98),Z2981⟩,⟨⟨(R u1 Z420 1),Z4013,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1303 18),Z2185,Z3319⟩,⟨⟨Z621,(R Z4103 u103 103),Z621,Z621⟩,(R Z1468 u31 31),Z2513,Z3613⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1669 1) 34),(R Z2751 u125 125),Z3813⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3949 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u95 Z1169 95),Z2011,Z3015⟩,⟨⟨Z469,(R Z4032 u23 23),Z469,Z469⟩,Z1343,Z2258,Z3445⟩,⟨⟨Z702,Z4123,Z702,Z702⟩,Z1504,(R (R Z2615 u55 55) u59 59),Z3654⟩,⟨(R u82 (R Z916 u66 66) 82),Z1756,Z2789,Z3842⟩⟩,⟨⟨⟨Z244,(R Z3967 u79 79),Z244,Z244⟩,Z1223,Z2064,(R Z3123 u128 128)⟩,⟨⟨Z528,Z4051,Z528,Z528⟩,Z1400,(R (R u109 Z2327 109) u125 125),Z3496⟩,⟨⟨Z729,Z4157,Z729,Z729⟩,Z1536,Z2656,Z3718⟩,⟨(R u18 Z973 18),(R Z1824 u44 44),Z2897,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3916,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1059,(R u109 Z1898 109),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z382,(R Z3994 u103 103),Z382,Z382⟩,Z1271,(R u98 Z2145 98),(R u63 Z3265 63)⟩,⟨⟨Z601,Z4077,Z601,Z601⟩,Z1436,(R u63 Z2399 63),Z3577⟩,⟨(R u48 Z793 48),Z1617,Z2719,Z3787⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3936,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1108 82),(R u98 Z1948 98),Z2992⟩,⟨⟨(R u1 Z426 1),(R Z4017 u23 23),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1316 82),(R Z2196 u59 59),Z3327⟩,⟨⟨(R Z643 u45 45),(R Z4109 u103 103),(R Z643 u45 45),(R Z643 u45 45)⟩,(R (R Z1473 u31 31) u61 61),(R Z2539 u97 97),Z3617⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R Z1729 u2 2) 34),Z2761,Z3826⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3955,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1197,(R u48 Z2019 48),Z3086⟩,⟨⟨Z498,Z4036,Z498,Z498⟩,(R (R Z1364 u31 31) u59 59),(R Z2270 u112 112),Z3458⟩,⟨⟨Z711,Z4145,Z711,Z711⟩,Z1510,Z2623,Z3680⟩,⟨(R Z938 u23 23),Z1769,Z2799,Z3854⟩⟩,⟨⟨⟨Z288,(R Z3974 u79 79),Z288,Z288⟩,Z1227,(R Z2089 u45 45),(R Z3198 u61 61)⟩,⟨⟨Z532,Z4058,Z532,Z532⟩,Z1406,(R u48 Z2342 48),Z3505⟩,⟨⟨(R Z749 u31 31),Z4161,(R Z749 u31 31),(R Z749 u31 31)⟩,Z1541,Z2671,Z3724⟩,⟨(R u18 Z985 18),(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3920,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1074,(R u34 Z1910 34),Z2965⟩,⟨⟨Z401,Z4004,Z401,Z401⟩,Z1282,(R u98 Z2154 98),(R u63 Z3269 63)⟩,⟨⟨Z612,Z4087,Z612,Z612⟩,Z1440,(R u48 (R Z2456 u44 44) 48),Z3585⟩,⟨Z814,(R Z1628 u31 31),(R (R Z2726 u55 55) u61 61),Z3794⟩⟩,⟨⟨⟨Z172,(R Z3940 u79 79),Z172,Z172⟩,(R u82 Z1115 82),Z1959,Z2998⟩,⟨⟨(R u65 Z441 65),(R (R Z4022 u23 23) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1325 82),(R (R Z2217 u111 111) u123 123),Z3337⟩,⟨⟨(R u109 Z653 109),(R Z4113 u103 103),(R u109 Z653 109),(R u109 Z653 109)⟩,(R u95 Z1485 95),(R u34 (R u18 Z2560 18) 34),Z3632⟩,⟨(R u82 Z902 82),(R u98 Z1739 98),Z2773,Z3830⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3959,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1205 u23 23),(R u48 Z2028 48),(R (R Z3096 u44 44) u59 59)⟩,⟨⟨Z513,Z4043,Z513,Z513⟩,Z1370,(R Z2275 u112 112),Z3464⟩,⟨⟨Z718,Z4149,Z718,Z718⟩,Z1516,(R Z2644 u123 123),Z3688⟩,⟨Z953,Z1782,Z2859,Z3864⟩⟩,⟨⟨⟨Z300,(R Z3978 u79 79),Z300,Z300⟩,Z1236,(R u109 Z2096 109),Z3220⟩,⟨⟨Z548,Z4062,Z548,Z548⟩,Z1413,(R Z2354 u45 45),Z3524⟩,⟨⟨Z779,Z4165,Z779,Z779⟩,Z1547,Z2680,Z3749⟩,⟨(R u82 Z1007 82),(R u98 Z1839 98),(R Z2911 u128 128),(R Z3900 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3925,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1082 18),(R u34 Z1922 34),Z2971⟩,⟨⟨Z405,Z4009,Z405,Z405⟩,Z1287,(R u98 Z2161 98),(R u63 Z3273 63)⟩,⟨⟨Z616,Z4095,Z616,Z616⟩,Z1452,Z2488,Z3593⟩,⟨(R (R Z826 u79 79) u112 112),(R Z1658 u128 128),Z2745,Z3803⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3944,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u95 Z1157 95),(R Z1979 u55 55),Z3007⟩,⟨⟨(R u65 Z449 65),(R Z4028 u23 23),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1332 82),(R (R Z2222 u111 111) u123 123),Z3385⟩,⟨⟨(R Z665 u79 79),Z4119,(R Z665 u79 79),(R Z665 u79 79)⟩,Z1500,(R u98 (R u82 Z2586 82) 98),Z3639⟩,⟨(R u82 Z909 82),Z1746,Z2782,Z3835⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z3963 u23 23) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1215,Z2053,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z519,Z4047,Z519,Z519⟩,Z1394,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3489⟩,⟨⟨Z722,Z4153,Z722,Z722⟩,Z1532,Z2652,Z3703⟩,⟨Z964,Z1799,(R Z2880 u55 55),Z3874⟩⟩,⟨⟨⟨Z315,(R Z3982 u23 23),Z315,Z315⟩,Z1248,Z2106,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z564 u79 79),(R Z4067 u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1423,(R u109 Z2364 109),Z3553⟩,⟨(R u48 Z784 48),(R u127 (R u95 Z1583 95) 127),Z2691,Z3760⟩,⟨Z1021,Z1852,Z2922,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1046 u23 23),(R u109 Z1886 109),Z2946⟩,⟨⟨Z353,Z3987,Z353,Z353⟩,Z1265,(R u34 Z2125 34),(R Z3229 u128 128)⟩,⟨⟨Z593,Z4074,Z593,Z593⟩,Z1430,(R u63 (R u48 Z2388 48) 63),Z3572⟩,⟨(R u48 Z790 48),(R u127 (R u95 Z1597 95) 127),Z2699,Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3933,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1094 18),(R u98 Z1942 98),Z2989⟩,⟨⟨(R u1 Z421 1),Z4014,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1305 18),(R (R Z2191 u44 44) u59 59),Z3321⟩,⟨⟨Z630,(R Z4106 u103 103),Z630,Z630⟩,(R (R Z1469 u31 31) u61 61),Z2525,Z3614⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1719 34),(R (R Z2752 u119 119) u125 125),Z3816⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3950,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1178 u119 119),(R u48 Z2013 48),Z3016⟩,⟨⟨Z486,(R Z4033 u23 23),Z486,Z486⟩,Z1344,Z2259,Z3446⟩,⟨⟨Z703,Z4141,Z703,Z703⟩,Z1506,(R (R Z2616 u55 55) u59 59),Z3661⟩,⟨Z917,Z1763,Z2793,Z3847⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z3969 u79 79) u103 103),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1224,Z2067,Z3177⟩,⟨⟨Z529,(R Z4053 u103 103),Z529,Z529⟩,Z1401,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3498⟩,⟨⟨Z735,Z4158,Z735,Z735⟩,Z1538,Z2664,Z3719⟩,⟨(R u18 Z974 18),(R u98 Z1826 98),Z2898,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3917,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1065,(R (R Z1901 u97 97) u103 103),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z386,Z3995,Z386,Z386⟩,Z1274,(R u98 Z2148 98),(R u63 Z3266 63)⟩,⟨⟨Z605,Z4078,Z605,Z605⟩,Z1437,(R u63 Z2401 63),Z3578⟩,⟨(R u48 Z795 48),Z1618,(R (R Z2721 u55 55) u61 61),Z3789⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3937,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),(R u98 Z1949 98),Z2994⟩,⟨⟨(R u65 Z434 65),(R Z4018 u23 23),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1319 82),Z2198,Z3328⟩,⟨⟨Z650,(R Z4110 u103 103),Z650,Z650⟩,(R u95 Z1474 95),Z2541,Z3618⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1735 98),Z2762,Z3827⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3956,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1199,(R u48 Z2020 48),(R (R Z3092 u44 44) u59 59)⟩,⟨⟨(R Z509 u66 66),(R Z4038 u103 103),(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1366 u31 31) u59 59),(R Z2271 u112 112),Z3460⟩,⟨⟨Z714,Z4146,Z714,Z714⟩,Z1513,Z2624,Z3683⟩,⟨(R Z940 u23 23),Z1770,Z2802,Z3858⟩⟩,⟨⟨⟨Z293,(R Z3975 u79 79),Z293,Z293⟩,Z1228,(R u109 Z2091 109),(R Z3199 u61 61)⟩,⟨⟨Z542,Z4059,Z542,Z542⟩,Z1407,(R u48 Z2343 48),Z3506⟩,⟨⟨(R Z750 u31 31),Z4162,(R Z750 u31 31),(R Z750 u31 31)⟩,Z1542,Z2673,Z3745⟩,⟨(R u82 Z997 82),(R u98 Z1836 98),(R Z2908 u119 119),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3922 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1076,(R u34 Z1911 34),Z2966⟩,⟨⟨Z402,Z4005,Z402,Z402⟩,Z1283,(R u98 Z2157 98),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z613,Z4088,Z613,Z613⟩,Z1441,(R u48 (R Z2458 u44 44) 48),Z3586⟩,⟨Z815,(R Z1629 u31 31),Z2732,Z3799⟩⟩,⟨⟨⟨Z184,Z3941,Z184,Z184⟩,(R u82 Z1119 82),Z1962,Z3001⟩,⟨⟨(R u65 Z443 65),(R Z4023 u23 23),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1328 82),(R (R Z2219 u111 111) u123 123),Z3339⟩,⟨⟨(R u109 Z654 109),Z4116,(R u109 Z654 109),(R u109 Z654 109)⟩,(R u95 Z1487 95),(R u34 (R u18 Z2561 18) 34),Z3633⟩,⟨(R u82 Z903 82),(R u98 Z1740 98),Z2776,Z3831⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3960,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1211,(R u48 Z2029 48),Z3111⟩,⟨⟨Z516,Z4044,Z516,Z516⟩,(R u95 Z1372 95),(R u109 Z2307 109),Z3465⟩,⟨⟨Z719,Z4150,Z719,Z719⟩,Z1521,(R (R Z2645 u119 119) u123 123),Z3689⟩,⟨Z961,Z1792,Z2872,Z3866⟩⟩,⟨⟨⟨Z305,(R Z3979 u79 79),Z305,Z305⟩,Z1241,(R u109 Z2097 109),Z3221⟩,⟨⟨Z554,Z4063,Z554,Z554⟩,Z1415,(R u109 Z2361 109),Z3525⟩,⟨⟨Z780,Z4166,Z780,Z780⟩,Z1548,Z2681,Z3756⟩,⟨(R u82 Z1009 82),(R u98 Z1840 98),Z2912,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3926,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1083 18),(R u98 Z1932 98),Z2972⟩,⟨⟨Z406,Z4010,Z406,Z406⟩,Z1288,(R u98 Z2163 98),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z617,Z4097,Z617,Z617⟩,Z1453,Z2499,Z3595⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),Z3805⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3945,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u95 Z1160 95),(R Z1982 u55 55),Z3010⟩,⟨⟨(R u65 Z450 65),(R Z4029 u23 23),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1334 82),Z2252,Z3395⟩,⟨⟨Z671,Z4120,Z671,Z671⟩,Z1501,(R u98 (R u82 Z2587 82) 98),Z3641⟩,⟨(R u82 Z910 82),Z1751,Z2783,Z3837⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3964 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1216,Z2056,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z522,Z4048,Z522,Z522⟩,Z1395,(R (R u109 Z2324 109) u111 111),Z3491⟩,⟨⟨Z723,Z4154,Z723,Z723⟩,Z1533,Z2653,Z3704⟩,⟨Z970,(R u34 Z1800 34),(R Z2881 u55 55),Z3875⟩⟩,⟨⟨⟨Z318,Z3983,Z318,Z318⟩,Z1251,(R u109 Z2109 109),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z565,Z4068,Z565,Z565⟩,Z1424,(R u109 Z2365 109),Z3559⟩,⟨Z785,(R u127 (R u95 Z1586 95) 127),Z2692,Z3762⟩,⟨Z1023,Z1855,(R (R Z2933 u59 59) u61 61),(R Z3906 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1053,(R u109 Z1887 109),Z2947⟩,⟨⟨Z361,Z3988,Z361,Z361⟩,Z1267,(R u34 Z2134 34),(R u63 Z3235 63)⟩,⟨⟨Z594,Z4075,Z594,Z594⟩,Z1432,(R u63 (R u48 Z2390 48) 63),Z3574⟩,⟨Z791,(R u95 (R Z1600 u79 79) 95),Z2700,Z3774⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3934,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1103 82),(R u98 Z1943 98),Z2990⟩,⟨⟨(R u1 Z423 1),Z4015,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1306 18),(R (R Z2193 u44 44) u59 59),Z3323⟩,⟨⟨Z632,(R Z4107 u103 103),Z632,Z632⟩,(R (R Z1470 u31 31) u61 61),(R Z2537 u97 97),Z3615⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1720 34),Z2753,Z3817⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3953,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1182,Z2014,Z3017⟩,⟨⟨Z489,Z4034,Z489,Z489⟩,Z1349,Z2265,Z3447⟩,⟨⟨Z705,Z4143,Z705,Z705⟩,Z1507,(R (R Z2619 u55 55) u59 59),Z3665⟩,⟨Z926,Z1764,Z2794,Z3848⟩⟩,⟨⟨⟨Z275,(R Z3970 u79 79),Z275,Z275⟩,Z1225,Z2080,Z3194⟩,⟨⟨Z530,Z4054,Z530,Z530⟩,Z1403,Z2329,Z3500⟩,⟨⟨(R Z747 u31 31),Z4159,(R Z747 u31 31),(R Z747 u31 31)⟩,Z1539,Z2665,Z3721⟩,⟨(R u18 Z981 18),(R u98 Z1827 98),Z2901,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3918,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1069,Z1905,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z391,Z3996,Z391,Z391⟩,Z1277,(R u98 Z2151 98),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z606,(R Z4079 u103 103),Z606,Z606⟩,Z1438,(R u63 Z2402 63),Z3579⟩,⟨(R u48 Z796 48),Z1620,(R (R Z2722 u55 55) u61 61),Z3792⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1113 82),(R u98 Z1950 98),Z2995⟩,⟨⟨(R u65 Z437 65),(R Z4019 u23 23),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1322 82),Z2205,Z3333⟩,⟨⟨(R u109 Z651 109),(R Z4111 u103 103),(R u109 Z651 109),(R u109 Z651 109)⟩,Z1478,(R u34 (R u18 Z2551 18) 34),Z3619⟩,⟨(R u18 Z891 18),(R u98 Z1736 98),Z2767,Z3828⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3957,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1200,Z2021,(R Z3093 u59 59)⟩,⟨⟨(R Z510 u66 66),Z4039,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1367 u31 31) u59 59),(R Z2272 u112 112),Z3462⟩,⟨⟨Z716,Z4147,Z716,Z716⟩,Z1514,(R (R Z2641 u119 119) u123 123),Z3684⟩,⟨Z950,Z1780,Z2804,Z3860⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z3976 u79 79),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1229,Z2093,(R Z3200 u61 61)⟩,⟨⟨Z546,Z4060,Z546,Z546⟩,Z1411,(R u48 Z2344 48),Z3517⟩,⟨⟨Z777,Z4163,Z777,Z777⟩,Z1545,Z2678,Z3746⟩,⟨(R u82 Z998 82),(R u98 Z1837 98),(R (R Z2909 u119 119) u128 128),(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3923,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1077 18),(R u34 Z1916 34),Z2968⟩,⟨⟨Z403,Z4007,Z403,Z403⟩,Z1285,(R u98 Z2158 98),(R u63 Z3271 63)⟩,⟨⟨Z614,Z4091,Z614,Z614⟩,Z1442,(R u48 Z2459 48),Z3589⟩,⟨Z817,(R Z1630 u31 31),Z2733,Z3800⟩⟩,⟨⟨⟨Z185,Z3942,Z185,Z185⟩,(R u82 Z1120 82),Z1965,Z3003⟩,⟨⟨(R u65 Z446 65),(R Z4026 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1329 82),(R Z2220 u123 123),Z3341⟩,⟨⟨(R u109 Z663 109),Z4117,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1490,(R u98 (R u82 Z2577 82) 98),Z3635⟩,⟨(R u82 Z906 82),(R u98 Z1742 98),Z2779,Z3832⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3961 u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1212,(R u48 Z2031 48),Z3112⟩,⟨⟨Z517,Z4045,Z517,Z517⟩,Z1375,(R u109 Z2309 109),Z3467⟩,⟨⟨Z720,Z4151,Z720,Z720⟩,Z1529,(R (R Z2646 u119 119) u123 123),Z3692⟩,⟨Z962,(R (R Z1794 u97 97) u103 103),Z2875,Z3868⟩⟩,⟨⟨⟨Z307,(R Z3980 u79 79),Z307,Z307⟩,Z1242,(R u109 Z2102 109),Z3222⟩,⟨⟨Z558,Z4064,Z558,Z558⟩,Z1418,(R u109 Z2362 109),Z3546⟩,⟨⟨(R u48 Z781 48),Z4167,(R u48 Z781 48),(R u48 Z781 48)⟩,Z1549,Z2682,Z3758⟩,⟨(R u82 Z1011 82),(R u98 Z1841 98),Z2920,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z3928 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1087 18),(R u98 Z1936 98),Z2977⟩,⟨⟨(R u1 Z411 1),Z4011,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1290 18),Z2166,Z3317⟩,⟨⟨Z618,Z4099,Z618,Z618⟩,Z1455,Z2511,Z3596⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z3806⟩⟩,⟨⟨⟨Z194,Z3946,Z194,Z194⟩,(R u95 Z1163 95),(R Z1983 u55 55),Z3012⟩,⟨⟨(R u65 Z452 65),(R Z4030 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1337,Z2253,Z3432⟩,⟨⟨Z694,Z4121,Z694,Z694⟩,Z1502,Z2594,Z3642⟩,⟨(R u82 Z912 82),Z1752,Z2787,Z3839⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3965 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1218,(R (R Z2058 u103 103) u112 112),(R Z3121 u123 123)⟩,⟨⟨Z524,Z4049,Z524,Z524⟩,Z1398,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3493⟩,⟨⟨Z725,Z4155,Z725,Z725⟩,Z1534,Z2654,Z3706⟩,⟨(R u18 Z971 18),(R u34 Z1802 34),(R Z2883 u55 55),Z3880⟩⟩,⟨⟨⟨(R Z323 u23 23),Z3984,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1254,(R Z2114 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z568,Z4071,Z568,Z568⟩,Z1427,Z2374,Z3560⟩,⟨(R u48 Z786 48),(R u127 (R u95 Z1588 95) 127),Z2693,Z3763⟩,⟨Z1032,Z1868,(R (R Z2934 u59 59) u61 61),Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
