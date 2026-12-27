import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2084361 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62126769446929) (lf 68725987057749) (lf 3195235)) (node (lf 7674638256168252850316) (lf 139100906021021) (lf 127008828350631) (lf 136349643374616)) (node (lf 32437539397643) (lf 981897982156300426) (lf 133605831098546) (lf 548918)) (node (lf 53330676293649) (lf 16443416787) (lf 3375389) (lf 131956025983066))) (node (node (lf 1188989885118226438) (lf 133603213598867) (lf 139103053717661) (lf 3482023)) (node (lf 14161240211) (lf 106115489988768) (lf 16175145161) (lf 136349911810076)) (node (lf 8043618172539944263826) (lf 15906611405) (lf 942183) (lf 123157785346106)) (node (lf 8264866511433774596240) (lf 119311441748167) (lf 3326251) (lf 133056342933606))) (node (node (lf 11476770955) (lf 35737953542169) (lf 1008926177661403294) (lf 3383707)) (node (lf 47832447000599) (lf 98531217821732469624815622) (lf 68726792478797) (lf 133051511095326)) (node (lf 8117288054694580748428) (lf 53331750412305) (lf 136905574121656) (lf 131954281152576)) (node (lf 1515697) (lf 136903762043093) (lf 3178821) (lf 1515697))) (node (node (lf 43432789794823) (lf 103366643826842) (lf 1013430876934635680) (lf 136349106503696)) (node (lf 84628054252200188107210772) (lf 15638012103) (lf 1657386792259289136) (lf 1425462)) (node (lf 18144022470673) (lf 8855446076609906933904) (lf 3162371) (lf 133054732320846)) (node (lf 128655344099466) (lf 8265118743802991411352) (lf 3162451) (lf 128655344099466)))) (node (node (node (lf 9799024774) (lf 106114751783057) (lf 68725987057693) (lf 3342697)) (node (lf 1812111379) (lf 138551150198940) (lf 127008761233574) (lf 11678220316)) (node (lf 50029859659795) (lf 6241755211) (lf 112434528969722038816768052) (lf 15033172022)) (node (lf 106113677910161) (lf 16443482325) (lf 3359007) (lf 126458870415456))) (node (node (lf 110511187435657) (lf 7852171315) (lf 9298167940976811344028) (lf 3309941)) (node (lf 29139004497941) (lf 680003) (lf 1630362445917470762) (lf 10603642910)) (node (lf 85835946946058649289785356) (lf 1695823) (lf 843831) (lf 131953878499386)) (node (lf 352291) (lf 14430036119) (lf 3359035) (lf 136355146301546))) (node (node (lf 11476885643) (lf 136902151184537) (lf 53332287299617) (lf 11678122000)) (node (lf 47830836371463) (lf 127008023109831) (lf 139104396091627) (lf 442403)) (node (lf 8117414157133615890572) (lf 62128917192777) (lf 1711436585663037532) (lf 14362001475)) (node (lf 1908921) (lf 123709622509721) (lf 3293509) (lf 1908921))) (node (node (lf 113811198713999) (lf 35738222026805) (lf 15705358563) (lf 11678187544)) (node (lf 7969714099905612644488) (lf 8560262142083443769480) (lf 132506990739632) (lf 14362722390)) (node (lf 35736342749209) (lf 133605361377491) (lf 3260675) (lf 123159664394326)) (node (lf 3288702989) (lf 1558296054712647754) (lf 3391835) (lf 3288702989)))) (node (node (node (lf 9597689991) (lf 16174817457) (lf 139103053766869) (lf 3506539)) (node (lf 5570256915) (lf 35737953509409) (lf 136905372803303) (lf 113260167282716)) (node (lf 50031738707987) (lf 7315628109) (lf 139104933028053) (lf 16107044918)) (node (lf 123705863938201) (lf 1761367) (lf 3522847) (lf 136354475212896))) (node (node (lf 1006739467) (lf 3825655859) (lf 1843407) (lf 3187075)) (node (lf 116558434312338) (lf 1679561) (lf 130307900137643) (lf 113260301500446)) (node (lf 86322065875085) (lf 1504245711217672206) (lf 8121131065) (lf 12885450816)) (node (lf 1368103) (lf 53332287348809) (lf 3350935) (lf 138554572243056))) (node (node (lf 112159850864778) (lf 33539064422427) (lf 1585320401323032608) (lf 113259361976336)) (node (lf 87421443301511) (lf 963883583378350214) (lf 138554573168874) (lf 14362001443)) (node (lf 1288047087694594062) (lf 123709085556881) (lf 139104664527069) (lf 16912449603)) (node (lf 10994520700901422022666) (lf 136904298930389) (lf 3375433) (lf 10994520700901422022666))) (node (node (lf 7600842271574514024582) (lf 68723570860085) (lf 860261) (lf 113259898847256)) (node (lf 7969822190145161560200) (lf 50033081278475) (lf 1990771) (lf 15436464230)) (node (lf 53330676293663) (lf 5973385299) (lf 3482023) (lf 131955757547606)) (node (lf 96768768688294) (lf 14832853203) (lf 3244381) (lf 96768768688294)))) (node (node (node (lf 13355835527) (lf 32439284441139) (lf 123709890928797) (lf 3285391)) (node (lf 10403111059) (lf 1441187618644951072) (lf 16712016103) (lf 10469810204)) (node (lf 102815008792731) (lf 13758980237) (lf 991347) (lf 105565599039546)) (node (lf 106113677861009) (lf 5839151175) (lf 3309861) (lf 16241279077))) (node (node (lf 2885902347) (lf 35737953558581) (lf 1794207) (lf 3416479)) (node (lf 17044108140551) (lf 1630279) (lf 1062978719843958954) (lf 10604027934)) (node (lf 121506572181645) (lf 53331750412365) (lf 136905641238745) (lf 123158187999296)) (node (lf 1450151) (lf 53332287332377) (lf 3473729) (lf 1450151))) (node (node (lf 17043571204103) (lf 1414162721943142426) (lf 15101305041) (lf 126453501706256)) (node (lf 963857191810515078) (lf 7047159881) (lf 62129722499121) (lf 15704342563)) (node (lf 10671546511) (lf 132505178546321) (lf 139104597410012) (lf 13825253454)) (node (lf 129204361715851) (lf 123709622395033) (lf 3359055) (lf 129204361715851))) (node (node (lf 114909770817679) (lf 68723839311917) (lf 7047274567) (lf 126454038577176)) (node (lf 32437673631771) (lf 129206509478091) (lf 133605898215603) (lf 16644423800)) (node (lf 53328528777233) (lf 5973385237) (lf 3326217) (lf 123159932829786)) (node (lf 96218677297294) (lf 53332555817037) (lf 3473761) (lf 96218677297294))))) (node (node (node (node (lf 1138823) (lf 12953460911) (lf 53332555767837) (lf 3309923)) (node (lf 7674638256168252850312) (lf 139101174472861) (lf 127558852821190) (lf 138548666662936)) (node (lf 50029725442059) (lf 1053962173398212746) (lf 2007157) (lf 13825065014)) (node (lf 88521357631641) (lf 14832836821) (lf 3391773) (lf 136354072559706))) (node (node (lf 84122371432583) (lf 12483715218) (lf 139103053652125) (lf 3506545)) (node (lf 14161436819) (lf 106115221553312) (lf 16712016073) (lf 138548935098396)) (node (lf 8043618172539944263818) (lf 14832738445) (lf 942167) (lf 12483076154)) (node (lf 8265006124671624773784) (lf 14564384967) (lf 3162419) (lf 136354877866086))) (node (node (lf 10403045515) (lf 66524816023577) (lf 1843297) (lf 83572547584016)) (node (lf 30238650327059) (lf 127007486189767) (lf 68726792478765) (lf 136350046027806)) (node (lf 8117414157133615939732) (lf 62127843434513) (lf 136905573990584) (lf 133053792796736)) (node (lf 1450121) (lf 119311441764505) (lf 3195205) (lf 1450121))) (node (node (lf 96216999387275) (lf 103366643761306) (lf 1859683) (lf 138548129792016)) (node (lf 84628054252200188107210760) (lf 14564335817) (lf 132507057856721) (lf 12886327360)) (node (lf 35736342749213) (lf 1728595) (lf 3187075) (lf 136353267253326)) (node (lf 3288703019) (lf 9150593986187708924056) (lf 3277139) (lf 3288703019)))) (node (node (node (lf 1006706695) (lf 132504104607919) (lf 105181121517887267174711324) (lf 3359083)) (node (lf 3422740499) (lf 138551351550108) (lf 1908841) (lf 10469425180)) (node (lf 32437673615371) (lf 7315497035) (lf 139104933028083) (lf 827446)) (node (lf 123708011454623) (lf 14832803989) (lf 3408159) (lf 128657893703776))) (node (node (lf 13490069641) (lf 7852204085) (lf 9298167940976811278492) (lf 3342709)) (node (lf 46731190542357) (lf 811075) (lf 1630362445917274154) (lf 102265185058846)) (node (lf 85837127663781805736280084) (lf 1504246261309063238) (lf 712759) (lf 133053390143546)) (node (lf 417827) (lf 972895731106496662) (lf 3391803) (lf 138554169589866))) (node (node (lf 13624500363) (lf 16711622809) (lf 1585320401323098192) (lf 9664118800)) (node (lf 47832447049751) (lf 127007486173319) (lf 132507057873101) (lf 12482723875)) (node (lf 1302559) (lf 53331750363153) (lf 1711436585663037500) (lf 14630469699)) (node (lf 1908873) (lf 136903762043081) (lf 3342661) (lf 1908873))) (node (node (lf 7600770206283894702214) (lf 35738222026797) (lf 16242229475) (lf 10200989720)) (node (lf 7969822190145161576596) (lf 1663051) (lf 132506990543024) (lf 14631157850)) (node (lf 53328528793625) (lf 133605092909203) (lf 3293443) (lf 14362124374)) (node (lf 7315267629) (lf 1558296054712647706) (lf 3473755) (lf 7315267629)))) (node (node (node (lf 11208302727) (lf 16174686353) (lf 139103053766861) (lf 3539307)) (node (lf 5570453523) (lf 1441187618913452080) (lf 132506789404873) (lf 117658213859356)) (node (lf 50031738707979) (lf 14027432139) (lf 136355885498580) (lf 16241279030)) (node (lf 106113677893777) (lf 5973401683) (lf 3178789) (lf 138553498501216))) (node (node (lf 1812062219) (lf 3825655831) (lf 1843359) (lf 3219847)) (node (lf 116558702747794) (lf 1745097) (lf 129758144512202) (lf 117658348077086)) (node (lf 121506572230797) (lf 14027448519) (lf 8121032793) (lf 113262583201856)) (node (lf 11745419399) (lf 66526963769431) (lf 3375425) (lf 136355683172466))) (node (node (lf 112160656171146) (lf 1414163272303001642) (lf 1585320401054597152) (lf 117657408552976)) (node (lf 118207768879239) (lf 1035941177416278150) (lf 131957302051020) (lf 14630469667)) (node (lf 1288047087694561294) (lf 132505178579089) (lf 139104664527037) (lf 117661569302606)) (node (lf 10994736873683535806474) (lf 123709622493337) (lf 3162443) (lf 10994736873683535806474))) (node (node (lf 1187857) (lf 68723570860077) (lf 893029) (lf 117657945423896)) (node (lf 1269787) (lf 99739700883462732043010058) (lf 134706483716307) (lf 15704899690)) (node (lf 35736342732825) (lf 7852433491) (lf 3514795) (lf 133055269191766)) (node (lf 792729753094504590) (lf 14698569931) (lf 3318163) (lf 792729753094504590)))) (node (node (node (lf 11208417415) (lf 32439284424723) (lf 139103322218701) (lf 3375473)) (node (lf 12013723795) (lf 106115288670369) (lf 15638257865) (lf 126454307012636)) (node (lf 102814874558611) (lf 14832771277) (lf 991335) (lf 113262180548666)) (node (lf 123705863905425) (lf 5839151127) (lf 3326245) (lf 16912449637))) (node (node (lf 5033385995) (lf 35737953558553) (lf 1761487) (lf 3473789)) (node (lf 30238650343447) (lf 56630151028807) (lf 129207784521898) (lf 126454441230366)) (node (lf 121508719730837) (lf 53331750412361) (lf 136905641238713) (lf 12885729344)) (node (lf 1515687) (lf 53332287234073) (lf 3506497) (lf 1515687))) (node (node (lf 43431850270727) (lf 103916399648939) (lf 15101272273) (lf 128652524994576)) (node (lf 48932092846103) (lf 99135754527527676485877768) (lf 1657386792527921232) (lf 16107044899)) (node (lf 720663361889681550) (lf 8265082710607389065360) (lf 139104597409980) (lf 126457662455886)) (node (lf 129205167022219) (lf 136904298930329) (lf 3457359) (lf 129205167022219))) (node (node (lf 6493974569610265067656) (lf 68723839311901) (lf 6913024071) (lf 128653061865496)) (node (lf 50029859676187) (lf 129207314784459) (lf 134156727894226) (lf 16912859260)) (node (lf 53330676293661) (lf 7852433429) (lf 3424537) (lf 14630559834)) (node (lf 1450033) (lf 68725987057755) (lf 3490145) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 11879702673) (lf 68725987057741) (lf 3342691)) (node (lf 7674638256168252833928) (lf 105565801365660) (lf 127558852821158) (lf 86871887822876)) (node (lf 50031738724379) (lf 1679437) (lf 68727597867123) (lf 14362001462)) (node (lf 106113677910173) (lf 16443449557) (lf 3490077) (lf 138553095848026))) (node (node (lf 10268778631) (lf 16241811602) (lf 9298167940976811344076) (lf 3539313)) (node (lf 7748434236364146507923) (lf 581699) (lf 1925227) (lf 10603487262)) (node (lf 8043618172539877081226) (lf 15906480269) (lf 942135) (lf 126456320278586)) (node (lf 8265006124671624773776) (lf 14430134471) (lf 3359031) (lf 138553901154406))) (node (node (lf 11476787339) (lf 12953526425) (lf 53332555800657) (lf 85771570872336)) (node (lf 47830836371475) (lf 127008023060679) (lf 68727060930637) (lf 138549069316126)) (node (lf 8117414157133615939724) (lf 62128917192781) (lf 136904768684216) (lf 136352327729216)) (node (lf 1908913) (lf 123709622509769) (lf 3227973) (lf 1908913))) (node (node (lf 96216999387271) (lf 102816283967642) (lf 106994141352965631956762658) (lf 85772107743256)) (node (lf 119309428007061) (lf 15638077641) (lf 132507057660081) (lf 1425475)) (node (lf 53328528793629) (lf 102158438002440724053245970) (lf 3195139) (lf 138552290541646)) (node (lf 4094009387) (lf 1794139) (lf 3293523) (lf 4094009387)))) (node (node (node (lf 1543626759) (lf 132503030849681) (lf 139103322218715) (lf 3391851)) (node (lf 5570224147) (lf 1581121) (lf 62129454243913) (lf 102265050841116)) (node (lf 50029859659787) (lf 7315529805) (lf 136905641320661) (lf 15435874358)) (node (lf 88521223381137) (lf 16443416725) (lf 3473695) (lf 131956428636256))) (node (node (lf 13490135177) (lf 4094074901) (lf 1843419) (lf 3252619)) (node (lf 86321931657363) (lf 696393) (lf 1630361895557480490) (lf 105563719991326)) (node (lf 85837127663781805736280076) (lf 1504246261309063182) (lf 2039929) (lf 136351925076026)) (node (lf 811043) (lf 1777753) (lf 3506491) (lf 133057014022256))) (node (node (lf 86321394720907) (lf 136352328261784) (lf 12986944727638820388896) (lf 102264245534736)) (node (lf 87421443301523) (lf 127008023044231) (lf 139104127639757) (lf 12885426211)) (node (lf 18144022454287) (lf 62128917192721) (lf 1711436585662906428) (lf 15033172035)) (node (lf 1044936280432230536) (lf 119311441666201) (lf 3211591) (lf 1044936280432230536))) (node (node (lf 7600842271574581174410) (lf 35738222026781) (lf 16242262243) (lf 102264782405656)) (node (lf 7969822186296669536392) (lf 50033081294923) (lf 132506722107568) (lf 15033811040)) (node (lf 35736342749201) (lf 133605361344659) (lf 3326211) (lf 126458199326806)) (node (lf 7315234829) (lf 1558296054712582170) (lf 3490139) (lf 7315234829)))) (node (node (node (lf 10134610055) (lf 132504104607889) (lf 139103053766813) (lf 3178861)) (node (lf 10403094675) (lf 1441187618913452064) (lf 16175145191) (lf 119857237147676)) (node (lf 85231410240267290920763402) (lf 14832738507) (lf 138554908754132) (lf 16643981366)) (node (lf 123705863938193) (lf 5973401671) (lf 3227941) (lf 15435874405))) (node (node (lf 2885804043) (lf 11437233557518980268054) (lf 1794263) (lf 3375485)) (node (lf 1237015) (lf 1745101) (lf 129758144512170) (lf 119857371365406)) (node (lf 121508719730843) (lf 13893165199) (lf 8120901689) (lf 117660629778496)) (node (lf 15503581351) (lf 53332287348761) (lf 3408193) (lf 138554706460786))) (node (node (lf 1171471) (lf 1414163272303001626) (lf 12986944727638820388896) (lf 119856431841296)) (node (lf 963857191877664914) (lf 1646665) (lf 138554371817676) (lf 15033172003)) (node (lf 1288046537603203086) (lf 132506252353737) (lf 139104664395965) (lf 119860592590926)) (node (lf 102816082649227) (lf 136903762026649) (lf 3244363) (lf 102816082649227))) (node (node (lf 44533509398541) (lf 68723570860061) (lf 958565) (lf 119856968712216)) (node (lf 17044376608787) (lf 99740291179273090748661770) (lf 134706483716275) (lf 16107552880)) (node (lf 53328528777241) (lf 5704933397) (lf 3547567) (lf 136353804124246)) (node (lf 96768768688270) (lf 990912328639266970) (lf 3375457) (lf 96768768688270)))) (node (node (node (lf 13356032135) (lf 63225878470707) (lf 123709890863261) (lf 3408241)) (node (lf 14161207443) (lf 106115490054320) (lf 136905372803273) (lf 128653330300956)) (node (lf 102814874558603) (lf 15906513101) (lf 991319) (lf 117660227125306)) (node (lf 123708011454617) (lf 5839052823) (lf 3162411) (lf 128658296356966))) (node (node (lf 5033517067) (lf 66524816023607) (lf 1761439) (lf 3506557)) (node (lf 47830836387863) (lf 56630687948871) (lf 1941613) (lf 128653464518686)) (node (lf 121508719730829) (lf 62127843434569) (lf 136905641107641) (lf 126456722931776)) (node (lf 1368201) (lf 66526963769369) (lf 3522881) (lf 1368201))) (node (node (lf 43432789811215) (lf 103916399583387) (lf 15101272225) (lf 131951059927056)) (node (lf 31337759285257) (lf 14027399367) (lf 1657386792527921200) (lf 16241279011)) (node (lf 1318945) (lf 8855378520966094717072) (lf 139104597278908) (lf 128656685744206)) (node (lf 102266259726474) (lf 136903761928345) (lf 3490127) (lf 102266259726474))) (node (node (lf 7674566190327676371080) (lf 106115557187741) (lf 128108608643271) (lf 131951596797976)) (node (lf 32437539397651) (lf 129206375243915) (lf 134156727894194) (lf 12482723894)) (node (lf 53328528744465) (lf 14564368595) (lf 3522841) (lf 126458467762266)) (node (lf 35737416605713) (lf 53332555816989) (lf 3514795) (lf 35737416605713))))) (node (node (node (node (lf 1204363) (lf 16174686383) (lf 53332555702301) (lf 3309929)) (node (lf 1543675923) (lf 138551351550138) (lf 127558852591782) (lf 10469269532)) (node (lf 32437673615379) (lf 5436448843) (lf 68727597867061) (lf 14630469686)) (node (lf 106113677910169) (lf 14564368533) (lf 3522845) (lf 15033213024))) (node (node (lf 10268844169) (lf 3825639475) (lf 8265136760400524181660) (lf 3277173)) (node (lf 29138736029715) (lf 614467) (lf 1630362445917470794) (lf 11678236702)) (node (lf 1286173) (lf 8707854109071898132620) (lf 843863) (lf 128655343566906)) (node (lf 8265006124671624741008) (lf 14430134423) (lf 3522871) (lf 131957099724906))) (node (node (lf 13624270987) (lf 16711688377) (lf 53332555735073) (lf 86871082516496)) (node (lf 30238650327047) (lf 118210990497927) (lf 110016824868412175078228012) (lf 1425443)) (node (lf 8117414155484147122316) (lf 53331750395921) (lf 2072701) (lf 138551351017536)) (node (lf 1515657) (lf 136904298930391) (lf 3260741) (lf 1515657))) (node (node (lf 96217938927759) (lf 1548349) (lf 133606435250403) (lf 86871619387416)) (node (lf 6789122479188201341064) (lf 15638143177) (lf 132506990739664) (lf 13825851470)) (node (lf 18144022437905) (lf 133605092925651) (lf 3227907) (lf 119861129461846)) (node (lf 4094042157) (lf 51133398212635) (lf 3359067) (lf 4094042157)))) (node (node (node (lf 4764852231) (lf 12953460881) (lf 123709890977949) (lf 3457387)) (node (lf 3422773267) (lf 35738221944865) (lf 13282196222757368004680) (lf 105563585773596)) (node (lf 50031738740763) (lf 5436448781) (lf 139104664576213) (lf 15704342582)) (node (lf 106113677893785) (lf 9003002018649834406036) (lf 3490079) (lf 133055940280416))) (node (node (lf 1138699) (lf 7852236853) (lf 1843415) (lf 3449251)) (node (lf 117108525703317) (lf 11953940565911115726914) (lf 130307900334251) (lf 10603749406)) (node (lf 88521223397525) (lf 1504246261309030414) (lf 8121131097) (lf 138550948364346)) (node (lf 1315106070263595042) (lf 53332287348821) (lf 3522875) (lf 136355548954736))) (node (node (lf 112710479126669) (lf 1531963) (lf 1585320401323098144) (lf 105562780467216)) (node (lf 118207768879251) (lf 1035945575865450695) (lf 139104396091597) (lf 13825064995)) (node (lf 1288047087694594070) (lf 132506252353741) (lf 1711436585126035516) (lf 16241279043)) (node (lf 1400875) (lf 136903762043033) (lf 3342663) (lf 1400875))) (node (node (lf 7600842271574581174406) (lf 68723839311931) (lf 827491) (lf 105563317338136)) (node (lf 7969822190145161576584) (lf 58829979639883) (lf 1085497268139327664) (lf 1425509)) (node (lf 53328528793617) (lf 981902380739747986) (lf 3350935) (lf 128657222615126)) (node (lf 97318524510375) (lf 1558295504352788506) (lf 3539291) (lf 97318524510375)))) (node (node (node (lf 11208351879) (lf 1466419) (lf 139103322218709) (lf 3244397)) (node (lf 12013707411) (lf 1441187618913386528) (lf 136904835915977) (lf 123155772080156)) (node (lf 87421711769747) (lf 15906480331) (lf 138555110105300) (lf 16912449590)) (node (lf 123708011454621) (lf 5973401623) (lf 3260709) (lf 16107044965))) (node (node (lf 5033287691) (lf 1515577) (lf 1794255) (lf 3391869)) (node (lf 17044108140563) (lf 14228750536) (lf 129758144315562) (lf 123155906297886)) (node (lf 103914654638229) (lf 1712209) (lf 66528306077785) (lf 119859653066816)) (node (lf 127005338427527) (lf 66526426882073) (lf 3440961) (lf 138555109113976))) (node (node (lf 17043571204107) (lf 1414163272302936090) (lf 15101305049) (lf 123154966773776)) (node (lf 963857191877664902) (lf 5973352521) (lf 138554573168844) (lf 15435874339)) (node (lf 10805829775) (lf 123709085524113) (lf 139104127525053) (lf 123159127523406)) (node (lf 129205167055019) (lf 136904298930377) (lf 3342667) (lf 129205167055019))) (node (node (lf 88520417992841) (lf 68723839311925) (lf 1892455) (lf 123155503644696)) (node (lf 17044376608779) (lf 99740291233316286277107722) (lf 134706483585203) (lf 16241770610)) (node (lf 35736342732817) (lf 7852466261) (lf 3383707) (lf 138552827412566)) (node (lf 96768768655502) (lf 1810525) (lf 3408225) (lf 96768768655502)))) (node (node (node (lf 7305658333200028598407) (lf 92487031301390908245950482) (lf 139103322218653) (lf 3457393)) (node (lf 12013756563) (lf 106115490054304) (lf 16712081641) (lf 131951865233436)) (node (lf 8043492070650799079562) (lf 14027432077) (lf 991287) (lf 119859250413626)) (node (lf 123708011454609) (lf 14564384979) (lf 3244331) (lf 131956831289446))) (node (node (lf 10403029131) (lf 66524279136281) (lf 1695903) (lf 3539325)) (node (lf 30238247673863) (lf 56630151012359) (lf 68727060930667) (lf 131951999451166)) (node (lf 6936696433977169445004) (lf 62128917192783) (lf 136905574121688) (lf 128655746220096)) (node (lf 1908903) (lf 123709622509781) (lf 3547567) (lf 1908903))) (node (node (lf 43432789794827) (lf 103366643826858) (lf 15101206689) (lf 133050571571216)) (node (lf 84626873552489231146975240) (lf 14564270279) (lf 1657386792527724592) (lf 16912449571)) (node (lf 18144022470681) (lf 8855446076609906966672) (lf 139104060407996) (lf 131955220676686)) (node (lf 128654538793098) (lf 9150593986187843240136) (lf 3539279) (lf 128654538793098))) (node (node (lf 7674638247921714299016) (lf 139101174472891) (lf 128108608643239) (lf 133051108442136)) (node (lf 50029725442067) (lf 129207314768011) (lf 134156727763122) (lf 12885426230)) (node (lf 53330676293657) (lf 14832804051) (lf 3244315) (lf 128657491050586)) (node (lf 62126769446957) (lf 68725718605853) (lf 3539297) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcaa239c473098d 0xb8c15b44c7867e 0x1eee29387748f73 0x16cc2c4c6410b11) (w 0xa5a3dfc14f0f7b 0xef433e47c18f7a 0x53a3e1c7af0f1a 0x15d42de47c5821e)) (q (w 0xa642b985ba8b7b 0x119c24147c78b1e 0x1f2e1e682b68f93 0x17d23e6c17108a5) (w 0x19042d447cf8b12 0x17242f985988b53 0x114a3e8c2af035e 0xc4c3dc47d38302))) (q (q (w 0x1f5e320861a8fab 0x7e22c8c5750b21 0xff434f47d983ae 0x14743b647db8f02) (w 0x1eec3d147dd8a36 0x43c0a847bb8fba 0x1ba23efc1710fbb 0x1c523f0c6f90a3a)) (q (w 0x1c123f1c51d0a56 0x1f963f187750a3e 0x1f9e28d851f0e19 0x1f9c38a85290f45) (w 0x5c40b686568f47 0x1fa611080088fcf 0x87c2c986310b45 0x9bc149421f835e)))) (q (q (q (w 0x5ac05d81528527 0x1fae2d485b28b47 0x1fb60c781910e71 0x15123f7c4c909cd) (w 0x142c27f47f1879e 0xa5c3de81528fe7 0x1d1c13e872e8f7b 0xa0c14087188feb)) (q (w 0x18e42fb47f58fea 0x1fe622887f78c6e 0x17ea3fdc5770c69 0x1ffe2dd87fd8bfa) (w 0x200e14b880188a2 0x17722edc6210bb5 0x1f3c22845dd8bfa 0x18dc31c85b4900b))) (q (q (w 0x202632085e6900f 0x15cc2d6480b8bea 0x16ae31c85aa901b 0x20342f6480f8b16) (w 0x20464048634901b 0x106e20d8417056d 0x1d4a3e5c3c30f95 0x1c09048138862)) (q (w 0x19042d241218246 0x169610b82548247 0x20563b1851f0e05 0x1cd440bc52b0dfd) (w 0x1aa429586b29033 0x1c1411e87749037 0x14ac38b481d8e6a 0x104e20982b6903f))))) (q (q (q (q (w 0x163a410c6390c6d 0x8f43c8458f8ae6 0x1e42411c7090e72 0x1b0a412c7690a3a) (w 0x1f92413c6b30a3a 0x20ae1e4882987b6 0x20b6354851f0d85 0x15be0d7856f0b35)) (q (w 0x15122cdc50b0a85 0x12412f482f837e 0x1ffc14b404984c2 0x20ce0eb84b69063) (w 0x20d637f851f0e89 0x20de384851f0f21 0x15ce2b985fb08a2 0x13f241cc20b0539))) (q (q (w 0x1fec2ec483b8a16 0x20f623384b48ff7 0x17d441fc6410bb1 0x17a2421c32f1083) (w 0x12443d848458c72 0x142c29f48478f4a 0x212e2ed858c9093 0x12443b6484d865e)) (q (w 0x1254243484f8ee2 0x9b43514851836a 0x1f1c0a9485384de 0x1a5c07d87788f8f) (w 0x149c290877290ab 0x1aec07c869a90af 0xb9c27648598e4a 0x15c430f485b85c6)))) (q (q (q (w 0x1e4c1ff877890bb 0xc7426b485f8d2e 0x1906320860a90c3 0x106020804500f5) (w 0x13b4274831d09a9 0xa52432c1c910c7 0x1fac12a4867900e 0x21ae318856090d3)) (q (w 0x21b60d780010b26 0x21c3c3870165 0x12aa2b0c5630ac2 0x208430e45638c16) (w 0x158e2bb85628c17 0x1a0230ec5030a95 0x95a437c23b047a 0x15d42d748718fd6))) (q (q (w 0x16be25e854e8aeb 0x21ce02280470975 0x16e22ecc7d70bb1 0x104a2b8c61f0ae2) (w 0xe1428944118822 0x187e310860e8827 0x9523ebc1b903e9 0x18e43064875843a)) (q (w 0x21de27284d28c1b 0x139a43cc20503ed 0x18c42f0487b8926 0x18c42e945e18b82) (w 0xabc17985c10ba7 0x21fe13f855c90fb 0x1d12440c4bf0a9d 0x12fc26f423f847e)))))) (q (q (q (q (q (w 0x221613a868e9107 0x221e27381c509d5 0xefe1df83c5056d 0x14fa444c3d7056d) (w 0x140c29f488b8a2a 0x7242a1488d8916 0x7142a2488f8a7e 0x15dc31a854e9123)) (q (w 0x443585c08aef 0x155428b45c1855e 0xa840e0829e8aab 0xd561aa82b690d7) (w 0x224e3b381050d25 0x113a44ac2df05a1 0xad421548319062 0x17f431144298852))) (q (q (w 0x225e1c484fa8857 0x226625183cb0a7d 0x113a44dc20903e9 0x53a44ec14f0f9e) (w 0x18e42c5489f817a 0x95440781509143 0x1702451c26f02da 0x121a452c2ed05e2)) (q (w 0x95a453c2e505ba 0x22a607c889f101e 0x1352455c27b0529 0x15dc2f348ad8642) (w 0x844274457787d2 0xcb4420844a8bcf 0x12fc25348af867e 0x22ce24884ec9163)))) (q (q (q (w 0xa7a45ac397089d 0x22842f448b7831e 0x43c1f687c50bd3 0xf641e982b69143) (w 0x22261e8888887a7 0xfb21aac34f06a9 0x139a45cc2ef01f6 0x18842f548bb915a)) (q (w 0x1f3c229460f8c1e 0x1741a081510c43 0x22fe07c814e917b 0x7e2460c3fb07d9) (w 0x202c22747d78fae 0x10ae21585fa9187 0x17ee22988410655 0x53a462c5290de1))) (q (q (w 0x231437046218c42 0x14341e0888e918b 0x232619f84da918f 0xa8a465c5290dc1) (w 0xcfc37a48cd841e 0x231c29586e8919f 0x234e2fb844e91a3 0x2346468851f0df1)) (q (w 0x1b82169c2d30755 0x147c37048d191a2 0x172c15748d58df2 0x235e14188b68b97) (w 0xa54403c8070a9d 0x1fa246cc26f02fe 0x1c0ee48db83b6 0x16fc2d348dd8446))))) (q (q (q (q (w 0x1ba429386f08b4f 0x238613a825491bf 0x238e26d842b0895 0x18de31c86370a9d) (w 0x15122ecc5d909b5 0xeb422748e5875a 0x23a619f88e291cf 0x121400e88db11b9)) (q (w 0x12ec28b84990906 0x231423384fb0a02 0x234415b8317099a 0x2376405845091a3) (w 0x1512475c0cb029d 0x23b624c84850376 0x120c373848b11d1 0x1b82474c3a50876))) (q (q (w 0x23a4477c6e90a56 0x119c46884bd07f6 0xda447748e9918a 0xdf444748f191a2) (w 0x23ce266850b056e 0x23d6180800305a1 0x23b247bc42f11dd 0x23dc37688e9075a)) (q (w 0x23c437588f30df6 0x1bd4462846711a2 0x17162e282ae91d3 0x14bc26d860b0a91) (w 0x7416848f18a66 0x23e624188f3890a 0x120c47dc1bf0911 0x23441d287e091fb)))) (q (q (q (w 0x231423388e911fa 0x23fe248853e91d3 0xd9c1be83810fc2 0x234447484cb056e) (w 0x142c2ac48d1918a 0x24060c0864891d3 0xfb2481c0b10281 0x17241574905821e)) (q (w 0x241e28b84fa8b93 0x1142484c35309d5 0x242e02e832d1082 0xaba486c34102de) (w 0x210c22945e18bc2 0x17b62fe85ec921f 0x12d4259804b0601 0x143c20b85589223))) (q (q (w 0xfec2ac86fa882f 0x72414e491387ee 0x245e12d81dc922b 0x114a48cc49911f1) (w 0x10d43f0491b866e 0xad4286804b0602 0x10ec3f0491d89f6 0x13ec41e850d123a)) (q (w 0x231446884670966 0x23e41d188ec8fc3 0x157c48384990906 0x20f4280804b122e) (w 0x1f8415b82f9062a 0x231446884670966 0x245e24884e68fc3 0x54248ec05d02a1))))))) (q (q (q (q (q (q (w 0x2ca426c05d109a 0xe242aa491f812e 0x74e0d481d28aab 0xbda160c2a50581) (w 0xa9c17a42f7854e 0xbce15382f285eb 0x1422247c471091d 0xaa41b2450988ea)) (q (w 0x7460d481d086cb 0x87a232c1ad08c9 0xa9c45241ab8356 0xa9e2b58000843f) (w 0x22b5c56d0001 0x159c00045658aca 0x62b480008acf 0x6ba2b4c593035d))) (q (q (w 0x165c0d7456d8b2a 0x6be2cc81ae8b27 0xaba2cac5c3055d 0x174416d42af8b8e) (w 0x160e31c858285b7 0x16122bdc62f0af5 0x16fc2be45858bfa 0x161e2df85868afb)) (q (w 0x18022cbc6310b39 0x18cc2b245998c66 0x165631985948acb 0x15b22b3c62d0acd) (w 0x18b42e2456d8c5a 0x630c80008b3b 0xaba2c9c6190b25 0x17cc2f242af8c32)))) (q (q (q (w 0xa9e2f982a68b7f 0x15e22e1c5f30b91 0x16c42d045798b62 0x15ae2d8856a8b43) (w 0xaae23782ab08c9 0x22a2232c31d10ed 0x5bc45e446f82be 0x24166836e8b63)) (q (w 0x16ac12a45c58146 0x172608288e08b8f 0x1f422e8c32109d5 0x77c13245e585ae) (w 0x94612884aa8be7 0x162a2fec5e902a1 0xdfc44b45c78b8e 0x13f41c085008c03))) (q (q (w 0x186642581508703 0x15aa316c4d509cd 0x3160a980c9018a 0xa5a064c50d11fd) (w 0x22e2317c26f0ae2 0x118c253463187fe 0x18e640382968c67 0x13fa403c0a306dd)) (q (w 0x182c2a548778a2e 0xfbe30783ee912f 0x13fa307c1fb052d 0x22a610b88a586c6) (w 0xcb245ec59102a5 0x1741a186198c32 0x248607d889e91c3 0x18e2491c4911175))))) (q (q (q (q (w 0x139c27684bd03f6 0xf4406446398922 0x7ec13382a0924b 0x15243fd832a924f) (w 0x15da3fdc4bf05de 0x1b822bbc4bf05de 0x12ca494c6f70a4a 0xa042ae492b897a)) (q (w 0x5e00b8008925b 0x136a497c8210a95 0x3cc0a74931897e 0x24d626985589267) (w 0x140c2a149378a22 0x15c42704939846e 0xffc1f5493b8532 0x254058493d81f6))) (q (q (w 0x1a9a49fc149028a 0x240414b4941887a 0x13a427381fb06a6 0x18ce25e86329203) (w 0x16ec32487fd0fa5 0xcdc273890106a6 0xa0c371849509ce 0xfdc267855f04ce)) (q (w 0x20c23e9c3fd0d12 0x17841b2490182f6 0xb0600782c08bc3 0xada4a1c7fd0895) (w 0xfa24a2c4210846 0x119c1b184b305d6 0xbbc2fd49478fc2 0x25260bf82948bf7)))) (q (q (q (w 0x23f24a5c8210a91 0x12fc2a443a5874a 0xb14249848291fb 0x253e1b183ea929b) (w 0x13a24a8c09106c9 0x180a4a9c4eb05ca 0x24415583650b7e 0x190446083e9094e)) (q (w 0x16fe2a486351012 0x7ec10a82990dc5 0x23044a883e88c07 0xcb4160832a92a3) (w 0x13ac30186488583 0xb0419b84490682 0x17bc2f585bd0bb6 0xabc2e685e312a2))) (q (q (w 0x1bbc2df84c10b2a 0x13b2157c2ef0dca 0x119c4834449842a 0xd9415682c08b2b) (w 0x42b285e30b9a 0xfa4019800f0122 0x2024195832d07da 0xab622585f5107e)) (q (w 0x13ea301c4670965 0xa82377c50f06ce 0x17c420549518326 0xbec259440b8b3a) (w 0xdc17b45f18996 0x182217bc32f0656 0x1fdc22749558ade 0x113a4acc54d12af)))))) (q (q (q (q (q (w 0x1f824adc2950ffe 0x12124aec5950566 0x24424afc48905c2 0x25862338603062a) (w 0x98a4b1c805029d 0x259e0ed8965823a 0x25a6180800706dd 0x136a4b5c4d70965)) (q (w 0x124c31644c5898a 0x212c196462d8562 0x18ae2b7862a92db 0x153411b85030a81) (w 0x17dc2de8821052a 0x18e419b84510bfe 0x133c2ac46398922 0xf2c1e082b692df))) (q (q (w 0x120c16f88f88783 0xf741ea82b692e3 0x25d612482a292e7 0x1ee61c1831b0f71) (w 0xa524bbc4cd056d 0x181c247497984de 0x25ee13782968c0f 0x97c131809f0449)) (q (w 0x25f62458482844b 0x136a495c2eb1255 0x17e442e8549111a 0x1512446c5f71042) (w 0x132424f84e90382 0x18be31784e092ff 0x22c24c0c3550fdd 0x202c1f649838c82)))) (q (q (q (w 0x261e1d18482930b 0x211419f85f70895 0x234424889470dea 0x149c1cf86e8928f) (w 0xfec4a3c9470de2 0x262617387e1075a 0x1ba429386030de1 0x2624375836905f6)) (q (w 0x1f84468837d056e 0xe843f042fb85ce 0x1f2423382df12e2 0xf2c1cf87e09313) (w 0x262437885270dd2 0xca449488d505f6 0x219e433854c85f7 0x14a4378846711d9))) (q (q (w 0xbec49488d50dc2 0x10d447742fb8df6 0xbec376498b8dd6 0x2344489894685f7) (w 0x1f861d682e70fc2 0xca43f089891189 0x258447447e18a16 0x14fc462849711a2)) (q (w 0x1bb419483e50fc2 0x104447447e18a16 0x237a468c8d11227 0xb7c17383cb0f92) (w 0x10d424b88de928f 0x1bac46889470a7e 0x24a417d850b0fc2 0x124446742fb91aa))))) (q (q (q (q (w 0x1b1c37286f1055a 0xcfc25f88e28fc3 0xe4446587e0919f 0xfec177892909e2) (w 0x1f8646a86f3075a 0x1bd43f0849111bd 0x1bcc46a848b119e 0x13b23f0c3fb075a)) (q (w 0xd0437a86490426 0x1b941568337067e 0xab649484f10d8e 0xeb41fd83911196) (w 0x19263f086f305de 0x23ba363c26f0c71 0x1bb417d86fb0c92 0x1b9624c86f08c93))) (q (q (w 0x11dc234839f09f5 0xa543ff84528fc3 0xa0c19f86e302fe 0x157434486f504ce) (w 0x8dc1fb83fd0fa6 0x1bc43728541055a 0xf041e786690fc2 0xeb437982ef0722)) (q (w 0x23bc49488d50a16 0x192617d86ed0c92 0xcb41f6814d1281 0x114430d883f1012) (w 0xcfc25f888d09b6 0x23120a6c3fb05de 0x23540a686f50922 0xfa2344c48b0de6)))) (q (q (q (w 0x18d42df880906e2 0x22342a484790896 0xcfc25f814d0ff6 0x5361c883fb05de) (w 0xab2334c24b0cd1 0x1bec1fd86f305de 0x16fc25e82ae855b 0x24a427883bb0772)) (q (w 0xab433483fb05de 0x1bd42a282370722 0x1a2429f8503029a 0x24a427886f30df6) (w 0x53647788cb11aa 0x534156c50b111d 0x1bb446a89290c92 0x2ec0a7414d85f6))) (q (q (w 0x5360a6898a855f 0x109a17dc33f1261 0x142c474855b0502 0xadc26788e88b7f) (w 0x13ec40384fc8c93 0x53647b814c8cd3 0x21f2344c4cb056d 0x24dc15b403d807a)) (q (w 0x1b9615984268dc7 0x54a376c1ff0add 0x89c0d546f18196 0x170c31485088de7) (w 0x18ae31585088deb 0x8be11783770de9 0xd9c37dc50d09f5 0x153c11785488fa7)))))))) (q (q (q (q (q (q (q (w 0x1f8604d8222845f 0x9923fdc1c109d9 0x10ec47747ff8442 0x14fa0a6c14d0dce) (w 0x10ac22946e7892e 0xecc229480789b6 0x2316125854490fb 0x10ac27048cb8932)) (q (w 0x23463f48260919f 0x156246ac80d04ad 0x177430848df899a 0x23be123854491c7) (w 0x133c2ac853909cd 0x15041c2851491ef 0x24c60e784a89253 0x1a2a49bc10507d5))) (q (q (w 0xfec1fe87170502 0x9ec20488309283 0x90e1218714928f 0xae42d9883f065d) (w 0xfec400897a9313 0x263623384ba9317 0x7d24c7c2750a9d 0x15c44414991839e)) (q (w 0xa54115854c8ae3 0x21c44bd499384ee 0x106415b487184de 0x90414a4419883a) (w 0x118c4be424184d2 0xe141be84fa92fb 0x265603281f686fb 0x98a4cbc20d03e9)))) (q (q (q (w 0x2614225499983ae 0x119c1be4985821e 0x26760f081f89337 0x12124cfc15d0541) (w 0xc5c18049a1836a 0xcb24d1c4bb096a 0x91415148419082 0x1b824d3c20f134b)) (q (w 0x88413049a98412 0x51404a81489357 0x26b60e58084812b 0x15224d7c4d70c05) (w 0x6d40f845378a6e 0x98c04f825e9363 0x26d619088869367 0x5424dbc0510281))) (q (q (w 0xf3c33b49b981f6 0xa5a411c23b1046 0x5e434249bb84ce 0x145628a888e937b) (w 0x25ea4dfc2230a01 0x1c722b8c2010ae2 0x2706133826f04c2 0x5de1368177052d)) (q (w 0x121a411c8230e11 0x10ac22a49c385ce 0xc84213442b9106 0x137222ac55d0ab6) (w 0x150c2458503112e 0xeb429f44dd8a8a 0x9c412948978a06 0x216c34449c58432))))) (q (q (q (q (w 0x271e24e84e68d13 0xc5425c825b0445 0x12e626685590ab6 0x12ec12d83f10ab9) (w 0xf04334822307e6 0x13f427d80a30972 0x142c447837d0a16 0x12d418b84ba8973)) (q (w 0x1c0c294875a862f 0x7e167801e8eb7 0x532167c34309c1 0x28c11184e183ae) (w 0x201a4e4c4fd09f6 0x14a43cf4807867e 0x14a437f479f8e22 0x114a4e6c73d1397))) (q (q (w 0xada420c33f1082 0x273e1be82e7062e 0x1ce4356816f0c9d 0x27264e489ce93a3) (w 0x273e158824b07c1 0x10b44e783f312d5 0x15041be84b906d2 0x19a21b4c4fb1392)) (q (w 0xdf427d8369073e 0x1ac407c869086d3 0x102422743f38e36 0x27260e0854092d7) (w 0x17c415b84a310b6 0xdf41b4839f0cd2 0x14ac3b3436989f6 0xda444745f18e0e)))) (q (q (q (w 0x273e19f832c86d3 0x274e18b84d70969 0x275632f82090e85 0x7d40f88043002d) (w 0x145a00bc2631366 0x12224d9c4fd0702 0x119c24249d788ce 0x7040dd81f093b3)) (q (w 0xd041a6875e93b7 0xfec1fe86a293bb 0x1a841de866493bf 0x1e0c1de867493c3) (w 0x27961aa84ec93c7 0xaaa4f3c4c909d1 0xcaa4f4c56f0c0a 0xd04229432b85de))) (q (q (w 0x1a54204878493d7 0x142c2ad49ed93be 0x27c6260854893df 0x1ec041831f00a5) (w 0x1ee41085ae80a7 0xe1e077838701cd 0x268a4f9c1bb03ed 0x140c45249f583ae)) (q (w 0x217e4f6885e93ef 0x1af24f6c2470545 0x75c43149f9897e 0x10bc1b749fb83e2) (w 0x6cc4ca49fd885a 0xd441ab82b68367 0x5400d81f686af 0x28060df854093ff)))))) (q (q (q (q (q (w 0xd7e1af82b106c1 0x1aa21b0c2b506b5 0xcfc2284a038a56 0x267e0fd899e940b) (w 0x281e0fb804503c1 0x28260e081bb13b6 0x18b2505c27f0539 0x13a2316c2b306aa)) (q (w 0x14943544a0d8922 0x142c508c6c1141f 0x1fea50ac88f1427 0x285e3dc87fb893e) (w 0x285c2a0855109cd 0x285e24f8a150f72 0x156426783c11035 0x156650a8a171426))) (q (q (w 0x284e35d85290d51 0x91c2a04a1591fe 0x286617783ec942f 0x1aea50dc359056d) (w 0xfec35a4a1d8922 0xb9c16f87c8943f 0x12140da86a69443 0x1212511c4670932)) (q (w 0x7643534a258932 0xb2451188268d4f 0xb44002836e8593 0xb341b580089447) (w 0xdb417f8008944f 0xb7c47642ff92d2 0x2464416846706db 0x20b41648467144e)))) (q (q (q (w 0x6d446d81dc9233 0x119c24c8485003a 0x143415b8317105a 0x762338501105a) (w 0x246400e82c51035 0x742338368803b 0x119c25c401d905a 0xc5c1b682b69233)) (q (w 0x119c286822311b6 0x20b400e80070006 0xdb6416846706d2 0xc5c15b82c505fd) (w 0x7400182c90976 0x119c1b683810a02 0x157a00ec01d0d4e 0x23ec3e442c987ee))) (q (q (w 0x19da00ec467003a 0x1e4217fc3b3076e 0xbfe17f8681076a 0xdb63b483bd0ce5) (w 0xece15982b506b9 0xbfe17f836d0ee9 0xdb633883b50ea5 0x3ba1dbc04503e1)) (q (w 0x7da353c02501a6 0xc9402843b7876e 0x50c0a4855f007e 0x20b42948a1c91b7) (w 0x7436048fb8d52 0xe1434449698d76 0xe162a288630a82 0x1a260e281bf03ed))))) (q (q (q (q (w 0xaba50ec49f10c5 0x6d423442af82be 0x92413e829e944f 0x191c0c086b68493) (w 0x5ec40147e78fce 0xad41f0480384da 0x1f9c4e84a298562 0x6660cc89a68fcf)) (q (w 0x2482124c18f0491 0xa34411492182be 0xaa615485e0851b 0x251a2f0c4750de9) (w 0xc03746f582f6 0x1406b406d80da 0x9ec433406f81aa 0x1f2423388f281ab))) (q (q (w 0x208e3fe844e81af 0x23ce3b283410cc5 0x251e32283410d21 0xc024e8ca0703e1) (w 0x12fc2544a2b8626 0x17ee19f85fa945b 0x12d4259804b03b9 0x28be05587d0896b)) (q (w 0x1d5a4aac955091d 0x12b2518c6570686 0xbbc4b64a3385de 0x91c101829c92db) (w 0x28de0eb8016946b 0x3d607b80f50ad5 0x191a05cc0b90ad5 0x1ab40ae8179119a)))) (q (q (q (w 0x182c44140f782f6 0x113c35b460b9102 0x28ee133825e9473 0x28f623482cd090d) (w 0xb9617282e30a89 0x153251fc8730fb1 0x199a4fbc3eb13ee 0x1a140ba80f7048a)) (q (w 0x16bc2744a4184fa 0x17dc410821104ce 0x1024520833708a2 0x1a1413f86c50d6e) (w 0x13b22d7c8fb04fa 0x16be10885af11f6 0x1512520c01d0d79 0x91c24c80f711ce))) (q (q (w 0x220431e87fd105a 0x3de204801d0d7a 0x284c07b85250d81 0x99c35b85af0d7e) (w 0x9fc362827d0d0a 0x67415140f78d52 0x10c421782d08b5f 0x239e1ce81528d83)) (q (w 0x213442e8479059d 0xd0c3ee810f0b1a 0x3e434a42cf80ba 0x532521c1510fba) (w 0x154c2f34a459072 0x2916522849f0a82 0x1de2523c50b0a81 0x2282524c75705de))))))) (q (q (q (q (q (q (w 0x91c52248a185de 0x292e29487a0948b 0x293606580bb0ce5 0x5240a1803f00a1) (w 0x2946105814c949f 0x294e3d985250e29 0x294c28c851f0e25 0x41408786848a33)) (q (w 0x1aac05e871c94a7 0x2f43824a558cda 0x195a526ca4d0cd6 0xa5252bc16702d6) (w 0x74a52cc23b02d2 0x296e12982550072 0x34e06780d30011 0x20f252ec49911dd))) (q (q (w 0x14ac3b94a5f897a 0x10741e94a618a4a 0xa821e4c3c90d26 0x19c4cb441d8412) (w 0xaf615e832e94c7 0x252246ac8d507d9 0xd142624a658b7a 0x7dc03287e8898b)) (q (w 0x111c4404a67876e 0x18d42d9826f12f6 0x1782223c61b1106 0xa5420284010456) (w 0x8ae25f88810a96 0x1416282850713d1 0x114a283c6ed0c09 0x136e1a484db05b2)))) (q (q (q (w 0x2229bc5370895 0x257c15b49e98236 0x29ae1d687cc94d3 0x1db2536c4370ea5) (w 0x29be2948a6108ce 0x7d2538c2ef0ecd 0x13642284a7383b2 0x16ec41087fd0a9e)) (q (w 0x114226cc2950b6a 0x24ac4e74a7587f6 0xbac4e7492b9192 0x18f429a882294ef) (w 0x256a29ac54d10ce 0x14c629a85310a5e 0x150a29ac4910a81 0x6d4512482387b6))) (q (q (w 0x1db2512c46712b7 0x1f945128a798a52 0x1c14530876f0e0a 0x119c51289b294f7) (w 0x1dc4427886294fb 0x1dc41038a7f88ee 0x18d426d822a9503 0x19042de87fd0c36)) (q (w 0x12fc25486130c22 0x1d240b88a810457 0x2a0e25281cf0a8e 0x7bc00186c1090d) (w 0x213c53f862d03c2 0x1d9a0f7c4770ee2 0x95c316c10f085a 0x12fc25486130aea))))) (q (q (q (q (w 0x147c541876903de 0x13f423184690fca 0x1cd413785470e0a 0x29ec25281cf0d66) (w 0xa4a0f7c4f10e3a 0x12a411882ab0a0e 0x15d43208253138a 0x152c31f86350b7a)) (q (w 0x14a43b68a81097e 0x1dac0f785030fca 0x9bc2a387050da2 0x29ec25281cf0e6a) (w 0x1c1453084f10e3a 0x141e2cf8a5a83df 0x194a2cfca610e09 0x29e438246c18402))) (q (q (w 0xfec21b8766938b 0x2a060b8863914f3 0x101420083fb0079 0x2204458822b09b6) (w 0xca45408771097e 0x5c4278876b0e92 0xd0453588fe807b 0x8342a586530a06)) (q (w 0x124448b84ed097a 0x12f41038a0c8457 0xeb447f85030a96 0x8ae11583370f9a) (w 0x152c24588970f99 0x1dc425f82fb067e 0x187427e43298456 0xf43b88463097e)))) (q (q (q (w 0x1ff419487531502 0x16ec320882110ba 0x147c2d985b50b72 0x1da40b882950fca) (w 0x81c4f2403d8e0a 0x18762488401924a 0x43c17783ef094d 0x118c1b1842d0ece)) (q (w 0xfbe25f84fd09fe 0x2964339882b1195 0x140c2a5863f0b7a 0x18743b884bf07de) (w 0xf43f284310ea6 0xf6359826f0e0a 0xfbe248820709d9 0x1f5431080f307e9))) (q (q (w 0x25c427983ef066e 0x14341d6876714f2 0x14d42a283f707f6 0xfd60b884910c72) (w 0x15403486c10f79 0xeb4403875303f2 0x15042a1848b08fe 0x22c223fc17109fa)) (q (w 0x232426282ab05e6 0xcc4aa86050bae 0x53c26d81ff0dda 0x1ff414b87c502a6) (w 0x16f42c8864110ba 0x18fc31a863b0c7a 0x12fc23f85030a96 0x5c411983f50ee2)))))) (q (q (q (q (q (w 0x9bc368876b0ed2 0x8f411b847709e2 0x10b453842f38472 0x10c415587531162) (w 0x1bb431a86050c82 0x213c25f84dd0a96 0xf6c2a185450a06 0x8e411d867305e6)) (q (w 0x11dc01e8237103a 0x1b443b584f1138a 0x1acc39a826f0e0a 0x1c140f78a6114f6) (w 0x18e43b8403d8e3a 0x16ec3fe87e5140a 0x45c0ad41ef852a 0xe041b740cd819a))) (q (q (w 0x265c3b841178a02 0xbce25688b1039e 0xa4c44081fb14fd 0x184c32085bd0c6a) (w 0x1dbc17787e505e6 0x33408b846308ce 0x19cc329869300ce 0x5740bf818102f6)) (q (w 0x1d4c137854703de 0x10cc3b483fb087e 0x141a149c4390ece 0x15d4410856d1102) (w 0x17fc2fb81ff0462 0x1dc419f8a051316 0x9bc368876b0c72 0x298a1fac23907f6)))) (q (q (q (w 0x111c1298771039e 0x8c430986410aea 0x119c3b782ef05e6 0x19c066811708c6) (w 0x5ec14886530d26 0x19cc1fa815d0302 0x1da4149881d0476 0x10fc21987670ea6)) (q (w 0x9bc38289c50872 0xf638e803d0e6a 0x45e0e781fb03e9 0xf6382803d14c1) (w 0x226a148c43f0ea5 0x80c1504293839e 0xdc416b85e085e7 0x11442278219060e))) (q (q (w 0x95446083eb0a9a 0x16ac42288210bea 0x8661fd858b0b12 0x111e410884513ed) (w 0x54412b80551321 0x13160c789a488ff 0x29f40da8a071361 0x1c1410185290eda)) (q (w 0x281201ec03d0a8e 0x25d43f244db8bea 0xb5c1bd85e089bb 0x1144095854d061a) (w 0xc36204844f0a9e 0x141e0e789b10ed9 0x11fe2c8857508fd 0x13122ebc19713d9))))) (q (q (q (q (w 0xf453044c58406 0x1314339403d8e0a 0x5940b585e18d26 0x95c40781548c3b) (w 0x1b061a68a7482ab 0x1f5615182470fc9 0x21b2403c4330ed1 0xa5c061823903fa)) (q (w 0x163c2d9814f052a 0x16b42d4805900ae 0x15e13782551146 0x8ac3b78a6f13a5) (w 0x14a43b685470652 0x120a02cc7e514da 0x25cc16e853f09ea 0x2834248831d06b6))) (q (q (w 0x26243e4422b9166 0x18bc3b782970916 0x8ac3b885710402 0x10dc3a9805d0682) (w 0x9bc3f285290eda 0x15c08787670ed2 0x1b4438282170ca6 0x7ca02bc7490ed6)) (q (w 0x94c02a81b1039e 0x48c2d48153046a 0x8ec52c85b30b12 0x48e3828673149a) (w 0x16438241f384de 0x16e442e85b51042 0x94c0e785bb0ffa 0x16a412a810f0ece)))) (q (q (q (w 0x9bc0fd82970b66 0x16638e803d042e 0x164115c42d0ed1 0x16a412a810f0ece) (w 0x85c0fd82970b66 0x16638e826f007a 0x73c11984d910e1 0x18e40fa87c50ee2)) (q (w 0x43c1fd80690432 0x9bc3a487670882 0x1db428f86b30886 0x32415b44d98a52) (w 0x22cc1a9835912e6 0x73c52f876e8ae3 0x1ff4129832909be 0x16ec2d4882110ba))) (q (q (w 0xa5c2d985b50b72 0x12ea317c33f04de 0x7d4537805514ee 0x94c19481cf0ede) (w 0x20fc410885d0ffa 0x16d42dc85bb0b52 0x14a43b6826f0b66 0x17d41948a5a8977)) (q (w 0x16242d5882110ba 0xca6137858b0b1a 0x41c08580610ac1 0x165c194814f02a6) (w 0xa5411c82330ad2 0x1dc431781ff0976 0x136421b87530ae2 0x15c3f285290eda))))))))) (q (q (q (q (q (q (q (q (w 0x1c14368876b0e92 0x110c278826f042e 0x8cc14a40578d66 0xf2083c7c50b66) (w 0x1acc38e805900ae 0x163c08340578e6a 0x43c12a85ad0b52 0x8aa083c6b30ece)) (q (w 0x85c382810700ae 0x1c7439a826f007a 0x20ac465876c80af 0x5c43b487e50a52) (w 0x1acc39a870500ae 0x5a402c81f280af 0x85c38e80570ce6 0x29843598735007a))) (q (q (w 0xfd40f740578e0a 0xa441fd826f0e0a 0x14a43b684390ece 0x201c39a87050fca) (w 0x88a02cc0570e3a 0x19cc3298067019a 0x5ec0bf81810d26 0x57402b8735007a)) (q (w 0x15e02b880700b2 0x21c00682d70b81 0x1534187803106f6 0x5440a7844f08a2) (w 0x1ff431a812d0256 0x16b42d485850b1e 0x9d407c840904aa 0x1661048950801b)))) (q (q (q (w 0x21e08782190f89 0x16ac12981cf1361 0x80c02e85a30b16 0x21c3b384370ea6) (w 0x1c1428f85290eda 0x13c42628a4d0ce6 0x1b4430e800d0d26 0x15c35987490ed6)) (q (w 0x21e38e803d042e 0x7be10481930fa9 0x7ce08783fb12c5 0x21c1338a350fc9) (w 0x3434981ef0ca6 0x1c7401e82170c3a 0x15c3a4876b0da2 0x21e3828a610d66))) (q (q (w 0x7be31685c7029d 0x65c52682f304ce 0xf410b871d098a 0x21c3b486b300ae) (w 0x8ae14482f28433 0x151c0f78a4d033a 0x1acc043876900ae 0x1c7410c869304ea)) (q (w 0x1f920f7c03d042e 0x137433942198bae 0x80c10c869302be 0x21c3b481ef02ba) (w 0x1f52043c0570d66 0x21c02b81850406 0x151c0c3822a830b 0xc320c3c08700ae))))) (q (q (q (q (w 0x1ff431a812b0152 0x17242d685a90b0a 0x147c21c87671126 0x1d240c587690812) (w 0x15c01e82170e0a 0x1c743498275010e 0x6140c3867309e2 0x61402b85470456)) (q (w 0x17820c2c70514c2 0x19c329817d02f2 0x27c219815b0ed2 0x6140ae82230136) (w 0xf601e8057010e 0x1dd202bc8010531 0x7140e08a470a3e 0x12f416440878eee))) (q (q (w 0x21743fe84df08a2 0x1c120c2c5b90b76 0x62e01e8187810e 0x1f920f7c8e90fc9) (w 0x8ae2ae82198a16 0xb2601e82918eee 0x1da216bc94f09fd 0x137c1a683431026)) (q (w 0x8142dc865310ba 0x142c25e881d0532 0x1cd40fd855d0abe 0xc36102865285e7) (w 0x7be01e81ef0eed 0x25cc0df84cd13a1 0xca6125888f148e 0x7bc2a9834d8fca)))) (q (q (q (w 0x7be0c5803d0eee 0x11441b883070551 0x17fc1f58905089e 0x41c23f821b0bde) (w 0x1d9c16a8769021e 0xfdc20a8945083e 0x1c743b5826703de 0x13c401e87770e0a)) (q (w 0x41e39a86b30316 0xb5a0f7c9ef0fc9 0xd3210dc58b108a 0x41c16481ef0aa2) (w 0x41e01e87770316 0xc41a483790b81 0xd1441880c3018e 0x1da445f8151030a))) (q (q (w 0x1624368876b0e92 0x3e4095812d0b66 0x9b414b85b50b06 0x7be0838284830b) (w 0x87a16bc5e91171 0x241406180c706ea 0xb543b388bf126e 0x106c206812b0ea6)) (q (w 0x162440485830862 0xfdc2d985b5030a 0x81c3b882f3052e 0x1b443b581fb03de) (w 0x9b401e87770e0a 0x41c34980f90e6a 0x109a0c2c71d0d66 0xc8427f837f07e2)))))) (q (q (q (q (q (w 0xbce10c822b0ab6 0x24dc1a6c50b1149 0x1d9c23f85ef0fca 0x3e411583f7081a) (w 0x9b40c281ef05e6 0x1ddc38e81070d26 0x41e3598735007a 0x7dc34481bb148d)) (q (w 0x16240a980550fca 0x1ddc13382950b66 0x1f120c2c735007a 0x10543b3810f0436) (w 0x61410c855d07ee 0x293401e87770e3a 0x1c1439a86730476 0x7be51389d0830b))) (q (q (w 0x41c35981870309 0x16cc52c4185807a 0x9b407c82af0b12 0x41c33981850d26) (w 0x1acc39a87050e3a 0x6162668468820f 0x167a10dc3fd126d 0x61c2cf42af820e)) (q (w 0x13ec24c8184830f 0x223c0518a4712e6 0x142c47482230496 0xabc3bb859f0fca) (w 0x41c3b94185807a 0x1c1438e8217043a 0x1acc0c38122820f 0x48c13382908247)))) (q (q (q (w 0xf408381850e6a 0x48e3828a610e3a 0xdc1b883070b81 0x113c22880c3018e) (w 0x1f143ee890507d6 0x16b42c785ed0ffa 0xb543b4810f04aa 0x10544a2841f0ece)) (q (w 0x1acc368876b0e92 0x3e4434418587ee 0x31c01885608523 0x3e445f81510186) (w 0x163c09681e90ad2 0x8e412a85ad0b0a 0x1dac3a48297052a 0xfdc39a87050da2))) (q (q (w 0x614349829101f2 0x2412018c6b30e0a 0xd401b8259101a 0x54406180c70ac2) (w 0x1d242b4810f029e 0x1f4201ac6d10ed6 0x113c2288371060e 0x21142fa890507d6)) (q (w 0x43c01a858b0b12 0x107c3b382d50ed2 0x9a43498415128a 0x1d24018826b04da) (w 0x1cd438286d10ed6 0x41c09183f70d66 0xc601e87770e3a 0x19cc3f2882b0559))))) (q (q (q (q (w 0x1da401e877702d2 0x1acc39a803102e2 0x7ba018c70514c2 0x1c143f2883b14de) (w 0x21c01ac03d0eee 0x1c7410b821d0ee6 0x23a201bc03d0e0a 0x1ddc3f2850b0652)) (q (w 0x1c14530803d030e 0x1c140c58a60810f 0x14a42838252818f 0x16a406387050e3a) (w 0x19cc11d82950b66 0x1cd43828037010e 0x21e0c08806806f 0x88c01a40c7861a))) (q (q (w 0x21c3298067019a 0x1cd401b80c702ba 0x5fc40340358062 0xc401b80350ce6) (w 0xd63828a610e6a 0x99c38282c914c1 0x142c2ae4035806a 0xd601a8284806f)) (q (w 0x15d414a823104a9 0x31e50285ff0b7a 0x1f9401a803714c1 0xd601e87770e0a) (w 0x15e043834100ad 0x298433983dd0b35 0x194c02b82370476 0x7ec1fb8945040a)))) (q (q (q (w 0x1dc4106865280af 0x5ec40180c70682 0x15c349889304da 0x14fa02bc3f703f6) (w 0x127442d89530aa2 0x27bc25e88c8818f 0x79c133826912aa 0x16f442e8299052a)) (q (w 0x17fc2fc852914c2 0x14b4368876b140a 0x20c12582e4820f 0x194c33980670052) (w 0x48e0ae808702fe 0x8dc3b68497148d 0x48c083852914c2 0x251416a80c70ee2))) (q (q (w 0x85c1a640c787ee 0x21d412a821b0ee6 0x1792083c5a91012 0x8e41bc830f03d2) (w 0x4ac0968451089e 0x16042fa8295052e 0x9b40bd81070b66 0x15c06386931126)) (q (w 0x1d4c3b387690fca 0xfdc21f84390866 0x1d2439a8031006a 0x1c1438e86d10ed6) (w 0x2822018c03d0eee 0x291a01ac1c913ce 0x14a4530876d0932 0x1ddc3f28705048e))))))) (q (q (q (q (q (q (w 0xada018c031007a 0xf6275885b0642 0x88a018c0310dd1 0x143c53440578146) (w 0x293435940c788ce 0xf61c1803c820f 0x16941fd810f088d 0xbbc4824123821e)) (q (w 0x61e1a98a1a830b 0x95c129808f0de5 0xd61038034811f 0x291c01b82e71289) (w 0x1334063418b8b36 0x124c1ac84ec818f 0x86e25082b683d3 0x13a2043c0870d65))) (q (q (w 0x7544b24239870a 0xa4628e866084d7 0x532157c28b04c1 0xfec2a642c983ee) (w 0xb9e13d869085cb 0xda2179c49f0471 0x1a52183c4f709f2 0x1024186c6850872)) (q (w 0x149c386430f93be 0xd3629587088653 0x1c421a9c4f50909 0xbca1acc70d0922) (w 0xcfc32e42f38422 0x22721bac9dd0ca2 0x1264243437981f6 0xca62958328870b)))) (q (q (q (w 0x114c1fd83410ea9 0x90c33543f1889e 0x8fc337424390de 0x304333423f90de) (w 0x19a2060c391149a 0xff41bc43f58a16 0x97c02481de86f3 0x103625084ec84bf)) (q (w 0x11fe19f88cf1409 0x124e33183fb0ca9 0x1b1225dc38d123d 0x9ec3d844d9943e) (w 0xb5c4dc44dd8d3e 0x101c20185ca85af 0x101e2c889b88807 0x13de345851f0d41))) (q (q (w 0x1c1a283c4910a89 0x27a22a8c7670196 0x140924553823a 0x13c0a0455b8006) (w 0x15c628885428ad3 0xbd22c2c49f0a89 0x6ec242403b8076 0x29243c542f58392)) (q (w 0x10dc21f86b48b2f 0x1ac421c87548b3f 0x15fc08a459f8b3e 0x1afa048c0910ace) (w 0x45624588fb05f6 0x159e294852512d1 0x24222bfc24b0b09 0x12fc3af45858996))))) (q (q (q (q (w 0x8f43b145c18eba 0x207c3bb423d8e06 0x172619489c48b8f 0x1e822ebca050f5d) (w 0x178642b876d0a46 0x1796361851b0d75 0x13f22f6c17b0d21 0x1a3a02bc4fb00ae)) (q (w 0xff434744fd82ca 0x18b61fe88b88c3b 0x1c32317c8110a91 0x1c4a290c5250a42) (w 0x17ba32ec5211496 0x101e3168165080e 0x1b4617780fb11c1 0x1bce1fe88051371))) (q (q (w 0x1c763c1851f0e0d 0x1db60b2816f0c89 0x1dce38b851f0f6d 0x191a3bac4f512e1) (w 0x13aa3b6c76d137a 0x159c354407b80f6 0x1e860b786508acf 0x1f4637e851f0e59)) (q (w 0x9964e984f504c9 0x1d8a3eac1610d2d 0x12408f48018a3a 0x5fc3a0404984c2) (w 0x5ac337411f8cfa 0x5fc333480382e2 0x147c3d7480782e2 0x14a433c480d8e22)))) (q (q (q (w 0x261c476480f8cd6 0x5ac0b286649027 0x199c0ba8684903b 0x8540d0481d903a) (w 0x1d8a40fc29f053a 0x1cb241dc671077a 0xef43214857877a 0x114441d83410cc2)) (q (w 0x6244664869889e 0x19cc0be86528313 0x1a0c1de87b690df 0x215e42b866c90e3) (w 0x110c17f843513c5 0x19c41f9889e90eb 0x1a4420487649127 0x113c1fd88f2912f))) (q (q (w 0xfec438489b88a6 0xed43bb487190d2 0x21c444d489d8d06 0x83c0c989ec90e3) (w 0x83c0c982a29147 0x20ec19f87c2914b 0x1f0e221844f08a2 0x20ee0b7817d0ccd)) (q (w 0x20ec323816b0c85 0x200640087529077 0x1ebe3b8851d0f5d 0x23063b285c10a9d) (w 0x4fc0a2838b0161 0xdf425183e0827f 0xfc21c5ca470b36 0x21c4249878513c6)))))) (q (q (q (q (q (w 0x43c3c243f190d2 0xc6c212459b8e5e 0x1c9428d872c90d3 0x1d841a0865e90e3) (w 0x233e24a8862919b 0x3ec38f49098422 0x148c359491f8d1a 0x23cc2048946929f)) (q (w 0x258e440878092a3 0xc3a066c1830199 0x126440941838a8e 0x11c62388954861f) (w 0x1b420d6c1ad0a09 0x594006450582c2 0xbce52282f2801b 0xde20d6c4750359))) (q (q (w 0x594379437982ca 0xd8615983608da3 0x22fa148c2910ca5 0x57c34f46f3817a) (w 0xd0c15e48138d7e 0x22fe1778982857b 0x19f435f86f30d3d 0x195c3ea86b692ab)) (q (w 0x2554394476d8eda 0xfec22747d58ee2 0x259628d87a492ab 0x1a5a409c8130cf9) (w 0x22a449b496993c2 0x24de2d4880904aa 0x1ac24c1c601120d 0x80c15148939126)))) (q (q (q (w 0x28144058a18930f 0x28624c4c10507fa 0x18c5394991820a 0x200c40386ac934b) (w 0xfec4ab82e4900f 0x26e628d873c92af 0x39a4dec33f0655 0x1ab24e2c0ad031a)) (q (w 0xd9c27f44fd89fa 0x187630e873693bb 0x13f40bd81710d09 0x1ccc0b886b089fb) (w 0x1cf40b886ba93bf 0x14c24f1c51b13c3 0x27be1fd89e784de 0x146c39e89e70f49))) (q (q (w 0x284280487190e2 0x2864358409f813e 0x180421240a18d7a 0x16ac137812293cf) (w 0x281e0e081f693ef 0x14024eec50f13b9 0x73c2b14a1b86d6 0x287e32084a68ac7)) (q (w 0x152a060c0c1020d 0x252a083c1cf1476 0x4042b0454b897e 0x8fc37f40fd81fa) (w 0x1d9450c87848203 0x14a4392423f8f56 0x1dfa4a5c6fd0ac3 0x8fc1f5896392c6))))) (q (q (q (q (w 0x178a51dc821108a 0x264c0f184750b26 0x15341b9836512f6 0x191252dc0931497) (w 0x147c3d44a5f80ba 0x29a608783ea94c7 0xcb4535c05d0cc5 0x1c1c294877c94db)) (q (w 0x29c61b0886894df 0x1ada539c0bb0e05 0x20ee41d867714ae 0x1e2a52bc0bb1141) (w 0x1d5a450c8a103e6 0x5c439f49df93be 0x5c439b4a758f16 0x29e6106814c94ef))) (q (q (w 0x1c3a53dc32109d6 0x22c0d54a6394c6 0x9540ff82270466 0x15d44bd82950f8a) (w 0x230431f85bd0b22 0x1d54399810f04de 0x6ae35887590ebe 0x9bc48288111101)) (q (w 0x1de43c58a490d6e 0x1ad2113c7390f1a 0x29d435e481194ee 0x154149814c9183) (w 0x187c32b87dd0956 0x17bc2f588e10b22 0x1adc25f8905021e 0x1e343bc878b1492)))) (q (q (q (w 0x238610480808527 0x198a493c9271101 0x28624d3c683134e 0x14a43844a779012) (w 0x22044064a7d8f12 0x235253fc8090c6a 0xf246ac2ef14a6 0x130c3154a8194a2)) (q (w 0x153c36d879706e6 0x9bc4c9888105ca 0x220425f82509507 0xbbc1f48a830e82) (w 0x20242ff85bd1432 0x17dc41085f50c82 0x9bc4b14a83889e 0x250c31e4a858e6e))) (q (q (w 0x1e04542833f1287 0x1d944ef81aa950f 0x24144f786ac8357 0x17d440482ef1506) (w 0x23452549ef889e 0x1f14534826f04ae 0x1af436c873f021e 0x15d4404882113de)) (q (w 0x17d42fb85bd0b22 0x2202046c44f0bfe 0x5c435f833f1286 0xcfc4c2494384de) (w 0xbbc4a187410d5a 0x110c543808d1182 0x1e040c286be811b 0xbbc1288a189183)))))))) (q (q (q (q (q (q (q (w 0x168a128c6411012 0x1954383894380ba 0x19562ff85910326 0x1efa493c9271105) (w 0x111a3dfca590176 0xacc21249858b4a 0x8444f649ef8562 0x1d5c29887629497)) (q (w 0x162c48e86609513 0x2a2441b89f70a62 0x20d438e810f04de 0x2412544c7e7105a) (w 0x23ec40489f70b2e 0x165e4bd85b30b6a 0x7ec53787e7139a 0x1804212832109d6))) (q (q (w 0x22ec544892308d2 0x25e2544ca7107ee 0x1d5c11e89f70b6a 0x10bc21e8a88847b) (w 0x18d453b87a89517 0x12f42a788370a62 0x8f40fd84eb021e 0x22ec4918597105a)) (q (w 0x16b211ec26f07ee 0x85c08782550ae6 0xe2406484ff105a 0xcdc18d842506fe) (w 0x8f613783f7047a 0x22ec27581fb0b2d 0x1804212831b0642 0x8f61fb823d08d2)))) (q (q (q (w 0x1804212831b14f5 0x10f411e457388d2 0x1b1c2b9423d885e 0x8f43bc85310f06) (w 0x2a2c21783f704de 0x1524297822e847b 0xcec10684eb097a 0x113c0a683370672)) (q (w 0x20242fa863508a2 0x1ab439f810f1432 0x1cdc39987310e72 0x13c41fb823d0e76) (w 0x8f6545842f087a 0x20b2297c8fb1175 0x14bc18d84250192 0x1092297c43d085e))) (q (q (w 0x13ac27f831b06fe 0x83410b8503097a 0x53412a854d0a9e 0x17bc40485750c6a) (w 0xfdc53a810f1432 0x165c29785728b2f 0x10f411e89df1516 0x218a297c26f085e)) (q (w 0x53410688350922 0x14be545852f139a 0x8f429788110ef1 0x279a11ec43d085e) (w 0x14be4b084670642 0x11440fd807b0bed 0x1ac432383411316 0x13fa03dc26f0d6e))))) (q (q (q (q (w 0xdfc1c485750b4a 0xc842a784250c7e 0x26122b9c3f7097a 0x165e2d985b50b52) (w 0x15cc27581fb12f6 0xfdc538807b021e 0x1fac4bc407b84de 0x150c10b823704aa)) (q (w 0x10941bf838909fe 0x1e8c53c84eb0636 0x1ec2b3810f0ae6 0x10bc11e852f087a) (w 0x159c11e407b84de 0x5c453e4573887a 0x8f4297807b0ae6 0x201448e407b885e))) (q (q (w 0x14bc4e645738682 0x1ee03d842f047a 0x29ba2d2c31b0ba1 0x10bc11e852f00f6) (w 0x8f6231898280f7 0x32649180c910d1 0x26d22d4c2110b49 0x1b1e21285d18636)) (q (w 0x10bc48484690c02 0x179239dc07b0e63 0x10f4217873b0a5e 0xe2412385428f53) (w 0x1ea410885a5084a 0x1e223d4c42f00f6 0x14bc3d147eb8a36 0x21a6217873b100b)))) (q (q (q (w 0x10bc39d852f14f9 0x23ee294864a9177 0x292c0c989098cb2 0x260e08783f70ae6) (w 0x1d6c4c1815d1495 0x10a43d488691176 0x10bc39d852f00f6 0x1404d82d280f7)) (q (w 0x64c4d684ee85a7 0xc8c190831b042a 0x1c740648a6e89df 0x1cec2978a6e8e77) (w 0x279a03dc42f00f6 0x1dcc06485a508d2 0x15cc331814d041a 0x1e14087874702e2))) (q (q (w 0xfdc3c987650d8a 0x1e9429487168e77 0x1cec434c52f0f53 0x1cee03d843d085e) (w 0x259245dc2d30445 0x1ec3b949658a5e 0x13bc4798a6c9307 0x11a42ed8601084a)) (q (w 0x8fc06482ef0bd6 0x1e4c21483f70f56 0x74a4c2c7850eca 0x24c12c825503ca) (w 0xdc42e5821f0b42 0x29a422682f105da 0x16ac42285f5120a 0xafc15d858b0b12)))))) (q (q (q (q (q (w 0x23cc331884d123a 0x1d943cd87510dbe 0x22ec27f4093821e 0x24a0e9c37f0712) (w 0x1094277866302de 0x129429787a503a6 0x43c39d8983130a 0x1ec3c987850d8a)) (q (w 0x10bc21489ef087a 0x1d1203dc24f07ee 0x29fc0c240939372 0x23c20c2c82d14c6) (w 0x1afc36184bf067e 0x17dc2eb41d38d7a 0x74c4fb81710a62 0x205421e8227011a))) (q (q (w 0xfdc278839104de 0x14cc17d41d3906a 0x1dfc543863b10ba 0x1d543c08a850f06) (w 0xfdc21781d30ef2 0x267c44141d380f6 0x9442fa861b08a2 0x61419f84bf04ce)) (q (w 0x10f441b880d14c6 0x1ec1fb842f102a 0x88a0c2c71d03a6 0x15cc32c41d386d6) (w 0x201210fc15d0326 0x6160c28259885e 0x95216cc2d908e1 0x15d451d825714b6)))) (q (q (q (w 0x1fdc50285ff0bee 0xcec15442ed940a 0x1ff41f4845105e3 0x11362d985bb1012) (w 0xddc22689930c55 0x130426182ef1506 0xbc21bbc54f0a9a 0xfa422883710672)) (q (w 0x18d431e88090ffa 0xbc61778a8306ee 0x186c22582d905f5 0x12fc128833f0bea) (w 0x1ccc3a0873f0e72 0x9bc13882730d9a 0x15d4045825484e3 0x17bc2c587c505e2))) (q (q (w 0x230408789f702e2 0x13c436d87970d7e 0xbb2139c7410117 0x1af408781710b2e) (w 0x13c436c87a70e7e 0xbec15c897c85b3 0x190442e832b094e 0xcfc31a863b107e)) (q (w 0xbb61778881097e 0x89c0d582d904e6 0x10bc2978271087a 0x13c41fb839108ee) (w 0x6ae0c2852d00f6 0x9c63ce85290e1d 0x2862139c26f1399 0x202178c4bf0c5e))))) (q (q (q (q (w 0x19c40c680eb0272 0x2d406d8651066e 0x114411b81fb00aa 0x1f7c3e2844f0d82) (w 0x162c2fb897912f6 0x9bc08789f70b2e 0x1d7c39986b113be 0x2782040c3f70eae)) (q (w 0x281419584a708f6 0x18d4446883f0c82 0x22c44084bf067e 0xe4411382d905de) (w 0x43c2b3408b8a5a 0x15d425b81cf04ae 0x109431f8321062a 0x22c28183890a9a))) (q (q (w 0x10bc21e84290102 0xfdc03d81850356 0x6ac4e68185111e 0x48a040c1ab04e6) (w 0x2282045c58b0b56 0x27e435f40b58176 0x15cc50c865a81b7 0x20842a480db021e)) (q (w 0x11442fa85f71012 0x5740c9829306ea 0x61452e80808357 0xdd444686c084af) (w 0x1d5c3af85c10ca2 0x1d5c35888a30f42 0x91c44889ec84e7 0x140c13981ab05b3)))) (q (q (q (w 0x15cc47d4273911e 0x5740878a7d043e 0xb641fb821f8326 0x10a4139875b0ace) (w 0xfdc21e8257085e 0x2060c2808100f6 0x1ff4502843d1021 0x1de42978a850c7a)) (q (w 0x1e043aa83f7085e 0x204537808100f6 0x9ce0e784b684af 0x29bc0c28a5d04ad) (w 0x237448240818102 0x95e177818582e2 0x14bc362833f0f56 0xfdc217843d0f26))) (q (q (w 0x1ec43a387850eca 0x2043d4807b0102 0xb3e10082ce8673 0x1740ae816b134d) (w 0x176c2fa832d140a 0x8fc17785eb1012 0x1d9419f87850f56 0x1b14087886906ef)) (q (w 0xce4217843d0f26 0x1ec04087850f62 0x234113407b87ee 0x27dc0b888d28103) (w 0x2363a287910d86 0x1ac44ef89f711a5 0x278c1278870844f 0x2522046c08d0fd6))))))) (q (q (q (q (q (q (w 0x89c3994339846e 0x23a113c7570eaa 0x7ac13982530462 0x15d441089790a9e) (w 0x17fc2fb84750b7a 0x9bc227883112b2 0xfdc1d683150642 0x8c610189ec811f)) (q (w 0x17fc2c88a73029d 0x1ac40b5810f089e 0x9ce1d683f70ce2 0x17d42fb82510c6d) (w 0x1e7c19f84bf0896 0x834544444d84e2 0xe441138081007a 0x10f41d684f107ee))) (q (q (w 0x1ec22b814d0f72 0x11ee122898688e3 0x11c4297808d0e39 0xfdc1f1814d098a) (w 0x27bc214843d075a 0x23603d838308ae 0x139c234853909f5 0x20411343e39246)) (q (w 0x9cc3aa408189e2 0x228c41d42278eae 0x23043d342738526 0x11c617788b08527) (w 0x1af433d80b50e1d 0x1904231829308e2 0x140c2fa84fb1012 0x64c0d5889b06ea)))) (q (q (q (w 0x5ac52b40b582ba 0x19f43d386bf0e22 0x36c12882ec8357 0x91c14f42518d7a) (w 0x15d4128812304ce 0x112c2ff85f50bee 0x9cc05a81ab067e 0xa841338962816b)) (q (w 0x17dc32a81fb1042 0x5ac19f844f0856 0x1de43bf86b50f02 0x1132091c3f70cea) (w 0x10a40918273016a 0xc841f18081044e 0xe7c3dc8383084a 0xf3c1c883f7075a))) (q (q (w 0x1ec22b843d011a 0x43c3df87088103 0x19dc35b826f02d2 0x273205ac7790e72) (w 0x13c405a8807011e 0x14bc04683cf087a 0xe0c22b84250102 0x2384325408f80f6)) (q (w 0x16c405d814d00aa 0x87c08781f30fba 0x112c2ff859102d6 0x159c407833f14de) (w 0x2a0453e875b0f3e 0xf3c040852f011e 0x10943dc8323011a 0xfdc22b843d0852))))) (q (q (q (q (w 0x20603d8383075a 0x20403d83c70ee5 0x5c44618904811b 0x2d621e86c4811f) (w 0x1d943d582ef011e 0x25943a387930f0a 0x1ec1d683f70f6e 0x2d2047c08d0102)) (q (w 0x20243c2823f021e 0x1a0c0bf844f0bea 0x21a41fb83ad079e 0x2043c98747011e) (w 0x1dca047c07b011a 0x43c1bb40b58102 0x10f41f186c50f62 0xc843c283f7073e))) (q (q (w 0x109404780b510d2 0x2043dc808d0f26 0x298a03dc07b0706 0x202438e84f71322) (w 0x298c4c488368103 0x1ada046c80d09ee 0x13f439c869702c6 0x15408b8296811f)) (q (w 0x101c2d9814d11aa 0x20d4531808104da 0x20dc40a882d09ee 0x20621e842f07ee) (w 0x20b205ac20d03d1 0x18cc43d4117887a 0xcdc30f8945129a 0xbbc50c81850bd6)))) (q (q (q (w 0x43c1fb883514c6 0x48e2178837022e 0x20d4531833f04ad 0x48c08b8185901a) (w 0x10bc40a883707ee 0x20603d80810f46 0x45e05680cf01d1 0x20b2091c42f106d)) (q (w 0x53421e80b5030a 0x17940b88092816b 0x23c0918945016a 0xfdc04089df0fce) (w 0x1c7421e842f00f6 0x24e26489528103 0x119c19086ef084d 0xac437240b592c2))) (q (q (w 0x1ac419f86be830b 0x7a605a87a28357 0x1f2210fc44300f6 0x119c162895f037e) (w 0x87c2118421056e 0x1e8c03d80810246 0xe9c3f087f28103 0xdfc14284548247)) (q (w 0x10bc02b847d0756 0x1ec1568080844f 0xeac24089d0847f 0x18044ee82230136) (w 0x10bc10585a5084e 0x1402105c24f029a 0x82c23489bf05a6 0x82e2178185049e)))))) (q (q (q (q (w 0xdfc128c5a9084d 0x10bc03d823f0416 0xdfc45d89dc8417 0x82c05a85d1084e) (w 0x10bc0c2807b049e 0x20b40b2808c830b 0x1c7441b84f7102a 0x10bc21e81e9011b)) (q (w 0x20e20c2c18500f6 0x8fc0c28283006a 0xd60a6824f00f6 0x7a60ae841d1075) (w 0x91445b420b8f86 0x241440485f50416 0x298c40a882d05de 0x1c740a68283106e))) (q (q (w 0x10f421783f7006a 0xd603d823f030a 0x2322049c2110125 0x12f4241885d0916) (w 0x258423382c50bf2 0x1e8c40a880d0416 0x10bc26283f7106e 0xa0c4a28093087a)) (q (w 0x61401a814d00f6 0x294c12a4035847e 0x1ec15680348127 0x6162f68732806b) (w 0x159415581a90959 0x173408981110b32 0xb0450c82a5001e 0x20fc4048641098e)))) (q (q (w 0xcfc457844b0bea 0x2054406847705de 0xa62007c7a314c6 0x28843d141118486) (w 0xe0c22b82508227 0x216a0d4c081006a 0xf1420d420b94a2 0x8fe03d8035106e)) (q (w 0x110c0d4843d0119 0x82c4a2408d847e 0xd4046807b0102 0x204278800e8103) (w 0xe44046894505aa 0x1ec01a83ad07ee 0xf847e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(6,2535548817783202240660741470543901),(7,5030639291295021850191835727355963),(11,846779546095444138),(14,1094503917570736158),(15,4665484109443757495728421985124487),(24,14362820694),(26,73450397984372782437875771),(27,1139547611231649980),(29,12175328513094859710491),(30,1085489020795486384),(32,6494024117452704669832),(36,65893393987040002270527634),(41,53198639723788536736989320),(43,134156727894202),(44,869298093920854161),(54,927837191354318991),(55,117658348617879),(61,76171292748756839694975035),(67,7895593808851984695313),(69,710651029405472784137509625887),(71,1008911880251736097),(72,1683603422718953213516427619811334),(73,94906506713487256108621874),(74,8117414157133615882380),(79,133605830647955),(80,856725236946700783730016108570),(90,42041764574133294031844151901581590684),(92,1012654900665982928595003260938),(96,963857191876878359),(98,8296213655892576140887563882840074),(99,76473598089726430331855014),(100,41875732788927864769848761443279388888),(102,716158662683549838),(105,118207768879242),(106,37783211921949165929889821),(107,73450914556265487358607560),(109,8855491084563197567006),(122,123615100178952994481725446),(123,8265010643666361106462),(126,117570471193471488559898630),(128,1116998270905221177),(131,114854852747382799903588395),(136,11807033183448947097632),(137,1117026314023018697),(138,911194294672766570551203979294),(139,65289927079803932852248712),(143,8855301930079440609313),(144,981886983952629915),(145,9335174031209341075607),(159,56825417187140972361957516),(166,174),(170,18136064199188363872485390),(187,11806208973588706598929),(193,702630267856855070),(194,7600923335265207566369),(195,132505379938449),(196,106115221414033),(197,9335174031207529119901),(204,12953264273),(213,8855364983771751915550),(214,4612231018310575874092),(215,1819509228529090594),(217,96768768483463),(232,1342104577746755594),(233,1094492921112510643),(244,67706967188404633487999009),(247,1053967119858139311),(249,309514329630138465305336471574),(268,139104664576214),(269,132506789249228),(271,41210997076764699075342278832660684859),(274,133053524959402),(275,23112715662002302228432309771481066982661021728918),(277,1139544311153213628),(279,517249969341432039186687935647780430217282),(280,136902151102624),(284,9298280541963551178928),(286,9298276039462697451619),(287,614091709883532988582042796091),(288,11806208973589042167833),(289,136349642924089),(292,1121502422637977753),(300,623996742166823852803930906830),(303,1053945679448522926),(306,623995835472481667524687380634),(309,846779546028187787),(312,15705358442),(326,8265118744344961491001),(328,136353804320784),(339,14942159955973048975366),(340,282280555275775397087943393298),(341,194621209362531),(342,139104933011672),(343,9298023807094353002650),(350,100949475365900790123339790),(352,827042477460455760500823244872),(356,11812520078),(359,2292167328366708820805541968470033),(361,569517707998579937309007175827),(363,264946977058585738679398146062),(364,136903694753952),(365,124523196739434889154707464),(370,14020088509750865256508),(371,7600761188634916823101),(374,4685546137609459657245335354990652),(376,309520072839559989372977274906),(377,136905372475576),(378,15503999161),(379,827043686533867342118183862342),(381,111225787599529900205940815),(383,1117015867252736089),(387,1121529913650340019),(390,85767947010076),(391,136904701657303),(395,129207784546474),(404,1884247),(405,12322906976431257542726),(412,11806749426435853090841),(422,15033172055),(425,9039999098385983758502),(426,132506252378321),(427,123709286916241),(428,1121524407836917814),(431,1080987069898670224),(432,1008923428546789520),(434,12470512451469814947858),(436,1121530463943221474),(438,7896134288640320413774),(442,1080977169931051089),(444,3579078226246335963158),(446,133605831155925),(448,133605831123122),(450,136904701427878),(451,55616491363022193669849224),(453,626472924476808986263375249560),(466,127008761372883),(473,1080981022584717456),(475,96768768655499),(479,123709622509772),(480,136903762043084),(484,8302030247994227081244),(489,123709622419609),(503,1121528813870252207),(504,7140032177226632345236223594078240),(505,7600896314770914394139),(506,76473745663672971553325268),(512,75264598474125558016647343),(513,123314123386407213708361757),(515,32342344752912628957028366),(517,2515266406971510306941989988876316),(518,132505111437488),(520,139103053766856),(521,136355885498585),(523,1139544312227045589),(524,123709890822301),(532,1135030266232520860),(547,1032515441575152628765896966170),(548,1085495067505336465),(554,76473561110659443088392348),(562,130307833077937),(567,26296350451642499535708185),(568,109412398870107956041179215),(569,13429788191944845393964),(573,106114617442457),(575,34155991763780352463994912),(583,1621361843598311496),(585,9298140877039728304144),(602,1062978719843827886),(604,1139547611231772898),(605,134702188167317),(610,106114617417881),(620,9298140884736309698590),(621,15200626076827052007456),(622,9298239962829606625341),(624,15772115115),(635,16644276252),(642,34156102417216046910119953),(643,1121528813870317752),(644,13724918087124272185396),(650,1135044011537137876),(652,2031858),(656,1884275),(663,623995230714383416589069009102),(666,1121530463808970936),(667,7708187196958688130282974519984208),(677,15385147571206445949020),(680,981902372550991895),(681,102814874558598),(682,136355885326525),(684,1139547611096924190),(685,981886983952621703),(688,126456319918135),(689,1860080661596823626),(691,15771877406),(692,66498483964537087903039633),(693,15089733908562725388294),(694,1787984031137497122),(695,1842027226665943074),(696,1139547609419653304),(697,29319845682366284873023505),(698,3547451),(699,309519165923766794971811274812),(700,3350793),(701,3449113),(702,3547417),(703,136905372663961),(705,3416349),(706,1085496716571312273),(707,3547421),(708,3383583),(711,3514655),(712,3547423),(713,1805998429646979106),(714,76171477315286115515269330),(717,9298140900131283918875),(718,14647165200672710262850),(719,6040436766),(720,3350827),(721,10551974489564368805902),(722,132505983885488),(723,3547447),(727,1013416031379914905),(728,3579064710499651502097),(734,3547457),(735,5132066197314388150353245138157755),(736,8855491110951476633678),(737,14942313105852063088706),(738,69823509818040105039192202),(739,16913186940),(740,1884374),(741,15052993570294320398402),(745,3187019),(748,1508768004824694864),(749,3481935),(750,3514703),(752,16242229462),(755,132506990739649),(756,2842911),(760,14631485530),(761,8633918497494601515146),(765,279806791223248859707182989344),(766,1562766664964194318),(768,133605831188693),(769,1094504467595583690),(771,1819520227202613320),(773,37783101309053563100954672),(774,3416427),(775,1441249191900184608),(780,24181431311140196295327758),(782,8043645193034236928064),(783,3481963),(784,29319698112917294823981078),(790,104576031436796394391986205),(792,104576695564619044209549341),(796,5050916748228279694518374927663136),(800,3383659),(804,76473745663681218024734920),(814,1982694),(820,9003105606939157643476),(836,15637799054),(851,7969961814928219381895),(864,106390084321065885076029457),(867,9298244503819945459924),(872,3579078221848289452046),(881,76473745650166570851860680),(883,1121530463137759433),(886,123616834470152191827386402),(887,1139544311555875029),(888,10551929453568162258958),(889,86441406101644783734988825),(890,4612122915974116933661),(893,1121529913046376658),(910,16644784218),(920,623995230935757854622996947137),(941,15436726350),(950,1008893188419747873),(953,16913465468),(954,606664070053707624449463402675),(975,16108011632),(977,2031846),(980,16913318012),(983,136355549724784),(989,16644882646),(990,19647258394216945615552526),(991,19647258425742143007178777),(992,1292568831210160160),(993,871584749913088801011032358944),(994,10551947470165694996502),(995,19647110820264355939139598),(996,1094503917638443206),(997,119311441690777),(998,12986944725439260139551),(999,2892063),(1000,16644522042),(1001,1121529913046393045),(1002,5801363422547628973613459480379424),(1003,11745443982),(1004,1058448728514674830),(1005,8855419025868775497821),(1006,10551947470165694996494),(1007,86441775180659589822799886),(1009,2031703),(1010,2031830),(1011,1008911880251637793),(1012,1094477525801844870),(1014,725165861937872960),(1015,1139543212648366288),(1016,1121523864993988761),(1017,1139547611231568050),(1018,851266649557827642),(1019,3121505),(1020,1715924790516776992),(1021,136905372598457),(1022,3514721),(1023,1094477525197996179),(1024,136353804828750),(1025,864774697848676383),(1027,864778000075071521),(1028,3383643),(1029,2892123),(1030,16644964464),(1031,15436283928),(1032,8043645194133748531233),(1033,8855148809893817745441),(1034,16644685902),(1035,12885614656),(1036,14362869824),(1037,14362591262),(1038,711654513232846881),(1039,596754805902741702082668232856),(1040,3416445),(1041,1121530462734844057),(1042,136354475982944),(1043,136353804435486),(1044,123709622501529),(1045,15101272217),(1046,16644292638),(1047,136903694680231),(1048,29319845722916825407553568),(1049,1062978718233223343),(1050,16644571200),(1051,16644833376),(1053,1008893188151312417),(1054,1094504467595583658),(1055,3383631),(1056,34155733468823776722681870),(1057,1589814654229069838),(1059,9298280537558256320614),(1060,1139547611231748312),(1061,2744607),(1062,24181431293125797785845777),(1063,9187528005075795230806),(1064,132506654916783),(1065,1134992872366907451),(1066,8265123215508995563547),(1067,9150422813660022513722),(1068,8486340030308973068315),(1069,132505715417264),(1070,3481969),(1071,1135030266030686301),(1072,138554573168849),(1073,1135039612953886896),(1074,1135039612953501872),(1075,37783211921949166198521888),(1077,12953551008),(1078,247607957051759257103510880262),(1079,7895891089862395871265),(1081,129207784038539),(1082,1116976276981891161),(1083,9298276039462093471922),(1084,96218408689806),(1086,12987052816778589241376),(1087,1139544860908855483),(1088,14020088508102268911676),(1089,13577366650333239574576),(1090,7084252354570109820987),(1091,16175169744),(1092,136904298930380),(1093,9298280542513307254996),(1095,16712106200),(1097,5801279234161443803774831741747232),(1098,977398780709625990),(1099,9298086840441269624910),(1100,136905573982409),(1102,9298122867041077305433),(1103,10551929440923711389721),(1105,136902150955153),(1106,106115221397649),(1107,127007620407462),(1108,134156726722611),(1109,11806479192865420607517),(1110,138554371817693),(1112,13356005721448725102666),(1113,1121528813870252208),(1114,12986944727638752886807),(1116,104576031414278396255133725),(1118,1950076232918024206),(1119,124826203070194478018682959),(1122,136904768684185),(1123,136905506873557),(1124,13577312604388730871887),(1125,136904701575321),(1126,8929151952371149709393),(1127,1135039612953878704),(1128,8965964399367460831366),(1131,1139516820946133145),(1132,309517654397557380915957006361),(1133,76472675504782428916056208),(1134,1562802403186180128),(1135,1139544861915709645),(1137,2974031),(1138,136904768421977),(1139,10551929462364255281166),(1140,1139547611231781084),(1141,10551929453568162258970),(1142,136904701657304),(1143,136904768684225),(1145,9298086833846011830353),(1146,65894353303314524758671559),(1147,76473745654662473696542925),(1148,8560329705974331457736),(1150,14020088509751939129436),(1151,1121530463808970968),(1152,29319845722916825407553565),(1153,544757696257672149703024853132),(1155,9298276039463033012434),(1156,15436218384),(1157,240188175867049786649616834577),(1158,3579082724901046706193),(1159,29319698112943135964528654),(1160,8707921672962785788108),(1161,9335174031210750632136),(1162,128106058186928),(1163,1121528814205984976),(1164,1139547611231772903),(1165,1585381974309797920),(1166,10551893412126692425745),(1167,8043618171433854951451),(1168,10551947485558790660121),(1169,76171514199766513923891408),(1170,9187573055923462873301),(1171,7708226831593123118503808989888592),(1172,9298280542513307263160),(1173,7464753749122787689680940827271182),(1174,1139544860908806301),(1175,1878069771875745852),(1176,1630397080600928354),(1177,1288114707726852118),(1178,9335151511563212128460),(1179,8377239354492949303023205873852442),(1180,136903694131257),(1181,34155991687204313848217632),(1182,12765709898993713274909),(1183,66498742345056558871937164),(1184,6973711486325084610614),(1185,86441775126610894857117713),(1186,139103053611165),(1187,7600761199081552486428),(1188,11806353092076122865689),(1189,15436562490),(1191,117658348314654),(1192,76169927396920719559073873),(1194,12987070831177367224352),(1195,37783211944481459865616416),(1197,136904701657263),(1198,76171477315286115515252910),(1199,127008761258150),(1201,940906974040123966614305194044),(1203,1058449279075721355),(1204,9150593952648576835612),(1205,12987070831177165439005),(1206,10588913033502559690766),(1207,1139544862318362829),(1208,8560329705974532849870),(1209,136903761952921),(1210,1121502421899804825),(1211,1139541013624946888),(1212,11806479192865622130720),(1213,11806479192865622065184),(1215,1139547611097555160),(1216,9335137998015416770772),(1222,1094503917571096746),(1223,14020088505352482938909),(1225,114859759342597481028821024),(1226,792729752825897095),(1227,1085463728873414798),(1228,1058449279075868826),(1229,1094503917571219669),(1230,8633913992245169733770),(1232,127558852821167),(1233,8670987648019868237962),(1234,1058442681200550027),(1236,106114751537206),(1237,1094478076094660755),(1239,76171292834334579537576138),(1240,127005405601962),(1241,1135043461848514738),(1243,544755278406032920444406988938),(1245,1441255788969852960),(1246,100949475383920686996774982),(1247,1094498968359354514),(1248,64684099083895969310842941),(1249,1040450824424702118),(1250,55616380669045303061651592),(1251,1121528814205796553),(1252,136905574121649),(1253,12885745728),(1254,15436611648),(1255,12322934001327489499150),(1256,1053944579198673062),(1257,1135039063265132714),(1258,8929021365024385925136),(1259,1094503917571063974),(1260,1094503917638443174),(1261,12416573610),(1262,1139544310817661106),(1264,8486367051903113371681),(1266,1085495068646342832),(1268,842259452384067718),(1269,12986944725439192760337),(1270,136902151110816),(1272,14020088509751536353357),(1273,101716638163086),(1274,71032730812578761746538634),(1277,76171219011303095710113958),(1278,123709286932626),(1279,96768768532615),(1280,136905573728423),(1281,10603913246),(1282,12987016787981905813536),(1283,101716570980494),(1284,128655344214191),(1285,1139516821147680944),(1286,1121528814205984944),(1287,10604142622),(1288,16241639454),(1289,15436333086),(1290,9187577559522083061790),(1291,136905574121665),(1292,12765628834750780792858),(1293,1094498968694833299),(1294,1135044011470176432),(1295,1860046026913366090),(1296,1094503917571219657),(1297,65894353330339971014918343),(1298,1121529913650503855),(1299,128658095595687),(1300,1008925627905581208),(1301,981899631557959818),(1302,13356005721448725102634),(1303,16616891588724640790027769954500288533),(1304,8265069165717538734161),(1305,13355924648408021327914),(1306,136902151209135),(1307,1058449279075877039),(1308,106393736979051713818525726),(1310,8634121186418619629703),(1311,8670987630975357599883),(1312,1094501713648107550),(1313,86446239585456102966550542),(1314,139104932995265),(1315,1139547611231748280),(1316,8265123242997524987979),(1318,117657944973335),(1319,66498447197151379519078544),(1321,711654509138894875),(1322,7896044219949998620695),(1324,11806208974138932191257),(1326,136904701575361),(1327,5756032712776511356943),(1328,16242098231),(1329,16644915306),(1330,15975317252734481530905),(1331,73449143430113391803678865),(1333,9297807599670978142223),(1335,15436824666),(1336,76170591772482038329360528),(1339,15237492540627860709402),(1340,16174686353),(1342,15436873824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084361,get4 s2084361 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084361 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206007821f047d 0x3c04081131289 0x3e38e803500f6 0x95410b839f09fd) (w 0x41450c85ef0aea 0xf1c3ab878b0d2e 0xcfc08f40818a16 0x236227844b030a)) (q (w 0x294c04988a907d5 0x17d440485ff0aea 0x11a448b808c8127 0xe7c21e84fb0126) (w 0xc8418d83cf075a 0x11541338081084e 0x3c1e3850b0706 0x2061fb807b006a))) (q (q (w 0x13ec2348499142d 0x1ec2858081073e 0xf2040c035001e 0x20c40fd84270636) (w 0xfdc1d6869502ea 0xe0c22a82670ef2 0x19d41e3807b0a16 0x1cdc01a800f079e)) (q (w 0x252411d8706807b 0x113c089c5ff0b7a 0x99c1d683f70e6e 0x1ec285838308aa) (w 0xf3c33a869502ea 0x3c1e380810ef2 0x1264537411f806a 0x20408f8247148e)))) (q (q (q (w 0x1ec4a2807b001e 0x20601a800f0796 0xb6a08fc49f0fdd 0x172c19e82bb091a) (w 0xa5c14a86ed01ba 0x2a4055811f0f1a 0x24dc2d985810256 0x1e2439c810502e6)) (q (w 0x1b543ab86770d2e 0xf1c1d687870e9a 0x2ae13383cf0a16 0x47c046843d0125) (w 0xf3c28583ad0156 0x2ec0aa40ab84ce 0x1adc38481cf00aa 0x53421e84b70d12))) (q (q (w 0x1a5c0828247148e 0x24c22740dd8cee 0x2ac06e843d103a 0xf3c28583c7075a) (w 0x44c04640ab84ce 0x99c1d68737007a 0x2ac3bc83cf0cea 0xc1418d8321062a)) (q (w 0x142c1c18455084e 0xfdc03d8081016a 0xf601a800f078e 0x2a415f80fd0255) (w 0x185c2e9856d05ee 0x11fc0f584730c2a 0x20fc42e848b1192 0x17d42fc8a470b0e))))) (q (q (q (q (w 0xcfc50282470bfe 0x5d401e8a450f02 0x1de433a86950efa 0x1d2c3bd86d30eaa) (w 0xc8418a82670156 0x109c22a83050636 0xe0c2a383f7016a 0xf3c03d850b078e)) (q (w 0x2042528035001e 0xd400783cb128a 0x10bc214400f80f6 0xf61738764806b) (w 0x1a8c3d588b90d89 0x24f4358407b8eca 0x24f435e40818d22 0xfa404082ef0d3a))) (q (q (w 0x2361a0890a8103 0x242054c26b11a1 0xfa450c803300b6 0x17d441f8809065a) (w 0xce177834108a2 0x1cb406485a50781 0x193410686fd0a3e 0xfdc21e86ab011a)) (q (w 0x1c9c177842f0e42 0x5c421e86aa80b7 0x1c6c38c872100b6 0x191a02dc00f085e) (w 0x1af435786a50066 0x2341778a628123 0x198428f864a811b 0x2054048808d0157)))) (q (q (q (w 0x49c1fb808d906e 0x3c01a842f087a 0x2462178a711246 0x13fa064c1b71329) (w 0xedc12d800906d6 0x155406ec1b51362 0x283407ec5530152 0x41610680c9115a)) (q (w 0x24601a805b0122 0x10f404881050fcd 0x16e01a842f00b6 0x24653889230e39) (w 0x3f405482670c71 0x24410680c90aa6 0x1de439b843d1022 0x10bc02d87850e3e))) (q (q (w 0x53401a800f07ee 0x2463f485f280b7 0x11a4300842f0d8d 0x152202dc73100b6) (w 0x187c31a8471035a 0xfa413c85eb1012 0x3f625f82ef0aee 0x186c31a853705f5)) (q (w 0x12fc30886410ffa 0x8f42384105867e 0xd8c2178721020a 0x1c64394872d01fa) (w 0xfdc38d87270e5e 0x187c23840fd88ee 0x27a405441138bd6 0x1f9c046411f84d6)))))) (q (q (q (q (q (w 0x28f40e280c8811b 0x81406e4155836e 0x2340aa811f0aaa 0xfdc09380fd087a) (w 0x18041d28906811b 0xbbc420408d811a 0x53206eca63101a 0xd402d842f011a)) (q (w 0xa3c441408d801e 0x19043fe861b140a 0x186a07ec33f0c22 0x744441803914ee) (w 0xaac30285a10dda 0x9dc07e88b10956 0xbb425f833f04f2 0x1c64394872105de))) (q (q (w 0x1c6c39387230e5e 0xe1201cc4770d96 0x22093c2cd036e 0x276c1d481d5014a) (w 0x223c2a2848709ea 0x4d409d81b50932 0x12a2052c127023e 0x4d63b2875d0b82)) (q (w 0x29605284f3111d 0xe8c0aac1b50709 0x10bc01c80a502e7 0x122201cc3f709e2) (w 0x256a052c2cd036e 0x23402d800f0072 0x47a01cc14d006a 0x118c498408d824e)))) (q (q (q (w 0x6d44ad864103e2 0x258c305863503f6 0x1dfc25f808d04ce 0x1de43758781067e) (w 0x1e1438f871d085e 0x3c1fb80390eaa 0x74201cc05b006a 0xdac2d08009005e)) (q (w 0x180448380a50c0a 0x12ac23182ab03ca 0x12fc17681051162 0x1ca4396872105de) (w 0xfdc38d87270e5e 0x2452017c47709e2 0xb340db84870406 0x10bc017827d023e))) (q (q (w 0xe4007805b029a 0x1932017c71d006a 0x99c3558059121a 0x53417782ed087a) (w 0x1c9c39787290e42 0x9f451a40598e36 0x164082c14d011b 0x1baa02cc42f07ee)) (q (w 0xbc02c871f011a 0x16c01a800f0072 0x98a01cc7a3005f 0x152407986350ac6) (w 0x16625f82ef05e2 0x151441781c503e1 0x190425581cf13b6 0x1e7c25f85490c6a))))) (q (q (q (q (w 0x223c281827105de 0x1adc0b48866811b 0x255a093c739051a 0x1641338127100e) (w 0x13ec3cf880f0a06 0xeb41e7839f04e2 0x1d6c21e87a9011a 0x3c4a5842f08d2)) (q (w 0xfdc02d802f0072 0x16e2a585f680b3 0x252c08280590299 0xe40178035001e) (w 0x20ca017c02f14de 0xba01ac321062a 0xe24447403984b2 0x53401a84250782))) (q (q (w 0xe4217852f1296 0x11fa017c00f005e 0x13140f48a3703f6 0x8ec532403584fa) (w 0x115433685ff04ce 0xeb41c183cf089e 0x1c84346817b07ee 0x14fc09182268073)) (q (w 0x142c38c86fd0072 0x25141e086e68073 0x142c2b080390846 0x10bc37e802f0fa2) (w 0x3c3e84039801e 0x18b40b288dc80b3 0xfdc346843d0d56 0x1ca419f87270e3e)))) (q (q (q (w 0x3c38d802f148a 0xf043738560811b 0x142c0468423128a 0x1bf4017803900b2) (w 0xe6007842f0e42 0xe402c89190ac1 0x3e017800f0dfa 0xe634782d70e7d)) (q (w 0x16943f489dd084d 0x265c10680c903aa 0x243402a866100b3 0x20b417786f9080e) (w 0x20dc53184f70a3e 0x3c017843d07ee 0x1fa2046c815085e 0x23438e4105876e))) (q (q (w 0x48e28f8782811b 0x20b4502880b0c59 0x20dc531880d09ee 0x10f404788150246) (w 0x23621783f7011a 0x15432580590dc1 0x10f43548407121a 0xbbc384868b07ee)) (q (w 0x10f435440598e0e 0x28142fa88091172 0x1bfc0bd80590e22 0x1c0c34587090e1e) (w 0xbc1fb808d0e0e 0x1663d1842f001e 0x1e8c017842f0169 0x5c4354405980b2))))))) (q (q (q (q (q (q (w 0x126c51e408d8e12 0xa0408f81b7014a 0x25143d1814d016b 0x48e017800f00b2) (w 0x16243fe81511471 0xf3408885b30b76 0x7e41748055075a 0x7140e1835f0fce)) (q (w 0x7ec07982050372 0x5c13182c70992 0xa040eb811f1066 0x48c4b38301029a) (w 0x10f420f842307ee 0x1640078281128a 0xb2202cc835005e 0x12540dd844900f2))) (q (q (w 0x9fc40f81a10536 0x10f4217827f10d6 0xcbc0a881aa80f3 0xae4130805501e6) (w 0x6ec24387e9140e 0x5c06481c903aa 0x21ac0ae82091416 0x164441f814d04fe)) (q (w 0x6843e185ff0bea 0x2054435883702ba 0x16413f83f700f2 0x10f4217802f001e) (w 0x91450540798f46 0x16403c814d0406 0x1e8a03cc02f001e 0x3c03c8945016a)))) (q (q (q (w 0x5a03cc14d005e 0x53413f81d70406 0x164007802f00f2 0x195c28286b680b3) (w 0x1de434b878b0f1a 0x11a40aa814c80f3 0x223c1cf83a309f6 0x2d601780590a16)) (q (w 0x96c447839f0fe5 0x109c2ab8315096e 0x48e217850b08aa 0x2d40918383111d) (w 0xbc02c850b001e 0x14fc24e84d2816b 0x532091c50b0782 0x12e4093c4af13b6))) (q (q (w 0x2514211818b0246 0x108420f85bf0502 0x3c02c80b50846 0x14943d9400f805e) (w 0x281c0a6402f8a3e 0x23ba05ac05500b3 0x91c4948123893e 0x1aa20b2ca45093e)) (q (w 0x54a060ca4d0182 0x75c4c6418580ba 0x6a621d8a608317 0x19720d6c27b0a99) (w 0xbc53083cf1196 0x17410087bc836f 0x7962178a6083a3 0x11b40f5c4af13b5))))) (q (q (q (q (w 0xc741e0850711da 0x12441068a0d09da 0x19740a68a61005e 0x8405380de8413) (w 0x172c2bc86ed0ad6 0x17c03083b90776 0x15ec3fe85a30f9a 0x16cc2db85bb0b12)) (q (w 0xcfc0b4823b0176 0xee41dd85ca814f 0x8b4044886c8417 0x168c070805f00c2) (w 0x114c2ff85910afa 0x23b210fc0bb0c42 0x1cac11281d708da 0xeb410586ed04d2))) (q (q (w 0x29c52c8267043e 0x1b743a7879903fe 0x19fc0b4823b005e 0xcfc32e814d036e) (w 0x6a43b081e50f1e 0x4242054227860a 0x222c07a856b0a8e 0xeb41dc83bb0416)) (q (w 0x1ff40a78a050f9a 0x16cc2dd848b0b12 0xa6449d805f00c2 0xad418282270f8e) (w 0xbc36e874f0f32 0x19fc0b4823b0176 0x7943c7833f036e 0x181a07ac1a90ec2)))) (q (q (q (w 0xc441dc83bb0b86 0x1ff426f8a050f9a 0x24ec2dc85bb10ba 0x42619f81690532) (w 0x8940eb846d12b5 0x1bb413382690e56 0x1b74053820b14b2 0x1e3c084814d0cba)) (q (w 0x6dc33f823b03ca 0xbc28f81a90ec2 0x29e3cc874f0a52 0x1ed451b89790e55) (w 0x11b416282b70a22 0x8ec4768155111e 0xf0432e81b70cfe 0x2322112ca61005e))) (q (q (w 0x20fc42e82c10616 0x89e19f85f50bf2 0xc2418885d90581 0x18242478227140a) (w 0x892113c33f0b9e 0x7ec0a68a5904ce 0x1e3c3d6810902d2 0x6dc33f823b03ca)) (q (w 0x14a428f81a90ec2 0x37a112c7990e9e 0x1842b580210112 0x15ec2d1814f00be) (w 0x8942d985b70b12 0xeec05382270af2 0x5a405d852b0dba 0x8ec0f2878f01ea)))))) (q (q (q (q (q (w 0x6a43b081b70cfe 0x1eb43a785290a3e 0x17fc2de8a588043 0x7fc0108453043e) (w 0x8243d6833f0212 0x1b743a7879900e6 0x6a43b0851f0a52 0x6dc33f81690476)) (q (w 0x8650881e50f1e 0x176c19782b902a9 0x233402e81850b1a 0x1e3c0a680210cbe) (w 0x1974017816903ca 0x284405d81a90ec2 0xba010c1b70cfe 0x2974017407382ca))) (q (q (w 0x29e01087430cba 0x275406fc1b503ed 0x16442d18055029a 0x5ac19f84530bfe) (w 0x29c1d683c70f1e 0x1d8432e8a61005e 0x1eb40db867f0352 0x2844010874300e6)) (q (w 0x19740aa802e814f 0x16342ed832f0572 0x19fc05d816702a6 0x29c1a1805d036e) (w 0x843a180730f5a 0x1bdc0d487611422 0x863898a61087a 0xbe1b883930551)))) (q (q (q (w 0x273a039c43b05a5 0x3e40a840a79096 0x384044814e81eb 0x75c3eb4089816e) (w 0x5960f1856e8213 0x11820d4c33f121d 0x113a0cdc19b07a6 0xcd40fb41b7877a)) (q (w 0x44e089863083c7 0x1f5a0f2c2671101 0x140c447420983aa 0x81c0a6421f875a) (w 0x13b2112c49f09d2 0x15fa113c49f1392 0x86c4c0423d92e6 0x40612181008437))) (q (q (w 0x53211fc281006d 0xd5427342438fb2 0x956419814c84a3 0x2124476897f08d9) (w 0x1fec2a24257893e 0x212432e4259893e 0x1efa134c257093e 0x1ce4384867710aa)) (q (w 0x12cc189891084d7 0x9de0b487be84e7 0x9e647c82dd0905 0xa8a146c52b0e05) (w 0x6d451f419f833e 0x10b421884671346 0x874381428f83ae 0xa4e1ff8446843b))))) (q (q (q (q (w 0x10c4217828d0ea5 0xa7e47587028537 0x227a152c20303ed 0x41c09a42a982d2) (w 0x1d942e086130c7e 0x4d627089d2820f 0x150c22b88df1111 0xaee1cd814e8557)) (q (w 0xafe33280bd0309 0xb063b484330d65 0x212163c17b02c6 0xb02169c04d004e) (w 0x1a4c339817502be 0xa84151827d048a 0xa860ae8031041e 0xb0615082c70e69))) (q (q (w 0x9c078824b0fc9 0x15a41e942c782ba 0x2b416342d588ae 0x1a4c0b486730012) (w 0xa8439a86b30582 0x19cc00480ad05aa 0x1cd421986b302d2 0x57416086930542)) (q (w 0xb4c0e080f0858f 0x50420c84590052 0x5a4339815d05aa 0x1acc1608693009a) (w 0xa615087350866 0x98c09d882908c1 0xb4c0e1807d008a 0x13401480af06ae)))) (q (q (q (w 0x1a4c018815d058e 0x1acc0b486730582 0xa615087350866 0x11603e80650dd1) (w 0x19cc05783570046 0x1cd421986b302d2 0x57416086930542 0x4e40cd413b8052)) (q (w 0x2bc1ab813b009e 0x5a433982c10d26 0xa8439a84330d66 0x5450386e88277) (w 0xb5407880e90036 0x19cc01480230276 0x57421986b302d2 0xb0434982a10e6a))) (q (q (w 0x6c00a80588053 0x57422d80f101d2 0x1acc0b486730046 0xa42a987350232) (w 0xa8401882c10d26 0x540e080e68037 0x66c027807d010a 0x19cc011815d0036)) (q (w 0x1cd408c86b302d2 0xb0434980290aa6 0x1f200dc2a10062 0x116409980e9002a) (w 0x8c0ae801b0792 0x46435981690ce6 0x1a4c01485530e6a 0x5615080310582)))))))) (q (q (q (q (q (q (q (w 0x2bc09883570089 0x5a43398023002a 0xa42a981190d66 0xa8439a803102ba) (w 0x2200ac2c10d26 0x56c06680d10412 0x1acc0a6811900ce 0x1da40bf81710ce6)) (q (w 0x1cd41608693002a 0x560ae82a10062 0x1a4c00dc4c50299 0x194c0c0873502f2) (w 0x8e00a876910de 0x59c349801b0ce5 0x194c21986b302c2 0x21a00dc023002a))) (q (q (w 0x194c00d873502da 0xbbc4864015802a 0x1dbc295870e8037 0x6e41a985408047) (w 0x87c17240298382 0x99c14085c712aa 0x1163f280150062 0xfb43b782eb0315)) (q (w 0x287c2fa40599432 0x9e425e845108c6 0x81c4598a0d066e 0x12443a9801505de) (w 0x346512876e810f 0x8fc3494087810e 0xfdc1fd83fd0eee 0x15043ba826081cf)))) (q (q (q (w 0x8dc13380f30a8a 0x202414c829700b2 0x17fc2fa848b0b7a 0x21c3b88a0508fe) (w 0x10fc2f8875301ce 0x5343f280150872 0x1c1453085c90062 0x754165800880b3)) (q (w 0x21e13189ab02aa 0x1a4c2e383ad0de9 0x281c2a98a470a8a 0x55424c83350596) (w 0xc40a687e5036a 0x21c3828a610b92 0x1f943828a61029a 0xba08cc0310b92))) (q (q (w 0x3ec1f5814f0186 0x11443498349068a 0x202441087fd008a 0x16cc2da85bb0b12) (w 0x46413382971062 0x543b583e50882 0x16435987050a4a 0x13d44e040458ed2)) (q (w 0x53c2e3897101e6 0x8cc52385450a82 0x164414c8297046e 0x11fc2ff848b0b7a) (w 0x1d9c21b8753140a 0x17243f28015008a 0x164359870514c2 0xa411c40458ed2))))) (q (q (q (q (w 0x8dc1338a4704c2 0xfba014c299052e 0x30e00a8451066e 0xa6401482331265) (w 0x17fc014c5bd0b22 0x1143b8884f0186 0x1f942e480150062 0x534382852914c2)) (q (w 0x1163b480590d66 0x246a014c4910051 0x142c4248227075a 0x81c43140c3802a) (w 0x17fc51280c30233 0x1acc00a84910052 0x5343f2876900b2 0x1c1453085c90062))) (q (q (w 0x1f3411b88e48053 0x188c2de87fd0532 0x220c06840c38c4a 0x137c25e88e90b8e) (w 0x10dc3a9833f07ee 0xc43f280e70ece 0x3463828a610b92 0xcfc06884990185)) (q (w 0x10dc3a980290ee2 0x1acc02280e70ece 0x1f9400a876900b2 0x29842e48031029a) (w 0x2d452340298e0a 0xae445883310eee 0x256c0da815508c6 0x1d4c17785df0c26)))) (q (q (q (w 0x10043b885f10862 0x10b414780230932 0x1c14530814d0052 0x11601885c90fca) (w 0x8ec2a283db0ce5 0x16f40224059846e 0xa424c80590532 0x1c143f285c9002a)) (q (w 0x11600c82d08053 0x297415282df066a 0x53402cc1b502aa 0xa439a87e50b92) (w 0x1acc06088bc8053 0x194c25480670c26 0x28743b88201097e 0x225442488cb0b8e))) (q (q (w 0x7dc02a83350032 0x1cd40118463039e 0x256c4d88a2702aa 0x12640a68059144a) (w 0x29843f285c9002a 0xa601481fb0e0a 0x11202cc33f08a5 0x289c42881f7114e)) (q (w 0xebc1d885ca808b 0x79c116886c8187 0xa6404480e10016 0x268a005c15301c6) (w 0x2c14a408988ce 0x34640187388017 0x18c4d8846b13e9 0x4240eb820500d2)))))) (q (q (q (q (q (w 0x3b403b80ea80d3 0x8043e0891c80ef 0x38e0b681d081c3 0x342073c86104e5) (w 0x34633b86b702d2 0xed432140eb900e 0x4ce29180208263 0x15c209dc2fd096d)) (q (w 0x136435b415b87a2 0xdd4518878c8317 0x79e0ed89d283a3 0x82621a843b001d) (w 0xcba10fc4790351 0x3d4362422d872a 0x6aa119c72f0d46 0x186211fc33709d6))) (q (q (w 0xfec00d426385de 0x3ec15d893c8543 0x36a152c8090b12 0x20842a782a5003a) (w 0xffc09985b30b6a 0x12f41e882508577 0x153c47f84910d6e 0x9ec28182bb0c72)) (q (w 0x1b0c35686bb035a 0x16cc2da82a51042 0x9461ff851d0a4e 0x142431386c90b25) (w 0x153c0f6837b08ea 0x4b409581ad1326 0x3ec15285810c6a 0x1474291852b1406)))) (q (q (q (w 0x94437f827b07fe 0x175401d40fb8a56 0x16741f483eb097e 0xd241d78393045e) (w 0x11442278a05068a 0x148c2f785ff0c7e 0x14ac38587010a3a 0xd0c197403b87f6)) (q (w 0x177447383308257 0x11c430986110b22 0x1c0c147870f05de 0xe442e481330862) (w 0x794043412d8a56 0x6a42fb87031042 0x239c1cb88b501e6 0xec2c8815302a2))) (q (q (w 0x4cc096870907f6 0xe442e4851d0e2a 0xd6408c403b8a56 0x119c387803b0e22) (w 0x149c099895b08c6 0x172428e87150a8e 0x1aa40a6852b0722 0x81c4fd403b8a56)) (q (w 0x21e24c814d036a 0xb2c14b8267023d 0x17430987030b7a 0x8140e7864b145a) (w 0x7dc0fc870f03f6 0x6d4084815508c6 0x1c4402a813312b6 0x1c541c885c9010e))))) (q (q (q (q (w 0x53429585470a3a 0x14ac354868b0076 0x14ac37e881701f6 0x21e4ff814c8077) (w 0x1ad434282930d89 0x16cc2da858902a2 0x544149858a8233 0x1ab434787370e8e)) (q (w 0x13b208cc119052a 0x142c27d412d893e 0x7b60af86f283cb 0x1f52117c24705e5) (w 0x5bc2b942519026 0x1ce051807282df 0x7d201ac4430069 0xfec17640a383ae))) (q (q (w 0x6e00d803283eb 0x11a2019c2050299 0x29c0a9428f8932 0xa4e53586c4814f) (w 0x5ba152c5270cf1 0x1aec32c869b0812 0x19d215dc7a510b2 0x11441da889d07f6)) (q (w 0xe2160c39108a6 0x1b0a01cc7330c3a 0x1afa0dbc6b7036e 0x1adc50281b70ab2) (w 0x1ab419c8a46836f 0x1aac464887f0916 0x99c2ac80930d7e 0x142c4748037097a)))) (q (q (q (w 0x17fc2de868507fa 0x6dc41685f910ba 0x1adc34283fd0d62 0x24e40d640938d6a) (w 0x17dc2de88211156 0x285435f41b78bfe 0x6dc4338a050a06 0x6de354827b0476)) (q (w 0x1ab450281230d7d 0x20b435883fd036e 0x207410480930d8a 0x10bc35b86850876) (w 0x10f433384350d6a 0xbc28189f08247 0x20408a80ff0a7e 0x20842b386bd0142))) (q (q (w 0x17e42fb880910ba 0xeb41dd81230bea 0xff435886b909e2 0x82404986c5105a) (w 0x1adc342843b103a 0x199c21a86b5085e 0x179c356402f887a 0x15240d684bd01b6)) (q (w 0x6c405f82348143 0x85c2f184870002 0x13fc1b283a3046e 0x140c1b9853f0a82) (w 0x3fc08183630142 0x208450c81150102 0x1aec2d3880910ba 0x17d42fc85f70d7a))))))) (q (q (q (q (q (q (w 0x25542b385290bfe 0x1b1441686a9005e 0x1a1440e83fd0126 0x1ac433386b50d6e) (w 0x13c41c886af0d4a 0x10bc21e84350876 0x21cc08440018412 0x12544d0402f93ea)) (q (w 0x24e0f584e88103 0x133c3f489dd056d 0xb1416689d1076e 0x21440da84e9119e) (w 0xfaa050c495040e 0x22c3ef40bf8bfa 0x79c4fa408b84de 0x3fe26b891081b7))) (q (q (w 0x40e2658273110d 0x1bbc26b80810299 0xad421d84351222 0x19d405d87068103) (w 0x26fc017814c8213 0x10d421d808100e6 0xd9c1c0837d0566 0x4563e987a28103)) (q (w 0x267403581c900ed 0x1c04d81b5090a 0x10ec0a680a5137e 0xe341c0837d087a) (w 0x454040836709f6 0x298c4de880c80ef 0x1f0c2fa883f102a 0xfec3b941238e3a)))) (q (q (q (w 0x84c46741ad8e3a 0x1dcc06a84f68363 0x6c40d389b7106a 0xeac15c81ad0246) (w 0x404003809f0136 0xad4104843b137e 0x10bc3e9838106fa 0xd9c27d838d0a06)) (q (w 0x45437784350102 0x1de21e8077100e 0x494090803f0291 0x80c0f089b0807f) (w 0x1dc4df8007029a 0x20dc08a808106ce 0x20da03bc42f0fa6 0x203204fc42f0fa6))) (q (q (w 0x10ec40a81f50142 0x9ec41a40d594c6 0x5c08f820309ee 0x7543b980d504ce) (w 0x1f4c052871d0fd2 0x1dc08a84350102 0x5e04f86ef0702 0x201c40e827d10d5)) (q (w 0x5c0a6407782ba 0x26840e28104802f 0x147c3354081836a 0x17ec388409f8d02) (w 0x147c381870f0e0e 0xa0408f40d5877a 0x206040814c8203 0x4164d081c51361))))) (q (q (q (q (w 0x20604080a50299 0x204052c3a50a01 0x2040e980a48103 0x784082814c822b) (w 0x1ca442b8840820b 0x1f7438e41218e36 0x6b612985ad0b1e 0x5740d681210e41)) (q (w 0x73c02a806b010a 0x20f434482eb0632 0x99c25a82730c06 0x12540e581c50abe) (w 0x3b408280c7003a 0x121428582170396 0xe8c0e4895f056e 0x10d421d84850912))) (q (q (w 0x5c104842f087a 0x26c04b8007000a 0x13ec0528081137e 0x224082401d822a) (w 0x10ec00e81b503ba 0x4544df8007086a 0xc3c483401d8102 0x7600b8115003a)) (q (w 0x2060ae89ed100d 0x57404089ed01a1 0x20fc42e892a8103 0x22650285f50bf2) (w 0x42204bc43b0eb5 0x16440a8815307ce 0x12cc25e88c90c4a 0xfec2cd409b85d6)))) (q (q (q (w 0x26c05386190212 0x62c3cf8a7d067e 0x29f4044879e8137 0x10f421a80970136) (w 0x814040409b885e 0x10bc21e809b1076 0x29621d843501b6 0x29e25d8a1b0165)) (q (w 0x195c137810f01c1 0x1e4c3c687ed0e42 0x57435b87790eae 0xb3c3a340c7831a) (w 0x29bc1fd87a50e5e 0x1d02068c0890926 0x1ec43c087290116 0x414068875a820b))) (q (q (w 0x62c04486be81a3 0x63c06380d10d62 0x3bc0ae80a7031a 0x5c05280d301da) (w 0xda421e842f003a 0x15421d843501b6 0x6fc0e58689076e 0x14e429d814d038a)) (q (w 0x2422044c3690916 0x29e2b3875b00ba 0x31e19283190965 0x34602a807f014d) (w 0x31c0688205014d 0x10f42a283c101ce 0x27ca053c4350876 0x70c0fb40d18382)))))) (q (q (q (q (q (w 0x15406880a7037a 0xaec10f879e814f 0x69c06389bf012a 0xeb41e0839f0136) (w 0x15143f8809714fa 0x8140e082870fce 0x10f421782090406 0x10ec21a80db014e)) (q (w 0x11e4386409b803a 0x1e7c2c881a90b46 0x114c2ff8567101e 0x41619f879e81cf) (w 0x20404b8a7d01ce 0x15143f883ad014a 0x1402073c43d085e 0x210a039c36b00e6))) (q (q (w 0x217c15d845108f2 0x2c40928065028e 0xac406380730012 0x25c53e810501fe) (w 0x91c0528081050e 0x39c29e80d10496 0x29c04d89d303b2 0x82421a843b01b6)) (q (w 0x10f4217801d002e 0x1ce044814d06d2 0x1cc28b813500ad 0x247c0a84073802e) (w 0x88428040899486 0x1f3c044409b86d6 0x4fc42f800108a2 0x69c02a80050ab6)))) (q (q (q (w 0x7640fb806b00a2 0x6ec19b818714fa 0x4b4040828713b6 0x216c11e822f0a8a) (w 0x15c15b85170942 0x10f400e8017085e 0x40c0a6802f040e 0xbe21d843500e6)) (q (w 0x22021c0430249 0xfec537406380c6 0x11e023830280e7 0x16002800700d5) (w 0x4bc05440a58162 0x743d140a7826e 0xedc03280088153 0x26c0a6820503ee))) (q (q (w 0x1df415087a480cb 0x1c1c15087168137 0x2424509809b0a52 0x194138809b8eb6) (w 0x10d4017801d0876 0x742178a7d087a 0x31e2178a7c80cb 0x20843d4807311f9)) (q (w 0x140c1d684530bee 0x1e7c500882f067e 0x218c3d1875b04e2 0x1ce0df81b90376) (w 0x6ec15189cb13c1 0x5c40ae843d0372 0x19406380731426 0x7421e84350876))))) (q (q (q (q (w 0x1fc40404065805e 0x10f40df81b90376 0x1a9c0314073885e 0x92c1e781f7022e) (w 0x1f9c047814d004e 0x10bc21e89ed0102 0x229440e406382ba 0x7043f8883b100e)) (q (w 0x10bc21e8063038a 0x16c502406380e6 0x1d6c1388a6f07f6 0x10ec031879f0f52) (w 0x16e2178a7d086a 0x9c450e82130135 0x10d421e842f14fa 0x140c28b805b0876))) (q (q (w 0x5c017806500ae 0x61c2064017803a 0xe7c447401d856e 0x2a400b850b03ca) (w 0x7d407e88b0802f 0x205453183fb05de 0x20d4406871d0ee6 0xe7c1e18876805f)) (q (w 0x298c17784a680b7 0x20da031c71d102a 0x12f40314065805e 0x99c2c5855f0c1a) (w 0x43c05d82770f8a 0x1ce38e872d0e2a 0x6ca040c51f0d01 0x23a43d1409b840a)))) (q (q (q (w 0x119c10481f1095e 0x2712054c205002e 0x291c3d140c7819e 0x119c05481bf0376) (w 0x281453e40a9802e 0x2242c485f50eb6 0x217c145808f146e 0x75c2a987fe8113)) (q (w 0x34605d86fe819f 0x29bc407808b03e6 0x25c082894b0f52 0x10d421e842f01d6) (w 0x45c02787ca812f 0x25c013818d012a 0x224067828714fa 0x10bc21e84350876))) (q (q (w 0x26c00484670412 0x2a410289a5002e 0x7cc13780d08113 0x29bc4a5880f12ae) (w 0x13c03f83370f52 0x1e8c50083c10a06 0x20bc3d1407f875a 0x31c0758a7d00fe)) (q (w 0x6ec21a842f087a 0x1fc43d1407f837a 0x1fc02981a3012f 0x28c0fb81bb037a) (w 0x10f404480550d12 0x26c0048467085e 0x2a410289a5002e 0x2260c6811680ff))))))))) (q (q (q (q (q (q (q (q (w 0x5c233807f0f3d 0x7446387a280ff 0x5c233807f0b0a 0x7621e8567040a) (w 0x23a4463889912ed 0x119c509407f8a16 0x1fa051c43d002e 0x119c3d1807f8412)) (q (w 0x2662067c0170153 0x252c07985bd1376 0x1b04045816f0bfe 0x29f4100805d07f6) (w 0x1d6c537879f1212 0x10ec06789cd0f52 0x1f9c00b8467086a 0x74051842f087a))) (q (q (w 0x22e23387a2803b 0x24c11c40a3802e 0x81c00b849f00fe 0x760a6801d0146) (w 0xeb403fc4990a89 0xcfc0878621106a 0x1d0433787190176 0x1ab439c86ff0e6e)) (q (w 0xe8c2a2409381d6 0xba051c49902aa 0x20441b851f00e6 0x15443c864a805f) (w 0xbbc08788410b62 0x19ac38886fd077a 0x1c5438487070e1e 0x28240758093005e)))) (q (q (q (w 0x28c40a882d036a 0x10d421d814d1412 0x10f42318209085e 0xbe00b801d08d2) (w 0x1740fb82050155 0xcfc131407380aa 0x43c41b880d14c6 0x205403987d10e3a)) (q (w 0x31c0044073905a 0x8140648027076e 0x1cc3f3808f0103 0x53450481b50146) (w 0x10f421a843b005e 0x5c00e8469085e 0x23c04080ea805f 0x6d4217843d0fce))) (q (q (w 0x20dc06e871c80e7 0xeac1d68081902a 0x240e6836b08fa 0x10d421d80c9004e) (w 0xedc0698073085e 0x11a40da81f700aa 0xe1a049c017003a 0x4dc13040ab834a)) (q (w 0xeac076812f09f2 0x2ac04083ad0d4e 0x1ac00282cd004a 0x7dc06980550126) (w 0x10bc21a843b076e 0x1cc0da802f087a 0x24e00b801d08d2 0x3bc07680a70349))))) (q (q (q (q (w 0x121c51e83a90746 0x24c0e281c3040a 0x6d4017842f087a 0x24e00b801d08d2) (w 0x298c38e883f0655 0x187408885b3102a 0x1e43ab40a78246 0xae40328101014e)) (q (w 0x7ec0e28487147a 0xbc21e8463086a 0x742348073036a 0x10bc0e88093002e) (w 0x1b4443a40798876 0x1244b4826704d6 0x10f421784350002 0x12449680648093))) (q (q (w 0xeac27c84f30102 0x1ac00282cd13fe 0x1e41db81f700aa 0x10bc21a843b03a2) (w 0xbc21e84630412 0x742348073036a 0x192024c093002e 0x19623484630202)) (q (w 0x298c27b84070e39 0x4053c837102a 0x3240fb805500ca 0x10bc21a843b040a) (w 0x7423481b5005e 0x202032c093002e 0x1240fb83ad00aa 0x10ec039806500f2)))) (q (q (q (w 0x11a40da842f086a 0x1cda024c017003a 0x20b201cc6ad0072 0x240358089014e) (w 0x121c51e80550746 0x71c1268a07076e 0x10ec02481c10392 0x6d421e842f086a)) (q (w 0x12600b801d08d2 0x162426e84db0079 0xe407981510232 0x10ec000885f055e) (w 0x12644248237086a 0x10f4217824b01d6 0x6d40518a0700aa 0xe8c44784f5005e))) (q (q (w 0x12400e846902aa 0xcbc0834039802e 0xf62d985bd107e 0x1cfc3a081f50fe9) (w 0xf414a87370e66 0x13c1338327066e 0x118c1048039023e 0xadc11b82b9049e)) (q (w 0x92c07588c7058a 0x10d40238055085e 0x13d4281884909a2 0x1ac0aa83a3111e) (w 0x281c21d81c1076e 0x28f421e802f0146 0x11a40da80490932 0xcc2017c017003a)))))) (q (q (q (q (q (w 0x1e2c5248a3311c6 0x15401787790eae 0xae44ed8a07039e 0x6d402481550146) (w 0x118c21784350876 0x53400b801d08d2 0xe627a825e805f 0xbc01ec0a10299)) (q (w 0x7600b801d08d2 0xbe43f827f0071 0x22c00b803d08d1 0xf600e8017045e) (w 0x75c0f881bf012d 0x5c262828908ce 0x5341018245053a 0xd9c0594047803a))) (q (q (w 0xb3401280ed0756 0x96c035800500b6 0x28c1db81f701a6 0x11c2348a271362) (w 0x66421e843b0512 0x91414e8017098a 0x9600e814d0406 0x9450580a903dd)) (q (w 0x5c0a68203048a 0xcfc1974025803a 0x16343ed87630bb6 0x544091809f01aa) (w 0x47c15c8001106e 0x3cc02a8a3d090e 0x98414e81f70392 0x142c0f48203144e)))) (q (q (q (w 0x21fc13f802f09ea 0x10bc21e84350876 0x9401e801d0412 0x600b80cf08d2) (w 0x534017c20303dd 0x5c0678001008f 0x11c00e4001803a 0xe42a04049802e)) (q (w 0x20dc51a8499048e 0x1e4c089869704fa 0x1de43ab878b0f1a 0x53201cc46908c6) (w 0x7423482470146 0x12fc531405b802e 0x190403d8063101a 0x1f0c38e85f51012))) (q (q (w 0x22fc38e406390be 0x17d44068a630ee6 0x21ac0c983f1102a 0x16c03b806304fa) (w 0xf4231843b0072 0x5c21e801d004a 0x1240008435085e 0x11440ae89268073)) (q (w 0x19043fe861b0c6a 0x1b140c584710c22 0x1adc52081ab0d7e 0x11a401c86b10d6a) (w 0x118c21e84350876 0x5c000803d003a 0x10f42b34039885e 0x5ac40740498072))))) (q (q (q (q (w 0x5c01c8467004a 0x299c0a6405b8092 0x223c500839f09fe 0x99c14482e50a06) (w 0x91c10788a3053a 0x1e7c50285f71042 0xf400087a30eb6 0xe4233843b003a)) (q (w 0x18e1fd805b002e 0x1a2c37e80350299 0x1c3436887dd08f2 0x24244a1805d0256) (w 0x17d42c8883f00c6 0x203c19f8a050bfe 0xfec02d875b0f3e 0x74012803d0876))) (q (q (w 0x5c01c8467087a 0x10d453787a90092 0x5c01c84670002 0x5c01c846714fa) (w 0x440fb4001885e 0x9ec39740118026 0x50a009c8530d1a 0x68c0294017807e)) (q (w 0x96217881a803b 0xa201ac5e91241 0x14ac34540398266 0xfe2198024807b) (w 0x1f92024c08701b1 0x4cc0184053885e 0x10bc01c405b885e 0xe415680528073)))) (q (q (q (w 0x14ac335406388ae 0x1ce1ab819a80cb 0x18c142803700a5 0xcc042403780b6) (w 0x1de21782188067 0x11e02b8467008d 0xca202bc8890559 0x10bc03b8031008e)) (q (w 0x10bc0188133006e 0x10b40878706806f 0x1de141886a808f 0xaa444f815d0dfe) (w 0xdc2178031008e 0x65c03b4079807e 0x1264155846880ef 0x56c03dca470cd2))) (q (q (w 0xa5411b87e50a16 0x16242d9822b04ce 0x206401f807902d2 0x18c02d803700ee) (w 0xfe335842f085a 0x18c47484cd00ad 0x132420b821a80af 0xc4295803e80ef)) (q (w 0x14ac37e403f885e 0xfe01f842f0062 0xdc01f824511ad 0x14401380e880f3) (w 0x50c0a480070132 0x104c15a80af002e 0x13c03940178a26 0x644031814911b6))))))) (q (q (q (q (q (q (w 0x134a040c037007e 0x1184280831d024e 0x2b4072822313fa 0x7040e489e50102) (w 0x157c01b803f0322 0x5c031855d0a1e 0x10b401b803f0322 0x206031855d0866)) (q (w 0xb44192855b0289 0x118424384d307b2 0x274423281c5040e 0x10bc218814d036a) (w 0xfc0c88433085a 0x21e031855f006e 0x27f40438467137d 0xfc0c888db015a))) (q (q (w 0x18c2ae850f006e 0x27f423489be810f 0x21c28788db015a 0xfc0c8855d002e) (w 0x10cc2168063006e 0x156c0288144810f 0xb407780d90006 0x21c26683d3056e)) (q (w 0x20446d80ad0a1e 0x6442af855d002e 0x10b40318037007e 0x10a016c42f0866) (w 0xc9403e8145012a 0xb40138073063a 0x157c2ae80170a1e 0x6442198063085a)))) (q (q (q (w 0xca00bc037007e 0xdc0c8804f06a2 0x122016c03f004e 0xe3c078809d0382) (w 0xf4c28780af01d2 0x18c013802d00e6 0x10bc01b803f0322 0x32c37e402d8866)) (q (w 0x38a019c71901c6 0x382021c7370aa2 0x43c40c807382da 0xa4401880330086) (w 0x10bc14d881b0f5e 0xce03c8433085a 0x118444384cf07a5 0xdc01f819100c6))) (q (q (w 0x9e4022814c806f 0x1dc27184e50f76 0xdc1aa834f082e 0x10bc218802d0066) (w 0x192a00bc01704ce 0x4ca016c6ff02da 0x5e2178031002e 0x5c1ed82ad00b5)) (q (w 0x12642f04017807e 0xde15680388067 0xb4401fc0190591 0xfd402b8469090e) (w 0x7240dd80290266 0x10b421784310382 0x1ea021c3d707a2 0x116216842f0a16))))) (q (q (q (q (w 0x10c21783d10bc2 0x2224266846c80af 0xf5c218805711f2 0x10c1e880450066) (w 0x640354057885e 0x7e403481550276 0x11b40a681d7036a 0xcc1eb88f91112)) (q (w 0x10bc21880570bc2 0x10c0228433002e 0x1f9401b842d07a2 0x1bc43454017885e) (w 0xc400085188067 0x1cb407c871511d6 0xc7445940378d42 0x3140614043941a))) (q (q (w 0xb601686a8808b 0x15e4cd8a21056d 0xa202dc3290061 0x1494010852b0002) (w 0x1a6000802080c7 0xd5a035c13901e1 0x59c0c240778a1a 0x1ee292866a80f3)) (q (w 0x82040c0650ce5 0x174381408793ae 0x1743b1408b8c96 0x117452e40938cc2) (w 0x148c014409593da 0x22604487e4812f 0x5204cc42f1031 0x940b1842f007a)))) (q (q (q (w 0x560478099011e 0xa2012c0011031 0x5c00085c701f6 0x54000842d0be2) (w 0x5401e8692802b 0x15fc1d940018002 0x231200ac45b0862 0x12201ec1c508b6)) (q (w 0x72c07880ef015a 0x10cc00b85150002 0x151422f803d12ea 0x5600a842f08b6) (w 0x5201ec03f090d 0x1dc41140158496 0x561258039002a 0x143401fc45b111d))) (q (q (w 0x1c058404986ae 0x24fc18f8a4f00a2 0x10c4002824280a3 0x2182002c1bb0866) (w 0x26dc12e84b706aa 0x5c21684311456 0x99203bc45f08b2 0x5c0ed811d13ca)) (q (w 0x140588076811f 0x540288287011e 0xb64000801708b2 0x1240e0843308be) (w 0x116c01f850d0a76 0x1418e8254800b 0x144143808f1456 0x14ec16c81c10002)))))) (q (q (q (q (q (w 0x10b4218803f0a1a 0x117c22c8433002e 0x16024801508b6 0x9740fb80a50281) (w 0x144218843303be 0x7a01fc45908be 0x7e2178431007a 0x7c004811b0121)) (q (w 0x10c401f89db00da 0x72400081c70376 0x10cc217806f0382 0x240a00fc31f0562) (w 0xc7c00f8007023a 0x10cc000845f08b2 0xd7445385c8803f 0x223c431850d003e))) (q (q (w 0xb640e481bb0382 0x116c22f842f0862 0x5c0028049002a 0x1e402e896c800b) (w 0xa1c2868050803f 0x1416c888f0002 0x116400b84330092 0xe400a845b08be)) (q (w 0x126421785c8800b 0x14c22d80050a8a 0x5641e8020800b 0x8201cc4fb0041) (w 0x13c4236403d88ce 0x1262858020807f 0x82028c3670041 0x1654010406d8a1a)))) (q (q (q (w 0x1de492802080df 0x8203cc7c90041 0xe04010408f92ba 0x26630180208123) (w 0x8204ec6690041 0x26bc010409f86fa 0x28e4d980208143 0x82052c0d70041)) (q (w 0x244c01040a7948e 0x2ae48c80208153 0x82056c98d0041 0xe2c01040af944a) (w 0x2ce27885188163 0x82007c00f0041 0xc1c01040bb823e 0x3161fa80208187))) (q (q (w 0x82063c6490041 0x1bec01040cf93b2 0x34e156802081a3 0x8202bc0570041) (w 0x40104025804a 0x8600284608003 0x1c2200dc01b0e05 0x26f438140d58a4a)) (q (w 0x148206bc70f0e22 0x25c0a680b302e6 0x5fc45186fe81b7 0x3860ae897481bb) (w 0x6d4102806703ed 0x39621986a881c7 0x1b82073c4330e11 0x39c35440e988f6))))) (q (q (q (q (w 0x38421e87e481d7 0x5d407340e19352 0x38634580e10cd6 0x384325817901cd) (w 0x66432540e18d16 0x1a2c0af866b02c2 0x3aa070c0e10d52 0x38437f817b02c6)) (q (w 0x1ac23040e18d16 0x11ec37f406b87a6 0x10fc0a68431011a 0x57423d40e782ba) (w 0x814020800881d7 0x334013809b0fae 0x604046864b00ce 0x1c240a680eb0dfe))) (q (q (w 0x1aa020c0e102ba 0x1f4041804f0382 0x20ac0774067804e 0x814038800701b2) (w 0x9c21784330382 0x24125808880e3 0x13c026806b07a6 0x9c0738071010a)) (q (w 0x384020800500ce 0x26c370400982ba 0x3a401640098012 0x104219815d0012) (w 0x1bfc0e3819e8013 0x19ac21986a902d2 0x38c37040278012 0xefc44487e4805b)))) (q (q (q (w 0x9c0028085009e 0x392013c0e102ba 0x9c10786ff02d2 0x392013c0090cd6) (w 0x24335864b02ce 0xb6437f4027804e 0x14c21986a902d2 0x24335815d004e)) (q (w 0x146c016870c804f 0x5f432580dd0e2a 0x9c384816b0d52 0x2607080090cd6) (w 0x214504813d0175 0x1064064802b015e 0x1514002819508c2 0x9e21785c900a6))) (q (q (w 0x10bc01384970b91 0x654230841900a6 0x552013c205000a 0x1c3410280c9112a) (w 0xa421880270a4e 0x148c3708053085e 0x3a013c42f0052 0xa2015c7e50166)) (q (w 0x106291802d885e 0x25ec137892f0b69 0x140c0248717097e 0x11c039404d8012) (w 0x11e21986a904de 0x192c02380170e2d 0x5543704047804e 0x176c09582b90e1a)))))))) (q (q (q (q (q (w 0x30429381850b1a 0x841ed83c70052 0x1bfc0cb864b0012 0x1aa4013808b008e) (w 0x2132023c7030866 0x43c01480bf0732 0xfdc2078707001e 0x1c0c0458343008e)) (q (w 0x1aa400487110862 0x192c37e80410866 0x16cc3074047804e 0x17242c4826f0086) (w 0x106406381850e2e 0xf5c44483d10182 0x9c325800907b6 0x10cc02087030d52))) (q (q (w 0x141c0e089e4809f 0x13c2e480770922 0x11c02086fd0dfe 0x124410889e4809f) (w 0x104027805b00ee 0x103c0074047808e 0x10c42178046801f 0x82016c02d0fc6)) (q (w 0xec01440479056 0x241248431001e 0xb412780410866 0xaa027c41f0e2e) (w 0x1c1c023804f0862 0x297401d402b885a 0x3c01485270e1a 0x1064218871707ae)))) (q (q (q (w 0x93c2198009083e 0x1e2007c041005a 0xaf415c870d0932 0x7c2ed870f0256) (w 0x61402e83430b1a 0xf1c01480c10536 0x1c44029800f0042 0x192c21986a90012)) (q (w 0x1042168707004e 0x22ca007c02b0cd6 0x1c5c2e4803b0422 0x93c0048017000a) (w 0x1c1c219842f0052 0x14c007802d085a 0x5c01d8716801f 0x93c004842d0e0e))) (q (q (w 0x10bc0148197005a 0xa2007c00f0866 0xb7c4e1401f8a56 0x9e10680428043) (w 0x1142015c43d012d 0x1e4c33188f302f2 0x26c40eb803e805b 0xada020c1c105ea)) (q (w 0x195a021c3df0086 0x22cc0e840478262 0xd84021404f866e 0x1d1a021c85b1166) (w 0x1c62029c013110a 0x22009c0530026 0x7c00440538a4a 0x7e00f870880b7))))) (q (q (q (w 0x149429580690e91 0x1ae04f809c80cf 0x1e2033c0670e01 0x1ba038c087037e) (w 0x1c1b7801711da 0xadc16182c50602 0xf418b8057015a 0x30c068400780e2)) (q (w 0x1ce01e80070122 0x2b4028843111e9 0x1c1598071062e 0x26840474007807a) (w 0x1cc003803d092a 0xf418b801509ae 0xe845114007802e 0xb0c17c82b6802b))) (q (q (w 0x10bc29c80a480a3 0xf400a803900de 0x23b200ac01700e2 0x5600a8039807a) (w 0x5403785c50145 0xf402889110562 0x264025801700e2 0x10c4488404b800e)) (w 0x12e01e804b056a 0xacc03484950149 0x5c15a80a10862 0x146003804b0962))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1013415479879106674),(2,1843409),(3,8671010169867101094002),(4,442401),(5,239478555724302879372056982676053456799775627191435274),(6,2535548817783202240660741470543901),(7,15100780598),(8,96768768417927),(9,1135012671697158205),(10,5050901892951498163771353121489010),(11,2072801),(13,2297122412420452001141218785080802821982617617),(14,37222278540424197716425408041853206664),(15,15034138720),(16,127008157278374),(17,15705227370),(18,12885835840),(19,9187564043224904753297),(20,1753174),(21,1302643),(22,871585958248612600885266841629),(23,1053967120327983279),(24,14362820694),(25,86443951878427745219477518),(26,12802450262551355957273),(27,86447346525261846580297759),(28,1121525515335434354),(29,58034269075629479643529248),(30,129208120270962),(31,15705333875),(32,1040434330676355187),(33,5050916748231932690344004375937168),(34,3189142692455342283396361881810283811928391690),(35,8264825971336050040848),(36,139104933027954),(37,8707921675712034717810),(38,5050926616387071076996054195290160),(39,75264155675692297979297873),(40,8671010169867101446258),(41,942113),(43,1058472920589369458),(44,12987016787981637378080),(45,1753121),(49,55),(50,10201260056),(51,67),(52,1761394),(53,9003029041347378724978),(54,136905641074802),(55,76171477279255118197964914),(56,129208120033394),(61,10201489432),(63,136904701575352),(64,14362542104),(69,927820691699654671),(73,9150512881256066441231),(74,1121523315909337264),(75,1753203),(78,9003029041347177382002),(79,124259378307186),(80,76171182131349938308202610),(83,1139547610493157490),(84,9335174027361318928498),(85,1139547610694869106),(87,1121525515335098482),(88,626472923849610675058424086642),(89,2031731),(90,12416499727),(92,1012654900665982928595003260938),(96,117658348617751),(98,76473745587107379573063794),(103,1058473471284396146),(105,139104932790386),(106,15033327712),(107,827016490425814922734827257910),(109,1777779),(111,127005405601934),(113,127005338362001),(122,10551803340134145040398),(123,8265010643666361106462),(166,174),(170,136904701427887),(178,15089887040847741280290),(187,11806208973588706598929),(193,702630267856855070),(194,10551893412126692392977),(196,106115221414033),(212,34155733468823776454246414),(213,8855364983771751915550),(215,1819509228529090594),(232,1080987069696835665),(241,932354536085250214),(246,10551929455767118389273),(261,123314123386405014953541657),(270,927804750391894067),(274,16712081644),(275,136905574195408),(278,12322825909438941618190),(280,136902151102624),(281,708177871660773688811612012558),(287,71334224208541891988955166),(288,11806208973589042167833),(296,708174245916458614943049252976),(299,1139547611097522392),(300,136905372664016),(308,139104932995288),(326,13825138766),(327,136904903041251),(328,136353804320784),(329,9297870661063897899023),(335,86445796552860405009211418),(338,126454038454296),(339,14942159955973048975366),(351,5801155429879026014521381324292113),(352,871585958027008451779867836448),(383,1117015867252736089),(390,85767947010076),(422,15033172055),(438,7896134288640320413774),(442,1080977169931051089),(444,3579078226246335963158),(505,7600896314770914394139),(513,123314123386407213708361757),(520,139103053766856),(524,123709890822301),(548,1085495067505336465),(567,26296350451642499535708185),(573,106114617442457),(643,1121528813870317752),(644,13724918087124272185396),(656,1884275),(666,1121530463808970936),(684,1139547611096924190),(702,3547417),(703,136905372663961),(705,3416349),(708,3383583),(712,3547423),(719,6040436766),(727,1013416031379914905),(728,3579064710499651502097),(734,3547457),(737,14942313105852063088706),(739,16913186940),(740,1884374),(760,14631485530),(775,1441249191900184608),(784,29319698112917294823981078),(792,104576695564619044209549341),(881,76473745650166570851860680),(888,10551929453568162258958),(890,4612122915974116933661),(950,1008893188419747873),(994,10551947470165694996502),(998,12986944725439260139551),(1006,10551947470165694996494),(1009,2031703),(1019,3121505),(1020,1715924790516776992),(1022,3514721),(1024,136353804828750),(1036,14362869824),(1037,14362591262),(1040,3416445),(1042,136354475982944),(1043,136353804435486),(1047,136903694680231),(1055,3383631),(1059,9298280537558256320614),(1068,8486340030308973068315),(1074,1135039612953501872),(1086,12987052816778589241376),(1095,16712106200),(1097,5801279234161443803774831741747232),(1098,977398780709625990),(1099,9298086840441269624910),(1103,10551929440923711389721),(1106,106115221397649),(1113,1121528813870252208),(1125,136904701575321),(1132,309517654397557380915957006361),(1141,10551929453568162258970),(1142,136904701657304),(1147,76473745654662473696542925),(1150,14020088509751939129436),(1151,1121530463808970968),(1152,29319845722916825407553565),(1159,29319698112943135964528654),(1174,1139544860908806301),(1178,9335151511563212128460),(1184,6973711486325084610614),(1187,7600761199081552486428),(1191,117658348314654),(1192,76169927396920719559073873),(1194,12987070831177367224352),(1197,136904701657263),(1199,127008761258150),(1205,12987070831177165439005),(1207,1139544862318362829),(1209,136903761952921),(1223,14020088505352482938909),(1230,8633913992245169733770),(1251,1121528814205796553),(1266,1085495068646342832),(1269,12986944725439192760337),(1286,1121528814205984944),(1287,10604142622),(1297,65894353330339971014918343),(1300,1008925627905581208),(1303,16616891588724640790027769954500288533),(1306,136902151209135),(1314,139104932995265),(1322,7896044219949998620695),(1326,136904701575361),(1327,5756032712776511356943),(1340,16174686353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084361 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x5403780691445 0x56028801700e2 0xb8405081b913c9 0x1c401e82b112be) (w 0x1c02584b1002e 0x10c400a400780a2 0x14940124007800e 0x4340a840158dfe)) (q (w 0x2dc05c402580be 0x1a4220403d80ce 0x14603485f08097 0x106202fc499019d) (w 0xf6c2a284610946 0x1be12584330002 0x16a038c2310299 0x55c077405b80d2))) (q (q (w 0x15140fb81cb02b2 0x1722039c24b105e 0x1e6057807780d2 0xa3c04e407d829a) (w 0x34c02480a707aa 0x272041c24b00d2 0x1a424c853908d2 0x7340088894810b)) (q (w 0x21403b81b502aa 0x10fc034807307aa 0x460a6807d0496 0x1bd432586c90035) (w 0x14ac00a802307f6 0x2674127834d0b8e 0x55444a80030032 0x19c1d68029087e)))) (q (q (q (w 0x8140e285450b92 0x440fd81b90406 0x144034807d0106 0x460a6824b00b6) (w 0x8c01d804d0e21 0xa42e3852b002a 0x81c10181c50a82 0x1a402d805103f6)) (q (w 0x6d40f181548037 0x92c041801b0b92 0x440258069029a 0x1ba008c14d00f2) (w 0x7142d780010322 0x10cc00283db0a8a 0x3a002c24b0022 0x401480118a56))) (q (q (w 0x172200dc0690866 0x136034801b012a 0x7142a2845d00e1 0x44000406f8382) (w 0x1a4219802900de 0xeb41bc4011809a 0x14ac52e87090d16 0xa7406080f70b92)) (q (w 0x1441078189114a 0x140088029048e 0x6d42e4404d80d2 0x9f40d0815703ee) (w 0x5341018231146a 0x1a40028011009a 0xbc4ad85c8809b 0x1f4034804d029a))))) (q (q (q (q (w 0x2c414780a6805f 0xd6c071814c809b 0x1b8c11383330882 0x121c01083e10706) (w 0x72402480d31452 0x14008804d0376 0x27c062406f80d2 0x1bc234407180d2)) (q (w 0x1722037c0d300e2 0x34c514806f00ae 0x1be008800500d2 0x44514805700ed) (w 0x1aa038c069000a 0x236401d406b80d2 0xfec06b84bf087e 0x8c38487110cd6))) (q (q (w 0xae400a852b0b8e 0x1c44328469090e 0x1402d8051107e 0x1bc03480290022) (w 0x6ec0e48237005e 0xbe29e806b0382 0x14ac2e389550e11 0xeb401785f50052)) (q (w 0x14402d801100de 0xb8c4e3402f80d2 0x1b447e83e10e22 0x150426a870f0a06) (w 0x1724410849900ae 0x1c5c1fd89550bee 0x1a451483ad0e12 0x1a4014802f0a56)))) (q (q (q (w 0x44002805b00a2 0x1fdc2a4402f80de 0x15e1fd89550077 0x1ae03780690b8d) (w 0x12fc01180390b91 0x15c29580690e22 0xa44478503076a 0x1a4014806500d2)) (q (w 0xb0425e803a8073 0xe412c8337044a 0xa4447850307f6 0x14037802f00d2) (w 0xd34028806b00b6 0x1603480110052 0x10b421a834d0061 0x17d443e8036805f))) (q (q (w 0x8b42ef883f0b22 0x24c07c83410b62 0x1cb436186a10cc2 0x1db421a8031086e) (w 0x1474017842d0872 0x10dc40084350062 0x164414f4037886a 0xeb413488968073)) (q (w 0x142201dc45308a2 0x15340068229043a 0x170c016862904ea 0xeb41d7844504d2) (w 0xd1c36787590a5a 0x3603386510696 0xfdc13488f712e5 0x344b5844f0eca)))))) (q (q (q (q (q (w 0x36348803b066e 0x225c016c52301a5 0x7442298451075a 0xe42ff863f001a) (w 0xf942cf871b07e6 0x1db421a8031086e 0xdc017842d0872 0x102452f8182801b)) (q (w 0xe5419780398526 0x114c22883ad005a 0x10e43b6843703a2 0x114a01dc5df085a) (w 0x2544028c5df045a 0x25bc4b940578072 0x15c291804901a6 0x10e43b6843707ee))) (q (q (w 0xdc006803b085a 0x15e21a8031005e 0x15c22783ad0afd 0x1db421a80310076) (w 0xdc017842d0872 0x23ac045403b801a 0x191c02bc0f901ea 0x16e4a383410c9a)) (q (w 0x544085804508a5 0x101434c868d0d0e 0xe411984090306 0xc421b805b08a2) (w 0x10b421c876d086a 0xec2c8800d005e 0xeb4016403980ce 0x1db421a803108a6)))) (q (q (q (w 0xdc017842d0872 0x104447b402d8072 0xdd42bf83dd12e6 0x10dc01c802d066e) (w 0x1912016c037005e 0xbe326864700ae 0x17437880f50df9 0xe621c881a806f)) (q (w 0xbc0068037086a 0x1db401685ff0b22 0x10e421a8031085a 0x1740194037886e) (w 0x16440178037061a 0xf94006802d0bfe 0x1db421a8031086e 0xc32006c42d0872))) (q (q (w 0x3d452a402d857e 0x206c017c05d030a 0x10dc1f28893005a 0x343b684350062) (w 0x114a019c439085a 0x199c1a08037876a 0xd3201dc6b70b3e 0x4a2022c031006e)) (q (w 0x90403a81fd145e 0x162c2c1826d02ee 0x15e03385890b66 0xc402283410699) (w 0x142022c5890bea 0x17402286770682 0x16242fa803b0b22 0xc43b6800d0066))))) (q (q (q (q (w 0xf9421c842d086a 0x15c52287328077 0x25ac1a3834b0eca 0x1c6c1f9803706ea) (w 0xdb433887590d9e 0xc421b803b0eae 0x10b421c876d086a 0xcc2c485f5001a)) (q (w 0x251c01b86648077 0x16242fa803b0d2e 0x10d401884370066 0x3421684390eda) (w 0xcc01b88248067 0xc421c842d0eda 0xd04400403b886a 0xcc21b803b104a))) (q (q (w 0x209a01dc435085a 0x1644449802d005e 0xc421b83e50bfe 0x3401984390eda) (w 0x19c2016c435085a 0xb401d867713d6 0x10d421b803305fe 0x3421684390eda)) (q (w 0x9b4307804e805b 0x2914293864f0cb2 0x17d422789510522 0x18842c481d10b66) (w 0x191407c80bd03da 0x11c321864d0c8e 0x1db4006802d0cae 0xc42168439086e)))) (q (q (q (w 0x84c459400d886a 0x11bc0b28296805b 0x1cf4201826d0482 0x291401686d70f2a) (w 0xa5c3a3402f80ce 0x22cc22481fb0026 0x1c4401787a5108e 0xcfc19b800d0a4e)) (q (w 0x25ac22785b30676 0xc429585890bea 0x15643624013886a 0xbe21c84370356) (w 0x149c392802d0e51 0x17d44b5802f0026 0x3421a80310b12 0x2162009c33f066e))) (q (q (w 0x1aac44f8527005a 0x240435640338062 0x12f411f81fb042a 0x9d42fb8821131e) (w 0x7b4017840912d6 0x10dc00982510066 0x3421a80310872 0x1a6a009c33f066e)) (q (w 0x4c34f8527005a 0xcdc00684350062 0x22cc1524013867e 0xcfc009867d14f2) (w 0x3421a8031066e 0x1bf40f6881a801b 0x10d4018852b0d16 0x114c2ff85910872))))))) (q (q (q (q (q (w 0xc4006852b0cd6 0x9401e400d886a 0x19c1534013829e 0xbe033820a805b) (w 0x2005c0670015 0xfe401740018866 0x1522017c7cd08a2 0x283c02540318ff2)) (q (w 0x10f421784350876 0x12c29287028067 0x10ec217843d086a 0x12f41fd80308077) (w 0x95c50683370e2e 0x141c28181c104b2 0x1482018c71111fe 0x2dc016403d8082))) (q (q (w 0x1f743e281af00c2 0x7fc01e86fd0482 0x1b2411b8299029a 0xba012c0250a4a) (w 0x43c2c487fd0026 0xa5437e85b30b76 0x13342af82671282 0x144424382c5056e)) (q (w 0x23b444781bb007e 0x1b2401983f70932 0x2cc06d8031067e 0x10ec02585250a42) (w 0xec217843d086a 0x16440124013846e 0xcfc22885ff0b7a 0xfec0098716804b)))) (q (q (q (w 0xc401d8033004a 0x149429080b301b6 0x10f421a843b0096 0x2cc290807f085e) (w 0x10d421d804b01b6 0x52009c42f087a 0x2cc06d801314ba 0x10d421d804b0a42)) (q (w 0x1494383842f087a 0x10f421a843b0096 0x12c292870b085e 0x10bc21e84350876) (w 0x2cc06d88ca8027 0x12c009807b0a42 0x10bc21d8435087a 0x10d421d804b01aa))) (q (q (w 0x12c029842f087a 0x10ec21e842f086a 0x2603180088027 0xa200ac0130101) (w 0x7c0098015076a 0x4c04b401f8026 0xb60098028804b 0x7c008802f8fc6)) (q (w 0x15f40054011804a 0x17fc08585bd0b22 0xba005c0370c42 0x3c000401f800a) (w 0xcdc11b800a8003 0x105449a82270a6a 0x2f400886fd001a 0x10dc381870b0d92))))) (q (q (q (q (w 0x2e01780ab0092 0x134c496801d0085 0x6405484110006 0x7042438021112a) (w 0x13424c81bb038e 0x1c2440c814b0016 0x28a40558049086e 0xbc2e4801f01a6)) (q (w 0xb429580010026 0x6d40a64003804a 0x151403683e10042 0xbc24c80130a82) (w 0xae40d487108017 0x17c05a848710ca 0x126400581bb0382 0x4c2e4802f0022))) (q (q (w 0x1c0c001852b0e12 0x14ac000801f086e 0x253a000c02d004a 0x1400080130056) (w 0x40098039005e 0x148c00240018012 0xe009802f0052 0x401782470015)) (q (w 0x600985c9004a 0x1c0c34580350c61 0x14ac2e38023001e 0x1c014881b0be2) (w 0x4c2198431002e 0x1724000842d004a 0x232c000c0150026 0x16442fa8050800b)))) (q (q (q (w 0xd040c2805d0b12 0x4c014852b0c96 0x15410280de800f 0x17fc2c881530017) (w 0x25cc013871100b2 0x5342958005075a 0x1c00980290002 0xe744874007805e)) (q (w 0x22c1a0800d872e 0x32007c0cb0c96 0x9c388833f0016 0x32c007800512e6) (w 0x10dc000814d000e 0xbc00980290006 0xa40018437051a 0xc21c881b0026))) (q (w 0x4c014834d0026 0xe00480130b92 0x11ea002c0250036 0x5340018001033a) (w 0xa 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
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
  intro h23 h59 h84 h91 h95 h97 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2084361 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1202,Z2341,Z3767⟩,⟨Z403,Z1536,Z2636,Z3938⟩,⟨Z626,(R Z1900 u97 97),(R (R Z2964 u123 123) u125 125),(R Z4036 u91 91)⟩,⟨Z797,(R u98 Z2151 98),Z3451,Z4129⟩⟩,⟨⟨(R (R Z164 u2 2) u20 20),Z1280,Z2374,Z3830⟩,⟨(R u65 Z450 65),(R (R Z1656 u95 95) u128 128),(R u84 Z2692 84),Z3959⟩,⟨Z667,(R u98 Z1948 98),(R u63 (R u59 Z3029 59) 63),Z4056⟩,⟨Z825,Z2198,Z3525,Z4155⟩⟩,⟨⟨(R u65 Z226 65),Z1406,(R u111 Z2430 111),Z3881⟩,⟨Z522,Z1770,Z2761,Z3978⟩,⟨Z719,Z2020,(R (R Z3119 u123 123) u128 128),Z4075⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2252,Z3632,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨Z318,(R (R Z1496 u95 95) u125 125),(R Z2487 u128 128),Z3916⟩,⟨Z588,(R u98 Z1828 98),(R (R Z2884 u55 55) u64 64),(R (R Z4017 u23 23) u91 91)⟩,⟨Z779,Z2062,Z3317,Z4111⟩,⟨(R (R Z1074 u81 81) u86 86),Z2271,Z3697,(R (R Z1074 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1216,Z2345,Z3800⟩,⟨(R u1 Z411 1),(R (R Z1551 u86 86) u90 90),(R (R Z2646 u119 119) u123 123),(R Z3943 u23 23)⟩,⟨Z631,(R u34 Z1910 34),Z2989,(R Z4041 u91 91)⟩,⟨Z811,(R u98 Z2160 98),Z3460,Z4135⟩⟩,⟨⟨Z185,(R u18 Z1297 18),Z2378,Z3848⟩,⟨Z471,(R u34 (R u1 Z1668 1) 34),(R (R Z2722 u55 55) u61 61),(R Z3964 u91 91)⟩,⟨Z692,Z1958,(R u63 (R u59 Z3036 59) 63),Z4061⟩,⟨(R u18 (R u1 Z836 1) 18),(R u111 Z2214 111),Z3589,Z4160⟩⟩,⟨⟨(R u65 Z237 65),Z1439,Z2453,(R Z3900 u23 23)⟩,⟨Z530,Z1789,Z2781,(R Z3983 u91 91)⟩,⟨Z723,Z2028,(R (R Z3198 u61 61) u64 64),Z4081⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2256,Z3639,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨Z336,Z1501,(R (R (R Z2537 u81 81) u97 97) u114 114),(R Z3922 u23 23)⟩,⟨Z613,Z1850,(R (R Z2907 u119 119) u128 128),(R Z4023 u23 23)⟩,⟨Z783,Z2102,Z3323,Z4115⟩,⟨(R u18 Z1088 18),(R (R Z2297 u47 47) u61 61),Z3735,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u84 Z1226 84),Z2361,Z3808⟩,⟨(R u1 Z424 1),Z1623,Z2678,Z3949⟩,⟨Z637,(R u34 Z1922 34),Z3003,(R Z4046 u91 91)⟩,⟨Z816,Z2170,Z3467,Z4139⟩⟩,⟨⟨(R u1 Z195 1),(R u59 Z1345 59),(R u127 (R u111 Z2416 111) 127),Z3866⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1735 98),Z2736,Z3969⟩,⟨Z702,(R (R Z1984 u47 47) u55 55),(R u59 Z3075 59),Z4065⟩,⟨Z917,Z2228,Z3613,Z4164⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1455,(R (R Z2459 u47 47) u64 64),Z3906⟩,⟨Z543,(R Z1794 u97 97),(R (R Z2801 u86 86) u114 114),Z3995⟩,⟨(R (R Z748 u31 31) u47 47),Z2052,Z3220,Z4101⟩,⟨(R Z1044 u23 23),Z2261,Z3652,(R Z1044 u23 23)⟩⟩,⟨⟨Z352,Z1507,(R u34 (R u18 Z2557 18) 34),Z3928⟩,⟨Z617,Z1867,Z2912,(R Z4028 u23 23)⟩,⟨Z787,(R u34 Z2119 34),Z3335,Z4120⟩,⟨(R (R Z1177 u95 95) u119 119),(R u111 Z2303 111),Z3745,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1236,Z2368,Z3823⟩,⟨(R u65 Z443 65),(R (R Z1631 u31 31) u64 64),(R u84 Z2682 84),Z3953⟩,⟨Z647,(R u98 Z1938 98),(R u63 (R u59 Z3019 59) 63),Z4050⟩,⟨Z820,(R u59 Z2184 59),Z3495,Z4147⟩⟩,⟨⟨(R u1 Z211 1),Z1395,(R u127 (R u111 Z2424 111) 127),Z3875⟩,⟨Z517,Z1746,(R Z2751 u125 125),Z3973⟩,⟨Z715,Z2013,Z3111,Z4070⟩,⟨(R u84 (R u82 Z997 82) 84),Z2236,Z3617,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨Z305,(R (R Z1473 u31 31) u61 61),(R u111 Z2463 111),Z3912⟩,⟨(R Z564 u91 91),(R u34 Z1813 34),Z2875,Z4007⟩,⟨(R u111 Z768 111),Z2056,(R (R Z3224 u125 125) u128 128),Z4106⟩,⟨Z1065,Z2267,Z3680,Z1065⟩⟩,⟨⟨Z388,Z1515,(R u59 Z2602 59),Z3934⟩,⟨Z621,Z1881,Z2958,(R Z4032 u23 23)⟩,⟨Z792,(R u34 Z2132 34),Z3359,Z4124⟩,⟨(R (R Z1181 u95 95) u119 119),Z2331,Z3761,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u84 Z1213 84),Z2342,Z3773⟩,⟨Z404,Z1542,(R (R Z2641 u119 119) u123 123),Z3939⟩,⟨Z627,(R Z1904 u97 97),Z2965,(R Z4038 u91 91)⟩,⟨Z804,(R u98 Z2154 98),Z3452,Z4131⟩⟩,⟨⟨Z172,(R (R (R Z1282 u81 81) u90 90) u91 91),Z2375,Z3831⟩,⟨(R u65 Z452 65),(R (R Z1657 u95 95) u128 128),(R u84 Z2693 84),Z3960⟩,⟨Z668,(R u98 Z1949 98),(R u63 (R u59 Z3030 59) 63),Z4057⟩,⟨Z826,(R u111 Z2201 111),Z3553,Z4156⟩⟩,⟨⟨(R u65 Z231 65),Z1413,Z2435,Z3895⟩,⟨Z524,Z1778,Z2762,Z3979⟩,⟨Z720,Z2021,(R (R Z3120 u123 123) u128 128),Z4076⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2253,Z3633,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨Z329,(R (R Z1497 u95 95) u125 125),Z2488,Z3917⟩,⟨Z590,(R u98 Z1836 98),Z2897,(R Z4019 u23 23)⟩,⟨Z780,Z2064,Z3318,Z4112⟩,⟨(R u18 Z1077 18),Z2275,Z3703,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1217,Z2354,Z3801⟩,⟨(R u1 Z420 1),(R (R Z1552 u86 86) u90 90),Z2647,(R Z3944 u91 91)⟩,⟨Z632,(R u34 Z1911 34),Z2992,(R Z4042 u91 91)⟩,⟨Z813,(R u98 Z2161 98),Z3462,Z4136⟩⟩,⟨⟨(R u84 Z186 84),(R u18 Z1303 18),Z2379,Z3849⟩,⟨Z472,(R u34 (R u1 Z1669 1) 34),(R (R Z2724 u55 55) u61 61),Z3965⟩,⟨Z694,(R (R Z1979 u47 47) u55 55),(R u63 (R u59 Z3037 59) 63),Z4062⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2220 u123 123),Z3591,Z4161⟩⟩,⟨⟨(R u65 Z239 65),(R u84 Z1440 84),(R (R Z2456 u47 47) u64 64),(R Z3901 u91 91)⟩,⟨Z531,Z1791,Z2782,Z3985⟩,⟨Z724,Z2029,(R (R Z3199 u61 61) u64 64),Z4083⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2257,Z3641,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨Z348,Z1502,(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z3923 u91 91)⟩,⟨Z614,Z1852,(R (R Z2909 u119 119) u128 128),(R Z4024 u23 23)⟩,⟨Z784,Z2106,Z3325,Z4116⟩,⟨(R u18 Z1089 18),(R (R Z2299 u47 47) u61 61),Z3738,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u84 Z1227 84),Z2363,Z3809⟩,⟨(R u1 Z426 1),(R (R Z1628 u31 31) u64 64),Z2679,Z3950⟩,⟨Z638,(R u98 Z1932 98),(R (R Z3015 u90 90) u114 114),(R Z4047 u91 91)⟩,⟨Z817,(R u59 Z2173 59),Z3488,Z4140⟩⟩,⟨⟨(R u1 Z205 1),(R u59 Z1351 59),(R u127 (R u111 Z2418 111) 127),Z3868⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z3970⟩,⟨Z706,(R u111 Z1989 111),(R u59 Z3079 59),Z4067⟩,⟨(R u84 Z949 84),Z2229,Z3614,Z4165⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1469 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3907⟩,⟨Z547,(R Z1795 u97 97),(R (R Z2802 u86 86) u114 114),Z3997⟩,⟨(R (R Z749 u31 31) u47 47),Z2053,Z3221,Z4103⟩,⟨(R Z1046 u23 23),Z2262,Z3661,(R Z1046 u23 23)⟩⟩,⟨⟨Z353,Z1509,(R u34 (R u18 Z2560 18) 34),Z3929⟩,⟨Z618,Z1874,Z2946,(R Z4029 u23 23)⟩,⟨Z789,(R u34 Z2125 34),Z3337,Z4121⟩,⟨(R Z1178 u119 119),(R u111 Z2313 111),Z3756,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1247,Z2369,Z3826⟩,⟨(R u65 Z446 65),Z1649,(R u84 Z2683 84),Z3955⟩,⟨Z650,(R u98 Z1942 98),(R u63 (R u59 Z3023 59) 63),Z4053⟩,⟨Z821,(R u59 Z2186 59),Z3496,Z4151⟩⟩,⟨⟨(R u1 Z212 1),Z1400,(R u127 (R u111 Z2425 111) 127),Z3877⟩,⟨Z518,Z1752,(R (R Z2752 u119 119) u125 125),Z3975⟩,⟨Z716,Z2016,Z3112,Z4071⟩,⟨(R u84 (R u82 Z998 82) 84),Z2241,Z3618,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨Z307,Z1478,(R u111 Z2466 111),Z3913⟩,⟨Z575,Z1824,(R (R Z2880 u55 55) u64 64),Z4009⟩,⟨(R Z771 u95 95),Z2059,(R (R Z3225 u125 125) u128 128),Z4108⟩,⟨Z1069,Z2268,Z3684,Z1069⟩⟩,⟨⟨Z400,Z1516,(R u59 Z2608 59),Z3935⟩,⟨Z622,Z1886,(R (R Z2959 u123 123) u125 125),(R Z4033 u23 23)⟩,⟨Z793,(R u34 Z2137 34),Z3434,Z4125⟩,⟨Z1182,Z2332,Z3762,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u84 Z1214 84),Z2343,Z3774⟩,⟨Z405,(R (R Z1547 u86 86) u90 90),(R (R Z2642 u119 119) u123 123),Z3940⟩,⟨Z628,Z1905,Z2966,(R Z4039 u91 91)⟩,⟨Z806,(R u98 Z2157 98),Z3456,Z4132⟩⟩,⟨⟨(R u84 Z175 84),(R (R (R Z1285 u81 81) u90 90) u91 91),Z2376,Z3832⟩,⟨Z455,(R u34 (R u1 Z1663 1) 34),Z2700,Z3961⟩,⟨Z670,(R u98 Z1950 98),(R u63 (R u59 Z3031 59) 63),Z4059⟩,⟨Z827,(R u111 Z2207 111),Z3572,Z4157⟩⟩,⟨⟨(R u65 Z232 65),(R u84 Z1437 84),Z2446,Z3896⟩,⟨Z525,Z1780,Z2767,Z3980⟩,⟨Z721,Z2025,(R (R Z3122 u123 123) u128 128),Z4077⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2254,Z3635,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨Z332,(R (R Z1499 u95 95) u125 125),Z2512,Z3918⟩,⟨Z607,(R u98 Z1837 98),Z2901,(R Z4020 u23 23)⟩,⟨Z781,Z2088,Z3319,Z4113⟩,⟨(R u18 Z1081 18),Z2276,Z3704,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1218,Z2358,Z3803⟩,⟨(R u1 Z421 1),Z1606,Z2653,Z3945⟩,⟨Z633,(R u34 Z1917 34),Z2994,(R Z4044 u91 91)⟩,⟨Z814,(R u98 Z2163 98),Z3464,Z4137⟩⟩,⟨⟨(R u84 Z187 84),(R u18 Z1305 18),(R u127 (R u111 Z2411 111) 127),Z3854⟩,⟨Z486,(R u34 Z1720 34),(R (R Z2726 u55 55) u61 61),Z3966⟩,⟨Z695,(R (R Z1982 u47 47) u55 55),Z3071,Z4063⟩,⟨(R u18 (R u1 Z840 1) 18),Z2223,Z3595,Z4162⟩⟩,⟨⟨Z275,(R (R Z1443 u90 90) u91 91),(R Z2457 u47 47),Z3902⟩,⟨Z539,Z1792,Z2787,Z3987⟩,⟨Z726,Z2031,(R (R Z3200 u61 61) u64 64),Z4085⟩,⟨(R u84 Z1021 84),Z2258,Z3644,(R u84 Z1021 84)⟩⟩,⟨⟨Z350,Z1503,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3924⟩,⟨Z615,Z1854,(R (R Z2910 u119 119) u128 128),(R Z4025 u23 23)⟩,⟨Z785,Z2109,Z3327,Z4118⟩,⟨(R u18 Z1095 18),(R (R Z2300 u47 47) u61 61),Z3739,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1228,Z2365,Z3810⟩,⟨(R u65 Z437 65),(R (R Z1629 u31 31) u64 64),(R u84 Z2680 84),Z3951⟩,⟨Z639,(R u98 Z1936 98),(R (R Z3016 u90 90) u114 114),(R Z4048 u91 91)⟩,⟨Z818,(R u59 Z2178 59),Z3491,Z4141⟩⟩,⟨⟨(R u1 Z206 1),(R Z1362 u31 31),(R u127 (R u111 Z2420 111) 127),Z3873⟩,⟨Z512,(R u98 Z1739 98),(R (R Z2748 u119 119) u125 125),Z3971⟩,⟨Z707,(R u111 Z2002 111),(R u59 Z3081 59),Z4068⟩,⟨(R u84 Z950 84),Z2230,Z3615,Z4166⟩⟩,⟨⟨Z300,(R (R Z1470 u31 31) u61 61),(R Z2461 u64 64),Z3908⟩,⟨(R Z561 u91 91),Z1799,(R (R Z2804 u86 86) u114 114),Z3999⟩,⟨(R (R Z750 u31 31) u47 47),Z2054,Z3222,Z4104⟩,⟨Z1063,Z2265,Z3665,Z1063⟩⟩,⟨⟨Z369,Z1510,(R u34 (R u18 Z2561 18) 34),Z3930⟩,⟨Z619,Z1875,Z2947,(R Z4030 u23 23)⟩,⟨Z790,(R u34 Z2126 34),Z3339,Z4122⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2327 u125 125),Z3758,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1248,Z2370,Z3827⟩,⟨(R u65 Z447 65),(R (R Z1654 u95 95) u128 128),Z2690,Z3956⟩,⟨Z652,(R u98 Z1943 98),(R u63 (R u59 Z3024 59) 63),Z4054⟩,⟨Z822,(R u59 Z2190 59),Z3517,Z4153⟩⟩,⟨⟨(R u1 Z213 1),Z1401,(R u127 (R u111 Z2427 111) 127),Z3878⟩,⟨Z519,Z1763,Z2753,Z3976⟩,⟨Z717,Z2017,Z3113,Z4073⟩,⟨(R u84 (R u82 Z999 82) 84),Z2242,Z3619,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨Z309,Z1481,(R u111 Z2468 111),Z3914⟩,⟨Z579,(R u98 Z1826 98),(R (R Z2881 u55 55) u64 64),Z4011⟩,⟨Z777,Z2060,(R (R Z3226 u125 125) u128 128),Z4109⟩,⟨(R (R Z1070 u81 81) u86 86),Z2269,Z3686,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z401,Z1529,Z2623,Z3936⟩,⟨Z624,Z1888,(R (R Z2960 u123 123) u125 125),(R Z4034 u91 91)⟩,⟨Z795,(R u98 Z2145 98),Z3439,Z4127⟩,⟨Z1196,Z2333,Z3763,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u84 Z1215 84),Z2344,Z3799⟩,⟨(R u1 Z408 1),(R (R Z1548 u86 86) u90 90),(R (R Z2645 u119 119) u123 123),Z3941⟩,⟨Z630,(R u34 Z1906 34),Z2978,(R Z4040 u91 91)⟩,⟨Z809,(R u98 Z2158 98),Z3458,Z4133⟩⟩,⟨⟨(R u84 Z184 84),(R u18 Z1290 18),Z2377,Z3847⟩,⟨Z462,(R u34 (R u1 Z1666 1) 34),(R (R Z2721 u55 55) u61 61),(R Z3963 u23 23)⟩,⟨Z671,Z1955,(R u63 (R u59 Z3035 59) 63),Z4060⟩,⟨Z828,(R u111 Z2209 111),Z3579,Z4158⟩⟩,⟨⟨(R u65 Z233 65),(R u84 Z1438 84),Z2450,Z3897⟩,⟨Z529,Z1781,Z2778,(R Z3981 u23 23)⟩,⟨Z722,Z2026,Z3177,Z4078⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2255,Z3637,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨Z334,Z1500,Z2525,Z3919⟩,⟨Z612,(R u98 Z1839 98),(R (R Z2906 u119 119) u128 128),(R Z4022 u23 23)⟩,⟨Z782,Z2093,Z3321,Z4114⟩,⟨(R u18 Z1087 18),Z2285,Z3733,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u84 Z1225 84),Z2359,Z3806⟩,⟨(R u1 Z423 1),Z1620,(R Z2671 u20 20),Z3946⟩,⟨Z634,(R u34 Z1918 34),Z2997,(R Z4045 u91 91)⟩,⟨Z815,Z2166,Z3465,Z4138⟩⟩,⟨⟨Z194,(R u18 Z1306 18),(R u127 (R u111 Z2414 111) 127),Z3861⟩,⟨Z498,(R u34 (R Z1729 u2 2) 34),Z2733,Z3967⟩,⟨Z698,(R (R Z1983 u47 47) u55 55),(R u59 Z3074 59),Z4064⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2224,Z3596,Z4163⟩⟩,⟨⟨Z288,Z1447,(R (R Z2458 u47 47) u64 64),Z3903⟩,⟨Z542,(R Z1793 u97 97),Z2793,Z3993⟩,⟨(R (R Z747 u31 31) u47 47),Z2051,(R (R Z3201 u61 61) u64 64),Z4097⟩,⟨Z1023,Z2259,Z3651,Z1023⟩⟩,⟨⟨Z351,Z1504,(R u34 (R u18 Z2551 18) 34),Z3925⟩,⟨Z616,Z1866,(R Z2911 u128 128),(R Z4026 u23 23)⟩,⟨Z786,(R Z2112 u97 97),Z3328,Z4119⟩,⟨Z1156,(R (R Z2302 u47 47) u61 61),Z3741,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1235,Z2367,Z3813⟩,⟨(R u65 Z440 65),(R (R Z1630 u31 31) u64 64),Z2681,Z3952⟩,⟨Z645,(R u98 Z1937 98),(R (R Z3017 u90 90) u114 114),(R Z4049 u91 91)⟩,⟨Z819,(R u59 Z2180 59),Z3493,Z4145⟩⟩,⟨⟨(R u1 Z207 1),Z1394,(R u127 (R u111 Z2422 111) 127),Z3874⟩,⟨Z513,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2750 u119 119) u125 125),Z3972⟩,⟨Z709,Z2011,Z3085,Z4069⟩,⟨Z962,Z2233,Z3616,Z4167⟩⟩,⟨⟨Z302,(R (R Z1471 u31 31) u61 61),(R u111 Z2462 111),Z3909⟩,⟨(R Z563 u91 91),(R u34 Z1810 34),(R (R Z2805 u86 86) u114 114),Z4005⟩,⟨(R u111 Z759 111),Z2055,Z3223,Z4105⟩,⟨Z1064,Z2266,Z3670,Z1064⟩⟩,⟨⟨Z384,Z1513,Z2594,Z3931⟩,⟨Z620,Z1877,Z2948,(R Z4031 u23 23)⟩,⟨Z791,(R u34 Z2131 34),Z3341,Z4123⟩,⟨(R (R Z1180 u95 95) u119 119),Z2329,Z3759,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z139,Z1259,Z2371,Z3829⟩,⟨(R u65 Z449 65),(R (R Z1655 u95 95) u128 128),(R u84 Z2691 84),Z3957⟩,⟨Z666,(R u98 Z1944 98),(R u63 (R u59 Z3025 59) 63),Z4055⟩,⟨Z823,(R u111 Z2197 111),Z3521,Z4154⟩⟩,⟨⟨(R u65 Z225 65),Z1404,(R u127 (R u111 Z2428 111) 127),Z3879⟩,⟨Z520,Z1765,Z2755,Z3977⟩,⟨Z718,Z2019,(R (R Z3118 u123 123) u128 128),Z4074⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2250,Z3620,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨Z315,(R (R Z1495 u95 95) u125 125),(R u111 Z2470 111),Z3915⟩,⟨Z586,(R u98 Z1827 98),(R (R Z2883 u55 55) u64 64),Z4015⟩,⟨Z778,Z2061,(R (R Z3227 u125 125) u128 128),Z4110⟩,⟨(R (R Z1072 u81 81) u86 86),Z2270,Z3688,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z402,Z1530,Z2624,Z3937⟩,⟨Z625,Z1898,(R (R Z2961 u123 123) u125 125),(R Z4035 u91 91)⟩,⟨Z796,(R u98 Z2148 98),Z3445,Z4128⟩,⟨Z1197,Z2339,Z3764,Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
