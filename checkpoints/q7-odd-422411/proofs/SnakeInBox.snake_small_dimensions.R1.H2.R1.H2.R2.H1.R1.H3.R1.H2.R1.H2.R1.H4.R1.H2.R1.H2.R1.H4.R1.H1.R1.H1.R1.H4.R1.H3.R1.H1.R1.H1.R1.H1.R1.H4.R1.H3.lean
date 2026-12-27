import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2082397 : Store4 := (node (node (node (node (node (lf 155655) (lf 12148170901) (lf 136905641320661) (lf 155655)) (node (lf 7674638256168252833928) (lf 16980123829) (lf 3457327) (lf 7674638256168252833928)) (node (lf 157232310468622) (lf 5436416017) (lf 3219847) (lf 157232310468622)) (node (lf 11879686315) (lf 193520221224992) (lf 1982578) (lf 11879686315))) (node (node (lf 13355835527) (lf 100617260679318) (lf 136905573990584) (lf 13355835527)) (node (lf 954862087519248530) (lf 106115221553312) (lf 3522881) (lf 954862087519248530)) (node (lf 106113677893785) (lf 6241853525) (lf 138548129792016) (lf 106113677893785)) (node (lf 96218677297294) (lf 13282160193960348811304) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 11476787339) (lf 106115288719513) (lf 3227907) (lf 11476787339)) (node (lf 119307280507029) (lf 14564270279) (lf 3342675) (lf 119307280507029)) (node (lf 100617059377319) (lf 188021991850006) (lf 133051376877596) (lf 100617059377319)) (node (lf 97318524493969) (lf 139104396091565) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 122887) (lf 3959775259) (lf 3359007) (lf 122887)) (node (lf 102814874558603) (lf 14027432077) (lf 3309933) (lf 102814874558603)) (node (lf 11342766217) (lf 1728667) (lf 1523770) (lf 11342766217)) (node (lf 102816619602099) (lf 7852679251) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 1204363) (lf 1482901) (lf 139104933028053) (lf 1204363)) (node (lf 3422773267) (lf 16980025501) (lf 3309875) (lf 3422773267)) (node (lf 4362346525) (lf 114912656949392) (lf 3383707) (lf 4362346525)) (node (lf 1417357) (lf 1982691) (lf 136355548954736) (lf 1417357))) (node (node (lf 84122371432583) (lf 35737953558569) (lf 942139) (lf 84122371432583)) (node (lf 3691192343) (lf 1745097) (lf 3227973) (lf 3691192343)) (node (lf 105563922071696) (lf 14564368595) (lf 105563317338136) (lf 105563922071696)) (node (lf 35737416622097) (lf 136904835915977) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 86321394720907) (lf 136901614297241) (lf 3326211) (lf 86321394720907)) (node (lf 101715094446217) (lf 15638143177) (lf 3539287) (lf 101715094446217)) (node (lf 127005875314855) (lf 991321) (lf 1425454) (lf 127005875314855)) (node (lf 106114751766673) (lf 138554371571884) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 79174434898054) (lf 102816351084699) (lf 3490079) (lf 79174434898054)) (node (lf 12550627467) (lf 183623811153990) (lf 3506545) (lf 12550627467)) (node (lf 15637815465) (lf 8389369941) (lf 138550948364346) (lf 15637815465)) (node (lf 133603213631667) (lf 134706483716275) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 2617368583) (lf 1396146674501828630) (lf 1135043461982617780) (lf 2617368583)) (node (lf 10403111059) (lf 1135009372759752860) (lf 3506487) (lf 10403111059)) (node (lf 270353) (lf 7718215763) (lf 100065222246416) (lf 270353)) (node (lf 1360113478899417102) (lf 127558852821190) (lf 138555109113976) (lf 1360113478899417102))) (node (node (lf 900812294115631238) (lf 66524279136281) (lf 1711436585663037532) (lf 900812294115631238)) (node (lf 450583) (lf 598087) (lf 3162443) (lf 450583)) (node (lf 1482921) (lf 14564368533) (lf 136349643374616) (lf 1482921)) (node (lf 62126769446957) (lf 132506789159081) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 1171471) (lf 106115288604825) (lf 3514795) (lf 1171471)) (node (lf 7969822190145161576584) (lf 181424519471114) (lf 3375457) (lf 7969822190145161576584)) (node (lf 819750800968704134) (lf 8120901705) (lf 105565330604086) (lf 819750800968704134)) (node (lf 132504104607913) (lf 1657386792527724592) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 44533509398543) (lf 12953542813) (lf 3260709) (lf 44533509398543)) (node (lf 10805813403) (lf 1712209) (lf 3342709) (lf 10805813403)) (node (lf 1342104577746755594) (lf 8389369885) (lf 136352327729216) (lf 1342104577746755594)) (node (lf 1089971177462849682) (lf 134156727763122) (lf 1089971177462849682) (lf 1089971177462849682)))) (node (node (node (lf 10134560903) (lf 100617327796375) (lf 1693419987324829752) (lf 10134560903)) (node (lf 14161436819) (lf 175926222913568) (lf 3408193) (lf 14161436819)) (node (lf 2214830097) (lf 16309199059) (lf 1179664) (lf 2214830097)) (node (lf 792729753094504590) (lf 127008761233574) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 2885902347) (lf 106115288719541) (lf 139104597410012) (lf 2885902347)) (node (lf 100065692762246) (lf 5436416071) (lf 3490127) (lf 100065692762246)) (node (lf 30239724199943) (lf 5973270551) (lf 105563585773596) (lf 30239724199943)) (node (lf 106114751783085) (lf 1117024664621220008) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 3154255887) (lf 9150449853405433594024) (lf 3522841) (lf 3154255887)) (node (lf 1946378251) (lf 7315529805) (lf 3514795) (lf 1946378251)) (node (lf 3825606697) (lf 119311240331416) (lf 133053121708086) (lf 3825606697)) (node (lf 8855301943827497320616) (lf 132506990543024) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 6493974569610265067656) (lf 12550774941) (lf 3309863) (lf 6493974569610265067656)) (node (lf 10537312397) (lf 663569) (lf 3449251) (lf 10537312397)) (node (lf 102266259734699) (lf 16980353229) (lf 133056342933606) (lf 102266259734699)) (node (lf 7852204085) (lf 68727597867061) (lf 7852204085) (lf 7852204085))))) (node (node (node (node (lf 141838208024582) (lf 16443154611) (lf 136905641320629) (lf 141838208024582)) (node (lf 3422724115) (lf 12953428125) (lf 3506479) (lf 3422724115)) (node (lf 157232310435854) (lf 132505178579089) (lf 3375485) (lf 157232310435854)) (node (lf 1417387) (lf 193520221159456) (lf 2031736) (lf 1417387))) (node (node (lf 11208417415) (lf 1515577) (lf 136904768684216) (lf 11208417415)) (node (lf 1237015) (lf 696397) (lf 3547567) (lf 1237015)) (node (lf 106113677893777) (lf 7852499029) (lf 85772107743256) (lf 106113677893777)) (node (lf 1450033) (lf 13282196222757367775272) (lf 1450033) (lf 1450033))) (node (node (lf 13624270987) (lf 136902151184567) (lf 3260675) (lf 13624270987)) (node (lf 88520954929289) (lf 15638012103) (lf 3359063) (lf 88520954929289)) (node (lf 96218610196615) (lf 1777753) (lf 136349911810076) (lf 96218610196615)) (node (lf 132503030849705) (lf 132507057627309) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 385039) (lf 12550824107) (lf 3408159) (lf 385039)) (node (lf 10537361547) (lf 15906480269) (lf 3285391) (lf 10537361547)) (node (lf 15637749927) (lf 1663131) (lf 131953878499386) (lf 15637749927)) (node (lf 133602945179827) (lf 7852679219) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 9799024774) (lf 2007221) (lf 139104933028021) (lf 9799024774)) (node (lf 5570256915) (lf 16979959965) (lf 3326259) (lf 5570256915)) (node (lf 270365) (lf 131955422757008) (lf 83572547584016) (lf 270365)) (node (lf 1941677) (lf 1892455) (lf 138554572243056) (lf 1941677))) (node (node (lf 92919001391241) (lf 35737953558553) (lf 2072701) (lf 92919001391241)) (node (lf 188435) (lf 1745101) (lf 3260741) (lf 188435)) (node (lf 434217) (lf 16443416787) (lf 1245208) (lf 434217)) (node (lf 62126769446959) (lf 136904835915945) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 112710479093899) (lf 106115288703129) (lf 3350935) (lf 112710479093899)) (node (lf 6789122479188201341064) (lf 14564270217) (lf 3244381) (lf 6789122479188201341064)) (node (lf 100617059360903) (lf 729113) (lf 131953073193006) (lf 100617059360903)) (node (lf 132504104607917) (lf 62129722499121) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 95667176464522) (lf 102816283967642) (lf 3522847) (lf 95667176464522)) (node (lf 1286173) (lf 183623811153934) (lf 3539313) (lf 1286173)) (node (lf 15637881001) (lf 6241820701) (lf 1572928) (lf 15637881001)) (node (lf 133602945163411) (lf 134706483585203) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 4764852231) (lf 1396146674501730326) (lf 2039929) (lf 4764852231)) (node (lf 12013723795) (lf 1135012671294636188) (lf 3522871) (lf 12013723795)) (node (lf 532513) (lf 5704933395) (lf 102264245534736) (lf 532513)) (node (lf 1360113478899384334) (lf 127558852821158) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 1006739467) (lf 66524816023605) (lf 16980549869) (lf 1006739467)) (node (lf 100615582834835) (lf 843847) (lf 3342667) (lf 100615582834835)) (node (lf 1482925) (lf 16443482325) (lf 138548666662936) (lf 1482925)) (node (lf 62126769446953) (lf 136904835670185) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 1140973575) (lf 136902151184553) (lf 3547567) (lf 1140973575)) (node (lf 7969822190145161560200) (lf 13691871370) (lf 3440993) (lf 7969822190145161560200)) (node (lf 1035923583082487942) (lf 8120901657) (lf 126456051843126) (lf 1035923583082487942)) (node (lf 132503030800529) (lf 1657386792259289136) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 114908697059465) (lf 16980123835) (lf 3309861) (lf 114908697059465)) (node (lf 86322065875085) (lf 663629) (lf 3252619) (lf 86322065875085)) (node (lf 102816082665643) (lf 12839492372788570325020) (lf 138551351017536) (lf 102816082665643)) (node (lf 1089973376486105234) (lf 133605831098546) (lf 1089973376486105234) (lf 1089973376486105234)))) (node (node (node (lf 11208302727) (lf 101167352135846) (lf 136905641238745) (lf 11208302727)) (node (lf 86321931657363) (lf 1441187618644951072) (lf 3440961) (lf 86321931657363)) (node (lf 4362346525) (lf 16309182611) (lf 131951059927056) (lf 4362346525)) (node (lf 96768768688294) (lf 1908841) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 5033385995) (lf 101717107974297) (lf 3162371) (lf 5033385995)) (node (lf 1253401) (lf 7047028807) (lf 3539279) (lf 1253401)) (node (lf 56628540203047) (lf 188022394601542) (lf 126454307012636) (lf 56628540203047)) (node (lf 97318524526737) (lf 1941613) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 3154239499) (lf 9150449853405299277976) (lf 3244315) (lf 3154239499)) (node (lf 3959660571) (lf 5436448781) (lf 3539297) (lf 3959660571)) (node (lf 7046897705) (lf 1810643) (lf 136351656640566) (lf 7046897705)) (node (lf 8855234388183685070992) (lf 132506722107568) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 7674566190327676371080) (lf 16980074669) (lf 3326247) (lf 7674566190327676371080)) (node (lf 14832345237) (lf 7583965201) (lf 3506553) (lf 14832345237)) (node (lf 95669055742090) (lf 14832738461) (lf 136354877866086) (lf 95669055742090)) (node (lf 7852171285) (lf 13724918087124272185396) (lf 7852171285) (lf 7852171285))))) (node (node (node (node (lf 1138823) (lf 1515701) (lf 139104664576213) (lf 1138823)) (node (lf 1812127763) (lf 16980123821) (lf 3522863) (lf 1812127763)) (node (lf 1318945) (lf 132505178546321) (lf 3391869) (lf 1318945)) (node (lf 1450157) (lf 193519952724000) (lf 2064508) (lf 1450157))) (node (node (lf 13355901063) (lf 35737953558581) (lf 1024115) (lf 13355901063)) (node (lf 3691192343) (lf 178126521466952) (lf 3178821) (lf 3691192343)) (node (lf 106113677861009) (lf 6241820693) (lf 100065759117336) (lf 106113677861009)) (node (lf 35737416622125) (lf 136905372803303) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 13624500363) (lf 101717107875993) (lf 3285391) (lf 13624500363)) (node (lf 119307817394327) (lf 14564335817) (lf 3424599) (lf 119307817394327)) (node (lf 127005338443943) (lf 729173) (lf 138548935098396) (lf 127005338443943)) (node (lf 106114751783057) (lf 138554573168812) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 96216999387275) (lf 12550824091) (lf 3440927) (lf 96216999387275)) (node (lf 12550643867) (lf 8707854109071898132620) (lf 3457393) (lf 12550643867)) (node (lf 12416589993) (lf 120960373571738) (lf 133053390143546) (lf 12416589993)) (node (lf 133603213615283) (lf 7718199347) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 1105927) (lf 1499191) (lf 136905641074869) (lf 1105927)) (node (lf 5570453523) (lf 864793395117523100) (lf 3359031) (lf 5570453523)) (node (lf 4362346521) (lf 131955422724240) (lf 85771570872336) (lf 4362346521)) (node (lf 1433647) (lf 57731273252903) (lf 136355683172466) (lf 1433647))) (node (node (lf 110511187435657) (lf 66524816023607) (lf 8389566557) (lf 110511187435657)) (node (lf 3691175943) (lf 14228750536) (lf 3293509) (lf 3691175943)) (node (lf 160532187676712) (lf 14832836821) (lf 131951596797976) (lf 160532187676712)) (node (lf 62125695688721) (lf 136905372803273) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 95118293082253) (lf 136902151184565) (lf 3449251) (lf 95118293082253)) (node (lf 7969822190145161576596) (lf 15638012041) (lf 3293533) (lf 7969822190145161576596)) (node (lf 127005875364007) (lf 8120901657) (lf 136351119769646) (lf 127005875364007)) (node (lf 132503030833297) (lf 62129454063665) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 95667176464518) (lf 12953542837) (lf 3178789) (lf 95667176464518)) (node (lf 51129237069845) (lf 183623811121166) (lf 3277173) (lf 51129237069845)) (node (lf 8560118009301034123400) (lf 8389369933) (lf 131954281152576) (lf 8560118009301034123400)) (node (lf 133603213598867) (lf 134156727894226) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 2617434119) (lf 1396146124410372118) (lf 1693419988130267224) (lf 2617434119)) (node (lf 14161207443) (lf 1581121) (lf 3350935) (lf 14161207443)) (node (lf 35736342732825) (lf 7718199315) (lf 105562780467216) (lf 35736342732825)) (node (lf 1360112928808026126) (lf 1044962122311188646) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 1812062219) (lf 66524816023593) (lf 16980549853) (lf 1812062219)) (node (lf 100615582834823) (lf 127007083520135) (lf 3359055) (lf 100615582834823)) (node (lf 12081004712) (lf 14832803989) (lf 100066027552796) (lf 12081004712)) (node (lf 62125695639569) (lf 1080992019110232232) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 3154255887) (lf 136902151184537) (lf 3424537) (lf 3154255887)) (node (lf 1269787) (lf 1679437) (lf 3473761) (lf 1269787)) (node (lf 1035927981128999046) (lf 136903762026649) (lf 1490998) (lf 1035927981128999046)) (node (lf 132504104607889) (lf 132506990739664) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 97316510998665) (lf 12550840477) (lf 3326245) (lf 97316510998665)) (node (lf 10537361557) (lf 663625) (lf 3375481) (lf 10537361557)) (node (lf 96218878664843) (lf 16980353237) (lf 1884262) (lf 96218878664843)) (node (lf 1482805) (lf 2007157) (lf 1482805) (lf 1482805)))) (node (node (node (lf 10134610055) (lf 101167352135830) (lf 136905574121688) (lf 10134610055)) (node (lf 99516339658901) (lf 12953526449) (lf 3473729) (lf 99516339658901)) (node (lf 4362346521) (lf 133055135768722) (lf 133050571571216) (lf 4362346521)) (node (lf 96768768688270) (lf 66528037642343) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 9597722763) (lf 136901614297269) (lf 3187075) (lf 9597722763)) (node (lf 84628054252200188107210772) (lf 4899528713) (lf 3162451) (lf 84628054252200188107210772)) (node (lf 10847144907794660253702) (lf 188022394601494) (lf 1277980) (lf 10847144907794660253702)) (node (lf 132503030849709) (lf 1639371844329504812) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 122891) (lf 1531963) (lf 3326235) (lf 122891)) (node (lf 10404224881745549475850) (lf 14027432139) (lf 3211625) (lf 10404224881745549475850)) (node (lf 11879653543) (lf 1810587) (lf 138550679928886) (lf 11879653543)) (node (lf 1466419) (lf 1085497268139327664) (lf 1466419) (lf 1466419))) (node (node (lf 7674638247921714299016) (lf 16980074653) (lf 3162411) (lf 7674638247921714299016)) (node (lf 8117288054694580748428) (lf 7583965261) (lf 3539321) (lf 8117288054694580748428)) (node (lf 102266125508746) (lf 16980353181) (lf 138553901154406) (lf 102266125508746)) (node (lf 12416622771) (lf 13724936101522781667380) (lf 12416622771) (lf 12416622771))))) (node (node (node (node (lf 1204359) (lf 16443187381) (lf 139104664576181) (lf 1204359)) (node (lf 5570224147) (lf 16980123805) (lf 3277107) (lf 5570224147)) (node (lf 2214830105) (lf 131955422757064) (lf 3416479) (lf 2214830105)) (node (lf 15906250925) (lf 1884387) (lf 133057014022256) (lf 15906250925))) (node (node (lf 13356032135) (lf 66524279136309) (lf 1024059) (lf 13356032135)) (node (lf 204823) (lf 1679561) (lf 3195205) (lf 204823)) (node (lf 88521156264080) (lf 7852433429) (lf 102264782405656) (lf 88521156264080)) (node (lf 35737416622121) (lf 132506789404841) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 7453250302387237781643) (lf 136901614297257) (lf 3293443) (lf 7453250302387237781643)) (node (lf 119307280507017) (lf 15638077641) (lf 3490135) (lf 119307280507017)) (node (lf 100616656707719) (lf 729161) (lf 105564793733166) (lf 100616656707719)) (node (lf 132503030849681) (lf 131957301805228) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 96216999387271) (lf 12550758555) (lf 3473695) (lf 96216999387271)) (node (lf 12550627475) (lf 5436399631) (lf 3482023) (lf 12550627475)) (node (lf 11879653513) (lf 1810525) (lf 136351925076026) (lf 11879653513)) (node (lf 102816619585683) (lf 134706483716307) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 1543626759) (lf 1396146674501828646) (lf 1135041812513849524) (lf 1543626759)) (node (lf 12013707411) (lf 1135012671697354924) (lf 3424567) (lf 12013707411)) (node (lf 270361) (lf 1728595) (lf 95667175669776) (lf 270361)) (node (lf 26941189316623) (lf 128108608643239) (lf 138554706460786) (lf 26941189316623))) (node (node (lf 900803498022609030) (lf 66524279136297) (lf 8389501021) (lf 900803498022609030)) (node (lf 188423) (lf 1630279) (lf 3342661) (lf 188423)) (node (lf 1417385) (lf 16443449557) (lf 133051108442136) (lf 1417385)) (node (lf 35737416605713) (lf 136905372803241) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 112710479126669) (lf 136901614280857) (lf 3482023) (lf 112710479126669)) (node (lf 7969822186296669536392) (lf 1663051) (lf 3318163) (lf 7969822186296669536392)) (node (lf 127005338427527) (lf 8120901717) (lf 102266795671606) (lf 127005338427527)) (node (lf 106114751733905) (lf 1657386792527921232) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 95667109314694) (lf 12953542829) (lf 3195173) (lf 95667109314694)) (node (lf 10478164982626875817996) (lf 183623408467982) (lf 3309941) (lf 10478164982626875817996)) (node (lf 1400875) (lf 6241755165) (lf 133053792796736) (lf 1400875)) (node (lf 837769598330101906) (lf 134156727894194) (lf 837769598330101906) (lf 837769598330101906)))) (node (node (node (lf 9597689991) (lf 101717107957911) (lf 1693419988130136120) (lf 9597689991)) (node (lf 12013756563) (lf 175926222979104) (lf 3375425) (lf 12013756563)) (node (lf 2214830105) (lf 1522279351851835410) (lf 126453501706256) (lf 2214830105)) (node (lf 97318524477583) (lf 127558852591782) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 5033287691) (lf 66524816023577) (lf 16980484317) (lf 5033287691)) (node (lf 83573018345606) (lf 13423403142) (lf 3457359) (lf 83573018345606)) (node (lf 1368103) (lf 16443416725) (lf 102265050841116) (lf 1368103)) (node (lf 62126769446929) (lf 1117020816129196200) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 139279) (lf 136901614182553) (lf 3490073) (lf 139279)) (node (lf 1946378259) (lf 6241787981) (lf 3490145) (lf 1946378259)) (node (lf 1384489) (lf 136903761928345) (lf 131953610063926) (lf 1384489)) (node (lf 7084346957107568115856) (lf 132506990739632) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 114910844559497) (lf 16980074677) (lf 3162407) (lf 114910844559497)) (node (lf 14832378013) (lf 925777) (lf 3424633) (lf 14832378013)) (node (lf 102816082649227) (lf 14832803997) (lf 131956831289446) (lf 102816082649227)) (node (lf 7852171315) (lf 68727597867123) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 11208351879) (lf 101167352037526) (lf 136905574121656) (lf 11208351879)) (node (lf 117108525703317) (lf 12953460897) (lf 3506497) (lf 117108525703317)) (node (lf 88521223381137) (lf 6241820755) (lf 136349106503696) (lf 88521223381137)) (node (lf 96768768655502) (lf 66528037642313) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 10403045515) (lf 106115288719529) (lf 3219847) (lf 10403045515)) (node (lf 84628054252200188107210760) (lf 14027399367) (lf 3277139) (lf 84628054252200188107210760)) (node (lf 10847144912192706764806) (lf 188022394503190) (lf 131951865233436) (lf 10847144912192706764806)) (node (lf 106114751783081) (lf 139104396091597) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 3154239495) (lf 3959840795) (lf 3391773) (lf 3154239495)) (node (lf 10537361555) (lf 15906513101) (lf 3309929) (lf 10537361555)) (node (lf 12416524455) (lf 1728715) (lf 126456320278586) (lf 12416524455)) (node (lf 11289920815357093109778) (lf 1990771) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 7674638256168252850316) (lf 12953493661) (lf 3359023) (lf 7674638256168252850316)) (node (lf 157232310468630) (lf 5436448785) (lf 3187075) (lf 157232310468630)) (node (lf 7315267629) (lf 139103053652125) (lf 1966192) (lf 7315267629)) (node (lf 1482931) (lf 139104933028083) (lf 1482931) (lf 1482931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151e0d681b70a8d 0x151c28781ab0a29 0x118628484608a1f 0x142424b4547892e) (w 0x16562a382988b27 0x127a250c4530941 0x165e234829b08a2 0x126c2ccc4f909ed)) (q (w 0x1676284847e8b37 0x13de27b84f909a5 0xe122cfc417070a 0x118426845a18226) (w 0x13422d2c1030b47 0x164c23f45a78a12 0x164e16383b888ff 0x13ea2d4c2e50559))) (q (q (w 0x114c23544fb88a2 0x8722d6c1010b57 0x52c10f45af83d2 0x6ac14d45b1816a) (w 0x120427384668b67 0x16de0f6800a8b6b 0x1042107c22d041d 0x125c14b4207840e)) (q (w 0x7f60fe81ee8b73 0x16ee14c85470205 0x12ae22284ab0549 0x2a2dec24b0269) (w 0x94409a45bf82ee 0x135a2e1c2830b83 0x171e24f85c589b2 0x139c25b45c98706)))) (q (q (q (w 0x12e626c84b8896f 0xa0409a44e78906 0x1136226848e8b97 0x2a247c5a30705) (w 0xa622e6c0df01c6 0x9442de45cf8b92 0x17460a6819a8b7b 0x1232240c44f0901)) (q (w 0x13ec20b45d38a12 0x166e2cd841689f7 0x13122eac5d3092d 0x175e23284c589f2) (w 0x142426145d9867e 0x176e22684648987 0x12122eec0910171 0x13ec263445388a6))) (q (q (w 0x13ee0a68220890b 0x156a2efc3790559 0x130c26845e18692 0x141628385048bc7) (w 0x4d2228c45108d1 0x31410f846982c6 0x179e0df81348bcb 0x4d22dec26f0b79)) (q (w 0x111424341b98372 0xa92222c47103be 0x112c23a4471894a 0xffc210444b825a) (w 0x6e60df81b888eb 0x4b22f4c26d0269 0xa6221fc43f08de 0xffc1f7446f8b8e))))) (q (q (q (q (w 0x17b60f3800a8bd7 0x134425ac5090969 0x162a2f7c2ed0a13 0x10722f8c57d074a) (w 0x12dc23345f387fe 0x50409a45f585da 0x17e61df83d88bef 0x8e42fdc2850269)) (q (w 0x3ec05045fd847e 0x40a07dc209066a 0x5341cb43358bb2 0x165e2cb81028bff) (w 0x3f2300c2010141 0x5dc0ce460386f6 0x64c2da81028c0b 0xf5c16383b68c0f))) (q (q (w 0x36c29d43b787b2 0x79c10e453b8abe 0xb241ed455f8166 0x113c2724609858a) (w 0x13961a4854c889f 0xf6c1eb82df0791 0x5cc0b2813485bf 0x5ea1e4c19f0342)) (q (w 0x10ea2a6c26b0306 0xc236860b89fe 0x11fc14c460d825a 0x10ec00141918322) (w 0x6040be443b887a 0x14c221ec1a1033e 0x105a23fc22b045a 0xdd42ef460f8462)))) (q (q (q (w 0x17562ea82108bbf 0x6140ce4611852e 0x13fc25e46138306 0x12c230ac4a5097b) (w 0xe6c20c44b189fe 0x152c0d4851a8c2f 0x18660c681ab0a97 0xab22a5c50f0a95)) (q (w 0x96a30dc32f0596 0x62c1e3461d825e 0x774135461f8872 0x188e1cd84228c43) (w 0x1292312c2050541 0x129615280030c16 0x882305c1ff03dd 0x7a4135462783d2))) (q (q (w 0x18ae16082b68c53 0x13a2316c46f0701 0xd2c1c044e989b2 0x10740b584208c5f) (w 0xf8c222812c8c63 0x175c19e444583ee 0x7a41f9463381fe 0x18de0c584388c6b)) (q (w 0x18e610885db0205 0xf6a2cdc59b052d 0x178c1c2463b874a 0xe6c1ed463d867e) (w 0x8dc14d84190346 0x19062d183848c7f 0x15c17c86438202 0x191e06d80fe8c8b)))))) (q (q (q (q (q (w 0xfba26bc4e909ad 0x142417444e983d2 0x176c1084649870a 0x192e32080fe8bb7) (w 0x3fa326c2f7079d 0x193e05885d98bb2 0xa82328c2f50709 0x91410f4653839e)) (q (w 0x12bc1524655828e 0x123232bc2f3095f 0x144081448d8b4e 0x131e26c84c68b4f) (w 0x136c32cc4a1052d 0x124e25184928cb7 0x54a32ec2f707a1 0x197e10d821d0046))) (q (q (w 0x13ba330c0b101fd 0xa941fe84ad099e 0x134c262833c8cc7 0xe4c0af84228ccb) (w 0x12a415246678756 0xe4c01382b68953 0xe9420e40278722 0x19ae1ff84388cd3)) (q (w 0xa921dac1630769 0x13dc20a44ad895a 0x28c23581028cdb 0x1854152446b8946) (w 0x2c41084615862e 0xdd61ba84388cdf 0xf5232dc65b0701 0x8ac14d4671874a)))) (q (q (q (w 0x874011821a8ce7 0x15c2fa81008ceb 0x19de12184208beb 0x152a300c08f0c01) (w 0x2d432a454b852a 0x111e22380028cab 0xa224c4490005 0x110c00144418882)) (q (w 0x110e236812c8007 0xa92096c4730259 0x141c22f42a5894e 0x115627c845488bf) (w 0x116222bc4d908ad 0x13fc23b44598946 0x11ce27f847c88db 0x1102152c5010549))) (q (q (w 0x13cc254444189e6 0xe271800288ef 0x111a23ec4cf0999 0x133c2564447899e) (w 0x117624a845c8947 0x122a23dc49508f5 0x1254224448b892a 0x125608886448893)) (q (w 0x1222253c4a10531 0xcac1f94489888e 0x2ac22444a987de 0x19a2256c103015e) (w 0x113c1e844cd8802 0x13661c7821a899f 0x4d2271c0a70c65 0x2a279c24d04a6))))) (q (q (q (q (w 0x74409a44f9803e 0x140625184de89ff 0x1382283c6590991 0x2a1dec3bd0946) (w 0x125c31f44e1816a 0x18fe23284610b32 0x76a322c27f0269 0xa5a32cc2a1030a)) (q (w 0x35407f46798446 0x19f60c281348cf7 0xa8233fc15b0741 0x73409a45c18b82) (w 0xb1c1eb468183a6 0x7541ed468387b2 0x10640fc83fc8d0b 0x101c1f741f9882a))) (q (q (w 0xdc0078448880f 0x1304007c2ed05d2 0xcec19f8087062e 0x105433f8416810f) (w 0x1a1e04a800a8cff 0xdca344c1cf0269 0xb4223bc4770996 0xde17682e9006e)) (q (w 0xe4a168c2cf05d5 0x5ea161c3990586 0xe020bdc26b04f6 0xe1c31a42e98cca) (w 0x18d60af81348997 0x18d2332c30f0675 0x7a410d4635840a 0x1a3613d81348d17)))) (q (q (q (w 0x1a3e1bd83770559 0x12c601b84b108e1 0xab21d1c5010745 0xb040134501875a) (w 0xd5415642c18722 0x954150469186ae 0x1a5610281348d27 0x108234bc2550845)) (q (w 0x82c2074699847a 0x1a7612381348d37 0x4d234fc2470845 0x9431546a18516) (w 0x1a8e17883d88c57 0x19aa34cc4030d31 0xb4c1b246a58bbe 0x100c0f283f085a7))) (q (q (w 0xab41df866a8d4f 0x1a560c586948d53 0x54a355c3890731 0xab2356c3af074a) (w 0x36425646af8812 0x13dc1c044ad8202 0x1ac614285ca89ef 0x6c60d881b30895)) (q (w 0xfea0d9c0b10205 0x13ba359c4a309de 0x135c1c244ef8946 0xd241c246b5879e) (w 0x19b633683848d6f 0xeac35cc2570845 0xeac123841e8d77 0x135e26b83d28d7b))))))) (q (q (q (q (q (q (w 0x166a35fc2830269 0x29431c43f787ee 0x1b0e0e584fe8d83 0xf52362c2530845) (w 0x1b1e1df84390836 0x1a1a364c32f081d 0xdc432d46878046 0x1b2e1b8862c8cb7)) (q (w 0xa5a366c2370ab5 0x69c22146cf8466 0xc0c2fc4443834a 0x6940d3812c8bf3) (w 0xcbc19483ec8da3 0x1b56033819e8da7 0xbaa19ac0a70669 0x13bc0fc42eb8a12))) (q (q (w 0x73c12882a083f3 0x1426141864489df 0x19160f2840307dd 0x17a236bc1450335) (w 0x4dc0c945e984de 0x4bc0de83b68db3 0x1b6e16e8308876f 0x7ba36ec0930015)) (q (w 0x1b7e1f983ed0406 0x1882370c14d043d 0x19ca310c21502de 0x10d434d46738356) (w 0x1b8e14b856a886b 0x1b9600f80210731 0x1ad2373c2fb07a5 0xa8414946b585ee)))) (q (q (q (w 0xbac1c246e981fa 0x2c419e42eb85ee 0x1bb608885148dd7 0x1bbe2b180db0a7d) (w 0x18e2378c3710701 0xfc27c46398162 0x4d201fc19d0336 0x2d411044f984de)) (q (w 0x13dc20b42218296 0x1bce16182b689ef 0x1bd60b2815f0335 0x4d21dbc3c1076d) (w 0x95c09a46f78c26 0x5940af81988df3 0x1bf613c81348df7 0x4d237fc24d0269))) (q (q (w 0x15ba380c23f0472 0x94c150470387e2 0x1c1e0a186d48e0b 0x1c2603380650015) (w 0x7040a180670331 0x74011819e8e17 0x87c10d86dd8dba 0x70c0de81348e1b)) (q (w 0x108416483b48e1f 0xed42114711883e 0x1c44207832f0552 0xc2c153830c876b) (w 0xc3617b83828617 0x1c4e0cf804102f9 0x5940af812f0dea 0x11be23783848deb))))) (q (q (q (q (w 0xab238ac3a507ad 0xeac1c94717860a 0x139e27381928e33 0x14c238dc2430845) (w 0x7ca298c3490696 0xfae10183eb0132 0x14aa03ec2cd00f9 0x1040cd471d8696)) (q (w 0x86c04981f28083 0x1040cf4093843e 0x5a40b1819e8083 0x1c861d782de8e3f) (w 0x14c2391c2f90a31 0x4d2392c3430846 0xe8a393c387028a 0x9c40f743a38562))) (q (q (w 0xab2047c08f0c02 0x724344440d881a 0x1ca604e80d28d13 0x1ca2395c2f70709) (w 0x10d2394c691049e 0x44c37643338666 0x1bb609284ee886b 0x23a1bac40506e9)) (q (w 0x46c365408f8402 0x101609787208403 0x1b21d1c2b30745 0xbb2035c06b000a) (w 0x1b615982f900b2 0x12a6254841107dd 0x1482365c71f0269 0xbe4286472d85f2)))) (q (q (q (w 0x14409b819e8e5f 0x1cce00e821e8e63 0x1a7239ac7130335 0x1bd412d423d847a) (w 0xe4c16183b884b7 0x1a7637983988587 0x4d2379c26f0e01 0x82c09a46f583c2)) (q (w 0x36406b84488e03 0x1ce613c86f48e6f 0x19c0d0473b84d6 0x7240e786f48e7b) (w 0x1a2c011821c8e7f 0x1bd410e474183d2 0x1cca3a1c023028e 0xb142114733803e))) (q (q (w 0x52c0d04745858e 0x1d2613b868c8e8f 0x1bd23a5c14d0435 0x1d3610e821f0292) (w 0xfa3a7c1490d39 0xacc043403f81ce 0x107c3648422810f 0x107a3a8c2530756)) (q (w 0x1bfe20f86ff04a6 0x87a3a9c4970531 0xc223aac2450282 0xc261eb83db077e) (w 0x107a3abc0db0a79 0x10a42b0475987fe 0x1d76139875b8b02 0x1d7e35883af0eb2)))))) (q (q (q (q (q (w 0x142a3b0c28509e6 0x45e29e8119022e 0xbba3b1c0a70a4d 0x84a177c2b300c6) (w 0xeac36247658162 0x181e03186068d8b 0x13c23b3c3a505bd 0xacc2ba448b8916)) (q (w 0x1864287856c8ed3 0x1ec0b381d88a1f 0x93c37c41d980fe 0x18660f483f08adb) (w 0x175611585d50ce5 0x1872339c2b305d9 0x50c0cf461d8266 0x1dae1b484a28287))) (q (q (w 0x1db60dd81c10269 0x1dbe1b68369095d 0x1daa328c3510ca1 0x27c18e476b86da) (w 0x1dc6074800a863b 0xe0a3b9c3190559 0x127422783d1085e 0x3321e8c49f0b8a)) (q (w 0x1943024775816a 0x1a76372869c8c0b 0x1c62372c3a5083d 0x6dc3734719828a) (w 0x1dde09b82148dcf 0x67a2e1c5c30541 0x9fc2e1477980a2 0x1b5e38986d68b87)))) (q (q (q (w 0x936201824d0841 0xc1434884cd0559 0xe1a266c63b0606 0x11840804713874a) (w 0x118412f80fe8ef7 0x1a44211477d892e 0x1dfe12b83bf075e 0x111a3c0c13b0429)) (q (w 0x7ba3c1c05f00b6 0xc6c0f747858132 0xf0c280478787da 0x1c5a1e1c3d907b6) (w 0xf0e1e185018606 0x28c2ce86d9043d 0x1b6614c85bb092e 0x1b7238bc1e30cbd))) (q (q (w 0x534370821b0082 0x1c4410183b48dbb 0xed6020870c8407 0x188a370c0b30015) (w 0x78c20346238686 0x1c361a18474880f 0x1c460ff82050435 0xa5a3c4c09d051d)) (q (w 0x15cc2ae878b845a 0x1e3e0d4862c8f1b 0x77a3c8c3490b05 0x15c0d944898912) (w 0x1c9c25485808f27 0x5cc0cf827507ee 0x174c2dc4795833a 0x1e540ee820f0f2f))))) (q (q (q (q (w 0x15ac0cf8137045a 0xe142468764841f 0x83c2b9872d045a 0x160c2aa819f026e) (w 0x83e0948791020a 0x6cc246c4610b71 0x6cc2aa45b9845a 0x1e6626d85ab0f2b)) (q (w 0x1e643cdc2f90709 0x13443cd479d80a2 0x4b23cfc1b308c2 0xa641128229035e) (w 0xe0c3b587a1852e 0x6cc23084d1092e 0x15c42c882f90f47 0x1e741a483470bc2))) (q (q (w 0x83e082820f00a2 0x6a43cec2f908dd 0x6ca3d3c5510f4b 0x18c3cf47a988c2) (w 0x2c42dd479f8f4e 0x1eae0d480550f4f 0x1e7c1a485e10ae2 0x83e082820f0a92)) (q (w 0x15c3d6c5a50709 0x1ebe2aa80b105f2 0x17842b880570f4d 0x83c0d187af0692) (w 0x16fc39d420f820a 0x157c1da81410296 0x1e942a447a781ca 0x129a3d3c56b0f4e)))) (q (q (q (w 0x52c1da47b18352 0x1040a0873a8f67 0x1ecc005817701c2 0x28c2d381a08f67) (w 0x2c0ae875502ee 0x16ac13a8185026a 0x16c42af879b09b6 0x28c02885ba8b4f)) (q (w 0x1cec0ae87550342 0x1cea3cdc17701c2 0x1e723dac1d70302 0x15ba3cec7a70346) (w 0x574345856f884a 0x1e742b980e50f6a 0x16ea2d3c7a70b4e 0x12ec17c82ed0672))) (q (q (w 0x15240d48055094e 0x1e6c005479d8f66 0x1e6e0d1855f0b62 0x15ec3d3c2af072d) (w 0x57417c867305da 0x12ec07287b502d2 0x1e6c2a48055094e 0xd242b8879d0346)) (q (w 0x4a4107855f0b4e 0x1cc43b2420f820a 0xfe40ef45a78366 0xc24383f70b36) (w 0x84401a80110112 0x2c40d986610eca 0x1444116848d0f2e 0x1454290810504ba)))))))) (q (q (q (q (q (q (q (w 0x16bc28e40038692 0x16ac08184250146 0x83c28c43f789b6 0x5941028258841f) (w 0x4143c887ae82cb 0x964001851e84b3 0x96637e81288007 0x9621fcc2f90705)) (q (w 0x83c001823b048a 0x83e11685548007 0x169c0d182010a79 0xd243cb848d0aaa) (w 0x60c149420f841e 0xf6c2c5425984d6 0xa6c1cd83cd0346 0xbc42cc84970832))) (q (q (w 0x3fc325846508c2 0xcfc1738384879b 0x118426185c50366 0x2c43c68497093e) (w 0x160c1a4820f0aba 0x83e0828003023e 0x2bc05580d9088d 0x18c243c1030202)) (q (w 0x8cc26d812d0b56 0x196c1c081a7034a 0xd2429a83710402 0x110422d80dc825b) (w 0x16c22dc0890883 0x84408180ff0272 0x12343cb865b0eca 0xd24096822d0162)))) (q (q (q (w 0x1b440318596825b 0x774223825903ea 0x35406c80d70272 0x1e5c1e687650422) (w 0x15742a2822d0162 0x4b612e8349025a 0x6cc33080d70f05 0x89426d86d10b56)) (q (w 0xdc4100865b0702 0xf3603181b28273 0xb64218842507f5 0x1b4422584a309e2) (w 0xa5c0d28229044a 0x125c26882990706 0xf3423184610a0a 0xdc409c8347068a))) (q (q (w 0x4b42c885430ab6 0x4142b5820f0a92 0x9aa107c003023e 0x3a413543fb8b7e) (w 0x6740a081bb0dea 0x2c0bb80650342 0x19ea032c5b10abe 0x16d40ca44f18146)) (q (w 0x28c0b785158206 0x86c10e826b026e 0x17c06b860c8b5f 0x28c08180ff00b6) (w 0x7a42c0405b843a 0x16ac212805b00bf 0x69c0d2823309b6 0xdc4100865b0702))))) (q (q (q (q (w 0xd2403285490a7a 0x194417a85ee80b7 0x16c2c240658562 0x41408f805b8b06) (w 0x109418787028403 0x964051820b067a 0x15ba2d8c573043a 0x13c42d8456f83d2)) (q (w 0x136c2d5856f043a 0xd241c084d10986 0x15c42b9853906e2 0x47c082820f0402) (w 0x196c29e42018006 0x16142b583490446 0x5942d384e4841f 0x596111855b079a))) (q (q (w 0x1292272c4250b19 0xce05582db0066 0x3fc08080ef015e 0x13940f4825901aa) (w 0x17141c181650476 0xd1423085d308be 0x125c24c849f068e 0x150c14b83710cb6)) (q (w 0x88c10785710b22 0x414001811f0402 0x5962a381008007 0x155a100c6cb0a91) (w 0x130216dc135075e 0x22c18b80dd08ba 0x117617c851081bb 0x130628881b705b5)))) (q (q (q (w 0xd404580130881 0x6cc33086eb067e 0x134426185550162 0xa62045c25d0702) (w 0x117426082db07a2 0x63c0cf854887a3 0x63e0d18051026e 0xe0a044c0890911)) (q (w 0xa6424f85c505ce 0x8940448215031e 0x1226009803504ba 0x4c244845b0421) (w 0x2c42e984c30682 0x116e12e803501ba 0xf2c1dd83d90a35 0x10c40d182f100e2))) (q (q (w 0x134428182990706 0x6cc330845b092e 0x108421183f507a2 0x10940458343068a) (w 0x854030808880e3 0xa6414b818f044a 0x1bac26484a10926 0x802045c0350162)) (q (w 0x22c1a1842300c6 0x1984028803501ba 0x97403883690366 0x1462038c555084a) (w 0xe1415c876b0f42 0x22e0588381067e 0x5fc1e582d90779 0x14620c7c4310706)))))) (q (q (q (q (q (w 0x63c3b7844b035e 0xd1c1a2842107ea 0x564112808b0686 0x125c2688299052e) (w 0x11942308505098a 0x9e42aa807108c6 0xf6a038c0eb04ea 0x15c28c408b875e)) (q (w 0x41408f807082b3 0x8060588554835f 0xd920d7c1af0005 0x134416784c30cca) (w 0x198216cc3850c92 0x1bf21dec0b10bb6 0x6bc1e5c24f04ae 0x8720d7c5850006))) (q (q (w 0x58c39c43d189c2 0x108420f80c5043e 0x18c2dd44318492 0x66c2a4854b08b7) (w 0x5a41d7821f0146 0x9e413186f502c6 0x78421886c90846 0x92408f810503d2)) (q (w 0x31423484228863 0x87410d827504f2 0x6bc00182490862 0x10c602a85ba835f) (w 0x108406784010c01 0x14f409c8554819f 0x1e042ba41398686 0x3fc232844d0aaa)))) (q (q (q (w 0x28c012839908d3 0x4e421080cf07d2 0xa40ee873d0a92 0x15240dd803e8733) (w 0xe6401180cf0272 0x7c413480d5026a 0x11a2011c029012e 0x77406786bb0146)) (q (w 0xa6411286d0807f 0xda429a84a30c22 0xcfc1c082b906e2 0x1184262849709a2) (w 0x80407f864b08ca 0xfc1a1869105aa 0x354011870b0a92 0x25c0f8826903ba))) (q (q (w 0x8e04b800b0052 0x79401fc4250b01 0x41407480238046 0x25e00181af0252) (w 0xa62067c3710a79 0xe041a38345031e 0x1184282849709a2 0xb7a09cc66108c6)) (q (w 0x68c0d5855705b6 0x33c09c855483e3 0xd8401f83f107ea 0x10942a0413981aa) (w 0x41404b813884d3 0x198204bc585035e 0xcc1c142b9891a 0x171407f810101de))))) (q (q (q (q (w 0x126424f846108be 0x341a38345092e 0x2c1b8865b052e 0x3a407382b90a6a) (w 0xae42ae403381aa 0x41404b82230066 0xba2019c1af01aa 0x1a9c210830f0686)) (q (w 0x184c2a440978806 0x63a077c05100c6 0xbd417983450d66 0x134414c83830702) (w 0x118c2308505092e 0x10841fa818e85ab 0xe041a18347068a 0x141424b84d10532))) (q (q (w 0xa4a0c7c46308c2 0x25c0c781b301de 0x414067803f0162 0x25e2aa8003035e) (w 0x77416dc0b10c21 0x88c12782590aaa 0x6bc0018105012e 0x1a4421040338066)) (q (w 0xba637b8548812f 0xe660c581850e29 0xac41a382f50c79 0xce01985848563) (w 0x96410e80c50d31 0x65222fc24903d2 0xf42231c1370072 0x9242af80e900be)))) (q (q (q (w 0x117c2c043d1884a 0xf0a1e8c42507a2 0xf442c241cd839a 0xe00181af0066) (w 0x15aa019c0ef0269 0x11343bb40038006 0x6be0d4843081df 0x6ca077c0ef08c9)) (q (w 0x16ac0d943d180a2 0xe02218c4db02b2 0xd2428f445f8692 0x6ca1fcc3f90702) (w 0x414218446982b2 0x150c39786b68863 0x164439686b68913 0xfe61fc848906e2))) (q (q (w 0x10c61fc84310aa9 0xb7a244c1d10e41 0x744045448d8346 0x130639183828933) (w 0x136c2d584690aa9 0x6d422544698982 0x19341e981f502fe 0x1b141cd85f1026a)) (q (w 0xe142be83430d2e 0x113c25b84d10ce6 0x6cc257846708c2 0xdbc05880570562) (w 0x1574290872d06d6 0x9bc23480cf0a8a 0x5fe0928121020a 0x6d62ae87930a41))))))) (q (q (q (q (q (q (w 0x4840bf81050861 0x58c380417f824a 0x9bc06286970cee 0xbb2218c21d0436) (w 0x1d342bc44c18672 0x40c339826f0146 0x136c26885ab096a 0x15c1b8838309c3)) (q (w 0x10942a0851d05f2 0x484082858503d2 0xc0bf8241024a 0xc0bf82410862) (w 0xbe402b84e08863 0x7a4212851d07f2 0xfec2a444e18b0a 0x40c07f806301aa))) (q (q (w 0x28c1fc84db0b56 0x138410e80b5043a 0x49409081050862 0xc0bf82410abe) (w 0x5fe11685828007 0xce0ee80330c71 0x13942c843fb8aaa 0x2a4308420f841e)) (q (w 0xb241ac44318456 0xcb6210841f065a 0x13c60b981bb0339 0x15fa03ec74500f9) (w 0x1b3429242eb85d6 0x18c081447f88fe 0x1082282c0a70a07 0x155a205c40b049e)))) (q (q (q (w 0x19d4005451d8356 0x15060fb80888a4b 0x1516122823b0d19 0x13aa2a3c27d0251) (w 0x15b420f456f894e 0x1274227864d0736 0x25a2b9c1ab0532 0x15cc2bf83bf0df2)) (q (w 0xeec2a482770866 0xc082857384f6 0x118403187948afb 0x169e0d58299092e) (w 0x16c61d781d307ad 0x169c2dac57f026a 0xbb419c83848b4f 0x171403182f70206))) (q (q (w 0x125c24f8461096a 0x169a2dfc1ab0532 0x4142be827704f6 0x15ac00185490a8e) (w 0x15f63bf85b08a8f 0x156a2edc3570bbd 0x133c23345ef879a 0x16242f781ab05ee)) (q (w 0x6ac17b846e899f 0xf322f8c55708df 0x8b414b849708c2 0x133c1e6c3490be2) (w 0x1a041ed44cf8776 0x10641c2839b05e2 0x126c24f85990b8a 0x17c61a4822d052e))))) (q (q (q (q (w 0xe9c1c3877307d9 0x17c42aa43b18762 0x1524267858304ee 0x2c40d585ba899f) (w 0xf342ad858900c6 0xe9c339857a879b 0x68c1ec83d705e2 0x9ec13b85bb026a)) (q (w 0x18c0588467096e 0x17c22c4c55b0bde 0x12d433945ef84ee 0xe9c2d0855309a2) (w 0x154e1ec83d705e2 0x9ec13b813503a6 0x16241a485ef00c6 0x152408284cf079a))) (q (q (w 0x7e409583a08be3 0x137433f83e107fa 0xbcc25582a509da 0xe0418f82b305ee) (w 0x1344375833f070a 0x11942308599098a 0x2c40d980650692 0x17c403185710aa2)) (q (w 0x4a42a4842b020a 0x4ae001854704fa 0x15bc0fcc1ab0cb9 0x179420f42a58356) (w 0x9ec13b84330842 0x188c1c244ed8492 0x127c22785c507a6 0x6ac17b8299093a)))) (q (q (q (w 0x3a41328524893b 0x9ec24e85b484cb 0x92408284ed04ee 0x9f4094856b0a92) (w 0xf5a276c0030256 0x18c2d745258efe 0x154608281e90a8f 0xf6c178876905b1)) (q (w 0xa942c183490afe 0x15fa152c4370776 0xf5c2c1834908de 0x5740a48163054a) (w 0x9dc13d821f026a 0xacc1f08578854b 0xd2420a833f067a 0x5b41cd858305b3))) (q (q (w 0x11940d18599098a 0x1d3c03181030b76 0x86409a84378712 0xa9405180c3016a) (w 0x994001827704f6 0x15442a381050abe 0x157c2a4810504ca 0x151409584ed0ad6)) (q (w 0xc32061c0030256 0x173a095c2f709ae 0x6ac09542658352 0x11ae23584da8257) (w 0x11be18685c70b65 0x1b420b2c165052d 0xdac25744d78946 0x5422484ed86de)))))) (q (q (q (q (q (w 0x64c328808501b2 0x11842ce85c50202 0xa642dd8497093e 0x15428c401580c6) (w 0xbe415887a28893 0x153c28985690162 0x109c0d785208aa3 0x109c2ae456f8162)) (q (w 0x154603185510ade 0x14622b7c1a90b29 0x15542b8c0b1035e 0x16562a481050af3) (w 0x139e09d84e70ce5 0x11840c784970cf1 0x2c403183710206 0x16762a785690a6e))) (q (q (w 0x16742d7c4270b09 0xe0c1a286568b3b 0x89422584ed0702 0x16ec14b81a5034e) (w 0xac4230849709a2 0x14dc03180b10366 0x1c342c045b58a9e 0x15d22e3c2b30c9e)) (q (w 0x171c2bf8581099a 0x6ac111853d01b6 0x125c2dd82970346 0x18c0d9842908c2) (w 0x16d42e3c5550162 0x47c2a481050b3a 0x11122e7c0c30b2a 0x131420b86eb011a)))) (q (q (q (w 0x11940d281a70b32 0x8b40d985970c72 0x2c42b380630692 0x125c0bf8296888b) (w 0x5fe03181b308c2 0x8cc0d2844b09d9 0xa5c14c8381046a 0x404230849709a2)) (q (w 0x14d403180db00ca 0x5fc2a7855b0bc2 0x4142e78595023e 0x5fe2b580c30a92) (w 0x195a11ac0c30ac1 0x114425c82ed095a 0x64c30384830672 0x120e1a2834700c6))) (q (q (w 0x68c0d583c30ac5 0x4dc0b181350906 0x11d420584090126 0x15241a184230842) (w 0xbd427644098492 0x171425685a10702 0x127c14c448388a2 0x102c1d786a08973)) (q (w 0x14622cac2490846 0x109c29045cf8352 0x17c603186d88bcb 0x181e1d787170269) (w 0x106c31b82890269 0x16541ab8309075e 0xdf42f881a30a96 0x152412481050252))))) (q (q (q (q (w 0x4a60bf82350b5e 0x17c22cac5db08e9 0x1d5c08045db8492 0xd9c31b81348c1b) (w 0x8741c0816303c6 0xd0c06284d1043e 0x11d41ff875908c2 0x41437785870202)) (q (w 0x1b1c04b40c58492 0x16841c082f106ce 0x41423a83ff0686 0x118426885810492) (w 0x18c21480c50c1a 0x4a408f85db0356 0x30c2a481050b5e 0x75a04bc23502fe))) (q (q (w 0x9843bd40c582d2 0x4a614c8191092e 0x144a0bfc5ab090d 0xe020ebc1050f4a) (w 0x5fc26d42358b4a 0x1b4422584ed0702 0x6940d382970466 0x14dc241849f0532)) (q (w 0x18c03281d7023e 0x5fe08285670692 0x173c03181050251 0x30c2a4809702fe) (w 0x4a6031812883af 0x19429e836b09ad 0xe042d0823305ae 0x118424b84d1052e)))) (q (q (q (w 0x18c2c1860d0692 0x5fc0eb811f0252 0x25c0618549020a 0x88c10f40978ad6) (w 0x125c0c9829b026e 0x30e23384610902 0x1b6208fc3a50845 0x1540d4817f8226)) (q (w 0x4d41d986ae8327 0x121e027807a83af 0x34406583310c01 0x1340c080788663) (w 0x195439981350e76 0x1bf20c0c2750052 0x2c42ae45a584ea 0x143c038c5bb00e2))) (q (q (w 0x18062a480630226 0xebc16f81a300e1 0x4bc2a480630c02 0x147a038c5a50226) (w 0x1806089855b0f56 0xd243cf85b90a21 0x16e603186010226 0x16e2038c54900e2)) (q (w 0x152413e80710796 0xeac1d7857680e3 0x16e609b813b02da 0x6ac2dc86210329) (w 0x120424b82990346 0x11942338461089a 0x120608980b10366 0x118408080390881))))))))) (q (q (q (q (q (q (q (q (w 0xa6405780ab092e 0x16e608981910b76 0x4bc015848103e2 0x18c12e82750dfa) (w 0xf2c2a480e501d6 0xec17741f184fa 0x40c09f80850882 0x16ac25a81950202)) (q (w 0xe0426d84d108a6 0x1b44221876b08da 0xb5201dc0630226 0x164436884250ed6) (w 0x125c14b822d044a 0x6cc15885bb08c2 0x21603181130162 0x5c426d80390b59))) (q (q (w 0xec3b584730702 0x18c08986d10886 0x2bc11a4039834a 0x44c36880390ed6) (w 0x2142aa403980c6 0x1c40f8827d0a92 0x16e41d7848c8077 0x64c24e86f50a36)) (q (w 0x3ac031825d04f2 0x152407282490a8e 0x5fa038c27d0226 0xc741b2413f80c6) (w 0x10c3a2868f0dd2 0x2c02480790102 0x9f413a813f0346 0x44c2a381e90abe)))) (q (q (q (w 0x4bc12480e50302 0x151c03887390056 0x3942a481130492 0x5c62e7813e80e3) (w 0xec2a485a5048a 0xe425086ce82ff 0x20417885a109b6 0x1941a4800b0092)) (q (w 0x3ac031811309ca 0x27c37440398346 0xc0c182868f055a 0x2c2c580490102) (w 0x4fc0d181ab0072 0x19542af854703d2 0x4bc0ab802b048a 0x152412e81130b4a))) (q (q (w 0x9f40728275041a 0x25c01d807102fe 0x14341b8818e8073 0x6a414c403b8226) (w 0x118424b81130076 0x44c2b785208077 0x40401d874900e3 0x3ae089806301aa)) (q (w 0x144422e837104c9 0x44c01d81b30a6a 0x7fc346403b80c6 0x5bc058826b0aba) (w 0x5fe08981910b76 0x5fc0d487490a41 0x152401d806301d6 0xebc2b983d681d7))))) (q (q (q (q (w 0x125c14c81a30a96 0x354080846100e2 0x1c62a480630226 0x120421182cb0611) (w 0x152c2888521075e 0x120a0c0c1a30352 0x12d429a845d0982 0x16ec24b849f0162)) (q (w 0x3ac03881810532 0x44c2a480630076 0x44c06a81648077 0x1722075c06300e3) (w 0x14d422e829706e2 0x44c21582590066 0x125c3d485108067 0xcc0bf82970352))) (q (q (w 0x88c127825701d6 0x152403181130076 0x8c09c40338072 0x15cc2d340238226) (w 0x44c2a4827704f6 0xe407480230b0a 0x89426b40238066 0x63c14b836d06d2)) (q (w 0xac42dd8461092e 0x18c08980b10366 0x15cc2d8403b8aaa 0xac24085bf0aae) (w 0x8c01d85850e92 0xcc2a480630226 0x10ac1fd82588047 0x1d242ae40338226)))) (q (q (q (w 0xa5c24b84610366 0x95c03880330226 0x18c0118223049e 0x1802011c0390a92) (w 0x118424b81130f16 0xf342f785888067 0x44c2a48085099e 0x44c01981b28077)) (q (w 0x1e3a019c54900c6 0x17842ad81a9002a 0x152401985350a22 0x154c3a440158226) (w 0x133c14c83cd0346 0x156c241812d093e 0x5401d85350bc2 0xe42a480630226))) (q (q (w 0x6c19840158046 0x8e05a8675043e 0x11c34186db07b1 0x62c0c281890a96) (w 0x2c1498263027e 0x1dc42a381e100d6 0x1492019c1130a92 0x4fc0d1854b075e)) (q (w 0x151c019827b0dea 0x157c2a481130ee2 0xe400a82490046 0x157c3b84033812e) (w 0xfe01f85848077 0xec2a3807183d2 0x21608982490046 0x1d2424e857d0afd)))))) (q (q (q (q (q (w 0x25c1248033010a 0x5401c85490226 0x19e4011803a8067 0x3540808461092e) (w 0x152403180970226 0x1ec41fb85208077 0x16c08983f909b6 0xcc2a480630226)) (q (w 0x83a02dc039002a 0x16c11d825903d2 0x54019803b0226 0x5c42a4405b8072) (w 0x4d40158436810b 0x21415280a30432 0x151c0f481e104f6 0x15142a481130046))) (q (q (w 0x25c019803b00b6 0x34200ac0150072 0x109c2b1402b8686 0x121c39440338b16) (w 0x108201cc00b0052 0x1ca4348802d081a 0x1ec00e80b88077 0x75c210405b81a2)) (q (w 0x3ae34880858846 0x61c06882e50d21 0xa403d8081003a 0x4b60d1829880f7) (w 0xd0c068801d00f2 0x44c03d82f10b42 0x44c00586790052 0x4b4040407b809a)))) (q (q (q (w 0x44c0ec806f0052 0x34c00c85dc825b 0x13c0798691019a 0x4d435d83868033) (w 0x82c0f7840f07e6 0x168415583430842 0x4b41788745060e 0xd8406f8551012e)) (q (w 0x40423084d1092e 0x44c2a4806301aa 0x108a066c0e3002a 0x3ce34882ad075a) (w 0x2c014801d0195 0xe6147809d0072 0x4d4096c3af0845 0xe4181803b0d22))) (q (q (w 0x134403d8019019a 0x3540808461092e 0x37c1ae836300c6 0x54089855101c6) (w 0x1ec2b680970a92 0x125c1b1835d012e 0x354080846109a2 0x154407180df00c6)) (q (w 0x662a480150226 0x16ac14c81b30a39 0x168201cc1130942 0x1e4178801d0056) (w 0x16a2015c0290102 0x20403f802d0086 0x11c03980d080f7 0xc1c2d082dd0686))))) (q (q (q (q (w 0x2c03d82f10e8a 0xe426d802b0172 0x62c0c28183013e 0x16a015c04d01fa) (w 0x1a3c348802d0e8a 0x27c1e1402d86f6 0xb407e802b030a 0x1f4211402b809a)) (q (w 0x3f434881850d1e 0x2404d806f0c06 0xae026802b000e 0xbb42d083390205) (w 0xbc423084b50b8a 0xa5c0408497093e 0x44c07e81850192 0xca016c223009a))) (q (q (w 0xd9c1bb846f039a 0x44c0158223005a 0x3f2015c54900c6 0xec147402d8f12) (w 0x16e016804f0077 0x108c019839b0255 0xdec1bb869101e6 0x15b4089805b06ce)) (q (w 0x25c2a880190056 0x6600a85490226 0x15fa015c1130af1 0x169c1df83bb03f2) (w 0x44c075803909d6 0xe6145828900c6 0x3ac01c83bf0b4d 0x1be414582890226)))) (q (q (q (w 0x6401582890516 0xc406940198a92 0x1a4407982a9013e 0x924348812d0057) (w 0xac04f87748063 0x1954124869101e6 0x3141ea402b8062 0x92401d403187b2)) (q (w 0xddc04f80fc8073 0x16e04e80ca8077 0x924348840b0109 0x11d40b1809280e7) (w 0x1f609a807b8846 0x87c0f981630eb1 0x12c07e80c1043a 0x1f409a86550016))) (q (q (w 0x32a025c37f0492 0x2cc09a821f02c2 0x30a025c04b0136 0x37c080800b016a) (w 0x1f608980d501c6 0x15240c985e50a25 0x1e204ec249010b 0x2c0d180290e66)) (q (w 0x13407180df00fa 0x12741e180328053 0x44c014803b030a 0x1342a480630492) (w 0x6c02d4029813a 0x2d432a821f026a 0xce287813e8037 0xae12485490056))))))) (q (q (q (q (q (q (w 0xb8c17080310065 0x1524015837b005a 0x924014801b0b9a 0x13c1bd802c8057) (w 0x6c2e6802b0072 0x12a014c2490052 0x6c2e682890492 0xa4124828b00e6)) (q (w 0x6600a80970032 0x6e089859d0a91 0x6bc24a83390be9 0x14d4288845d01b6) (w 0x16d42e381130ae2 0x5408985490036 0x1004049401b8032 0xd5421184210d5a))) (q (q (w 0xa612481330786 0x197c0f184250ac9 0xb7c1d783a5026a 0x4fc2b181a30052) (w 0x15240898569093a 0x1334303402b8492 0x162c014858f05be 0x12740d18429084e)) (q (w 0x1524042802b0be2 0x24a014c2490226 0x1a0c38a86a502a6 0xae099812f0782) (w 0xefc21c820b0519 0x924015807306f2 0x176c0d1854b0057 0x158a016c1130a92)))) (q (q (q (w 0x12e40d181ab0056 0x14dc03184090906 0xb62a4802d0226 0x135c31b81f50519) (w 0xbcc17a836706d6 0xd0c26885a10702 0x4041ff847508c2 0x44c377853f0b0e)) (q (w 0x18c214802b0356 0xa401685db0346 0x6400d82490046 0x540898549012e) (w 0x44c222854e8033 0xa5c3be86108037 0x44c0588583045a 0x6e2a4801b0aaa))) (q (q (w 0x2ac10f8463088d 0x40408180a3015e 0x1522011c4530b56 0x11da014c1130252) (w 0x19fa015c2f30646 0xc7c191833b0566 0xe0417984ed06e6 0x132426d84fd0b42)) (q (w 0x112c23e802309ba 0x88c11986d1087e 0x69c0d281ab0692 0x8e089806300ca) (w 0x120c2d0802b0701 0xa5c2cd849f0b8a 0x18c03283490046 0x160c01484270226))))) (q (q (q (q (w 0x5400c801b0ac2 0x57c1c940158a92 0x130c043401982d6 0x2640fe401b896a) (w 0xfba011c3ed07de 0x1b92014c3ed0f0a 0x542b5402b8806 0xb618884a4802b)) (q (w 0x52018c10b0a71 0xd5434d40338eba 0x161201cc697083e 0xce2c08033084a) (w 0xee08580db0201 0x12e128824b0bf5 0x158429e80630075 0x15d403685188077))) (q (q (w 0x13601d8467096e 0x11d2027c5ab0075 0xd0c1a4858304aa 0x42c088850c80b7) (w 0x1b6320803a80cb 0x1ac2039c72300ca 0xa1c2a4807309de 0x494039407980b6)) (q (w 0x54143805b00f2 0x139a02dc0330a92 0x15542ba851900b2 0x54139805a80b3) (w 0x100c0ff83ee80f3 0xac09a407d8d86 0x7440e5807d070e 0xfba015c2550d26)))) (q (q (q (w 0xea03ec1ff0416 0x21e1fc80858b46 0x75409a827f00ca 0x1524150818503a2) (w 0x54019802b00f2 0x106402784fc812f 0xf5c1cd85830692 0x4d40e582830316)) (q (w 0x25c11182510496 0xcc2a480150056 0xb7c389807c8057 0x1f6090829f0522) (w 0xcc03e83990099 0xac092812100f2 0x4940438549002a 0x5401581050242))) (q (q (w 0x162015c0790a92 0x152409a81cf0e46 0x13613f81850346 0x18f202cc6890d25) (w 0x1c8c28c81110402 0x5741a18397055e 0x16432c86bb0756 0xac12a8693009a)) (q (w 0xb92026c01504fe 0x132202cc07700ea 0x28c027c33d009e 0xd7c1ad80590196) (w 0xfc41a1830f0d22 0x7fc10486590842 0x13414881310806 0x6141e280330a92)))))) (q (q (q (q (q (w 0xac00a82550d26 0xcbc069404d80f2 0x32a02cc411066e 0x2a03ac0d30c56) (w 0xb9402382ad056a 0x3e404783f106be 0x27c04d80f501f6 0xa41c3839700ea)) (q (w 0xc2c035805904fe 0x73c0b3816902ba 0xa0c0bc83c50d7e 0xa7400a85c304fe) (w 0x1e9a014c0150b86 0x131c03f833f0b26 0x24248815100de 0x7740fe8211000e))) (q (q (w 0x2c4027830f07e2 0xe1c2c183490aaa 0x8e11185490046 0xe5c00483870dbd) (w 0x5c0a882b700de 0xee4183807f0102 0x81c19582a90556 0xd2403940178046)) (q (w 0x5a011c5490b06 0xa8431282910312 0x2c402740178046 0xc3c2c185550692) (w 0xa440ff820b07e2 0x13bc00b81c90a92 0xcc00a80290046 0x5e03c802b009a)))) (q (q (q (w 0xe0c0d6842f0a41 0x113c26883d3079e 0x15fc01d846708c2 0xd0c34b839b0e46) (w 0x484092808700e6 0x540158017020a 0x170200bc0790a92 0x54137826d09fe)) (q (w 0xa82011c0790006 0x33c0da40298b7a 0xe1426d85ab08d2 0x1a5c1a1827100ca) (w 0x4d40e781690e46 0xae137802904da 0x18c032879907f1 0x9b41388135039e))) (q (q (w 0x1e400b802b0052 0x5413780150a92 0x1e400b8003002e 0xae2d78560802f) (w 0xc150403380b6 0x8c01940038482 0x49427785e88047 0x86c01c84e08077)) (q (w 0x76c0b4815d0d16 0x9c401d806504de 0x8c03c80030482 0xe00a80170066) (w 0x5621484270b1d 0x1b8200bc3710619 0x14a2011c21d0cea 0x24a019c113021e))))) (q (q (q (q (w 0xe60a483ab0eb2 0xee087810b0a45 0x11e28282f70c81 0x36c321404d8afe) (w 0x14b4293806305ee 0x14c4026804f8a46 0x24a026c18d0006 0xf6c21981630762)) (q (w 0x744140827307b2 0x164178806c80b3 0x74415081270bf2 0x6340018531009a) (w 0xa14140813504e6 0xcd41598576809b 0xc0278063008e 0x1ec01c8343031a))) (q (q (w 0x1d7c13982810d62 0xc01d85fd009a 0xe62b58287031a 0x149a026c5050a65) (w 0x16ac02684270a0a 0x1660c6800309b6 0x1341b885050a45 0x150a02dc18d0006)) (q (w 0x109c29b406b86e2 0x1b61c0858506e2 0x14fa000c001062d 0x11c037c58b06e2) (w 0xe12023c381009e 0xd2c299404f8e46 0x1ae035859080e7 0xb4a03ac0630201)))) (q (q (q (w 0xaac19480090122 0xea41ac80b7065a 0x197c33a8677083e 0x1de0ff820b043a) (w 0xc1c286a3008d 0x5c2964047831a 0x5e039834b0a46 0xab41b8840104d1)) (q (w 0x1a0c17883030706 0xc039801707b2 0x11c1a18677031a 0x63400182a1024e) (w 0x62c0c28283010a 0x6340018077026a 0x15a41b88536808f 0x2dc04a83f1002a))) (q (q (w 0x63400185310702 0x82c10e8675010a 0x1b200ac27f03fe 0x63400180590a62) (w 0x5409a828300b3 0x16200ac5e9008e 0x8e412184f90a12 0x142401d4015802a)) (q (w 0x560c68003002a 0x11e0e781230e09 0xd64167860905d5 0xcbc1f580f706ca) (w 0x57438d841f0e0a 0x28c10f821d02c6 0xc03a810301aa 0x18c138823f031a)))))))) (q (q (q (q (q (q (q (w 0x11c02784db0b56 0xb441b24059802a 0x40a036c723096e 0x28c1f5806d08ce) (w 0x87c10d80f701e2 0x1c6c0b481630e0a 0x8fc02c83430cee 0x54023806304e2)) (q (w 0x73c09182a0808f 0x5411f804f00b3 0x63400180470a62 0x4dc1308194808f) (w 0x4040518763043e 0x136c22985ab0206 0x9c40c68003008e 0x11e00a823f00c6))) (q (q (w 0xbdc178849900dd 0x87a027c381070a 0x7a405187510406 0x122403185470206) (w 0x136c2d5807501aa 0x11c148823f009e 0x13e00a812f0262 0x5c031846b043d)) (q (w 0x13c3928163075e 0x11c11f818d0006 0x28c16c4017802a 0x58c1d3821f0d16) (w 0x1bc11f86850736 0xfe42328599098a 0xbdc035805b05e2 0x11c1488381070a)))) (q (q (q (w 0x14c400a812f0262 0x5e0c68003002e 0x151c0f485050a5d 0x354026823f084a) (w 0x5c26d85ab00ea 0x4bc09880470522 0x5e0c68003002a 0x11e088810f0a15)) (q (w 0x8fc00b803b00b2 0x15ac0c68003002a 0x18dc2e540158072 0xecc1ac401787fe) (w 0xe63ac84750da6 0x189a01dc2b30669 0x18c01d404d803a 0x13e3b483348077))) (q (q (w 0xa5400a405980c6 0x18c17b87ac802b 0x1ae1d382de80b7 0x194a036c12f03a2) (w 0xe1c01c406f824a 0x1ce1a6852a8073 0xfa03bc4290a25 0x189409a407984e6)) (q (w 0x5600a854880f7 0xd242c684290acd 0x1fe0df82a080fb 0x18b2042c1410081) (w 0x79c0bd4087885a 0xc60898030811f 0x212049c1130ad5 0xc5401640858386))))) (q (q (q (q (w 0x2560bb826a805b 0x1a7a04bc1090a79 0x94403f4099875e 0x26e1d586fe80ff) (w 0x1b52035c12f00d5 0x294281409d829e 0x2ae22a849a813f 0x1d1a057c39b0d69)) (q (w 0xf242a4401d803a 0x4d413781ee8173 0x175c1a040c183fe 0x31600f81548187) (w 0x3f2064c0570205 0x1442cb40498092 0x16cc05580bc8197 0x19c40c3863a8157))) (q (q (w 0x7ec17e8662819b 0xe041cf80870646 0x171420c8417070a 0x2ac24d849f0b32) (w 0x21e0d582370b66 0x2ae1fe848b03bd 0x2460f3809104d5 0x1a2c0a686870995)) (q (w 0x8740c18634819f 0x3460f486270c52 0x2e2069c23b0439 0xef205cc05100c6) (w 0x62404040df81b6 0x5041da4081830a 0xe42078c24701d7 0xe4a013c027057e)))) (q (q (q (w 0x3ce161869d0e3e 0xada07ac3a707b5 0xc1ac40218042 0x674062819a81ef) (w 0x3e61cd86e6818b 0x67c1ca82bf0041 0x861d3814501ea 0x40408180ad0e6d)) (q (w 0x3d61c38644815b 0x3ee1a28347095d 0xc4c01b800f0965 0x130c00d833b0546) (w 0xacc1c284d1096a 0xbfc1808470801f 0xde0bb80ce8037 0x33e115810d0d81))) (q (q (w 0x175207ec3e10679 0x30c0d940a5814a 0x7a403c40c38162 0x17b4131801c80f3) (w 0xcc39f82a0803b 0xea023c105008e 0x15242ba852b0e3a 0x85c05a8047003a)) (q (w 0x8640f486ab0bda 0x1d2200ec5ed004a 0x1d4c2b54025825e 0x10d2023c10308c2) (w 0x112402340b58ec2 0x1d840d181d3016a 0xefc18183dc808f 0xb2c063861b005e)))))) (q (q (q (q (q (w 0x11c2a4402f82da 0x26420f802f0386 0x7840128135075e 0x7400282190146) (w 0x1a4405b4025842e 0x7a4012803e805f 0x740bb81a0804b 0xf417240478432)) (q (w 0xccc21980470086 0x108c20f830b005e 0x79c0f481690382 0x85c3a48025000a) (w 0x3c42a48071003a 0x962a480710e92 0x14017c003016d 0x79c00e8025031a))) (q (q (w 0x10d40708048803b 0x17da012c1050062 0x86c137801504da 0xed201ec6f300f2) (w 0x4d40df8141047e 0x34a021c2850502 0x10c015404783c6 0xbb200ac015007a)) (q (w 0x2a419f403d85f6 0x7410f40438696 0x7e00f804c803b 0x23a024c22d0571) (w 0xe8c258404d81ce 0xf4c190836f068e 0x12ec17b830d070a 0x9f429e84eb09b6)))) (q (q (q (w 0x15fc209875b007e 0xd0c35c871c80e3 0x74c1ed4079875e 0xe1417882f90a32) (w 0x1c41d784db00f2 0xfa038c13502ae 0x1c203cc75b04f6 0x1d6c01f807904ee)) (q (w 0xb9c016833a80e3 0x13b4256805d00c2 0xd241c2838105e6 0x14f424b84610ca2) (w 0x1d6c01f827d0532 0x1c42c184db0992 0x1c72016c4a70b02 0xe142ba83430d76))) (q (q (w 0x118425b84d10ce6 0x86a02ec1b308ce 0x24026401d803a 0x9401d852a809b) (w 0x134050800b0006 0x107c1a1832f0666 0x58c2a485750846 0x740a081490e86)) (q (w 0x4d413e8273048e 0x1d6c01f827704f6 0x14ac0398058803b 0xe24001874f0062) (w 0x9ec09a827d04e6 0x160c3ad803f04ee 0x960028549003a 0x125c2cd84c301f9))))) (q (q (q (q (w 0x454051829700e6 0x51c295821f046e 0x15ac012800b0caa 0x9dc13d813504e6) (w 0x742c1827d0a7a 0xfc3ad804d0b02 0x125c2308504804b 0x9142958115052e)) (q (w 0x15ac2a480250446 0x9dc13d813504e6 0x1d6c01f827d0a7a 0x2e4027852a804b) (w 0x68c1da82450032 0x504018802d0692 0xe2400e8583004a 0x4d4139856b04fa))) (q (q (w 0x1d6c01f827704f6 0xf9438e833c8033 0x130c05d84310152 0x15541158297092e) (w 0x9f429e81150032 0xfc139856b0b02 0xf8c16d401d8eb6 0x9f429e81090b36)) (q (w 0x160400c8555045a 0x1d6c01f82730ad6 0x15f428c40258b06 0x18f417b82f90afe) (w 0x1c642ba80b10566 0x9dc13d81350712 0x7429580190aaa 0x9f429e811b004a)))) (q (q (q (w 0x1d6c01f82730ad6 0x9600e852b0006 0x13b425782ff0705 0x127c23085c5015a) (w 0xd441a78297092e 0xbe402e402d845a 0x15ac28c802d0b06 0x9dc13d813504e6)) (q (w 0xfc3ad827d0a7a 0xb601280190aaa 0x15fc0d882fd01f5 0x89402e82f10116) (w 0x16ec2308497052e 0x9cc2b580b10366 0x1d6c13b827b026a 0x9400c8555007e))) (q (q (w 0x4d40e080250f22 0x1d6c01f827704f6 0x1c7c35c4019805a 0xfc13b827b026a) (w 0x941a1801d0a56 0x1e4400c80510eb6 0x14ac04b8003004a 0x9f4139856b003a)) (q (w 0xba00cc03f0eb6 0x8741c3831b029a 0x1c4427486190e82 0x7600c820b040a) (w 0x342012c0730679 0x240028019005e 0x1d2016c2670a9a 0x42414b849708c2))))))) (q (q (q (q (q (w 0xbc379856a805f 0x14f400587410446 0x152407280e901ce 0x64016862901aa) (w 0x8740488770805b 0xbe13380190e82 0x52c37d867d0331 0x3a4073800b003e)) (q (w 0x7400c8267005e 0xc3c012401f805a 0x125c1fa84c30c32 0x43403982970b36) (w 0x9142b585830a56 0x4d4111823f048e 0x18a40518173006e 0x64016801f01a2))) (q (q (w 0x141c19e401d803a 0x96053810d003f 0xfd41ff859b0b05 0x64012830f07e2) (w 0xb600e810d0056 0xbe111852b0ad6 0xe1c31b83a90bbd 0x17ac1ff823d0be6)) (q (w 0x5401783430a62 0xbe00e802b0032 0x1d642f584d9070d 0x740158019006f) (w 0x8dc016402f805e 0x15ac2c1852b0a62 0x15aa016c02f002a 0x92401b402f802a)))) (q (q (q (w 0xb400e802b0032 0xee3a58002806f 0x68201fc387005a 0x1040ba81a30196) (w 0x88405180b30016 0x24c001814d09f6 0x91411d856b026a 0xe1c01f82230482)) (q (w 0x6f41ed403f805a 0x15fc1cd8085026a 0x1cac20a802305e2 0x134427a8223070a) (w 0xfbc1fa84c30a0e 0xc01b85830692 0x101c00a856b005a 0x740158019007e))) (q (q (w 0xacc27d8574803b 0x7419e833b0146 0x160c01680030692 0xfc1f9830f006e) (w 0x54049401d8032 0xa1c29e401d803a 0xac049810b0047 0x944083852a805b)) (q (w 0x9bc136853d026a 0x146201bc02d04e2 0x14f409a81cf0232 0x9bc13880370542) (w 0x24c016810504da 0x860e18020806f 0x198201fc353010d 0xd0c378404d806e))))) (q (q (w 0x152404e8518809f 0x47c2bf81ab036e 0xd841f940598346 0x160c0278059070e) (w 0xa6414b8223045a 0x134230849709a2 0x15ac2c2853d0aaa 0x35401b801d0032)) (w 0x3a4073800b01ca 0x4f8056 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(1,1425561),(7,4206321567951277522967),(10,1581239),(11,9335174031209676677288),(12,242),(13,213310893596689),(14,1499314),(15,3246996287880211726358),(16,1085494518957334697),(17,16980123676),(18,396361851547877401),(19,127558852821201),(20,869297544232173721),(21,2064570),(22,1523745),(23,1499200),(24,12886179873),(25,12886147105),(27,33),(28,76473745663675168294510744),(29,1040432681274720409),(30,1504264402646474766),(31,299615948062177963931875876886),(32,96768768655499),(33,188021186420761),(35,1094475326912929942),(36,544971292730982426),(37,139101174440089),(38,19193585690),(39,138551351459995),(45,508955139558866966),(47,102816619585650),(50,10470162465),(53,1135039612752101545),(54,1135039612752240809),(55,869295894494912657),(59,102264246001680),(61,869291496649851040),(62,136355683713113),(63,869290946692645017),(64,936843840987472008),(68,34456525915544701768908806),(69,1121528812326486185),(73,1572897),(74,842270998598467723),(77,9187577554022981533865),(78,1040428282691068039),(79,1288059733152104473),(82,34154552728568326877610009),(85,307044495029234019142147137554),(87,1049400842832773152),(96,869294795654496402),(97,369333656042602510),(98,8486322025807343861928),(100,157232310435857),(102,1121528813870252205),(103,292764215704494094),(104,1094477526070411414),(110,34457485285851971472023562),(111,2176968032516785307677),(117,828762948562706601),(119,1292624905967648790),(121,9150666051479267565734),(122,1121529913314599093),(123,119311240331438),(124,1657452763560812561),(139,85772108693537),(161,792729753027199111),(172,1179663),(216,1842034374364004401),(217,157233854021646),(220,106114953126063),(256,1490967),(272,824256600088977543),(294,1121529912375124149),(301,74960485203602560897114264),(344,4899209238),(352,127558852821209),(367,1135039612819210412),(372,98967321952302),(390,193521630543904),(406,1121530462466408600),(442,139104530301141),(474,828762948562706598),(475,9335169526511208620205),(488,157239759790112),(514,1135044011469701289),(515,1139544311555612853),(536,292764215704551449),(541,213856219643910),(542,837765749099577482),(547,222652312666118),(550,3449143),(551,3481969),(552,3514655),(555,3514649),(556,3547417),(557,292760367212527638),(559,193522167414816),(560,3383583),(570,1139547611231617208),(573,3350823),(575,1116992773347090489),(578,1544801200426909752),(583,157786093256736),(585,3547447),(586,5905793041),(592,3547457),(593,222656742391880),(596,9298276039463032750258),(597,220457719136328),(602,3383631),(606,3187027),(609,3383639),(610,3449175),(611,3514711),(625,396361849333039129),(630,224306613780509),(632,842269349196734606),(633,136902151184556),(635,4464634533977927385120),(637,1040432131183337622),(640,132505379938449),(641,157233317150742),(642,157233317150745),(650,1734183115005916004366),(669,1035930179346415643),(672,35365286342613526883942406),(678,842270998531358858),(714,9335174031209743712409),(716,3449209),(717,4464634531777360625696),(719,4464634531778367258656),(725,3547423),(731,1094477525801844870),(733,292760366205812750),(738,3514721),(744,1040432131049119914),(745,3383607),(748,396355252263272470),(751,16980353224),(753,2892119),(755,869293696008708268),(757,1139547611231699122),(761,1139547611231748312),(765,139101174399144),(767,1044962120432017583),(770,842269899086766219),(773,102266796662930),(775,13872496542762075086873),(776,2398328961401299927062),(777,11745468558),(778,4206235996809310306322),(779,1693481561116835896),(782,1116998273120706712),(783,1139544862251253964),(791,193520220766233),(792,136905573990569),(793,396361849333039126),(795,139104597278893),(798,396360752371597334),(799,710650428004830577800832614425),(800,157785824821280),(801,396360749821411342),(802,1121529913046163637),(803,1288061931168702486),(810,100616656593031),(816,157233854021658),(819,1121523315976634537),(820,1121530463808970968),(821,1139547611231781084),(822,4464634540574997348384),(823,170428060852274),(825,183625354706958),(841,1121502421899804825),(842,15906316456),(846,127008760971407),(850,1139547611231781064),(851,1121529911972421813),(852,76473745663681218024734920),(856,16980123816),(859,193522167316512),(862,1121530463137489065),(864,2066283061724913541134),(866,1121523315305357481),(875,69822329064270008021229734),(878,1040432681274704047),(881,175934745804832),(882,1121530463808970936),(885,188022394601527),(886,106114214731921),(887,1080966175620202523),(888,1585335794216992797),(895,1121530463204679852),(898,1121502421899878560),(899,792729753027223687),(900,96217066512527),(903,132503232192687),(910,1245273),(913,1179729),(915,1022416083205062823),(917,193521630511136),(922,837766299459616934),(933,1040432681274720431),(935,1040455771018829958),(938,824254950418882710),(940,1139547611231748280),(946,170428060852262),(947,9298280541963484004524),(948,1884231),(950,98967926202513),(951,224308761436232),(956,96768768655375),(963,73753441132027985081565363),(968,2031705),(969,157233854021649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2082397,get4 s2082397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2082397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xe3409e805b0741 0x12fc18b808d042a 0x128c255847b09be 0xe041b7831f09da) (w 0xeac3b440598576 0xd0c1268423026a 0x119426286eb0682 0x6405880d5009a)) (q (w 0x15fc1a1872a80bb 0xe1c09a806d0d8a 0x17418783f30d4e 0x1184268803704de) (w 0x6406a802b009a 0x1c74378405d809e 0x17413784f280c3 0x1bc2027c02b009e))) (q (q (w 0x161429e804f0f22 0xdc026846109a2 0x13601580e501aa 0x19bc20b80110a81) (w 0x2a008c0350eca 0x13e015854d013a 0x1554058803708b5 0x1d9c2c1405d803a)) (q (w 0x4ec14b8575045a 0x18c2308515092e 0x9ac0b781830a06 0x2c4026802b006e) (w 0x15fc0d1801d0aaa 0x1762b5805d0356 0x1b623084d10de1 0x1b41a186c50f21)))) (q (q (q (w 0x145409d857500db 0x4d403180b10206 0x14f4137826d02de 0xdc02e827104d6) (w 0x742aa804d0056 0xe9407a405d8b0a 0x160c20282df026a 0x125c2bf8297045a)) (q (w 0x16ec23081a3036e 0x18e01580190206 0x125c04484610cc1 0x160c11682970c22) (w 0x641ef81f50c8a 0x18a038c0b104ba 0x60c01b80b100ae 0x742aa804d04d6))) (q (q (w 0x4f2031c56b0056 0x184410a84790452 0xd406b8089088e 0x125c23085d30cc2) (w 0x340d185bb0532 0x14f418d800b009e 0x7d4105827507e2 0x2c412e803707be)) (q (w 0x1554026826b02ee 0x1742a4802b003a 0xe2c03185190ad6 0x6c43b7404f8032) (w 0x15fc158830d044a 0x125c268806b052e 0x14408185bb08c2 0x4d40a281c1033e))))) (q (q (q (q (w 0x60c0588037009e 0x742aa804d04d6 0x15ac02e85490056 0x13e2c280630a32) (w 0x2c03381c10285 0x5dc00c83f30636 0x160a033c02b04d6 0x191429e80d90092)) (q (w 0x19c09a827500e2 0xfcc18d800b001a 0x18c28c804f070e 0x60c01b80190ad6) (w 0x1554026826b02ee 0x1742a4802b003a 0x1c140928060801b 0x179c01b80190952))) (q (q (w 0xacc02b80c28093 0x130c2688048809f 0xacc02783410a32 0xe1c2ba83f3061e) (w 0x14f405880370032 0x9b42c2813504e2 0x1554026826b0306 0x1742a4802b003a)) (q (w 0x1b40814049801a 0x1240a2819f00a2 0x9b429e81350bce 0x9ac0c1800d04e2) (w 0x2c42c2805d0a92 0x15540158037009a 0x20c055400d803a 0x2f410881f7064e)))) (q (q (q (w 0xd3405482310c1e 0x13d4264849308b2 0x8b400f40498986 0x18dc04d401f8692) (w 0x17ac1ff8017070e 0x185200bc00d0032 0x84402182bd0106 0x124c26180bf017a)) (q (w 0xc7c27e84f508b2 0x167c27b841705ae 0x160c1f8823107ea 0x2a401b801907be) (w 0xc3c1a5801d0aaa 0x9542ca80168087 0x19ba026c00d0032 0x1324024825f0926))) (q (q (w 0xf7c02186eb09c6 0x3421580370032 0x126209801d0aaa 0x34024804b0a55) (w 0x94c358404b8446 0x160c1a4804a809f 0xcb2025c00d009e 0x641ff8017009a)) (q (w 0x16c2a4404d801a 0x1ac40e881bf0afe 0x13e05883490542 0x160a024c2310091) (w 0x1554025804d009e 0x13e0068037003a 0x14641c680550279 0x49423c8215082a)))))) (q (q (q (q (q (w 0x14ac223808907ea 0x4c113822f07e2 0x35c008830f0086 0x191c375833f01b2) (w 0x130c2cc86610366 0x134426985ab0926 0x160c1a4838109b6 0xdf429e804b009a)) (q (w 0xdc00c83df06ce 0x1554058804f001a 0x402c4011803a 0x6c25e841702b6) (w 0xcfc1c0838506d6 0x131426884150dd6 0x11942308599089a 0x48428c853d0f26))) (q (q (w 0x2c400c83df024a 0x1242aa40018692 0x5c2c18349003a 0x10ec00d40138022) (w 0xe041c2805306d6 0x130c2d584d10366 0xcf406c80d70992 0x200dc0b10c66)) (q (w 0x6c18783f107ea 0x49409085190a7a 0x641a480130a56 0x742aa804f006e) (w 0x600880170b06 0x7a008c34d0049 0x15540588037061e 0x4e000856b003a)))) (q (q (q (w 0xfc41fa83490b35 0xdc00c822d0026 0x742aa80010ad6 0x1b94395857e8027) (w 0x128426882970446 0x2c419e84c90986 0x1a9200bc01907fe 0x17cc31883a90d2a)) (q (w 0xc3c00b834308ea 0x17ac1ff83f1070e 0x15542b580130b06 0x3401b801d0032) (w 0x3a404a40018002 0x4e0d18778801b 0x1a200bc61300f5 0x19aa003c0070012))) (q (q (w 0x1c9c36b40098316 0x200dc12f070e 0x794000401d83fe 0x96159833a803f) (w 0x1562021c2f707a5 0xa32024c54f0852 0x81409a825306fa 0x127c2e283808097)) (q (w 0x13611186e30686 0x13e0828081022d 0x12c1458285009a 0xd9c1ab82c50596) (w 0x1714317404b8bbe 0x14ac2b58297093e 0xb1c1118367009e 0x4d4142828b059a))))) (q (q (q (q (w 0x177c10283ff0c62 0x13600c804b0be6 0x6400083870f0d 0xea40268249009f) (w 0x8141ff804b0be6 0x11d2025c0190bbe 0x177c02587590592 0x22a025c02b0032)) (q (w 0x1bfc2b5404d8386 0x13c2aa83ab0862 0x2400e813507fe 0xb400c802b0096) (w 0xe2027c00103ba 0x14ac02782470d7a 0x2400e813507fe 0xe600c802b0096))) (q (q (w 0x1aa43ac80af0afd 0xe41ab835504ae 0x4d43188343005a 0xeec1ff8009003a) (w 0x12c00c802b0cd6 0x1cac2f180248013 0xe60e180ea804b 0x62025c1dd0001)) (q (w 0x1c1c2db401f803e 0x400c801f026a 0xcfa027c60509e2 0x9a029c2b30692) (w 0x1872013c0cd074a 0x540be800b0166 0x1b740f1870e80ab 0xd2c02d40598e96)))) (q (q (q (w 0x147a019c5290066 0x4dc34e405d80ae 0x3dc2498613042a 0xeac1d484c9026a) (w 0x7741a182c10dd6 0x18442b540618162 0x2c40ee826f0126 0x409a81e90aaa)) (q (w 0x10843338223003e 0xfb4187831900c2 0x240f4801f0aaa 0x30401940618002) (w 0xc295810f014a 0x155405881dd0a92 0x9bc2b540338002 0x33c028861280c7))) (q (q (w 0x15540ee852b00c6 0x4d4013857f0066 0x7b40f4801f0cce 0x6ca031c0090002) (w 0x2c4028869d01de 0x414014809280cf 0x184c34e819700ce 0x9c2bf803300c6)) (q (w 0x7b40ee8667026a 0x240f4801f0aaa 0x106c16040278002 0x6ca013c061004e) (w 0x184c13780510126 0x14ac087809e8053 0x4d401485490006 0xcfc157839702be))))))) (q (q (q (q (q (q (w 0x19bc2488451098e 0x77400f85550162 0x7a420f82230002 0x401383e90012) (w 0x113c02140338686 0xa40cd84670346 0x16a014c57f02e6 0x1524001852b021e)) (q (w 0x15542bf80b10052 0xe3c1d583a5026a 0x7c1a180330736 0x4013800903d2) (w 0xc9407680dc8067 0x3fc3758381006a 0x43c1a586c1017a 0x115c22884c70b8a))) (q (q (w 0x19bc00184910a56 0x4d42aa80b10052 0x18c4111839b071e 0xcc2108669083a) (w 0x9740ee801f07be 0x9c1f4800903d2 0x1c1404940278002 0x16ac1e84029820a)) (q (w 0x1cac2a484db033e 0x66a019c0b100b6 0xd2c295800304c6 0x58c2bf80290066) (w 0x240008169075e 0x140c02685488067 0x18f417882f70afe 0xd619f84c90b56)))) (q (q (q (w 0xa429581bf0005 0x108a014c093021e 0xd2c29582570066 0x2c401480350686) (w 0x7a401387690aaa 0x312014c0010012 0x4d40018173030a 0x7a4014834b0a56)) (q (w 0x9c0008009003e 0x140c02882e88067 0xcfc26485ab0366 0x1da42aa80b10066) (w 0x240f48027003e 0x1a4a013c0290002 0x43c29580030372 0x7c01381050126))) (q (q (w 0x71434940278012 0xce12280388053 0xd617c848f0191 0x160201cc1e30b01) (w 0xfa42c0404387da 0x16e1f38580809b 0x1602030c1ed0b01 0xdd42c0406383d6)) (q (w 0x1a6203858080cf 0x1602035c3df00f9 0xf7c00c406d81a2 0x1261ef80488033) (w 0x160202cc0590b01 0x9c2c04047808e 0x14141a58640804f 0x1ce187804280e3))))) (q (q (q (q (w 0x1d62c183490cd9 0x203cc07f0bf5 0x4c081407b8c16 0x4e25085ab0536) (w 0x84203ec50107b1 0x190a025c44d0096 0x1fe2bd853b0692 0x12d426886b70b05)) (q (w 0x1fe339807e8103 0xacc06d800f0bb1 0x145c289850d0692 0x20403f805700ba) (w 0x1da007c72300ca 0x146a02ec07f00ae 0xba041c6ef092a 0x124042c5ff01f2))) (q (q (w 0x15c01e81b3055e 0x16ac227808300ee 0x1ac1c284db09aa 0x204032872300ba) (w 0x126391800300ca 0x6cc15780850aa9 0x2042d5844f007a 0x15fc26d84d500ae)) (q (w 0xc1a483850a32 0x1943918049001e 0x88c30b400f8b06 0x642aa80590bfe) (w 0x6cc03f82ed055e 0x134425a84db0b56 0xd241c284d30b32 0x3c001806502b2)))) (q (q (q (w 0x3e00487230b06 0xd2014c1250051 0x4c400d40358222 0xf608780708037) (w 0x9a024c2710055 0x53400940578032 0x12e02584d280bb 0x1902032c3f500e5)) (q (w 0xbc431f406b8692 0x5740b4839680e3 0xdc4024853c80e7 0x1e400140498856) (w 0x1242c282810242 0x124358858480ef 0x944037800e80f3 0x1614139807700f2))) (q (q (w 0xd428c40498092 0xd242c180030052 0x12400a85550162 0x71437680168053) (w 0xc01a8519024a 0x136c2d581b300a2 0x2c401b80290702 0x5e02480150aaa)) (q (w 0x13d422f842d0c1d 0x84424885d30b8a 0xdc13980a90b0a 0x155400b852b0462) (w 0x1c7400081dd002a 0x15c2c14029802e 0x37c01140298052 0x8c4000802b03ba)))))) (q (q (q (q (q (w 0xa42b080570b06 0x14ac00a8555006e 0x96c02c4017802e 0x8e02f8039002a) (w 0x152428280710079 0x1522011c71d0046 0x1cac01f84db00ba 0x8dc38e80230afe)) (q (w 0x1212011c0a70002 0x15d4021805307ea 0x441878023070e 0x15ac38e8237014e) (w 0x4600a80190b06 0x46008811d005d 0x405481dd0c21 0x46008847f0aaa))) (q (q (w 0x4600880170ad5 0x4200ac76d009d 0x4602b852b006e 0x4e00981370425) (w 0x4a011c0330021 0x6c01040138926 0x71c03e401b8386 0x15403184fa8043)) (q (w 0xed42e8809d0016 0x53409a81bb0082 0x19c01040298032 0x4400180190782) (w 0x12c3954021826a 0xd242aa80b1045a 0xac01085830afe 0x4400780030052)))) (q (q (q (w 0x2400e856b0062 0x5140e08734803b 0x860088003025e 0x3e008800f003a) (w 0x7600782890055 0x7409a828b0055 0x1c03d401d801e 0xac1be8438800f)) (q (w 0x1cc15b82a7078e 0x1d3c01d86dd009a 0x6412286550046 0xa60088003025e) (w 0xd94153805b0c3d 0x140718045056e 0xdf4003843d0342 0x3c01080290032))) (q (q (w 0x1cd4039801b01e6 0x440018145025e 0x16004802b003a 0x15fc01183b70269) (w 0xacc034863d05ee 0x160c2ba802b0692 0xe1c00880030032 0x940328074800f)) (q (w 0xedc2bf82f7073a 0x15d401581350692 0x28c3aa80470b06 0x440018019000e) (w 0x1e0498005070e 0x2c400984c900a5 0x160c2ba8555045a 0x1400880030ad6))))) (q (q (w 0x16004802d000e 0x2c05980e700d9 0x6402f800d0442 0x322003c0110006) (w 0x160c28c82f900d6 0x2438480148013 0x18400f80110006 0x80400280190002)) (w 0x640138005000e 0x170126 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h53 h59 h61 h94 h95 h109 h111 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u39 := (R (R (R Z4109 u53 53) u103 103) u117 117)
  have u43 := (R (R (R Z4119 u53 53) u107 107) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have good : Claims4 f s2082397 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1322 82),Z2994,(R u1 Z9 1)⟩,⟨Z405,(R u94 Z1539 94),Z3540,Z405⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u48 Z2029 48),Z3868,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u82 Z1103 82),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R (R Z4159 u53 53) u117 117),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1393 u95 95) u123 123),(R (R Z3120 u123 123) u128 128),(R u65 Z127 65)⟩,⟨(R Z510 u66 66),(R (R Z1657 u95 95) u128 128),Z3619,(R Z510 u66 66)⟩,⟨Z815,(R u34 Z2128 34),Z3917,Z815⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2670 u50 50),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1426,Z3321,(R u65 Z232 65)⟩,⟨Z595,(R u98 Z1827 98),Z3706,Z595⟩,⟨Z948,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3958,Z948⟩,⟨Z1214,Z2794,Z1214,Z1214⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u61 Z1467 61),Z3460,(R u39 (R u15 Z318 15) 39)⟩,⟨Z652,(R u98 Z1944 98),Z3816,Z652⟩,⟨(R u82 Z999 82),(R u111 (R u109 Z2315 109) 111),(R (R Z4060 u53 53) u117 117),(R u82 Z999 82)⟩,⟨Z1262,(R u61 Z2918 61),Z1262,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u94 (R u82 Z1331 82) 94),Z3003,(R u65 Z28 65)⟩,⟨(R u1 Z423 1),(R u94 Z1545 94),Z3560,(R u1 Z423 1)⟩,⟨(R u15 Z780 15),(R (R Z2059 u103 103) u112 112),Z3881,(R u15 Z780 15)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4163,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨Z172,Z1399,(R u63 (R u61 Z3137 61) 63),Z172⟩,⟨(R u43 Z522 43),(R u98 Z1736 98),Z3635,(R u43 Z522 43)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z2145 98),Z3925,(R (R Z827 u79 79) u112 112)⟩,⟨Z1190,Z2681,Z1190,Z1190⟩⟩,⟨⟨Z275,Z1430,Z3327,Z275⟩,⟨Z605,(R u98 Z1839 98),Z3724,Z605⟩,⟨Z952,(R u48 (R u43 Z2229 43) 48),(R (R Z4029 u53 53) u117 117),Z952⟩,⟨Z1222,(R (R Z2804 u114 114) u117 117),Z1222,Z1222⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1490,Z3465,(R (R Z348 u79 79) u103 103)⟩,⟨(R u109 Z664 109),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3831,(R u109 Z664 109)⟩,⟨(R u82 Z1009 82),(R u48 Z2341 48),Z4064,(R u82 Z1009 82)⟩,⟨Z1274,Z2947,Z1274,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1364 u31 31) u59 59),(R Z3017 u114 114),(R u1 Z100 1)⟩,⟨(R u65 Z443 65),(R u94 Z1551 94),Z3578,(R u65 Z443 65)⟩,⟨(R u48 (R u15 Z786 15) 48),(R u43 Z2067 43),Z3901,(R u48 (R u15 Z786 15) 48)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2641 u119 119) u123 123),Z4167,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z190 u66 66),Z1404,(R (R Z3203 u30 30) u64 64),(R Z190 u66 66)⟩,⟨(R u43 (R u15 Z531 15) 43),(R u43 (R u39 Z1751 39) 43),Z3661,(R u43 (R u15 Z531 15) 43)⟩,⟨(R u82 Z907 82),(R u98 Z2158 98),Z3938,(R u82 Z907 82)⟩,⟨Z1197,Z2692,Z1197,Z1197⟩⟩,⟨⟨Z300,Z1437,Z3337,Z300⟩,⟨Z616,(R (R (R Z1877 u33 33) u45 45) u53 53),Z3758,Z616⟩,⟨(R Z964 u81 81),(R u48 Z2240 48),Z4035,(R Z964 u81 81)⟩,⟨Z1226,(R (R Z2883 u55 55) u64 64),Z1226,Z1226⟩⟩,⟨⟨Z363,(R u94 Z1529 94),Z3493,Z363⟩,⟨(R u94 Z700 94),Z2011,Z3849,(R u94 Z700 94)⟩,⟨(R (R Z1048 u17 17) u53 53),(R u48 Z2345 48),Z4077,(R (R Z1048 u17 17) u53 53)⟩,⟨(R Z1285 u81 81),(R (R Z2961 u123 123) u125 125),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1381,(R (R Z3096 u59 59) u64 64),(R u65 Z116 65)⟩,⟨(R u65 Z452 65),(R (R (R Z1630 u30 30) u31 31) u64 64),Z3615,(R u65 Z452 65)⟩,⟨(R u48 Z792 48),(R u109 Z2096 109),(R (R Z3913 u53 53) u117 117),(R u48 Z792 48)⟩,⟨(R Z1176 u95 95),(R (R Z2646 u119 119) u123 123),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z211 1),Z1421,(R (R Z3224 u125 125) u128 128),(R u1 Z211 1)⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 Z1800 34),Z3686,(R (R Z564 u79 79) u107 107)⟩,⟨Z934,(R u43 Z2179 43),Z3946,Z934⟩,⟨Z1210,(R Z2699 u114 114),Z1210,Z1210⟩⟩,⟨⟨(R u39 Z310 39),Z1442,Z3439,(R u39 Z310 39)⟩,⟨(R u15 Z620 15),(R u34 Z1917 34),Z3763,(R u15 Z620 15)⟩,⟨(R u18 Z981 18),(R (R Z2271 u107 107) u112 112),Z4047,(R u18 Z981 18)⟩,⟨Z1230,(R (R Z2909 u119 119) u128 128),Z1230,Z1230⟩⟩,⟨⟨Z400,(R u94 Z1534 94),Z3505,Z400⟩,⟨(R u94 Z714 94),(R u48 (R u39 Z2020 39) 48),Z3861,(R u94 Z714 94)⟩,⟨(R (R Z1071 u81 81) u117 117),(R u109 Z2363 109),Z4155,(R (R Z1071 u81 81) u117 117)⟩,⟨(R u18 Z1303 18),Z2978,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1323 82),Z2995,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z414 1),(R u94 Z1540 94),Z3542,(R u1 Z414 1)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2053,Z3873,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R u48 (R Z2459 u47 47) 48) u64 64),(R (R Z4160 u53 53) u117 117),(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u65 Z128 65),Z1394,(R (R Z3122 u123 123) u128 128),(R u65 Z128 65)⟩,⟨Z512,(R u34 Z1723 34),Z3620,Z512⟩,⟨Z817,(R u34 Z2134 34),Z3918,Z817⟩,⟨Z1182,(R Z2671 u50 50),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z233 65),Z1427,Z3323,(R u65 Z233 65)⟩,⟨Z596,(R u98 Z1828 98),Z3716,Z596⟩,⟨Z949,Z2223,Z3959,Z949⟩,⟨Z1215,Z2795,Z1215,Z1215⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u94 Z1478 94),Z3462,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u109 Z653 109),(R u98 Z1950 98),Z3823,(R u109 Z653 109)⟩,⟨(R u82 Z1000 82),(R u111 (R u109 Z2317 109) 111),Z4061,(R u82 Z1000 82)⟩,⟨Z1265,(R u61 Z2919 61),Z1265,Z1265⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u94 (R u82 Z1332 82) 94),Z3004,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z424 1),(R u94 Z1546 94),Z3561,(R u1 Z424 1)⟩,⟨(R u48 (R u15 Z781 15) 48),(R (R Z2061 u103 103) u112 112),Z3895,(R u48 (R u15 Z781 15) 48)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2594,Z4164,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z184,Z1400,Z3177,Z184⟩,⟨(R u43 (R u15 Z525 15) 43),(R u98 Z1739 98),Z3637,(R u43 (R u15 Z525 15) 43)⟩,⟨(R u18 Z891 18),(R u98 Z2151 98),(R (R Z3935 u53 53) u117 117),(R u18 Z891 18)⟩,⟨Z1191,Z2682,Z1191,Z1191⟩⟩,⟨⟨Z282,Z1432,Z3328,Z282⟩,⟨Z612,(R u98 Z1840 98),Z3745,Z612⟩,⟨Z960,(R u48 (R u43 Z2230 43) 48),Z4030,Z960⟩,⟨Z1223,Z2875,Z1223,Z1223⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1499 u95 95) u125 125),Z3467,(R (R Z350 u79 79) u103 103)⟩,⟨Z671,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3832,Z671⟩,⟨(R u82 Z1011 82),(R u48 Z2342 48),(R (R Z4074 u53 53) u117 117),(R u82 Z1011 82)⟩,⟨Z1277,Z2948,Z1277,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1366 u31 31) u59 59),Z3071,(R u1 Z101 1)⟩,⟨(R u65 Z446 65),(R u94 Z1552 94),Z3579,(R u65 Z446 65)⟩,⟨(R u48 (R u15 Z787 15) 48),(R u43 Z2068 43),Z3902,(R u48 (R u15 Z787 15) 48)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2642 u119 119) u123 123),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z195 1),Z1407,(R u94 Z3221 94),(R u1 Z195 1)⟩,⟨Z541,(R u43 (R u39 Z1763 39) 43),Z3670,Z541⟩,⟨(R u82 Z910 82),(R u98 Z2160 98),Z3939,(R u82 Z910 82)⟩,⟨Z1200,Z2693,Z1200,Z1200⟩⟩,⟨⟨(R u15 Z305 15),Z1438,Z3339,(R u15 Z305 15)⟩,⟨Z617,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3760,Z617⟩,⟨(R Z966 u81 81),(R u48 Z2242 48),Z4044,(R Z966 u81 81)⟩,⟨Z1227,(R (R Z2884 u55 55) u64 64),Z1227,Z1227⟩⟩,⟨⟨Z386,(R u94 Z1530 94),Z3495,Z386⟩,⟨Z702,(R u48 (R u39 Z2013 39) 48),Z3854,Z702⟩,⟨Z1051,(R Z2354 u45 45),Z4078,Z1051⟩,⟨(R Z1286 u81 81),(R (R Z2964 u123 123) u125 125),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1389 u95 95) u123 123),Z3111,(R u65 Z117 65)⟩,⟨Z486,(R (R Z1631 u31 31) u64 64),Z3616,Z486⟩,⟨(R u48 Z793 48),(R u109 Z2109 109),Z3914,(R u48 Z793 48)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2647,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),Z1423,Z3317,(R u1 Z212 1)⟩,⟨Z565,(R u34 Z1802 34),Z3688,Z565⟩,⟨Z935,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3955,Z935⟩,⟨Z1211,Z2753,Z1211,Z1211⟩⟩,⟨⟨(R u15 Z314 15),Z1446,Z3445,(R u15 Z314 15)⟩,⟨(R u15 Z621 15),(R u34 Z1918 34),Z3764,(R u15 Z621 15)⟩,⟨(R u18 Z985 18),(R u111 (R u109 Z2303 109) 111),Z4048,(R u18 Z985 18)⟩,⟨Z1231,(R (R Z2910 u119 119) u128 128),Z1231,Z1231⟩⟩,⟨⟨Z401,(R u94 Z1535 94),Z3506,Z401⟩,⟨(R u94 Z716 94),(R u39 Z2021 39),Z3863,(R u94 Z716 94)⟩,⟨(R (R Z1072 u81 81) u117 117),(R u109 Z2364 109),Z4156,(R (R Z1072 u81 81) u117 117)⟩,⟨(R u18 Z1308 18),(R Z2989 u50 50),(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u94 (R u82 Z1325 82) 94),Z2997,(R u65 Z24 65)⟩,⟨(R u1 Z417 1),(R u94 Z1541 94),Z3543,(R u1 Z417 1)⟩,⟨Z777,Z2056,Z3874,Z777⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R u48 (R Z2460 u47 47) 48) u64 64),(R (R Z4161 u53 53) u117 117),(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u65 Z129 65),Z1395,(R u63 (R u61 Z3125 61) 63),(R u65 Z129 65)⟩,⟨(R u15 Z518 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3632,(R u15 Z518 15)⟩,⟨Z820,(R u34 Z2135 34),Z3923,Z820⟩,⟨Z1184,Z2678,Z1184,Z1184⟩⟩,⟨⟨(R u65 Z239 65),Z1428,Z3324,(R u65 Z239 65)⟩,⟨Z598,(R u98 Z1836 98),Z3719,Z598⟩,⟨Z950,(R u48 (R u43 Z2224 43) 48),Z3960,Z950⟩,⟨Z1216,(R (R Z2801 u114 114) u117 117),Z1216,Z1216⟩⟩,⟨⟨Z329,(R u94 Z1479 94),Z3463,Z329⟩,⟨(R u109 Z654 109),Z1955,Z3829,(R u109 Z654 109)⟩,⟨(R u82 Z1007 82),(R (R u109 Z2327 109) u125 125),Z4062,(R u82 Z1007 82)⟩,⟨Z1268,(R u61 Z2931 61),Z1268,Z1268⟩⟩⟩,⟨⟨⟨Z88,Z1341,Z3007,Z88⟩,⟨(R u1 Z426 1),(R u94 Z1547 94),Z3572,(R u1 Z426 1)⟩,⟨(R u15 Z783 15),(R (R Z2062 u103 103) u112 112),Z3896,(R u15 Z783 15)⟩,⟨Z1129,Z2604,Z4165,Z1129⟩⟩,⟨⟨Z185,Z1401,(R u61 Z3183 61),Z185⟩,⟨(R u15 Z529 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3639,(R u15 Z529 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2154 98),Z3936,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1192,Z2690,Z1192,Z1192⟩⟩,⟨⟨Z287,Z1433,Z3333,Z287⟩,⟨Z614,(R u98 Z1841 98),Z3747,Z614⟩,⟨Z961,(R u43 Z2233 43),Z4032,Z961⟩,⟨Z1224,Z2878,Z1224,Z1224⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u94 Z1527 94),Z3488,(R (R Z351 u79 79) u103 103)⟩,⟨Z678,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3847,Z678⟩,⟨Z1021,(R u48 Z2343 48),Z4075,Z1021⟩,⟨Z1280,(R (R Z2959 u123 123) u125 125),Z1280,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1367 u31 31) u59 59),(R (R Z3092 u59 59) u64 64),(R u1 Z102 1)⟩,⟨(R u65 Z447 65),Z1606,Z3613,(R u65 Z447 65)⟩,⟨Z789,(R u43 Z2080 43),Z3903,Z789⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2643 u119 119),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),Z1412,(R u94 Z3222 94),(R u1 Z205 1)⟩,⟨Z546,Z1782,Z3680,Z546⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2161 98),Z3944,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1201,(R Z2696 u114 114),Z1201,Z1201⟩⟩,⟨⟨(R u15 Z308 15),Z1439,Z3434,(R u15 Z308 15)⟩,⟨Z618,Z1905,Z3761,Z618⟩,⟨(R Z967 u81 81),Z2265,(R (R Z4045 u53 53) u117 117),(R Z967 u81 81)⟩,⟨Z1228,(R (R Z2906 u119 119) u128 128),Z1228,Z1228⟩⟩,⟨⟨Z391,(R u94 Z1532 94),Z3496,Z391⟩,⟨(R u94 Z703 94),(R u48 (R u39 Z2016 39) 48),Z3858,(R u94 Z703 94)⟩,⟨Z1052,(R u109 Z2361 109),(R (R Z4153 u53 53) u117 117),Z1052⟩,⟨Z1288,Z2965,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1390 u95 95) u123 123),(R (R Z3118 u123 123) u128 128),(R u65 Z125 65)⟩,⟨Z497,(R u94 Z1643 94),Z3617,Z497⟩,⟨(R u48 Z796 48),(R (R Z2114 u97 97) u107 107),Z3915,(R u48 Z796 48)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2652,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),Z1424,Z3318,(R u65 Z221 65)⟩,⟨Z588,(R u34 Z1803 34),Z3697,Z588⟩,⟨(R Z940 u17 17),(R (R (R u43 Z2193 43) u47 47) u59 59),(R (R Z3956 u53 53) u117 117),(R Z940 u17 17)⟩,⟨Z1212,(R (R Z2776 u50 50) u53 53),Z1212,Z1212⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1447,Z3449,(R u39 (R u15 Z315 15) 39)⟩,⟨(R Z643 u45 45),(R u98 Z1932 98),Z3794,(R Z643 u45 45)⟩,⟨(R u82 Z997 82),(R u111 (R u109 Z2306 109) 111),Z4049,(R u82 Z997 82)⟩,⟨Z1235,(R Z2911 u128 128),Z1235,Z1235⟩⟩,⟨⟨Z402,(R u94 Z1536 94),Z3517,Z402⟩,⟨Z719,(R u48 Z2025 48),Z3864,Z719⟩,⟨(R (R Z1074 u81 81) u117 117),(R u109 Z2365 109),Z4157,(R (R Z1074 u81 81) u117 117)⟩,⟨(R u82 Z1316 82),(R Z2990 u50 50),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1329 82),Z2998,(R u65 Z25 65)⟩,⟨(R u1 Z421 1),(R u94 Z1542 94),Z3559,(R u1 Z421 1)⟩,⟨(R u15 Z778 15),(R (R Z2058 u103 103) u112 112),Z3875,(R u15 Z778 15)⟩,⟨(R u82 Z1115 82),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z4162,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1398,(R u63 (R u61 Z3128 61) 63),(R u65 Z130 65)⟩,⟨(R u43 (R u15 Z519 15) 43),(R u98 Z1735 98),Z3633,(R u43 (R u15 Z519 15) 43)⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z2137 34),Z3924,(R (R Z825 u79 79) u112 112)⟩,⟨Z1187,Z2680,Z1187,Z1187⟩⟩,⟨⟨Z244,Z1429,Z3325,Z244⟩,⟨Z600,(R u98 Z1837 98),Z3722,Z600⟩,⟨Z951,(R u48 (R u43 Z2228 43) 48),Z4019,Z951⟩,⟨Z1218,(R (R Z2802 u114 114) u117 117),Z1218,Z1218⟩⟩,⟨⟨Z332,(R u94 Z1481 94),Z3464,Z332⟩,⟨(R u109 Z663 109),(R u39 Z1965 39),Z3830,(R u109 Z663 109)⟩,⟨(R u82 Z1008 82),Z2329,Z4063,(R u82 Z1008 82)⟩,⟨Z1273,Z2946,Z1273,Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1363 u31 31) u59 59),(R Z3016 u114 114),(R u1 Z99 1)⟩,⟨(R u65 Z440 65),(R u94 Z1548 94),Z3575,(R u65 Z440 65)⟩,⟨(R u48 (R u15 Z784 15) 48),Z2064,Z3900,(R u48 (R u15 Z784 15) 48)⟩,⟨Z1135,Z2624,Z4166,Z1135⟩⟩,⟨⟨(R Z189 u66 66),Z1403,(R u61 Z3185 61),(R Z189 u66 66)⟩,⟨(R u43 (R u15 Z530 15) 43),Z1746,Z3641,(R u43 (R u15 Z530 15) 43)⟩,⟨(R u82 Z906 82),(R u98 Z2157 98),Z3937,(R u82 Z906 82)⟩,⟨Z1196,Z2691,Z1196,Z1196⟩⟩,⟨⟨Z288,Z1436,Z3335,Z288⟩,⟨Z615,Z1852,Z3756,Z615⟩,⟨Z962,(R u48 Z2235 48),Z4034,Z962⟩,⟨Z1225,(R (R Z2880 u55 55) u64 64),Z1225,Z1225⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u94 Z1528 94),Z3489,(R (R Z352 u79 79) u103 103)⟩,⟨(R Z695 u30 30),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3848,(R Z695 u30 30)⟩,⟨Z1023,(R u48 Z2344 48),Z4076,Z1023⟩,⟨(R Z1282 u81 81),(R (R Z2960 u123 123) u125 125),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1370,(R (R Z3094 u59 59) u64 64),(R u65 Z115 65)⟩,⟨(R u65 Z449 65),(R (R (R Z1629 u30 30) u31 31) u64 64),Z3614,(R u65 Z449 65)⟩,⟨(R u48 Z790 48),(R (R Z2089 u33 33) u45 45),Z3912,(R u48 Z790 48)⟩,⟨Z1161,(R (R Z2645 u119 119) u123 123),Z1161,Z1161⟩⟩,⟨⟨(R u1 Z207 1),Z1413,(R u94 Z3223 94),(R u1 Z207 1)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3684,(R (R Z560 u79 79) u107 107)⟩,⟨Z917,(R u98 Z2163 98),Z3945,Z917⟩,⟨Z1202,(R Z2697 u114 114),Z1202,Z1202⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1440,Z3437,(R u39 (R u15 Z309 15) 39)⟩,⟨(R u15 Z619 15),(R u34 Z1916 34),Z3762,(R u15 Z619 15)⟩,⟨Z970,Z2269,Z4046,Z970⟩,⟨Z1229,(R (R Z2907 u119 119) u128 128),Z1229,Z1229⟩⟩,⟨⟨Z398,(R u94 Z1533 94),Z3498,Z398⟩,⟨(R u94 Z713 94),(R u48 (R u39 Z2019 39) 48),Z3860,(R u94 Z713 94)⟩,⟨Z1063,(R u109 Z2362 109),Z4154,Z1063⟩,⟨(R u18 Z1297 18),Z2966,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1392 u95 95) u123 123),(R (R Z3119 u123 123) u128 128),(R u65 Z126 65)⟩,⟨Z498,(R u94 Z1646 94),Z3618,Z498⟩,⟨Z814,(R u34 Z2122 34),Z3916,Z814⟩,⟨(R (R Z1180 u95 95) u119 119),Z2664,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1425,Z3320,(R u65 Z231 65)⟩,⟨Z590,(R u98 Z1826 98),Z3703,Z590⟩,⟨(R Z941 u17 17),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3957,(R Z941 u17 17)⟩,⟨Z1213,Z2793,Z1213,Z1213⟩⟩,⟨⟨(R u15 Z317 15),(R u61 Z1466 61),Z3452,(R u15 Z317 15)⟩,⟨(R u109 Z651 109),(R u98 Z1943 98),Z3799,(R u109 Z651 109)⟩,⟨(R u82 Z998 82),(R u111 (R u109 Z2313 109) 111),Z4059,(R u82 Z998 82)⟩,⟨(R Z1260 u17 17),Z2912,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z403,(R u94 Z1538 94),Z3536,Z403⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u48 Z2026 48),Z3866,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u18 Z1089 18),Z2375,(R (R Z4158 u53 53) u117 117),(R u18 Z1089 18)⟩,⟨(R u94 (R u82 Z1319 82) 94),Z2992,(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
