import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3449251) (lf 90119) (lf 90119)) (lf 1417385) (lf 1745097) (lf 59930564976683)) (node (node (lf 43432789811215) (lf 10603487262) (lf 43432789811215) (lf 43432789811215)) (lf 12684992683) (lf 14832771277) (lf 136905641320629)) (node (node (lf 954848893111279762) (lf 117660227125306) (lf 954848893111279762) (lf 954848893111279762)) (lf 16308936883) (lf 6241820693) (lf 3383707)) (node (node (lf 103914654638221) (lf 15369715802) (lf 103914654638221) (lf 103914654638221)) (lf 35738222026805) (lf 139103053652125) (lf 3293511))) (node (node (node (lf 2617368583) (lf 105562780467216) (lf 2617368583) (lf 2617368583)) (lf 15503581351) (lf 118211393151111) (lf 68727060930667)) (node (node (lf 113810124972175) (lf 136350046027806) (lf 113810124972175) (lf 113810124972175)) (lf 97318524477583) (lf 114363102478534) (lf 8121032793)) (node (node (lf 14429708423) (lf 15369502784) (lf 14429708423) (lf 14429708423)) (lf 12685090997) (lf 1540279456911474758) (lf 3473695)) (node (node (lf 87971601793166) (lf 16644874360) (lf 87971601793166) (lf 87971601793166)) (lf 103916399665309) (lf 133606435250403) (lf 3539287))) (node (node (node (lf 900812294652502150) (lf 95667712540696) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416589993) (lf 13490512009) (lf 9298240007368016167084)) (node (node (lf 82209907429036952849055752) (lf 1876131) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446957) (lf 7583965201) (lf 2072795)) (node (node (lf 50029859676187) (lf 15435874371) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023577) (lf 103972048106303450790821912) (lf 3408175)) (node (node (lf 35736342700049) (lf 16913416316) (lf 35736342700049) (lf 35736342700049)) (lf 1441187618913452080) (lf 7047274535) (lf 3195235))) (node (node (node (lf 9887797121270329483274) (lf 86871887822876) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 102816082649227) (lf 113813212455051) (lf 16443662563)) (node (node (lf 1220755) (lf 13087653934) (lf 1220755) (lf 1220755)) (lf 106114751766673) (lf 50033618214931) (lf 16980484317)) (node (node (lf 120407060603019) (lf 126457662455886) (lf 120407060603019) (lf 120407060603019)) (lf 136902151184537) (lf 121510733373595) (lf 3309885)) (node (lf 864779649611399312) (lf 811075) (lf 62129454243881) (lf 3342701)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (lf 1876141) (lf 1876181) (lf 1630362445917274154)) (node (node (lf 25840603750407) (lf 105563719991326) (lf 25840603750407) (lf 25840603750407)) (lf 11879686285) (lf 14832738445) (lf 136905641074869)) (node (node (lf 1253523) (lf 126456320278586) (lf 1253523) (lf 1253523)) (lf 8929061900174174208146) (lf 14295916693) (lf 3293455)) (node (node (lf 8117288054694580748428) (lf 16242131034) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570860085) (lf 1135028616360984732) (lf 3359055))) (node (node (node (lf 13355786375) (lf 117657408552976) (lf 13355786375) (lf 13355786375)) (lf 3288670247) (lf 8486466154191170060422) (lf 68726792478765)) (node (node (lf 113811198697611) (lf 12482723875) (lf 113811198697611) (lf 113811198697611)) (lf 96768768688270) (lf 113813011087502) (lf 66527500640313)) (node (node (lf 1253401) (lf 16241918016) (lf 1253401) (lf 1253401)) (lf 16443220149) (lf 118761685926086) (lf 3195173)) (node (node (lf 2214846493) (lf 131956831289446) (lf 2214846493) (lf 2214846493)) (lf 139101174472885) (lf 1876069) (lf 3473755))) (node (node (node (lf 5033287691) (lf 13087473688) (lf 5033287691) (lf 5033287691)) (lf 15637749897) (lf 15638143177) (lf 1657386792527921232)) (node (node (lf 114910844559497) (lf 15704809578) (lf 114910844559497) (lf 114910844559497)) (lf 62125695639569) (lf 114912858284177) (lf 1990843)) (node (node (lf 50029859659795) (lf 16107044931) (lf 50029859659795) (lf 50029859659795)) (lf 16711622837) (lf 119311441666201) (lf 3211569)) (node (lf 88521357631641) (lf 106115557171377) (lf 13208337187768711561254) (lf 3178857))) (node (node (node (lf 112709673787531) (lf 105563585773596) (lf 112709673787531) (lf 112709673787531)) (lf 8633913991695816810658) (lf 129206509461643) (lf 134706483716275)) (node (node (lf 1728659) (lf 11677769774) (lf 1728659) (lf 1728659)) (lf 132504104607913) (lf 133605361361107) (lf 3162371)) (node (node (lf 6862900449933387776138) (lf 136353267253326) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 33539064422427) (lf 1810525) (lf 3440961)) (node (lf 811043) (lf 1859779) (lf 108807751456828358694338600) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (lf 56628003282983) (lf 56630687948871) (lf 130307900334251)) (node (node (lf 81605370651179753903570950) (lf 117658348077086) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15906218125) (lf 1504246261309063238) (lf 991335)) (node (node (lf 14429708441) (lf 136351925076026) (lf 14429708441) (lf 14429708441)) (lf 7852171315) (lf 16443482325) (lf 3424537)) (node (node (lf 8117414157133615890572) (lf 15436914790) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738221912093) (lf 193520221225040) (lf 3539279))) (node (node (node (lf 1368199) (lf 128652524994576) (lf 1368199) (lf 1368199)) (lf 3288670217) (lf 5973352521) (lf 110016824868412175078228012)) (node (node (lf 113811198828687) (lf 1335363) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622125) (lf 7583965263) (lf 136904835801273)) (node (node (lf 10330573028833030774792) (lf 13826023502) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1515687) (lf 8120901719) (lf 3326245)) (node (node (lf 35736342749201) (lf 131957099724906) (lf 35736342749201) (lf 35736342749201)) (lf 139100905906333) (lf 958565) (lf 3375457))) (node (node (node (lf 13624254603) (lf 10201374744) (lf 13624254603) (lf 13624254603)) (lf 58827831877675) (lf 58829174317131) (lf 132507057856721)) (node (node (lf 7674638256168252850316) (lf 1982627) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524526737) (lf 941365585509941392) (lf 1135040162709586106)) (node (node (lf 50031738707987) (lf 16643981379) (lf 50031738707987) (lf 50031738707987)) (lf 12416524441) (lf 977398781112287384) (lf 3326259)) (node (lf 106113677910161) (lf 106115490054320) (lf 127008828350631) (lf 3359083))) (node (node (node (lf 95118293082253) (lf 119857237147676) (lf 95118293082253) (lf 95118293082253)) (lf 3288703019) (lf 6241755211) (lf 16309182643)) (node (node (lf 46730922074131) (lf 131953073193006) (lf 46730922074131) (lf 46730922074131)) (lf 8855301943827497320616) (lf 8043744303020015894674) (lf 3260675)) (node (node (lf 8043618172539877081226) (lf 15369683030) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1414162721943142426) (lf 6241869853) (lf 3547567)) (node (lf 1859747) (lf 630857) (lf 136904835915977) (lf 3309941)))) (node (node (node (node (lf 1597587) (lf 86871082516496) (lf 1597587) (lf 1597587)) (lf 11745435815) (lf 118211393167559) (lf 15772442795)) (node (node (lf 87420906365063) (lf 126454441230366) (lf 87420906365063) (lf 87420906365063)) (lf 1360113478899417102) (lf 114912858300615) (lf 2039929)) (node (node (lf 1302675) (lf 113262583201856) (lf 1302675) (lf 1302675)) (lf 7852236853) (lf 1761367) (lf 3522845)) (node (node (lf 157232310509582) (lf 16108003440) (lf 157232310509582) (lf 157232310509582)) (lf 106115557187765) (lf 193519952724000) (lf 3342675))) (node (node (node (lf 40133852274697) (lf 138548129792016) (lf 40133852274697) (lf 40133852274697)) (lf 11879653543) (lf 5973286921) (lf 132507057873069)) (node (node (lf 44531361898509) (lf 14362632278) (lf 44531361898509) (lf 44531361898509)) (lf 35737416622097) (lf 5436448785) (lf 1121530463204868280)) (node (node (lf 7969822190145161560200) (lf 14631329882) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953542169) (lf 5973385241) (lf 3162411)) (node (node (lf 35736342732825) (lf 16242311280) (lf 35736342732825) (lf 35736342732825)) (lf 9298010295745849426076) (lf 2007269) (lf 3490145))) (node (node (node (lf 11476885643) (lf 131951596797976) (lf 11476885643) (lf 11476885643)) (lf 96218878664843) (lf 99740291179273090748661770) (lf 132506990739632)) (node (node (lf 1812111379) (lf 16912769148) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 1728595) (lf 1711436585663037500)) (node (node (lf 102815008792731) (lf 117661569302606) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184565) (lf 1558296054712647754) (lf 3473723)) (node (lf 106113677861009) (lf 1597507) (lf 127008761233574) (lf 3506539))) (node (node (node (lf 1171471) (lf 131951865233436) (lf 1171471) (lf 1171471)) (lf 4094042157) (lf 7315628109) (lf 68727597867061)) (node (node (lf 99516339658901) (lf 105565599039546) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827363070096) (lf 5973385299) (lf 3416479)) (node (node (lf 85837127663781805736280084) (lf 16242098262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685107355) (lf 8389369933) (lf 3260741)) (node (lf 10773348927599370633250) (lf 1646787) (lf 8855486620552901755048) (lf 3277175))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (lf 1482921) (lf 1876169) (lf 58830516477995)) (node (node (lf 43433863553039) (lf 10940039198) (lf 43433863553039) (lf 43433863553039)) (lf 11611234445) (lf 15906513101) (lf 134706483601589)) (node (node (lf 954862087250813074) (lf 119859250413626) (lf 954862087250813074) (lf 954862087250813074)) (lf 12550824083) (lf 14564368595) (lf 3293449)) (node (node (lf 121508719763613) (lf 126458467762266) (lf 121508719763613) (lf 121508719763613)) (lf 35738222026797) (lf 1135028616763703500) (lf 3342663))) (node (node (node (lf 4764852231) (lf 9664225296) (lf 4764852231) (lf 4764852231)) (lf 127005338427527) (lf 127007486173319) (lf 62129722712141)) (node (node (lf 113811198713999) (lf 138549069316126) (lf 113811198713999) (lf 113811198713999)) (lf 96218744414351) (lf 936862535504150670) (lf 8121032761)) (node (node (lf 1761439) (lf 126456722931776) (lf 1761439) (lf 1761439)) (lf 12416622741) (lf 14564384979) (lf 3490079)) (node (node (lf 1318945) (lf 16912449637) (lf 1318945) (lf 1318945)) (lf 103916399599773) (lf 8634112179769926238370) (lf 3277145))) (node (node (node (lf 1138699) (lf 102264782405656) (lf 1138699) (lf 1138699)) (lf 15637815465) (lf 14564335817) (lf 9298226494919463764140)) (node (node (lf 97317584773263) (lf 15435874339) (lf 97317584773263) (lf 97317584773263)) (lf 62125695672337) (lf 132505178595533) (lf 2072763)) (node (node (lf 50029725442067) (lf 15436636262) (lf 50029725442067) (lf 50029725442067)) (lf 11511308765289616048152) (lf 136903762043093) (lf 3457327)) (node (node (lf 2214797329) (lf 138555109113976) (lf 2214797329) (lf 2214797329)) (lf 1441187618913452064) (lf 6913024071) (lf 3309923))) (node (node (node (lf 9887797121271134789642) (lf 10940022812) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 129204361715851) (lf 120410282221707) (lf 16443662547)) (node (node (lf 10403094675) (lf 113261375242286) (lf 10403094675) (lf 10403094675)) (lf 132504104607917) (lf 12470386349580669698066) (lf 16980484285)) (node (node (lf 102815008776339) (lf 128656685744206) (lf 102815008776339) (lf 102815008776339)) (lf 136901614182553) (lf 14698569931) (lf 3350935)) (node (lf 319523) (lf 1630403) (lf 66528037642313) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (lf 1876149) (lf 1026937276964864194) (lf 1630361895557480490)) (node (node (lf 43432789794823) (lf 10603749406) (lf 43432789794823) (lf 43432789794823)) (lf 15906250925) (lf 15906480269) (lf 9298276040563618513076)) (node (node (lf 14429659283) (lf 128655343566906) (lf 14429659283) (lf 14429659283)) (lf 1482805) (lf 14832836821) (lf 3457297)) (node (node (lf 8117414157133615939732) (lf 136354072559706) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860077) (lf 6241853521) (lf 3408207))) (node (node (node (lf 1171591) (lf 119856431841296) (lf 1171591) (lf 1171591)) (lf 3825541159) (lf 1646665) (lf 68727060930637)) (node (node (lf 96217938911367) (lf 12483584058) (lf 96217938911367) (lf 96217938911367)) (lf 96768768655502) (lf 1712209) (lf 13872496542763149099064)) (node (node (lf 48932092846089) (lf 136352327729216) (lf 48932092846089) (lf 48932092846089)) (lf 16443154581) (lf 1777753) (lf 3227941)) (node (node (lf 18144022437905) (lf 16242229350) (lf 18144022437905) (lf 18144022437905)) (lf 106115557073053) (lf 827491) (lf 3490139))) (node (node (node (lf 9597722763) (lf 113259898847256) (lf 9597722763) (lf 9597722763)) (lf 8560118009301034123400) (lf 14564270217) (lf 1657386792527921200)) (node (node (lf 114910844690577) (lf 16107044899) (lf 114910844690577) (lf 114910844690577)) (lf 62126769446929) (lf 132505178595473) (lf 1925339)) (node (node (lf 32437673615371) (lf 16107724912) (lf 32437673615371) (lf 32437673615371)) (lf 12953526441) (lf 136903762043033) (lf 3162419)) (node (lf 88521357631633) (lf 106115557105825) (lf 128108608643271) (lf 3211625))) (node (node (node (lf 95118293049483) (lf 13087506460) (lf 95118293049483) (lf 95118293049483)) (lf 8633859947400709554314) (lf 8634058123378647646346) (lf 134706483585203)) (node (node (lf 14161436819) (lf 15369355310) (lf 14161436819) (lf 14161436819)) (lf 132503030800529) (lf 133604958691475) (lf 3187075)) (node (node (lf 8043618172539944263826) (lf 138552290541646) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1414163272303001642) (lf 6241869909) (lf 3473729)) (node (lf 1368227) (lf 598083) (lf 136905372803303) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (lf 56628003266567) (lf 56630151012359) (lf 15906726091)) (node (node (lf 87420906365067) (lf 119857371365406) (lf 87420906365067) (lf 87420906365067)) (lf 8707709976289488486540) (lf 1504246261309063182) (lf 991319)) (node (node (lf 1253511) (lf 138550948364346) (lf 1253511) (lf 1253511)) (lf 4094107701) (lf 14832803989) (lf 3522841)) (node (node (lf 1302559) (lf 15704342629) (lf 1302559) (lf 1302559)) (lf 68723839311917) (lf 1585317652275527712) (lf 3162451))) (node (node (node (lf 1630343) (lf 131951059927056) (lf 1630343) (lf 1630343)) (lf 7046832169) (lf 7047094345) (lf 110016824881924623227781164)) (node (node (lf 6420178585566483398790) (lf 1597603) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62125695688749) (lf 5436465169) (lf 136905574121688)) (node (node (lf 14563942553) (lf 14362001475) (lf 14563942553) (lf 14563942553)) (lf 1466535) (lf 5973401625) (lf 3162407)) (node (node (lf 2214846481) (lf 16242262122) (lf 2214846481) (lf 2214846481)) (lf 9298023808194401697964) (lf 1876195) (lf 3408225))) (node (node (node (lf 10403045515) (lf 15369175064) (lf 10403045515) (lf 10403045515)) (lf 58827831894059) (lf 58829979623499) (lf 132507057856689)) (node (node (lf 7674638256168252850312) (lf 16643981347) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849709) (lf 1080978823360118928) (lf 2072701)) (node (node (lf 50031738707979) (lf 16644595832) (lf 50031738707979) (lf 50031738707979)) (lf 16711622825) (lf 1117012018828214424) (lf 3211577)) (node (lf 88521223381137) (lf 106115490054304) (lf 127558852821190) (lf 3391851))) (node (node (node (lf 112710479126669) (lf 15369207836) (lf 112710479126669) (lf 112710479126669)) (lf 4094009387) (lf 7315497035) (lf 1099011914909499570)) (node (node (lf 29139004497941) (lf 16241770542) (lf 29139004497941) (lf 29139004497941)) (lf 8855234388183685070992) (lf 8929188018558074372242) (lf 3293443)) (node (node (lf 1286173) (lf 126458199326806) (lf 1286173) (lf 1286173)) (lf 103916399648939) (lf 68725718605853) (lf 3178821)) (node (lf 368681) (lf 696393) (lf 136904835915945) (lf 3342709)))) (node (node (node (node (lf 873787397950750854) (lf 10939924496) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005338443943) (lf 127007486189767) (lf 129207851638955)) (node (node (lf 96216999387271) (lf 128653464518686) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899384334) (lf 114912858300559) (lf 8121131113)) (node (node (lf 14429708435) (lf 117660629778496) (lf 14429708435) (lf 14429708435)) (lf 12685058227) (lf 5973401683) (lf 3359007)) (node (node (lf 157232243359758) (lf 1982565) (lf 157232243359758) (lf 157232243359758)) (lf 106115557187757) (lf 1585317652275527712) (lf 3359063))) (node (node (node (lf 9740205152083120300038) (lf 85772107743256) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12416524455) (lf 14027399367) (lf 139104396091597)) (node (node (lf 44533509398541) (lf 14630469667) (lf 44533509398541) (lf 44533509398541)) (lf 62126769446959) (lf 62127843418129) (lf 136904768684216)) (node (node (lf 1269787) (lf 1876035) (lf 1269787) (lf 1269787)) (lf 66524816023605) (lf 8120901705) (lf 3195179)) (node (node (lf 2214830105) (lf 136355548954736) (lf 2214830105) (lf 2214830105)) (lf 1581121) (lf 1892455) (lf 3514795))) (node (node (node (lf 13624369291) (lf 16241590296) (lf 13624369291) (lf 13624369291)) (lf 129204361732267) (lf 99740291233316286277107722) (lf 1085497268139327664)) (node (node (lf 3422773267) (lf 102266258800686) (lf 3422773267) (lf 3422773267)) (lf 106114751783057) (lf 50033618231379) (lf 1711436585662906428)) (node (node (lf 120407194837147) (lf 119860592590926) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280857) (lf 1558296054712647706) (lf 3506491)) (node (lf 725166411895472272) (lf 581699) (lf 1908841) (lf 3539307))) (node (node (node (lf 43431850270731) (lf 16241623068) (lf 43431850270731) (lf 43431850270731)) (lf 4094009357) (lf 14027432139) (lf 13724918087123332661300)) (node (node (lf 117108525703317) (lf 12482797626) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 6241820755) (lf 3482023)) (node (node (lf 85837127663781805736230924) (lf 136353804124246) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12550824107) (lf 6241755165) (lf 3293509)) (node (lf 1384611) (lf 1679555) (lf 9150634525732254580904) (lf 3309943))))) (node (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (lf 1876137) (lf 1745101) (lf 1630362445917470794)) (node (node (lf 25840603750411) (lf 95668115193886) (lf 25840603750411) (lf 25840603750411)) (lf 15906218155) (lf 14027432077) (lf 139104933028053)) (node (node (lf 954862087519248530) (lf 12483076154) (lf 954862087519248530) (lf 954862087519248530)) (lf 16308986035) (lf 14832804051) (lf 3293453)) (node (node (lf 121508719730837) (lf 128657491050586) (lf 121508719730837) (lf 121508719730837)) (lf 35738222026781) (lf 1135028616763703452) (lf 3162443))) (node (node (node (lf 9597689991) (lf 13087408144) (lf 9597689991) (lf 9597689991)) (lf 15503515783) (lf 7896134315035445444742) (lf 62129722712109)) (node (node (lf 96217938911371) (lf 11677319203) (lf 96217938911371) (lf 96217938911371)) (lf 792729753094504590) (lf 114363102478478) (lf 8120901689)) (node (node (lf 1761415) (lf 128655746220096) (lf 1761415) (lf 1761415)) (lf 16443187381) (lf 14564384967) (lf 3522847)) (node (node (lf 18144022470681) (lf 16913309820) (lf 18144022470681) (lf 18144022470681)) (lf 139100906021037) (lf 8929260084949279064226) (lf 3359067))) (node (node (node (lf 1812062219) (lf 105563317338136) (lf 1812062219) (lf 1812062219)) (lf 12416524425) (lf 15638077641) (lf 9298240007367613317292)) (node (node (lf 114909770817679) (lf 15436374118) (lf 114909770817679) (lf 114909770817679)) (lf 35737416572945) (lf 114912858316945) (lf 1990891)) (node (node (lf 50031738724379) (lf 15704342595) (lf 50031738724379) (lf 50031738724379)) (lf 12953526453) (lf 119311441764505) (lf 3506479)) (node (lf 4362346521) (lf 1441187618913386528) (lf 6913024039) (lf 3342691))) (node (node (node (lf 86321394720907) (lf 95667980976156) (lf 86321394720907) (lf 86321394720907)) (lf 129205167022219) (lf 129207314800843) (lf 16443662515)) (node (node (lf 1269907) (lf 117659421818926) (lf 1269907) (lf 1269907)) (lf 132503030833297) (lf 120410953392339) (lf 139104664395965)) (node (node (lf 102815008776331) (lf 131955220676686) (lf 102815008776331) (lf 102815008776331)) (lf 9150449853405299277976) (lf 14698569883) (lf 3375425)) (node (lf 352291) (lf 1663171) (lf 66528037642281) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (lf 1026919682631073954) (lf 1630279) (lf 15906726115)) (node (node (lf 43433863536647) (lf 13087522846) (lf 43433863536647) (lf 43433863536647)) (lf 12684992653) (lf 8707854109071898132620) (lf 9298262528114529304756)) (node (node (lf 10671562887) (lf 131953878499386) (lf 10671562887) (lf 10671562887)) (lf 3825639475) (lf 16443449557) (lf 3522833)) (node (node (lf 8117414157133615939724) (lf 138553095848026) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570860061) (lf 6241787937) (lf 3457359))) (node (node (node (lf 11208351879) (lf 15369109520) (lf 11208351879) (lf 11208351879)) (lf 7046766631) (lf 5973286983) (lf 68726792233005)) (node (node (lf 113810124955783) (lf 12885426211) (lf 113810124955783) (lf 113810124955783)) (lf 96218677297294) (lf 5436465229) (lf 136905641238745)) (node (node (lf 10330573015638421438472) (lf 138551351017536) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 9002857885867424759956) (lf 5973401685) (lf 3260709)) (node (node (lf 35736342749209) (lf 136354877866086) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472877) (lf 860261) (lf 3539291))) (node (node (node (lf 10403029131) (lf 117657945423896) (lf 10403029131) (lf 10403029131)) (lf 1400875) (lf 15638012041) (lf 1657386792527724592)) (node (node (lf 6493974569610265067656) (lf 16107462768) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 91882494582086001678942224) (lf 132505178579089) (lf 1925307)) (node (node (lf 50029859659787) (lf 1982531) (lf 50029859659787) (lf 50029859659787)) (lf 12953526425) (lf 136903762026649) (lf 3277107)) (node (lf 106113677910173) (lf 106115288670369) (lf 128108608643239) (lf 3309929))) (node (node (node (lf 112710479093899) (lf 113260167282716) (lf 112710479093899) (lf 112710479093899)) (lf 8633913990596238000266) (lf 1679437) (lf 16309313747)) (node (node (lf 1220629) (lf 126455514972206) (lf 1220629) (lf 1220629)) (lf 132504104607889) (lf 133605361377491) (lf 3195139)) (node (node (lf 8043618172539944263818) (lf 119861129461846) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1414163272303001626) (lf 6241869901) (lf 3506497)) (node (lf 1400995) (lf 630851) (lf 132506789404873) (lf 3506545)))) (node (node (node (node (lf 1597579) (lf 83572547584016) (lf 1597579) (lf 1597579)) (lf 10846892702916925472774) (lf 98531217785703672605851654) (lf 15906726059)) (node (node (lf 96216999387275) (lf 10604027934) (lf 96216999387275) (lf 96216999387275)) (lf 1433647) (lf 1504246261309030414) (lf 843863)) (node (node (lf 14429659271) (lf 12885450816) (lf 14429659271) (lf 14429659271)) (lf 7852204085) (lf 16443416725) (lf 3244315)) (node (node (lf 157232310509594) (lf 15705350250) (lf 157232310509594) (lf 157232310509594)) (lf 68723839311901) (lf 193520221224992) (lf 3277139))) (node (node (node (lf 13356032135) (lf 16241524752) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 5436416009) (lf 139104396091627)) (node (node (lf 7600770206283894702214) (lf 13825761358) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 35737416622121) (lf 62127843434513) (lf 136905574121656)) (node (node (lf 14563877001) (lf 14362894422) (lf 14563877001) (lf 14563877001)) (lf 12349489318) (lf 66526426882073) (lf 3211559)) (node (node (lf 4362346527) (lf 136355146301546) (lf 4362346527) (lf 4362346527)) (lf 9298023808194401697948) (lf 1908965) (lf 3440993))) (node (node (node (lf 11476787339) (lf 126454038577176) (lf 11476787339) (lf 11476787339)) (lf 90068884532266470469812234) (lf 58829979639883) (lf 132506789224625)) (node (node (lf 7674638256168252833928) (lf 16644333688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 1080978823360086160) (lf 68726792364093)) (node (node (lf 85231410240267290920763402) (lf 16912449603) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 16711622809) (lf 1794139) (lf 3359035)) (node (lf 106113677893785) (lf 106115489988768) (lf 127558852821158) (lf 3441003))) (node (node (node (lf 918828891648401546) (lf 126454307012636) (lf 918828891648401546) (lf 918828891648401546)) (lf 3020251149) (lf 6241787981) (lf 2007157)) (node (node (lf 46731190542357) (lf 136351119769646) (lf 46731190542357) (lf 46731190542357)) (lf 8855301943827497320592) (lf 8929206032956583854226) (lf 3326211)) (node (node (lf 51131384569883) (lf 128657222615126) (lf 51131384569883) (lf 51131384569883)) (lf 12685107379) (lf 8389369941) (lf 3195205)) (node (lf 434217) (lf 696397) (lf 136905372803273) (lf 3211639)))) (node (node (node (node (lf 1006706695) (lf 95667175669776) (lf 1006706695) (lf 1006706695)) (lf 15503532199) (lf 127008023060679) (lf 1062978719843958954)) (node (node (lf 113809185431687) (lf 131951999451166) (lf 113809185431687) (lf 113809185431687)) (lf 1360112928808026126) (lf 114912858267791) (lf 8121131097)) (node (node (lf 1761427) (lf 119859653066816) (lf 1761427) (lf 1761427)) (lf 12148170901) (lf 5973401671) (lf 3408159)) (node (node (lf 10805829787) (lf 1982693) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 1859683) (lf 3424599))) (node (node (node (lf 9740205152083657170950) (lf 86871619387416) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11342766217) (lf 14564270279) (lf 139104396091565)) (node (node (lf 82209907429036952849072140) (lf 14631067738) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695688721) (lf 7583965257) (lf 2072819)) (node (node (lf 17044376608787) (lf 1597541) (lf 17044376608787) (lf 17044376608787)) (lf 35737953443865) (lf 5973286937) (lf 3244331)) (node (node (lf 2214830097) (lf 138554572243056) (lf 2214830097) (lf 2214830097)) (lf 35738222010417) (lf 7047274595) (lf 3539297))) (node (node (node (lf 13624500363) (lf 136349643374616) (lf 13624500363) (lf 13624500363)) (lf 102815948431499) (lf 120410416455883) (lf 132506990543024)) (node (node (lf 5570256915) (lf 105564793733166) (lf 5570256915) (lf 5570256915)) (lf 132504104607919) (lf 47834460741651) (lf 1711436585126035516)) (node (node (lf 102814874558611) (lf 13825253454) (lf 102814874558611) (lf 102814874558611)) (lf 106115288604825) (lf 1558296054712582170) (lf 3522875)) (node (lf 864779649745649816) (lf 614467) (lf 66528037642343) (lf 3244397))) (node (node (node (lf 43431850270727) (lf 136349911810076) (lf 43431850270727) (lf 43431850270727)) (lf 7315365933) (lf 15906480331) (lf 139104933028083)) (node (node (lf 117110136348821) (lf 13087752250) (lf 117110136348821) (lf 117110136348821)) (lf 1378130076700524562) (lf 7852433491) (lf 3514795)) (node (node (lf 103914654638235) (lf 138552827412566) (lf 103914654638235) (lf 103914654638235)) (lf 846779546229620890) (lf 8389369885) (lf 3342661)) (node (lf 1417379) (lf 1745091) (lf 9150666052578913616040) (lf 3342711))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3375485) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482925) (lf 1876173) (lf 1630362445917470762)) (node (node (lf 43432789794827) (lf 102265185058846) (lf 43432789794827) (lf 43432789794827)) (lf 12685025453) (lf 15906611405) (lf 139104933028021)) (node (node (lf 10671562899) (lf 15369453626) (lf 10671562899) (lf 10671562899)) (lf 16308920467) (lf 16443416787) (lf 3326221)) (node (node (lf 6936696433977169445004) (lf 131956025983066) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311931) (lf 1135028616763637916) (lf 3195211))) (node (node (node (lf 11208302727) (lf 113259361976336) (lf 11208302727) (lf 11208302727)) (lf 8486285992611741450374) (lf 8486430125394151096454) (lf 68726792478797)) (node (node (lf 113810124955787) (lf 11678277678) (lf 113810124955787) (lf 113810124955787)) (lf 96768768688294) (lf 114363102445710) (lf 66528306077785)) (node (node (lf 963857191877623942) (lf 131954281152576) (lf 963857191877623942) (lf 963857191877623942)) (lf 12685058197) (lf 14430134471) (lf 3178789)) (node (node (lf 35736342749213) (lf 128658296356966) (lf 35736342749213) (lf 35736342749213)) (lf 106115557138589) (lf 8929278099347788546210) (lf 3391835))) (node (node (node (lf 2885804043) (lf 10201096216) (lf 2885804043) (lf 2885804043)) (lf 15637881001) (lf 14027399305) (lf 1974385)) (node (node (lf 114910844559501) (lf 15704342563) (lf 114910844559501) (lf 114910844559501)) (lf 62126769446953) (lf 132505178595529) (lf 1990875)) (node (node (lf 32437673615379) (lf 15705071722) (lf 32437673615379) (lf 32437673615379)) (lf 12416622745) (lf 136903762043081) (lf 3522863)) (node (lf 4362346513) (lf 1441187618644951072) (lf 6912794663) (lf 3359079))) (node (node (node (lf 95117487743115) (lf 102265050841116) (lf 95117487743115) (lf 95117487743115)) (lf 6862972516324592599178) (lf 120410416439435) (lf 134706483716307)) (node (node (lf 1466515) (lf 119858445107246) (lf 1466515) (lf 1466515)) (lf 106114751733905) (lf 133605092925651) (lf 1139544861982818492)) (node (node (lf 120407194820747) (lf 16242032718) (lf 120407194820747) (lf 120407194820747)) (lf 1531963) (lf 990912328639266970) (lf 3408193)) (node (lf 417827) (lf 1728707) (lf 62129453998121) (lf 3408241)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 56630151028807) (lf 130307900334283)) (node (node (lf 43433863667727) (lf 113260301500446) (lf 43433863667727) (lf 43433863667727)) (lf 15906349229) (lf 1695823) (lf 9298276040562678857908)) (node (node (lf 1302681) (lf 16241868858) (lf 1302681) (lf 1302681)) (lf 4094074931) (lf 14564368533) (lf 3375385)) (node (node (lf 8117414155484147122316) (lf 15435874405) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311925) (lf 5973352481) (lf 3490127))) (node (node (node (lf 13355835527) (lf 126453501706256) (lf 13355835527) (lf 13355835527)) (lf 3825606697) (lf 7047028807) (lf 110016382146554406048989228)) (node (node (lf 113811198697607) (lf 12886237248) (lf 113811198697607) (lf 113811198697607)) (lf 1450033) (lf 5436465225) (lf 136905641238713)) (node (node (lf 10330573028833030774804) (lf 13825065027) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 1515699) (lf 5973401673) (lf 3309861)) (node (node (lf 2214846489) (lf 138553901154406) (lf 2214846489) (lf 2214846489)) (lf 139101174472861) (lf 893029) (lf 3318163))) (node (node (node (lf 11476770955) (lf 119856968712216) (lf 11476770955) (lf 11476770955)) (lf 58827026571307) (lf 1663051) (lf 1657386792259289136)) (node (node (lf 7674638247921714299016) (lf 1982499) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783085) (lf 132505178546321) (lf 1794235)) (node (node (lf 50031738740763) (lf 1982659) (lf 50031738740763) (lf 50031738740763)) (lf 16711688377) (lf 136903761928345) (lf 3309875)) (node (lf 106113677910169) (lf 869298094524989600) (lf 128108608413863) (lf 3342697))) (node (node (node (lf 112711552835723) (lf 117658213859356) (lf 112711552835723) (lf 112711552835723)) (lf 1417261) (lf 5436448843) (lf 16309313715)) (node (node (lf 15944596496403) (lf 128654538260526) (lf 15944596496403) (lf 15944596496403)) (lf 7084346957107568115856) (lf 133605361344659) (lf 3227907)) (node (node (lf 8043618171440365453450) (lf 14362124374) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1414163272302936090) (lf 8389369947) (lf 3522881)) (node (lf 1466531) (lf 696387) (lf 132506789404841) (lf 3539313)))) (node (node (node (node (lf 1335443) (lf 85771570872336) (lf 1335443) (lf 1335443)) (lf 10847144904496058220550) (lf 98531217821732469624815622) (lf 15772442827)) (node (node (lf 113809185431691) (lf 15369224222) (lf 113809185431691) (lf 113809185431691)) (lf 1360113478899417126) (lf 1504245711217672206) (lf 205616728293462)) (node (node (lf 1761433) (lf 13087801408) (lf 1761433) (lf 1761433)) (lf 4094074901) (lf 9003002018649834406036) (lf 3391773)) (node (node (lf 1288047087694594062) (lf 16107044965) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 95509714816837451367415836) (lf 193520221159456) (lf 3293523))) (node (node (node (lf 13745036271623) (lf 136349106503696) (lf 13745036271623) (lf 13745036271623)) (lf 7046766601) (lf 7047159881) (lf 132507057873101)) (node (node (lf 1187857) (lf 14362001443) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 7583965261) (lf 136905573990584)) (node (node (lf 14564139161) (lf 14630469699) (lf 14564139161) (lf 14564139161)) (lf 1515577) (lf 8120901717) (lf 3309863)) (node (node (lf 18143888220177) (lf 138554169589866) (lf 18143888220177) (lf 18143888220177)) (lf 9298023808194401632412) (lf 1941733) (lf 3473761))) (node (node (node (lf 13624270987) (lf 128653061865496) (lf 13624270987) (lf 13624270987)) (lf 102816082665643) (lf 99739700883462732043010058) (lf 132506990739664)) (node (node (lf 1204243) (lf 16912449571) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 1080978823225868432) (lf 1711436585663037532)) (node (node (lf 87421711769739) (lf 16913031292) (lf 87421711769739) (lf 87421711769739)) (lf 106115288703129) (lf 50033349713947) (lf 3391803)) (node (lf 106113677893777) (lf 106115221553312) (lf 127558852591782) (lf 3457387))) (node (node (node (lf 918828892453707914) (lf 128653330300956) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315234859) (lf 7315529805) (lf 68727597867093)) (node (node (lf 117108525670547) (lf 138550143057966) (lf 117108525670547) (lf 117108525670547)) (lf 8855301943827497287824) (lf 1744981) (lf 3350935)) (node (node (lf 51131384569877) (lf 131955757547606) (lf 51131384569877) (lf 51131384569877)) (lf 12685107371) (lf 6241820701) (lf 3227973)) (node (lf 434221) (lf 11953940565911115726914) (lf 136905372803241) (lf 3252619)))) (node (node (node (node (lf 2617319431) (lf 102264245534736) (lf 2617319431) (lf 2617319431)) (lf 11745419399) (lf 127008023109831) (lf 1941613)) (node (node (lf 96217938927759) (lf 16241639454) (lf 96217938927759) (lf 96217938927759)) (lf 97318524510375) (lf 113813078204559) (lf 8121131065)) (node (node (lf 1302663) (lf 12885729344) (lf 1302663) (lf 1302663)) (lf 16443154611) (lf 5839151175) (lf 3440927)) (node (node (lf 10805829775) (lf 16643981413) (lf 10805829775) (lf 10805829775)) (lf 139101174472891) (lf 13060754226330580041762) (lf 3473751))) (node (node (node (lf 92919001391241) (lf 10939990040) (lf 92919001391241) (lf 92919001391241)) (lf 15637749927) (lf 15638012103) (lf 132507057627309)) (node (node (lf 82209907429036952849072136) (lf 1335397) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416605713) (lf 5436416017) (lf 2072811)) (node (node (lf 32437673631771) (lf 1876163) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023593) (lf 8120901657) (lf 3359023)) (node (node (lf 4362346525) (lf 16644980856) (lf 4362346525) (lf 4362346525)) (lf 35738221944865) (lf 7047274567) (lf 3162467))) (node (node (node (lf 7453250302387237781643) (lf 138548666662936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129204227498123) (lf 129206509478091) (lf 132506722107568)) (node (node (lf 5570453523) (lf 11677491246) (lf 5570453523) (lf 5570453523)) (lf 132503030849681) (lf 50033483997203) (lf 16980549821)) (node (node (lf 102814874558603) (lf 15369617486) (lf 102814874558603) (lf 102814874558603)) (lf 136902151184553) (lf 1558295504352788506) (lf 3277117)) (node (lf 864779649745617040) (lf 680003) (lf 62129454243913) (lf 3309933))) (node (node (node (lf 25840603766799) (lf 138548935098396) (lf 25840603766799) (lf 25840603766799)) (lf 11879686315) (lf 13758980237) (lf 136905641320661)) (node (node (lf 810733705035423890) (lf 113262180548666) (lf 810733705035423890) (lf 810733705035423890)) (lf 12550840499) (lf 7852466261) (lf 3547567)) (node (node (lf 121506840682645) (lf 14630559834) (lf 121506840682645) (lf 121506840682645)) (lf 1548349) (lf 139103053717661) (lf 3211591)) (node (lf 1482915) (lf 1679561) (lf 1925227) (lf 3424633))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23724e2c5af0c61 0x20824e3c2bd0596 0x271e4e3881d0576 0x102a4e4c4b10921) (w 0x10ec25249cb8886 0x204c3e349cd8952 0x1c6e409871a8f8f 0x14fc42a49cf8eca)) (q (w 0x274e409876493a3 0x21624eac9cf0789 0x6524ebc9bb0a7e 0x24440da89d9829e) (w 0x2ca4edc98b1142 0x131425249dd80aa 0x1dba4f0c0a313bf 0x278e1e3876f8dfe))) (q (q (w 0x1db24e8c9d11359 0x279639183c70dfa 0x154a3ffc8010ffd 0x152420549e78886) (w 0x27a6409873e8a93 0x1ec24f5c1b50b31 0x27be0cc89ed8e36 0x1ec43aac8130ea9)) (q (w 0x26a4260882e93e3 0x2274260881893e7 0x1cfe4e9873e93eb 0x129a4fbc23f0bf9) (w 0x11ec4e549f98056 0x204c3f249fb894e 0x1314264840a93fb 0x2806230840a93ff)))) (q (q (q (w 0x1f72392c6ff0e49 0xfdc31887770fee 0x1dde4f487e48c63 0x21e2501c2bb078d) (w 0x1c82502c9870ae2 0x129a503c7430fd6 0x70c2cc4a09881a 0x1a4c4b94a0b8982)) (q (w 0x1a544bd4a0d8d22 0x65a506ca0d135a 0x28460da8a0f829e 0x23d4509c69311c9) (w 0x27ee4fd84a8942b 0x193a50bc2530531 0x1f941e385990d52 0x260a354c7650f62))) (q (q (w 0x286634889890b42 0xbf439388030e95 0x1184250474b83f2 0xf0250ec4c31437) (w 0xc943474a1f870e 0x19e41c486d88d1f 0x197c24186589443 0xadc2f2864a9447)) (q (w 0x9e0138040944b 0x10ec21384c30815 0x28a65038196944f 0x1962515c7550ec9) (w 0x8842ea4a2d8bd6 0x28c62a586ba945f 0x28ce1e289cf0331 0x28d6404880b0f65))))) (q (q (q (q (w 0x28de442811111c9 0x6a51cc0b10341 0x6a51dc9351172 0x23644ab88f7014a) (w 0x28fe3808806947b 0x1db4520c7bb0f71 0x1e32522c5971487 0x1eec3c7478d8fd6)) (q (w 0x165a523c7450f1f 0x202c3b34a4993da 0x204c3d24a4b9012 0x1d6a527c7b1149b) (w 0x202c3ab4a518dfa 0x1eaa52ac71d14a7 0x22f400d4a5194a2 0x293440348bd9272))) (q (q (w 0x296652283c494af 0x296e46c89570035 0x22be48b88af0035 0x22ae47e88ab0035) (w 0x1cc41fb86f70ef9 0x297e20f84a094bb 0xa9a2a2c5450a91 0x1bec3a145498442)) (q (w 0x5b4008816a8e87 0x5400c816882d7 0x5b6460801a82d3 0x20043ce48c18816) (w 0x2986409879a8f3b 0x298e4be86931385 0xaa23a3c6ff0e8d 0x29843d84a6584b2)))) (q (q (q (w 0x2026405880894cf 0x83237ec6fd0e45 0x274c3cd4723847e 0x1d4c40287288f37) (w 0x29c0d04a6983f2 0x29b6167820c94d7 0x832537c0b10551 0xfda45cc9711172)) (q (w 0x23641064a718ee6 0x1a4c48848d9934a 0x1a4c45049a59202 0x1bdc3984a739122) (w 0x2940d046f783f2 0x29d633e86b68e63 0x1c8a536c2d514d9 0x1adc35d85b90d02))) (q (q (w 0x27a43d8472383d6 0x29e652183c494ef 0x29ee48c80a7115d 0x166a53ec2dd07a1) (w 0x28fc3c44a7f946a 0x2a064098788947f 0x202c3d34a838f62 0x2a1e20f84a6950b)) (q (w 0x1c82544c67d0d65 0x2a3624a8a8b8f1a 0x2a3e4bb85eb12e5 0xcd2548c2e307a9) (w 0x412549c1eb03de 0x4161938513030a 0x2ca0c2ca8d0331 0x2a5625384a100ae)))))) (q (q (q (q (q (w 0xcd254bc3e30851 0x3840824a998636 0x88454c8a6c820b 0x1a4c4b84a6d9526) (w 0x8842eb4a939342 0x2a6e11082ac9533 0x129c252842900ba 0xe1443f4a9d8152)) (q (w 0xe144874a9f870e 0x1b2444f4aa190f6 0x2a9636489289547 0x2a9e1f183e90bb1) (w 0x662554c6c51251 0x29a41a14aab93ca 0x229c470801a94d3 0x24c445a801a955b))) (q (q (w 0x2a413082a8916b 0x2ac65038198955f 0x18fc32b4ab38536 0x289e2058a27156b) (w 0x17ea113c1eb044d 0x2ade32e8659088a 0x2ae618f86650611 0x2aee10c82d50555)) (q (w 0x21d255ec69512f1 0x2afe4848899027e 0x2b062da85b90d69 0x2b0e22184490cbd) (w 0x110c562c47b09ad 0x1fa2563c4a70952 0x14c447a4ac98df6 0x101426b4acb91ca)))) (q (q (q (w 0x204c3e84acd8802 0x2b3e21184a69027 0x2b461c6825306dd 0x1f42569c2b9078d) (w 0x2b56303864b13fa 0xf0a56bc24105dd 0xc841dc4ad99496 0x48408d801a95b7)) (q (w 0x2b7e2db864295bb 0x1c9c570c8030dd1 0xa72571c1f9000e 0x1cfc1e24ae584a6) (w 0x1ba40034ae78532 0x10ec54b46e98dd6 0x1f463e886088dd7 0x1f42574c8090fcd))) (q (q (w 0xcc25347018e02 0x12a437584a48fa3 0x2bae13f826c8dd7 0x2bb63ab880b0e81) (w 0xf42515ca2b06dd 0x2bc61748aef8772 0x23d2579c2010406 0x102a57ac91104a6)) (q (w 0x1bfc3ae4af7898e 0x7c42d985a48dff 0x1d763aa88068b4b 0x1e2257cc4650951) (w 0x1bec3b5478993fa 0x1540d046fb8fd2 0x1fac3eb47e980b2 0xa0414382a893fb))))) (q (q (q (q (w 0x2bf611c82a895f7 0x1f4a57fc2530c11 0x1d5c1b747d39016 0xdaa37cc6f906fe) (w 0x17b432b47578dfe 0x1dde3bb82989603 0x1e4e3b988030f25 0x1dcc3c2c8030f09)) (q (w 0x20ca22bc3f708ae 0xa5415d88f10572 0x2c1631086dc9607 0x2c1e48e86c71251) (w 0x12a2584c6210c99 0x14c2524b0b883e 0x2c3e1c68868961b 0x1282588c0b10949))) (q (q (w 0x2b453d4b138832 0x158c2944a7b9232 0x2c5e10382f8962b 0x195c32e82430bf5) (w 0x2c6e35e89289633 0x23e258ec20106c9 0xc943464b1f84a6 0x24b2590c6b30d76)) (q (w 0x80417a4b1b9636 0x2a9447c42f585ee 0x176c33a86b285ef 0x2c8e2ed86ba954b) (w 0x1acc35b82470bf1 0x2c9e13182ac964b 0x6a594c0b10951 0xf5241fc849107e)))) (q (q (q (w 0x1dca595c3d70642 0x1dce1fb800715c2 0x3d40778039006e 0xde0db812f0262) (w 0x68207ac1fb0035 0x176c35a41fb8126 0x297652e81f895c3 0x2cb64b6814510dd)) (q (w 0x10922d1c5b30b45 0x29e42ca4b2f887a 0x1614202858694f3 0x161e26085988b0b) (w 0x1fb2598c05b0951 0x12240674b338f76 0x27b42ca4b358902 0x1c7259cc195166f))) (q (q (w 0x10ec2eb4b3b9016 0x29541b74b3d888a 0x4fc5a0c195167f 0x2d161ca83c29687) (w 0x145a321c4870c85 0x196228bc5270a4a 0x2a0c2c84b4785d2 0x18125a4c4b10926)) (q (w 0x11040204b4b8c42 0x91612280298052 0xf4a220c5eb0cbd 0x2cec3d34b4d83aa) (w 0x53c2ae89d90f4f 0x138426d87729677 0x11540a0855c89b7 0x195c1458642969f))))))) (q (q (q (q (q (q (w 0x1fac3d44b518cbe 0x1f5e30585590fae 0x18fc2054b5388aa 0x2d5e4f6859896ab) (w 0x2042598b59832e 0x2d7609f819496b7 0x35406880250081 0x2d7e2b7855c804b)) (q (w 0x2a5257ecafd0559 0x2c325b0c4a7005a 0x293c2ca4b0d80b6 0x2ccc3dc4b638ab6) (w 0x177c25e86488f73 0x2d960ad81a09667 0x2d9e2cc8a830921 0x19225b4cb570329))) (q (q (w 0x55c4324b6b8962 0x2db60d781bb110a 0x2dbe10e85ef0ba9 0x16525b8c4af0b31) (w 0xb9c1eb4b738a7e 0x2dde25888f096eb 0xf4a5bcc239044d 0x6bc4204b7b875e)) (q (w 0x2dfe1ce8b4c96fb 0x21023bec77d07ed 0x292c36e4b81822e 0xe1c0e283c31707) (w 0x2e1e2558596970b 0x2d125c4c38711b5 0x14a25c5c7bd0ede 0x12ac2504b8d8066)))) (q (q (q (w 0x129401784a0971f 0x19243dc85909723 0x2e3421385289727 0x12845c88428972b) (w 0x2e464f681968853 0x89a5cbc4b10c99 0x165a5ccc3350062 0xd2c19a4b9b949e)) (q (w 0x17cc10e85d4973b 0x192457486d6973f 0x2e8e350869d1743 0x174c2ea80350849) (w 0x2e9e21185d8974b 0x27de2e989f70bb1 0x10a25d4c5eb0d65 0x165a5d5c4ab089e))) (q (q (w 0x2df44424bad8f62 0x6c56e810b16fb 0xdc2453c8e1114e 0xd3c46e4add829e) (w 0x2ec635e88f6975f 0x15725d9c23f0bf1 0x45c2a94bb5829e 0xfda5dcc529176f)) (q (w 0x2a0c2cb477b8ef6 0xfda5ddc0810926 0xbb440e47938f26 0x2ef60da81b311ba) (w 0x1eaa5dfc54d0d6d 0x274c3d247ab8f76 0x1eee5c585948f4b 0x274e46e83411701))))) (q (q (q (q (w 0x16625c5c4110921 0x107c2944bc18956 0x2f162f586569787 0x65a5e3c081032d) (w 0x1ada546c081151a 0xfa42d24bc9869e 0x9e11e80268b4b 0xc2211ec1f10b45)) (q (w 0xf9c278430983de 0x168e2dc868c89e3 0x10922d3c1f10b4d 0xf9c27a442587c6) (w 0x99e0f6826689eb 0x9b2134c1ed04d1 0x7b4135426d83da 0x13ce1f384f284d7))) (q (q (w 0x1a2a213c3e3084d 0x16e4347468b8b72 0x11ae1f2846a8d1b 0x17f22fcc5b50bf1) (w 0x16dc32245fd8b6a 0x19062db86408c8b 0x2ae22fdc5b50bf5 0x7b4575468f83de)) (q (w 0x2bae1f18b2e9573 0x116a20bc3db082d 0xf7422c445b87ba 0x9560f2825488b3) (w 0x19ea2f4c5ad0bd1 0x79c17e467b8b62 0x8560f1821485fb 0x18ba319c5af0c65)))) (q (q (q (w 0xf7c271462f8b5e 0x85e0f1821689c7 0x167a20ac3db0829 0x29459341e983d2) (w 0x1d2e0f3874a8b3f 0x2a72536c3c914d9 0xf7c26d4a9d802a 0x289e1048a2689b7)) (q (w 0x1a379c6f3000d 0x1bb400346f58dea 0x1bbe37780068ddb 0x7e2003c6f1000d) (w 0x1ca40fc46f18e4e 0x1ca639581f88e4f 0x7e2395c72d03f1 0x1dd41fb41f98e5e))) (q (q (w 0xfde3bc83f68e5b 0x1a5a397c7f90d2d 0x1fec34b47758fea 0x1a5e3fe86968ef3) (w 0x1c4238bc80b0e2d 0x1fac38547119002 0x1c363b8870c8e17 0x1c62389c7710e25)) (q (w 0x200c3df47198ee2 0x1cce40187328ee3 0x1f0239cc8030e71 0x201439d47bf900a) (w 0x1e1e40287868e77 0x1c9a376c8050dd9 0x20143964727900a 0x1bbe3fb86ee8e5b)))))) (q (q (q (q (q (w 0x1a394c7f70e51 0x1f8c39540078fc6 0xfde3f183f68e57 0x1c12381c7af0e05) (w 0x1ebc38447058f5e 0x1e063d787808e13 0x1bca3cbc7af0f2d 0x1ebc3bd46f38f5e)) (q (w 0x1c1e3b187068ef7 0x1bd23a8c7630ea1 0x7ac00d46f58ec6 0x7fe0ff801a83d7) (w 0x6a0f8c1f10035 0x7bc00d41ed83da 0x7f60fe801a83df 0x6a3b1c8b10035))) (q (q (w 0x220c00d47af917e 0x1f8e462801a8f83 0x6a3f5c8d10035 0x218c00d47f5919a) (w 0x1fe646a801a8fef 0x6a3fdc8c90035 0x34106401b9036 0x4e009820c801b)) (q (w 0x83200bc0170419 0xf840f4420d9166 0x24fc0b641e98b56 0x1ff61f4823c82db) (w 0x7c22d3c5b30b4d 0xf643b141f187d2 0x1ebe49e87ae8ec7 0x1f02106c93f0419)))) (q (q (q (w 0x250c3f147c1911a 0x1fae4a787ea8fc7 0x1fda3fac94b0fe9 0x254c3fc47f790d6) (w 0x1fee4a387fa8ff3 0x2a7200dc8250035 0x6945a148018012 0x20160d98b5a9007)) (q (w 0x2e2a405c3e3144d 0x2a143c5481b88aa 0x8042fd865e8f17 0x7ba431cadf0516) (w 0x1972435c013001a 0x22c61e68883890e 0x1932459c3690c11 0x1e9c0cb48bf8df6))) (q (q (w 0x23265458196918b 0x4ec0d048cd892e 0x15c23548d180f2 0x24f625384a111ab) (w 0x195c32f828b15bd 0x2a761c986f6944f 0x51436e8a570ab9 0x2ea252bc38d0ae6)) (q (w 0x12c0c44b2f8cfe 0x7c25a1c1570342 0xf525adc11f0232 0x1bec1e24b8b8756) (w 0x15cc5a74bcb870e 0x2f3e5c183c4979b 0x40a5e8c0e909e1 0x6240c680e1064e))))) (q (q (q (q (w 0x7a437a87c4864f 0x22fe45f83c497a7 0x2e225eacae90db1 0x297c4714b898d92) (w 0x6325ebc44f08aa 0x345564bd98276 0x2f760098bdb802e 0xf541ae835705c6)) (q (w 0x124a5efc8eb07a6 0x17ac5a848c99192 0x187c1578bce97c3 0x2f3e2f586570cbe) (w 0x2f8e08e81251559 0x239a5f2c2390669 0xdfc1ea4be78d8e 0x104c24a4be9855e))) (q (q (w 0x1e9c2ad407d80fa 0x2fb6091888497d7 0x15c0048a97094d 0x19243c4849097df) (w 0x2fc60ca88848f13 0x1f325f9c02d03d5 0x1dec3ef4bf58ef6 0x15c556462f8c5e)) (q (w 0xa1c1d38bda97ef 0x23ac1eb83d305ce 0xf4c14382f297b7 0xe6c1ea4bf987ae) (w 0x18843244bfb85c6 0x2ffe33a86b697fb 0x30061e386fb0c9d 0xf52601c34d1699)))) (q (q (q (w 0x38c0814c05855e 0x2212071c191031a 0xfcc2714c078336 0x1bd43c18799082e) (w 0x1574011804501ba 0x2f723c1c9c90ab2 0x6fc53c479991d6 0x1e4e3c984e297bb)) (q (w 0x164220bc023082d 0x4444204c099482 0xbb444288dd038a 0x197440e8bbd977a) (w 0x16442ca84ab0966 0x15fc2c0840a9817 0x160637b87e08aff 0x23ca3f0c1c50785))) (q (q (w 0x303e47b8c0d8d7a 0x156420684d90a51 0x14a407484f49823 0x10742f685d29827) (w 0x305e17683d4982b 0x23ba60cc41d0ba5 0x303c5d186210d8a 0x23c425888f311ea)) (q (w 0x306e06e84e29747 0x307632e84450cb1 0x7a427187970f85 0x2d7c2ac860501ba) (w 0x1b5c4038a4d1026 0x23bc22a8bb1183f 0x3086479861f0d8a 0xabc17683c711b9)))))))) (q (q (q (q (q (q (q (w 0x2d7c60d85589847 0x124c20b84909837 0x1974611881c882f 0x105c255858f0966) (w 0x1eb43d4876f0f1a 0xfdc3bf87951836 0x23a460f86270e5a 0x23bc607845511be)) (q (w 0x1a9434e8c210d8a 0x14dc298853b0d22 0x163e5d188f511e6 0x23bc22a87831691) (w 0x1ec45408a4d0d8a 0x12c42c886910d26 0x23cc47a88a511be 0xbb432f46278b1e))) (q (q (w 0x2e8e36288f28f07 0x102c36b863b11ed 0x23ac47084f709fa 0x3745e94c1b8c3e) (w 0x156430280450046 0x204c24884930aba 0x16443d88a81149a 0xc9c4324bd388aa)) (q (w 0x236c52b814f146e 0x23dc2ca81a30d92 0x18ec243848b1482 0x13dc60d840b101e) (w 0x156409d80dd0f26 0x23a447588e10aba 0xc9e30f88f311be 0x303c3bd86770dad)))) (q (q (q (w 0x201c30281e90f86 0xc9c3d48a4d13fa 0x23bc47a88df11d2 0xc9e30f88f30d8a) (w 0xffc2f686bd144d 0x12ac25784ad064e 0x229446f861f17a6 0x23bc22a86930b1e)) (q (w 0x23d434888ed0d8a 0xc9e479862711e2 0x1dfc27183f3082d 0x37400386ed0f2a) (w 0x15742ac80450046 0x2a0452684910926 0x1aaa011c5910f62 0x19742ed82ed13a6))) (q (q (w 0x1ed43ff88f50cae 0x3743c984fd1816 0x237c474855d0ab2 0x23cc36288ef08aa) (w 0x105e5de865c87e7 0x16543d88a4d07e5 0x12b4259881d082e 0xc9c01184ab095e)) (q (w 0x1a4c36288ef08aa 0x189c4788691142a 0x23d445288df0b1e 0x15bc5d8432791e6) (w 0x1242193c8f3064e 0x23ca1f9c47508e2 0xc9c20bc8e70d8e 0x163e1d38012864f))))) (q (q (q (q (w 0x1254248804908b5 0x48408a8b7c8093 0x11c4302445b914e 0x1bdc3e7460588f2) (w 0x19de51a85948c4f 0x290c2ca477f8db6 0x92a3e7c3c30f2b 0x10fc2ea424b807e)) (q (w 0xe145ee48a78bb2 0x295e524819493a7 0x42e08a810b1559 0x4e208ac8b30ab9) (w 0x304a082c3d3020a 0x289a20ec401083a 0xcd25bec3ff0bda 0x2a2c2494bb1860a))) (q (q (w 0x2f765f58194977b 0x165a5f5c6f70fe5 0xcdc1e14c0b9482 0x306e17683d6981f) (w 0xcdc60fc6750d69 0x1dbc40483c30db6 0x12ac2cb87bd0f66 0x10fc5904bcf979e)) (q (w 0x2f3e2f58bce9843 0x210404981c31039 0x221451b81a108b6 0x29c251bc1a311ca) (w 0x17a2611c0490f0a 0xd3c1e84bf597ea 0x309e51a86dc984b 0x30a62be838d0b2e)))) (q (q (q (w 0x102a615c337078d 0x150c2054c2d8bea 0x17c42e94c2f8a8e 0x30662f88c189863) (w 0x30ce2ba852d0b21 0x30d62e9843d1749 0x102a615c76f1855 0xf5a61bc54f0a9a)) (q (w 0x12044e54c3986c2 0x168c35b49cb8a16 0x30f61c383c29877 0x1ad261fc3870789) (w 0x2722620c6870692 0x155c621c529081a 0x2a94324455789b2 0x20243db8ac90dae))) (q (q (w 0xd2435b4aa58f66 0x311e19485a2988b 0x17cc624c3530d75 0x313613f82ee9897) (w 0x168a5e5cbcb0c9d 0x2d2a627c5f90406 0x48c5f84c519026 0x314e1c38a7897e3)) (q (w 0x197262aca4f0ab9 0x1a046224c578956 0x1974172881c988b 0x1b6a62cc4ab0966) (w 0x1a544764ad995b2 0x17ac5bb4c5b91ca 0x229446f88ed0046 0x12c43108b9296ef)))))) (q (q (q (q (q (w 0x15740a78bec98bb 0x31642c887b1149a 0x19cc18087990c7e 0x14ac29186c911b6) (w 0x2ddc2dd823d18bf 0x23ac4708519185e 0x17dc356845511e6 0x15bc2ed8c5d11e2)) (q (w 0x2dde19388ef0a56 0x23c45bb85eb18b5 0x23bc19385db18ba 0x1ad25bbc56f0a56) (w 0x165434087bd1856 0xb9417581c50f32 0x1e0c32f88dd055e 0x12c425988f1103a))) (q (q (w 0x229446f80230956 0x1ec2011c32711e6 0x31742c885bd18a2 0x7146294c518962) (w 0x1e643408c5e98b7 0x316c46e82e305d2 0x1b2451188db055e 0x23844758c2f11e6)) (q (w 0x15bc193854b1082 0x8c62888f10a56 0x1464193854b1082 0x8f422a852b0ade) (w 0x152c42080230b76 0x115419388e10a32 0x2ddc2b7852b11de 0x12c43108bd28047)))) (q (q (q (w 0xe1c5e74bd38ade 0x237442081c518a3 0x236c35a834f06aa 0xc9c47986c90cc2) (w 0x31762218b7c98b7 0x23c461a856f18b5 0x2294477852b17a6 0x1a544768b7711be)) (q (w 0x2e8c47b802311ca 0x1562011c8e1091e 0x2a0452689c90a3e 0x147e25885910f62) (w 0x8e47986bd0045 0x29342ac85570ab9 0x188432487e51502 0x155e2b784550962))) (q (q (w 0x237462c81c50b2d 0xd3c31f87b31082 0x1adc2058a8506aa 0x136433184e70ab2) (w 0x123c47588e1172a 0x17dc2fa8c450f32 0x23cc2ab88f10bd6 0x15bc4778455064e)) (q (w 0x2e2456c45578bb6 0xd3c42088dd038a 0x1aec33a833706aa 0x15bc19388f30d66) (w 0x155e47b8557114b 0x188428f851d0f11 0x176c2f588f10962 0x1a54476856f08aa))))) (q (q (q (q (w 0x23dc2ab88e5114a 0x8c35e88ef064e 0x1f62011cba311e6 0xd5435b43279482) (w 0x23cc0118be68a3f 0x155e2588bfc8047 0x3062452c39b07a1 0x1dc43784b778b42)) (q (w 0x2840e581a08ee3 0x51444288651713 0x17e25e9c13b029e 0x2d0c5ed4be78486) (w 0x221446e8865103a 0x6ec0e1850b0a1e 0x21042a881af038a 0x18dc2054b438346))) (q (q (w 0x316620f85d297b7 0x6bc51b8b6d08b5 0x1a2435b4a378a32 0xb34393874896db) (w 0x1d2621089f8859b 0x102a4fcc0970951 0x25c5564c5b8a0e 0x1e1422c4c5f813a)) (q (w 0xb1437b445994e2 0x31861aa86ba8f0b 0x297c3a48bf7094d 0x1ee43264bf7883e) (w 0x2f0c0748bf698c7 0x100420c8c1297ef 0x319e02a84a498cb 0x1284253805708b5)))) (q (q (q (w 0xb0416386f688b7 0xc36186874a98d3 0x192a635c44f0949 0x1ad41e885db055e) (w 0x236c1c388dd069e 0x23d41bf86210d92 0x19d436e87b71592 0x18843d988090dae)) (q (w 0x75c1e94c6d91de 0x2374432834f18df 0x1b2446d8387071a 0x31b447b486586fe) (w 0x31c61a783d298db 0x129403c80a1180d 0x1c94526855d089e 0x219436e8811100e))) (q (q (w 0x239c36488db17a6 0x301e01188e30d8e 0x1fc63bd87f10cf5 0x23bc3108c0711e9) (w 0x12ac260881d11e2 0x23dc5d18c6d0b22 0x23cc35e88f111e6 0x2e4c2558bd69747)) (q (w 0x1b5c36e869b022a 0x1ecc52688131012 0x116a08ac6210f62 0x4542ca85910956) (w 0x23c401188e3083e 0x116e34888ec822b 0x239c4778a13022a 0x1b2436386c511b6))))))) (q (q (q (q (q (q (w 0x1af45d188f311ee 0x301c40e411591e6 0x2a945d1c4ab0982 0x2f5e36288ef0c42) (w 0x45c2cb8a371081 0x2e82603cbf70956 0x1aec33a85db1746 0x23bc31083550d6e)) (q (w 0x239429988410d8a 0x14ac4788bd7180e 0x27625d1c02311c6 0x1e42524c078e4a) (w 0x23dc5d188f498db 0x31ce51b8b809747 0x1b74408872517e1 0x130440e886517a6))) (q (q (w 0x1a544728c730b2e 0x1b2446d802311c6 0x23bc31086c711ce 0x14ac4788bd70d8a) (w 0x2e8c47688f711ea 0x23c65f5867a90cb 0xc6618c84ff0fe1 0x12925d1c43f0941)) (q (w 0xc6436b4bd388d2 0x219447943198dba 0x219647986bd022a 0x1a64565853f1701) (w 0x277a08ac865022a 0x11f432b445f88be 0x130c2f58a5f10cb 0x149450d8be29597)))) (q (q (q (w 0x130c47088eb185e 0x238c47588e1185e 0x4cc5ef4a1b8046 0x19fc36d855106fe) (w 0x23741a786b50cea 0x16543d9880918a2 0x7145d74b818bd6 0x1e625a1c8411686)) (q (w 0x198432b8b9f0516 0x1ad42618a230d02 0x2d0c2a683550816 0x23843628c5d1702) (w 0x1a5447685eb11d6 0x286c47286c911b6 0x23cc01188e311ee 0x130c57b4a1b822a))) (q (q (w 0x2f0c3338c589447 0x19ca57bc5eb1752 0x139c33f86b7065e 0x131c2fa8a269687) (w 0x2cdc5074b818816 0x29c40e88850366 0x12944738079012e 0x1d2455684610d8e)) (q (w 0x8f45a18b810986 0x47436488db0d8a 0x286c57b88eb11c2 0x8c47188f3022a) (w 0x2c4e2638b12975f 0x2e043cc84c31569 0x2cbc6258c450d8a 0x238434a88ed0bd6))))) (q (q (q (q (w 0x1b1c23548ed91d6 0x23b647688e4956b 0x8c4718a1b175e 0xdc250dc11511e6) (w 0x1e4c18c80df0c02 0x15742cb84f90862 0x2a1440487b10ab6 0x283c38e871b14a6)) (q (w 0x207444281b3029e 0x239c03c8097014e 0x118423686c7094a 0x2d0c55688db1702) (w 0x23a4475811d0d92 0x238411e851911be 0x23d436288ef15ee 0x238c295874911ee))) (q (q (w 0x2d0c5c0481d8046 0x1b1411e881d0986 0x238c47588e115ee 0x23b429588f50046) (w 0x238c4798a1b0a56 0x8f608a88f50046 0x8f240ec2410cbd 0x42a11ec8f30d7a)) (q (w 0x154c22d841f143a 0x238c08a83ff080a 0x42e11e86990046 0x107c52f88d5094d) (w 0x1b14085845b11ab 0x8c47188f30d8e 0x27645f6410b847a 0x1b2436388db11ce)))) (q (q (q (w 0x1ef44208725146e 0x12ac26185910a8a 0x23cc47588e10216 0x14ac01188e3022a) (w 0x210602d81a08217 0x8f434c810b1429 0x2fdc2738a228217 0x116c47588e11786)) (q (w 0x218a011c02311c6 0x2194513445b88fa 0x116e22d8b1890c7 0x1b1449e843f144d) (w 0x131e26383ff0d8e 0x23cc08580231425 0x1662011c23d022a 0x17ac62c410b8f72))) (q (q (w 0x8f61128ba6822b 0x219611284230bad 0x8c47b856f082d 0x105e0748bc28047) (w 0x236e2e9844913ed 0x238e2f983630d75 0x1ad2473c41b1861 0x193a474c5f306a6)) (q (w 0x13042c388eb8f72 0x8e606802291db 0xcd2477ca5106dd 0x1a1c35b48f785f6) (w 0x102c24386569427 0x286e2f585d2942b 0x1b4250ec35f0d75 0xabc1e84a378c3a)))))) (q (q (q (q (q (w 0x2ab628685a294a3 0x318c2c34af78d6a 0xca435a4b438982 0x15f40de877e974f) (w 0x2f5e23f8074975f 0x193a5efc1450ab5 0x1aec5648be38bb6 0x2fb65ff86da97d7)) (q (w 0x2fc601880e903d5 0x1eea5fbc56f18a5 0x15f453c47bb8afa 0x291461f4bff872a) (w 0xe3436e4c0d8ade 0x314e12682a89863 0x2c225c1cb83187d 0xd043e74c638df6))) (q (q (w 0x52c37a4c738a7e 0xe3c1e14c75828e 0xc5436d433b8676 0x1bc263bc38f0786) (w 0x30fa63cc2b1056a 0x1bca63dc3871456 0x274a63ec149029a 0xce41e149d38ae2)) (q (w 0xad40fc4c7f8702 0xafc3c24c818562 0x15c45b147858efa 0x26e04d82aa9907) (w 0x3032642c2df0551 0x1642643c1c70572 0xaa262ac14f18aa 0x2a42544c8985a6)))) (q (q (q (w 0x323628184f09917 0x1d2a647c7b113d5 0x2ae41564c9181be 0x9b41534ab98556) (w 0x325616f82aa9927 0x2f4230ac6150cb9 0x11ec2354bd18a06 0x16545278558992f)) (q (w 0x326e54184929933 0x2e2a64ec35d07ad 0xe9c1e94b8b85c2 0x328605182aa993f) (w 0x354124844d0049 0x1a9e35386d6804b 0x65a651c14515a1 0x6f44304ca58282))) (q (q (w 0x32a6363889e994f 0xe34568875d1609 0x108404e84a69957 0x272c02985668843) (w 0x32b623384a10952 0x29fe2608a7f1609 0x2c865908c4f1649 0x2ada592cbf10a51)) (q (w 0x1dda627c20105a6 0xf123bbcb0904a6 0x39c0f74a2b9456 0x325e64b84a6995f) (w 0x16455c4cb19652 0x9cc5714cb3855a 0xb2c6318c3e996b 0x32de240856698c7))))) (q (q (q (q (w 0x32e60f681eb0559 0x2ca61f183e51651 0xdba65dc2dd03c1 0x11242eb4aed95da) (w 0x32fe20f85d8997b 0x84e109821115c5 0x166e58487b90b35 0x192a660c57d1955)) (q (w 0x1adc2ed867517aa 0x2b044d04bd58d76 0x1b142d2861c9987 0x331624084d68b4b) (w 0x16cc2da8c591321 0x33263368bc2998f 0x175a39fc73f052d 0x119c3f54ccb883e))) (q (q (w 0x333e1c68878999b 0x17a372c6e5188d 0x1762623c2850522 0x30fa668c02d005e) (w 0x46451d4cd38572 0x12ac6354cd5823e 0xdac10788f698d7 0x23de3a386ff052e)) (q (w 0x335e19a811f195d 0xa5a66cc5eb0ba9 0x2bba66dc2af041e 0x89c10182010472) (w 0x32f266ec335023e 0x2b0c5ed4cbd8836 0x338621f8a9699bf 0x2a5a671c2930025)))) (q (q (q (w 0x55c0d04ce5887a 0x50c077817899cf 0x50e2fa865681df 0x33a6041808f1031) (w 0x33a4447807f104d 0x33ae25a864e99d3 0x33b644481b31041 0x23fc447813f10d9)) (q (w 0x227409f887899df 0x15f42ca4cf1921a 0x33d6258849299e7 0x33de48c808f1111) (w 0x33e641a82db1251 0x2674009800d0fd5 0xb54167800c99f7 0xb541678cfa99fb))) (q (q (w 0xb54167886a99ff 0x340e140826c9a03 0x7b41534d05854e 0x7ac1068013001a) (w 0x22aa683c013001a 0x34264838013001a 0x2fca683c20d1a0d 0x2fce15482a700a6)) (q (w 0x341a684c0171a11 0x4c3e04d07802e 0x225c00b8897001a 0x4c00b88ae9a17) (w 0x22ba686c921001a 0x120c56f4d0f8156 0x7fa688c6590cbe 0x343a689c0a50156))))))))) (q (q (q (q (q (q (q (q (w 0x2ac0f64d0f814a 0xb4c15382ab04b2 0x345e45384249a2b 0x249268cc5a10bb1) (w 0x8ec1534aa99552 0x14142784d1b8482 0xab412d8ab89a3b 0x12cc26089649a3f)) (q (w 0x15bc2b8887e9a43 0x349610f82ac9a47 0x349e43e853f1075 0x34a64c5853f109d) (w 0x7a2695ca810925 0x1242696c6f70f8a 0x11542494d2f88aa 0x27c052801a9a63))) (q (q (w 0xd7c0064d338156 0x63c0f04d3586b2 0x34e62c2848c9a6f 0x348c438857d1319) (w 0xdf4366826a9a47 0x34ee364885a84d7 0xf5a69ec2d50419 0x70c5a14d3f86be)) (q (w 0xc41554d418a7e 0xb4c6854d438056 0x11245d94d4585b2 0x1aea6a3c6b50d6e) (w 0x168c28684011766 0x7c01e4d499a8e 0x1c0c0fc403d8872 0x2f405f8275007a)))) (q (q (q (w 0x134c1ff84d4807b 0x10e620284d084eb 0x9b2269c4b10b2d 0x80468d82ab00aa) (w 0x192a11dc2410476 0xe7c1e844d58bba 0x20762fb881c873f 0x224a68dc6bd113d)) (q (w 0x11542ae4d4b88aa 0x353e267840a9a9b 0x15224f1c2af13c5 0x328c1b78885049a) (w 0x32ba2a4c145071a 0xaac19a80a9015e 0x204437f85489aa3 0x91c22485fc8a93))) (q (q (w 0x7d417e4d538d62 0x1bcc39b874f042e 0xdac1b7802101b6 0x27a43aa82970532) (w 0x7d612983c10eca 0x1d5414c804506dd 0x7d43b2804593d2 0x1120fac2530782)) (q (w 0x94c303404584a6 0x35562b788928e9f 0x5c26abc5f30ba9 0x81c1db4d5980b6) (w 0x1b2c44d43b5876a 0x24f42ab888e876f 0x12ac2fc83ff087e 0x227444d86210c92))))) (q (q (q (q (w 0x15244434d5b8bb6 0x226c36388930d92 0x28c57d45498d8a 0xb2c44288191abb) (w 0x21841d588890576 0xa1c2ab888f0a92 0x203456486c51136 0x1b644068ac91ab6)) (q (w 0xdfc44e862117aa 0x226c36382010bb6 0x28fc40d45498d8a 0x2e542b788910db6) (w 0x22642558a23111e 0x152460e85eb0cba 0x19fc33188931136 0x225c44686c70d8a))) (q (q (w 0xa1c147867506fe 0x1abc35686df1146 0x1abe1a788a48a93 0x2c9240dc34f0669) (w 0x11142fe4035806a 0x8241478ab6910b 0x2f561a786ba947f 0x356e298853310b9)) (q (w 0xf5a6afc53f1099 0x3ac1844d618696 0xaa2075c31f0cd6 0x19ae22285f90caa) (w 0x357e6ad8d5f12f5 0x25626b1c455136d 0xcd26b2c84b0a66 0x4743e04d67863e)))) (q (q (q (w 0x14a421f8b949ad3 0x35b629988569ad7 0xf426b7c53310b5 0xa9a6b8c2cf075a) (w 0x39c1844d7380aa 0x1b1444f4d75866a 0xeac1d38d0a9aef 0x35ce6b982aa9af3)) (q (w 0x35ee17482e31a15 0x344435a850d19bd 0xdd419a4cdf8d76 0x8fc1554d7d9aea) (w 0x19ac2534d7f8486 0x11ac4e64ce199c2 0x6fc6064d8187fe 0x36162fb8d109b07))) (q (q (w 0x34d400980170ff5 0x34d61af8359132a 0x361e294843f0d75 0x362629586bb1abd) (w 0x10242da85510d65 0x85a6c5c4030b72 0x1f2c399872d000a 0x16b411685e90f92)) (q (w 0xd841ce83d2800b 0x6d40e3881886c3 0x1de02880768f93 0xcb26c6c6890815) (w 0x1b6c07682fb0cea 0x294c404817906da 0x29620bcc38d0e2e 0x154252cc385037e)))))) (q (q (q (q (q (w 0x169a6c7c3ff080a 0xf9c5f845a787d2 0x2f462918bd097e3 0x2f5a372c5110dc9) (w 0x16dc3214bd780a2 0x2ece2da8bb28c87 0x335262fc0a318bd 0x1f246764cd58246)) (q (w 0xd860ea836099db 0x361a435c01710d5 0xf7c3c94d878a8e 0x1fc62d887f08f27) (w 0x351a22cc3dd08b1 0x6fc5ff4d479582 0x36161008d8497ff 0x84a656c0151959))) (q (q (w 0x834435421383c6 0x36462a38c6490d7 0x31ca627c209189d 0x2c46584c73838a) (w 0x338657e8ce09963 0x158602d856108d5 0x2422684c9071a11 0x340c1524d938d2a)) (q (w 0x365613e8a5c9a07 0x15f46cbca410b29 0xd141d483d09b33 0x20e26cecd071b37) (w 0x21b26cfc96b0966 0x9b26d0c8170966 0x368e1538d73050a 0xf426d2c6c71125)))) (q (q (q (w 0xffc56f4da7868a 0x21bc614897c9b53 0xd2c1a287989b57 0xc2400582268f33) (w 0x36b618d8d7d044f 0x36be2da85b70cb1 0x19626d8c66f0b4d 0x36a42fd46e38dc6)) (q (w 0x1ecc4048b049b53 0x36d6363891c9b67 0x343a6dbc2211a8d 0x360454b4db98232) (w 0x1baa658ccb11b77 0x8340f54dbd80ba 0x21a26e0c0131b7f 0x18642d34dc38376))) (q (q (w 0x175445385fc9b8b 0x176c2068a988bfb 0x26bc2ee89c29b8f 0x372e2b8882a9b93) (w 0x129a6e6c6c71315 0x7345bd4dcf8146 0xde021803696f7 0x40a313c6270bd1)) (q (w 0x8e46be4dd18a2a 0x375611c8d749ba7 0x7aa6ebc1cd193d 0x32e26ecccd7043e) (w 0x1f026edc119023e 0x1f426eec0af0152 0x32bc19a4ddf815e 0x378e18085a69bc3))))) (q (q (q (q (w 0xc043408db70669 0x379e00b8cb89bcb 0xb541068cfd0026 0x5c3f14de9859e) (w 0xb541678cfd0026 0x4c00b87f89bd7 0x37be4d08ded801a 0x9041678345069e)) (q (w 0x37ce584892c9be3 0x37ca68bcd170bb1 0x1baa6f9c7e50d7a 0x376a6fac00908d2) (w 0x2d0a6fbcb290162 0x2b342a84df98c42 0x37f622a860a9bf7 0x122c5134dff9026))) (q (q (w 0x1a0c3394e018cae 0x380e2b7892c8d07 0x1025dec4551779 0x132c0ed4e05889a) (w 0xe6c1cc8d069c0f 0x382e17186ae9c13 0x9ae00880e504d5 0x33ea706c6cd0b4d)) (q (w 0x38464ce8e0f802e 0x34009801703e1 0x8842fe4e138b66 0x385e17f886a9c2b) (w 0x4c70cc01703d5 0xb3c4524e1b841a 0x387e28385a29c3b 0x388643e85731315)))) (q (q (q (w 0xf42711c72b0ebd 0x2e8a712c35f05aa 0x134a5d1c5f9088a 0x2ba45844db39b66) (w 0xbfc1be4ae9960a 0xb9c70b4e278742 0x75c1ea4e2985c2 0x5760ae837c9c57)) (q (w 0x1762716cc690ef9 0x14940934e2f9c1a 0x35a60928d689c63 0x38ce342850b0d6d) (w 0x111622284430d75 0xdf2713c15f1c4d 0x20f271ac30301ca 0xaf440c4e37822e))) (q (q (w 0x36a66d48d109c73 0x2f5271dc2210669 0x38f62fb8af795ee 0x38fe44f86c51135) (w 0x17cc35a8aad0d75 0xd4c709435f86be 0x141c5c64e418692 0x216a721caad0b46)) (q (w 0x391e42b8e458d8a 0x392608c811f107d 0x214c0098017107d 0x1fea429c853001a) (w 0x265400b8013001a 0x5c00681ec9c97 0x4c00688b49c9b 0xf42727c95f002e))))))) (q (q (q (q (q (q (w 0x194c35a4e5185d2 0x115464d85928ca7 0x128445a84b30106 0x251c45e86550a56) (w 0x1b042b486b50d6e 0x6c32986e70d7e 0x5400c83e511c2 0x164e0d1800f07c6)) (q (w 0x283c470c13f10e1 0x48c0ed4c9b832e 0x17d42bf81330aa2 0x38cc66186b50d6e) (w 0xf4c2c986990dce 0x194c53e83d105da 0x1a1c707457f87a2 0x39442bf85b90cfa))) (q (q (w 0x307a2bfc3d105c6 0x1af467d45938bb6 0xeb434c8cc3002e 0x1ad2329c57f0752) (w 0x194c2bf85f70dbe 0x194e33e86b48aff 0x2cea33ec14f11c1 0x20c4b348e188aa)) (q (w 0x33ee55e89aa983f 0x383a719c34f0afd 0x1b9c17185b9064a 0x1b9e35e8b470cb2) (w 0x22f2728c3451c1d 0x5c00687f70ae2 0x15c443d4e538026 0x205272bc9891cab)))) (q (q (q (w 0x26fa72cc1bd0376 0xd2c7284e5b8a7e 0x2400780349ca3 0x39462db8e50806b) (w 0x39760a2814f10c1 0x394272fc14110cd 0x1b9e35e86e70c7a 0x283a1e4c3c90dc5)) (q (w 0x383a728c299140e 0x2624728807f105a 0x1af43608d7b035e 0x94c42982ed055e) (w 0x1b0c68486bf1c96 0x4c00d4e0f85c6 0x393c20180831cc3 0x48c2ea86eb09a2))) (q (q (w 0x158408c811f0662 0x158624080790342 0x1644731ca770531 0x12ac2b4853f0ac2) (w 0x214c1298e0f1bde 0xd143cc8e4b1a12 0x169c3618e33069a 0xabc5a386bd0d7e)) (q (w 0xb8c16e82ed079a 0x1b9c37086570cb2 0x343f143c98792 0x15864c88013002e) (w 0x1b861e486e307a1 0x124a371c07f1069 0x2e62373c299148e 0x39423ccc3d31b5a))))) (q (q (q (q (w 0x1bac4b34b4780fe 0x11542ea811f0246 0x157403c820f089e 0x1d0c3d58a17052e) (w 0x1eae12987590eb6 0x362414b8d970e89 0x43c091820f0346 0xbec1bf833507a6)) (q (w 0x94c3d5837106de 0x51443d47ab9caa 0x1afc2d389b30f56 0xb7401182af0d7a) (w 0x243c1e48b7b0dc2 0x1b044c486c30d7a 0x6cc5a343c98d7a 0x26cc41a889f04a6))) (q (q (w 0x243c17682af0f57 0xb7401183c91312 0x1b0c36086bd0dc2 0x132c32f43c98d7e) (w 0x383e04789ee8dc3 0x11c65a4e5589a6 0xf1265ac29b052e 0x132c32d4e658576)) (q (w 0x28762f98a1c9ccf 0x2aaa734c08f1565 0x1fca735c2b900fe 0xc4417e867b0ea2) (w 0x16e42da86b28cf7 0x1540258ce28ea3 0x104422a89a68fe7 0x249a671c4950926)))) (q (q (q (w 0x1d3a736cb03138e 0x35cc66b4e6f8c42 0x39ce17083d49ce3 0x157258ec2071639) (w 0x15a40c648ef91de 0x53c03f81969ceb 0x2d1e1298b469cef 0x256450780791399)) (q (w 0x1d6c22784550dfa 0x1dea73cc36f11de 0xd043f04e7b8aea 0x2a761c78a9c9cfb) (w 0x1df22c6c58d1609 0x2dc273fc5790aea 0x15e473d4b718a76 0x19e633c8d2c9cf7))) (q (q (w 0xa5c14c8021042d 0x192421b85989a5b 0x1a9c2c84e81897a 0x3a0e73d86d68d4f) (w 0x15e42ba84b108ad 0x2c145848e810ade 0x1db44048ac91482 0x18841e287670ed6)) (q (w 0x1bc43998d2c88af 0x3a1e04f81a09d0b 0x25b2318c4790c61 0x3a2e2b78e898d8e) (w 0xaa2746c56f0b2d 0x371c24a4e8f8152 0x3a460578ab89b8f 0x2fc2749c15703f5)))))) (q (q (q (q (q (w 0x1a7436d4e9588ce 0x203c3528d969d2f 0x1f3a74cc6db15b2 0x1a7e74c869f0d3a) (w 0x25c3e7c4670949 0x3a6e0a586e89d33 0x355a74ec5eb0d69 0x4fc4374d578436)) (q (w 0x3a86365896c9d3f 0x3a8e36e86010ab9 0x3a9627c84310f25 0x314a753c3ab1171) (w 0x314e0cb836f00f2 0x2d32754c0790555 0x7e21abc3a706ae 0xca41dc4eab9cf6))) (q (q (w 0x2ba62608ae89d5b 0x314e39286ff18a5 0x66a753c3a71d4d 0x1b144ba4eaf94aa) (w 0x1a041ac86b69d63 0x3a362608e8c9d67 0x3ac275ac3591bad 0x1bf40ca4eb7960a)) (q (w 0xe3409f836d0eb6 0x53c2b78a569d73 0x3af63d38b4e9d77 0x25e25efc57117bd) (w 0x143c0c84ebf8d7a 0x3b0e260864c9d83 0x33164e68cc50949 0x32725c3cb870cb9)))) (q (q (q (w 0xeb445c4c9d839e 0x2b0c243840a9d8b 0xbb43704ec78cba 0x3a6e0a38e9a9d93) (w 0x1b6a765c6210c95 0xaf45844ecd8ade 0x3b161d48ec49d9f 0x3b4604480850de5)) (q (w 0x193432584330bd1 0x3b1a769c27904fa 0x281c14c4ec78a16 0x3a2e745869e9dab) (w 0x31cc76bc10f1099 0xe1c363896d0ade 0x3b66448897b1202 0xe1c0da8e8b12f5))) (q (q (w 0x23ba4bdc90112fa 0x25ec76c4e8b88aa 0xdba4bdc97912fa 0x293476cc8091d46) (w 0x3b6e3b287670eaa 0x2ed42cb8e791755 0x1ef440882211d46 0xabc6298d510f5a)) (q (w 0x3b6c1e18c3f066e 0x25d44b6856f029e 0xe1c49a86c50d8e 0x2eae0da890112fa) (w 0x53c2b78edb1d61 0x39e622a8bb49aa3 0x1b1462989750f5a 0x30fc1578901029e))))) (q (q (q (q (w 0x25f41c3856f1aa2 0x2eac4ac81b51202 0xd4c45c4bab9d12 0xfdc3974c538692) (w 0x2eae5d588908e5f 0x113c4038a4d1769 0x17d430f84290dba 0x20a426586e10cba)) (q (w 0x314461f8cd3055e 0xe1c49a856f1aa2 0x25f44808e89036a 0x2eac472889112f6) (w 0x11422b86089db7 0x1d9440982530c42 0x1161c382bb078a 0xaec1e28d511d11))) (q (q (w 0x25f41c38edb12ee 0x239444881b51202 0x37c33d44579756 0xdb42ad86db09fa) (w 0x1c745298a851012 0x35462b7814f141e 0x197432f863f1859 0x353e2668d4e985b)) (q (w 0x35447444edb985a 0x239422b8959011e 0xe1c44881b51756 0x25ec34c890112fa) (w 0x2e1e30f8b8688af 0xb4c3b68b851482 0xd5462983c3109a 0x24044be8387066e)))) (q (q (q (w 0x14ac6224bab92f6 0xb4c16c8bf71172 0x19ca629c901055e 0x1a041998d5197a2) (w 0xaa412c88b90e46 0x2946298e711b0a 0x1ff45d581191bb2 0x15bc62889350d8a)) (q (w 0x25f422b86c712da 0xdaa5d5c90112f6 0xc443178c5384a6 0x11dc27f87f103ee) (w 0x1d5440486dd0db6 0x2fdc3b287670862 0x15bc1c383c5181a 0x29045c386dc8623))) (q (q (w 0x13fe3b3876d1012 0x17dc45c83011731 0x2e1e32e865f0c72 0x202436d8c7711e1) (w 0x165c20587b309ee 0x3a2625584cd099e 0x94c40882fb0ead 0x17dc4ba86dd1732)) (q (w 0x197432f8b870c3e 0x13fc1e18e89066e 0xae415a82b11052 0x2eac4728311055e) (w 0x1b1c4b6856f18a2 0x22dc4b8896f1266 0x24044be8387126a 0x13fe323897b0d32)))))))) (q (q (q (q (q (q (q (w 0xdbc1b580db0619 0x1d5e0e28ed6861b 0x3ada27fc45709fe 0x22e25c3c7671012) (w 0x34cc10c82a904b2 0x379408c8e711bb2 0x30fc19b82af0596 0xe1c49a8b870786)) (q (w 0x15bc27f89771202 0x25ec22b86c712da 0x114758497b92fa 0x25bc499897b11ca) (w 0x13fc4bb897d1202 0x28ba22bc4570eae 0x350c65744ff8bb6 0x1d5e11083351ae6))) (q (q (w 0x25e2472c07f1051 0x324a22bc91b08ae 0x3afc22b497b9ae6 0x2e1e0848a3a88af) (w 0x29d4329844917cd 0x17e422486b69757 0x18ca5f3cc410d0e 0x133c32f45818b02)) (q (w 0x153c35d46338bda 0xcd22a7c3550be2 0x283a649c31b0642 0x115457f4de5811e) (w 0x39c610c8d7495ff 0x285a744c5bd0c95 0x39da576c25315da 0x196275bc56f166e)))) (q (q (q (w 0x1c945ae4cdf99be 0x39cc45c4ebf8f7a 0x115c1a2834b1d4e 0xf5c1738ea69daf) (w 0x3b5e22b8ed707a6 0xd2c45c8ec51ce5 0x3b12739c457068a 0x39cc1e983d705ce)) (q (w 0x1a4c4df4e7388ae 0x270c2b7898a9dbb 0x3b864f785989dbf 0xa72771c4b70fe1) (w 0x1df2503c199140e 0x146c5ee4ee58972 0x1c940cc4bdd9672 0x166428e81849dcf))) (q (q (w 0x388c1cb418593de 0x3ba626089bc9c47 0x28ca57ec0a915f9 0x14ac5d74eeb80fe) (w 0xa1c5164eed8cea 0x2bc1564eef851e 0x3bae15c8eea9de3 0x348441384b11065)) (q (w 0x3bce0a08b389a43 0x31f277ac5f30bad 0x12cc4ad4ef78112 0x3be62ca85990ade) (w 0x1ad428584490aa1 0x3a744c14efb8d6e 0xbac32f4efd930e 0xaa277fc4cb0bee))))) (q (q (q (q (w 0xcf40fc4f0185a2 0x3c1604781989e07 0x3c1e16b82190555 0x393610680131c99) (w 0x3c26343835b0d6d 0x3bca785c63d0cb9 0x20c5734ef38ae2 0xaec5cb4f0d8572)) (q (w 0x3c3e0f58334972f 0x3c4648c80831041 0x3c4e5cb87b909a5 0x3c5626987b916d5) (w 0x134a78bc2bb19ed 0x2d7a78cc4b111d6 0x15bc4154f1b88aa 0x35544514f1d9072))) (q (q (w 0x21e40a089869aab 0x3af675e8ca49e3f 0x15dc3be4f218ae2 0x1c9465245778af6) (w 0x3c8e0a78bdc8af7 0x3c8a792c4b3190d 0x35d2793c82b1e3a 0x17ac35d4f29843a)) (q (w 0xfa41f185d29e57 0x302e60587ec9e5b 0x262443d814117b9 0x3cc670b8b989e5f) (w 0x3982799c0710319 0x21ea730c00d002e 0xa145164f358afa 0x2400581709e6f)))) (q (q (q (w 0x36366c686b69e73 0x3cca79dc6850d6d 0x30dc09c4f338762 0x3cfe15c8b469e7b) (w 0x3c8a787c1ef1e1d 0x262c4e18f418ade 0x3d1657a89b49e87 0x556377871502a9)) (q (w 0x1f02377cedd12f1 0x18844b247158212 0x5c3fb4f4792c6 0x22627a4c013001a) (w 0x3d364508f4b8d22 0x4c00680170fe9 0x22ec49b8a5c9e9f 0x252452e4f5192fe))) (q (q (w 0x34427a9c8cb132e 0x26127aac659051e 0x6227abc9b70ade 0x3327acc3b3051a) (w 0x4d609a8c3700d2 0x2ed27adc6810d69 0x6a44344f5d8f16 0x2b761298adc9ebf)) (q (w 0x2d3a7b0c57110d1 0xa3c32c4b4f8ae2 0x3d9613f8e4c9ec7 0x209a2bdc57b0f59) (w 0x326a7b3c88f1cee 0x224c438808f0352 0x26d27b4c90312b6 0x32927b5c91104a6)))))) (q (q (q (q (q (w 0x20c27b6c5711492 0x205a7b7c81f04a6 0x37ba7b8c1a90366 0x22727b9c3ad0752) (w 0x328c4c54e399c72 0x24444da89c310fa 0x228409f8ad09eeb 0x3dde48889c310fa)) (q (w 0x258a7bccca51ed1 0x26c27bdc8ff142e 0x228a7bec90d04a6 0x2f327bfc913141e) (w 0x29541b5457b8af6 0x81c1794bcd8332 0x76460d4f818406 0x3dc465388189f07))) (q (q (w 0x1eae3d5890e994f 0x226c43b81a91cd1 0x23c4434f8592c6 0x1ddc44e4f8791fe) (w 0x39527c4c8871146 0x21bc4ac8f8b8afa 0x3e3608b897712fa 0x3e3e4b282bd104d)) (q (w 0x3e4608b8f8d1121 0x219a7c9c1a916b9 0x326e64d8f799ef2 0x7aa7cac69312d1) (w 0x4fc40b4f978212 0x3e6667882bd103e 0x2c1274fce9f1201 0x397c5ee4f9b900e)))) (q (q (q (w 0x15c443e4bdd9e46 0x3ada7cecbdd0d26 0xb8c1e84eb78366 0x6d40d788449f3f) (w 0x6d40e2883c9f43 0x210c6f2883c9f47 0x27ba7d2c84b109e 0x20d45058fa780fe)) (q (w 0x22f27d4c5331372 0x3eae00b8013001a 0x3eb64c58ef310f9 0x3ebe0d781a91075) (w 0x3ebc41e81bb10c1 0xf4417681da9f63 0x26647a74fb387a6 0x3c142588b569e9f))) (q (q (w 0x212c29f89689f6b 0x3eae4c08faa9f6f 0x37947dcc53f1221 0x3e966948fb71f4a) (w 0x20527ddc53f1bdd 0x3edc25988370a7e 0xdb27dec5950b2e 0x20a2596c901165a)) (q (w 0x39827dfc84d0386 0x70c40b4fc1905a 0x269272cce591076 0x3d0e28c86931e86) (w 0x3f0e0cc807f103d 0x3f1642f853f1385 0x3de64438f871ef1 0x29ca7dccfb91085))))) (q (q (q (q (w 0x1ef439285191e0a 0x3f262be887c9f8f 0x3f2e436857d12d5 0x367a7e1c9d91f85) (w 0x3f362cc85950ade 0x1c946f28ebf10d9 0x15bc7e24ebf8f7a 0x14cc4be4fcf9f7a)) (q (w 0xbb47a74fd190be 0x3f244e14fd385c2 0x3f3e7e78fcc9f93 0x34fa7eace070cb9) (w 0x3dfa7ebc2e703ae 0x1ecc39288091d9a 0x75c1eb4f7f8f7a 0x2bda7edc2e71fb3))) (q (q (w 0x80c11c82431762 0xec0964bb18696 0x3edc25889d69fbb 0x20f27efc5950b2e) (w 0x20527f0c1b30386 0x3f8e7f08819035e 0x26d27cacf9512b1 0x260a7f2c9bb0b36)) (q (w 0x26ba7f3c96d0d2a 0x21527f4c97d0d2a 0x1a4c4b64feb8a66 0x1a4c4374fed9316) (w 0x25d27f8c87d1fdf 0x3dd4349886f1946 0x3fce7f68a63134a 0x3fd642581bb10d9)))) (q (q (q (w 0x3fde4bb86931375 0x1d6c52085910962 0x3fe669186c51fe6 0x242a7fdcc931ae9) (w 0x3d1c36e4ffd960a 0x1c740ca4fff92d6 0x2c02800c13f02f2 0x1b5c2a8861f088a)) (q (w 0x3a7435d86750a1a 0x144c08150038bd6 0x2762289c187031a 0x259a59bc56f166e) (w 0x17ac3c150058d8e 0x1bbc41a8cfb1372 0x401425984b10d8e 0x1e0e2cc84ab0a32))) (q (q (w 0x2e6419a8225024d 0xb841718d20a00f 0x402e36386eea013 0xeac715500d8a32) (w 0x40361a7900c9c57 0x1c948028f051951 0x1e0e3c1900f8f7a 0x2f54808c6890aa1)) (q (w 0x2df474e85eb15ee 0x1b1c36586ef19f6 0x4056661886aa027 0x405e0eb82e1079d) (w 0xf4c1d583a71c21 0x1b1c44f8fa903ae 0x4064363887aa033 0x12ac09485192026))))))) (q (q (q (q (q (q (w 0x306e0eb8c1aa033 0x20d280cc57d2031 0x404e80986c70996 0x1f144d981e91cdd) (w 0x233c4dc8c750d96 0x404c363890f129a 0x66403f80890f8b 0x1a540948519032a)) (q (w 0x1ec439288131952 0x1e0c80c85990f7a 0x6bc6544783a01a 0x403c2ca47838f06) (w 0x1a543e2500d8f06 0xd3c80547c58a32 0x66403f80890f8a 0x1c940948519032a))) (q (q (w 0x16543d888130f7a 0x1e0e654900d0f06 0x6bc6bc8c7114e5 0x14643c181a31f62) (w 0x1b1c4e047838252 0x2f523c1c7830f8b 0x40363308ca9986a 0x3f9c4c48efd0bd6)) (q (w 0x403e323834f1272 0x23fa809c7251e09 0x15bc79185951c1e 0x3ed44c35019835e) (w 0x146480c895b201e 0x2f52807c695035e 0x17ac263867f0aa2 0xd3c7f389891dfa)))) (q (q (q (w 0x1c947e14efd8c8e 0x2f742ca8c1b0f7a 0x1a5428c8efd0ade 0x3eaa77ecf43069e) (w 0x3c7280cc3ab074e 0x30940eb82af1686 0x3d5c310901918e2 0x348c4c489870d8a)) (q (w 0x3c8c486501b8ade 0x4064638501d930e 0x3e4c793887103ae 0x1b147fe4f279e46) (w 0x75c638837f121e 0x3c9c481881f17ba 0x20240cc807f203a 0x16543de87b30e4a))) (q (q (w 0x4a48078efd2036 0x3c9e0d787831e86 0xdfc19a8cdb1849 0x94c56e836f05f6) (w 0x1c847ab8a530e86 0x27640a786c50e3a 0x244c4c689c11e46 0x1e0c7a1834f1e4e)) (q (w 0x2cdc4ad4cdb835e 0x106c5b04f2791fe 0x1a2419a8a230aa2 0x306c57b8bd5063e) (w 0x3ff61a78e9d0bd6 0x3b866748d211dc1 0x2bbe1738fd715dd 0x1b2c3638d850ddd))))) (q (q (q (q (w 0xaf46fc501b85d2 0x6bc3638fa89bf3 0xd2c100820315de 0x402c28c86d32036) (w 0x14cc3698cdb0a32 0x3d5c6fc8986a017 0x406e369856f1e3a 0x6647e1807f1055)) (q (w 0x407e3de87251f87 0x1b1480d90218b2a 0x2bbc29981af1f52 0x402c7a1900f1dfa) (w 0x336c10182010696 0x14cc0d781290da6 0x2bbe1d78c6e8da7 0x21ea637c6bd0ddd))) (q (q (w 0x26247d48ef315de 0x6bc1a7857f0d7a 0x336c3608c6f0a66 0x2b722bfc5330a32) (w 0x26dc38e82fb14a6 0x87436289d9066a 0x1f144e089af131a 0xd2c34a81af1226)) (q (w 0x80c7948cfa8f8b 0x15fc1a587c50d7a 0x1bba2bfc5190da6 0x75c7d446d38d92) (w 0xe744048c712006 0x15bc2ca8f2f0f66 0x33ec4e086cf1312 0x6bc094834f0d92)))) (q (q (q (w 0x1b4c2bf85330a32 0x15fc361857f0a32 0x401c00c8ffc8aff 0x2bdc194831f1f66) (w 0xd3c5608e9d0bd6 0xf441d5886e8f8b 0x25f448082e31d72 0x3a9c1e84c6f9172)) (q (w 0x12c43bb8dab055e 0x25d44bb808f0c42 0x336e4be890112b2 0x6640ca808f19dd) (w 0x130415e87769b57 0x75c76b4efd80fe 0x32b40f888da9daf 0x49420f8bc3023a))) (q (q (w 0xf4417381da9e87 0x80410183b907a6 0x2a146a68eb09f53 0x53c2b78de50e3a) (w 0x25b44be890112b2 0x1ad42a385f89d63 0x3da27fec34f1792 0x1ef43928f7913b2)) (q (w 0x3de62b78e549ed3 0xeac1e88289031d 0x34242b78b3aa00f 0x3f7a805cfab11b2) (w 0x6427b4cd231ed2 0xeac0358293079a 0x3f1475d8d28a01f 0x115480550239f72)))))) (q (q (q (q (q (w 0x40967d58e4f1c96 0x2642813c44f1675 0x21ac6f790298d22 0x367c77c882aa057) (w 0x1c6c3d885991f9a 0x26346948ef89f9b 0x3f3e7de8fcf1e3a 0x3dd2816c583031d)) (q (w 0x1c6c52987b116e6 0x2d8a5b9cd230e3a 0x37bc2b7814f0a7e 0x6bc7d588d91a12) (w 0x33a44f78fce96c7 0x25ac7db8f26a05f 0xeac1d39024a063 0x40c473482af079e))) (q (q (w 0xcd4107902f03ae 0x405e1d59016a067 0x40d633185231791 0x40de35a85cd0ce5) (w 0x76c55983ab14a1 0x294614a8bf919d2 0x40e629486ad0ba5 0x40e429285cf17a9)) (q (w 0x40d440d90370cc2 0xccc29285d8a077 0x40ec33786651792 0x40c40478c9aa077) (w 0x6bc094903316e6 0x23c5b981989937 0x40bc81885fd1836 0x40ce0d781290666)))) (q (q (q (w 0x3d8e1718f6307a1 0x40ec64d866f2065 0x6bc2bf86c71d62 0x38ac5b94c9b8d8a) (w 0x4094170808f0332 0x6bc094902f2062 0x326c1a2834f1c57 0x23f264dc6c50d8e)) (q (w 0x165476d89391d7e 0xf441d58d2303b6 0xb8c295854307ae 0x199480a8bc91ffa) (w 0xd3c5608b990602 0x3ac409482950d32 0x326c0d7857f0d8e 0x2e641808e2a9d7f))) (q (q (w 0x326c36286c7052a 0xd147154c9b9d7e 0x1b1c3628ebf1936 0x3ea47ed902e9937) (w 0x3f6e1a5903b1d7f 0x3b84812c2e91b09 0x361c21385290a56 0x3f5c09286c5206a)) (q (w 0x3f6e7ed834b1f52 0x40ce1738fd91f51 0x326c1a58fdb1d7d 0x15fc0d781291d62) (w 0x14f43c94c9b8d8e 0x156c2ca80df0a72 0x294c54287b115ba 0x3aec38e871b08de))))) (q (q (q (q (w 0x15bc0d789d91676 0x3ac64ba846f829e 0x25f44b789010d8a 0x406c7744ebf92da) (w 0x3ba62cc85951e3a 0x20ac40f8add1061 0x1c9437f819900fe 0x26327edcee90f7a)) (q (w 0x3f5280dc913029e 0x30941eb83ab051e 0x21ac3328ffd05c6 0x2b0481d8b990602) (w 0x3bf441b5035852a 0x3f1429f89d7136a 0x4a47ed903d9f72 0x16a4237503f835e))) (q (q (w 0x392c46c8d092083 0x349a821c86b1f56 0x3eb2822cfb91f26 0x65455f90450d22) (w 0x3f4196504796e6 0x31641f486611446 0x41261d383d10caa 0xb8c32a8e1318b1)) (q (w 0x413675d8d08a097 0xf441d5901911b2 0x412e25590492096 0x12a44159027103d) (w 0x2dcc0cc807900fe 0x3322813c1af1a46 0x22145668c5913ce 0x2d8466390272096)))) (q (q (q (w 0x2e6419a85bb083e 0x3afc0d78129052a 0x326c362857f0d8e 0x131c2fd8f6293cf) (w 0x19bc8218cbf207e 0x279c17d83010666 0x15fc75f90350d8a 0x279e09486c71936)) (q (w 0x297c664c47d0cb9 0x132c176903f91aa 0x37061d38dc0a097 0x413e80b81d707a6) (w 0x242c4c28ebb136d 0x182c1298912a0a3 0x27dc2ce90511696 0x113c25584c91026))) (q (q (w 0x165425484a70f62 0x65482280791e3e 0x413c6918b730332 0x16ec20f8cc72096) (w 0x4a414a8b99066a 0x2dce08e8125035e 0x410c65f9017208d 0x2dcc18083330cde)) (q (w 0x4a4362903513ce 0x1b1c64d8ebf035e 0x221454a49e78afe 0x27cc34889ba96e7) (w 0x20da75fc5990b0e 0x14fc69489d71d1a 0x3c7281ac1291f8a 0x410e81a85951d7e)))))))))) (q (q (q (q (q (w 0x25f44b78eb11201 0x4ec0c74eb192da 0x1ac828cb69208b 0x143c28584ab0756) (w 0x412c2a98a95204e 0x2f0c2958d53197a 0x175c33681f11c26 0x4a414a841f197e)) (q (w 0xcc41a78345035e 0x3ac408e812513ce 0x15fc3638c9b0d8a 0x2d8c1048a228cdb) (w 0x2d8e1f384d909ce 0x19cc294850d1771 0x3eaa5b1ca9516c6 0x2da265ec8d9209a))) (q (q (w 0x2adc623813b2046 0x126465e81fd05c6 0x101451384ab093a 0x149c33985b90d1a) (w 0x17ec7648b6307c6 0xd140d78129098e 0x1b143fe811d024a 0x40b25b1c34f065e)) (q (w 0x160a623cd5908f6 0x14c0c78d538902 0x7f40358c470952 0x40c1d5867307ce) (w 0x12ac5668cbd0d1a 0x4a414a8a95204e 0x1ebc2374c47835e 0x23647d58e4b1a12)))) (q (q (q (w 0x4a482350278026 0x1ac0c7502d835e 0x2c34826c3ab208f 0x1444566902703fa) (w 0x19cc2dc868d0a2a 0x3ac462383e30a4e 0x2e2e0eb8b8a8d1b 0x392c6849041204d)) (q (w 0x1a345c588d91f56 0x19b43fe8b63205a 0xcbc7588125023a 0xd14363857f052a) (w 0x326c36289e7069e 0x403c02c904c8cdb 0x279e81a8ee88d1b 0x2d8e48486911221))) (q (q (w 0x3ba4623c07913dd 0x14ac2928d85158e 0x8045ce82390e46 0x2f22391c6c50696) (w 0x40947ed852b0cca 0x1c8e362872305f6 0x22ac52d846f1179 0x20e2237c7af0ff6)) (q (w 0x1fc415881f1d76 0x16643de87250332 0x12ac24c85290a56 0x14ac5e0449988b6) (w 0x240a5e0c529152a 0x3d5c62989130ade 0x165436e8fc49b0b 0x127432e861f1b0a))))) (q (q (q (q (w 0x294c40487b11782 0x1e40cc871d0e36 0xbec338849900be 0x5f411f85ef173a) (w 0xf44688837f0302 0x81417484c707ae 0x9a41a590331f52 0x5f614a82010d8a)) (q (w 0x11bc0be901f13cd 0x3ac4092811d0e46 0x1b14363857f035e 0x19b41a590331936) (w 0x4940f8417d8252 0x1b240be4181823a 0x173c250895882fb 0x16544bb8d890962))) (q (q (w 0x20243d8844f2006 0x12ac38e871b1676 0x25b475d89d90ade 0x25aa237c97d1202) (w 0x30941578e691e4e 0x2bdc5ea83290a56 0x12661a785eb1d3a 0x22f445a8f790fe9)) (q (w 0xe9c6d3466d94b6 0x81c5fc82f303b6 0x12f429c84588ce3 0x2cec7938ebb096e) (w 0x256c4ae896b12ca 0x26e2391c1af11fe 0x348c39189e79caa 0x19c465e4723835e)))) (w 0x1c8c8278d2114a2 0xa5424c866d0086 0x2b040be81af0252 0x24cc20f069e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648864107700828045351),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(17,1425454),(18,70427603630808318149271692),(19,109962371203209),(20,109412682498185),(26,118761685573767),(27,381139348316336702776378328410316899295249),(30,203543699398976242476939802418115188018589915515330574),(34,2535581007247792619714919440703520),(36,827043686533867342118183862342),(59,918845935957803149),(62,12322888955985366491143),(77,792729752825897095),(113,544757697290793403921059741836),(117,134704335896755),(119,703177750965524787600633831443),(122,873791246241448070),(130,66801121396443998319747208),(133,202865801560096),(138,9187564043226314367183),(154,41376846295519755571068577554225021067),(161,1121528814205796553),(170,1338782645162543749576811622776838),(174,6936818042713054355603),(180,878304192523108507),(181,981886983952629915),(182,125903880405126),(188,69289822828910869351608530264234631194),(190,76171292622623053504045081),(192,15235473546),(194,3210093800228508655630),(244,23757373539),(245,873790146729820294),(246,873792345753075846),(247,873796743799586950),(248,124804368777350),(250,17780493412830554714585628074362396706),(252,14905419600110310195234),(253,720663361889640587),(254,873793445264703622),(255,873797843311214726),(262,107214464712872),(265,2089335797133173826439968242941962),(266,1324083581899038726),(267,1324114368224616454),(275,599232499111751435999570624679),(285,1053944579802652841),(286,127008761307271),(290,109413823348873),(293,70124486732194071539032209),(298,10994736881380184383498),(307,837765199746654346),(308,1053944579064430763),(309,6936818042713322913939),(310,1053944578930204810),(314,131955422773392),(358,2271877479334687806636249575604240),(378,1080969475564880016),(379,12885426234),(382,168228769128466),(388,1089973376486105234),(390,777456570030584210928213245992),(392,170161124152283496592122683575818258866208),(396,63140865398122214537117884574230708290),(403,2974049),(413,11806479223652350337056),(427,106115020071065),(431,76171514204268461733347497),(432,1121502422637977753),(463,1139516821147680944),(474,1135012671898730652),(475,120407127310366),(484,139104396050625),(505,1504253408134668358),(507,14794739153262386675778),(522,12027736546106405347334),(523,1040450275608486035),(526,8929264583050610270409),(528,968388282986668167),(530,963883583378350214),(531,1035941177416278150),(532,69521130771167260737863874),(540,959381633421082768),(544,1121528813870252208),(546,136903225057464),(555,117660630597718),(556,262473514573395310948597170186),(557,5111781311226121239412233716981960),(559,1058459725644046478),(565,1053962173263995018),(567,2810232854638192244020710571621386702257651743),(588,12656163636972887752644544228748343348086528666150123394555929),(611,1135040712935071945),(617,1585329197416046624),(618,13577348635934797389872),(621,2028466291749516060052333485178886),(625,1522263958689046546),(632,981902380739747986),(633,1089988771796639890),(634,1089990970819895442),(639,127008761045097),(649,465519862336850895076083253388),(651,9003002018100078502036),(655,136905573990553),(674,8412692696941886718105),(676,616568195236737835388193980446),(679,136904701452441),(683,13577366650333239771215),(688,1035926881885814886),(699,15052993575241854238749),(701,309517351944682983435171766286),(703,7121154829024921640985),(704,2515296122368525333366585419956258),(706,138553297944732),(707,1585329197147226129),(710,114852565058373786186252321),(711,68915893012521213693763723),(713,136901546647657),(717,309519165923766793322409361440),(719,1058442130840871051),(721,1135041812513849524),(722,1062978720112394410),(723,16242262243),(756,13282196222757367775272),(764,1080992019110232232),(765,1117020816129196200),(766,9150666051479267508390),(770,1630361895557636173),(778,1085496716772638891),(787,2434149150677748454006948261855266),(791,2271899778577775247328590166507564),(792,2515288693821595332952751874785324),(793,1085494517279621265),(800,1135039063399415980),(801,1135037413930541228),(802,1135039063399170220),(809,1139547611231748280),(821,70428415436174596618125454),(822,41875550185333848592578462939854667807),(824,4868256205348831265879781008408720),(827,209463139827744),(828,2535600817310809674953263623241762),(829,540496282352246802),(830,981870484633411611),(833,8966135550450710519986),(837,1135043461982863540),(838,584374196584054767858239045771),(839,134702658117778),(843,224308425965654),(847,4612231004564197179424),(851,940940819941246109653683372112),(852,124523824041323385426673696),(855,1121502422638133421),(873,16644751547),(880,1085495067438088337),(881,1089950277815230479),(882,134706416558269),(883,24181431311148993462222862),(884,14351864145614343323654),(885,8486466158039661658246),(886,14499438098204019736582),(887,16644980950),(888,14315123789751604543522),(889,14942159955973048975366),(890,15089733908562725388294),(891,15089887040847405711394),(892,1878104952422088730),(893,3023169),(894,3514655),(895,3547451),(896,1860046026913169450),(897,3318025),(898,3318029),(899,3350797),(900,3318031),(901,3481873),(902,3547409),(904,3449113),(905,3547417),(906,711652863026184222),(907,3416349),(908,3547421),(909,3383583),(914,3547423),(915,14499591230488700059682),(916,14647165183078376472610),(917,14794739135668052885538),(918,14499591248083033849922),(919,297136440726627609514198237250),(920,788217906391629963),(921,3186983),(924,3186987),(925,3219755),(927,1445681871819456550),(929,3481903),(931,3547439),(932,118211460325511),(933,3689583029963033214994),(935,13355929156955920621615),(936,16711983320),(938,3383611),(939,1040438178899951791),(942,3121467),(945,80273610948675),(951,3547457),(952,13097638680886774136866),(953,2028448957264014187361744988487686),(954,215512332943446),(955,309519165923712734181814820878),(956,222109402710102),(957,14942313105852063088706),(958,15052993570294320398402),(959,4612208486567603830816),(960,3318087),(961,41875124192829126125879259106432639001),(962,16617053857906804223007045228454756369),(963,3219787),(964,34156139369251542462447686),(965,2842959),(966,3481935),(967,3514703),(969,30226318708694410943070226),(970,176477790994464),(971,3318099),(972,599232499370032877378047639712),(973,2810177),(974,3449175),(978,2842945),(979,2842911),(981,599233708037471952189918674991),(983,80273610948709),(988,3023201),(989,4612082370932482768925),(991,3219811),(992,711649014735487006),(994,2810232856466347275744278550391437028798742680),(995,3383655),(996,86871082803233),(999,986402681496125579),(1000,114363101986951),(1001,3416427),(1003,32342381650910976496189482),(1008,1441187618913452057),(1009,1035908187906162790),(1012,94018982895755),(1013,133050705985670),(1016,36272091504896278249619508),(1017,584376614251204040031361687691),(1018,1080944184179867760),(1019,702641815480746012),(1020,1116972981198831736),(1021,1053922586415644778),(1022,15705358563),(1023,3449209),(1024,7896143326083057836171),(1025,2213875024314985848857),(1026,396360199998488593),(1028,3416445),(1029,596757225119548087985425981574),(1033,3383659),(1037,136902151127206),(1038,1121528812326559913),(1055,684627416971264024),(1056,914318695957905547),(1065,810742502202212376),(1073,9298244509318241714379),(1074,127558852665479),(1077,1026919683100868776),(1089,1085489020191482032),(1090,1117024664621293736),(1106,869297544769175725),(1107,127008761258150),(1109,837749804301860922),(1111,864771402066083904),(1112,72845935029523422786298017),(1113,109411771653769707727052827),(1114,927821796849270862),(1116,963869287847886934),(1118,981864992377716826),(1119,34156139261156903793066016),(1120,64080595611984007657504902),(1122,1562766664964194318),(1124,24181431311140196295327758),(1126,23879015370781403396653070),(1128,87971600752655),(1130,70730683825120790760251596),(1132,1135006073687965820),(1133,74962256293719262833090758),(1136,32342160285471893740584991),(1137,1121523315305160857),(1138,7895855029176183808015),(1139,1121523315976560841),(1140,136905574113449),(1141,1589832797848731696),(1142,4169432583401338306577),(1143,27808651491857247890653210),(1144,297140974198442139580014854178),(1147,130873008645351149733797930),(1182,8634058125577939419334),(1213,8633913992795529773222),(1234,136353804664890),(1250,13429788191944845393964),(1251,864786795631353905),(1252,1504264403250921542),(1253,1026942225639678146),(1254,113813011112078),(1255,2629919),(1256,1117019161626460249),(1257,3357703773920434716701),(1258,1292568831210160160),(1259,1117024659184681049),(1260,1288079525166710815),(1261,86447346669393529881428033),(1262,6420237140058287759494),(1263,932357836364718222),(1264,932357836364963985),(1265,1950155949793017888),(1266,1292568830941724704),(1267,73148866938215045236260895),(1268,3383599),(1269,1585315452715278367),(1270,2892063),(1271,194065950040078),(1272,2892091),(1273,1080990364070625361),(1274,1080950781651853342),(1275,74962256293719262832951494),(1276,932356186828841099),(1277,68916778559838786648817806),(1278,3481963),(1279,8412670175645416308881),(1280,68916594069877852527411339),(1281,11806425149669892284448),(1282,1080983767806247005),(1283,1734183115005916078094),(1284,114363101986887),(1285,1585329197147168785),(1286,16644882646),(1287,10551947470165694996494),(1288,10551947473466041819150),(1289,1139547609419415733),(1290,596757225045801650684908077250),(1291,11142315338119512449038),(1292,1058470721632542810),(1293,1121528813870399686),(1294,1121523315305357481),(1295,11806479192865622130736),(1296,14020088512500382261301),(1297,8892357580805304344770),(1298,13577348635934796931113),(1299,9298244509318241714380),(1300,1364608281359892494),(1301,19647258443765338347929626),(1302,1121528814205984944),(1303,127558852821167),(1304,1121523864993988761),(1305,2398346971950310744078),(1306,3121505),(1307,623994928519799479781247369386),(1308,932341340871843994),(1309,963850593868234838),(1310,76168193357941247314985006),(1311,74962293182682366792278184),(1312,3514721),(1313,2892097),(1314,176477790928928),(1315,2744623),(1316,157786093256736),(1317,3121473),(1318,3383643),(1319,2892123),(1320,21924821799447555443379254571645517211473709105183),(1321,3416379),(1322,2580767),(1323,414375148330934298),(1324,3394561233270834855965),(1325,1134987379708313724),(1326,2028448957264014187371642338213922),(1327,1040449725382910154),(1328,3383639),(1329,138555109851260),(1330,792729753295634571),(1331,2892119),(1332,297135834677144667480610062360),(1333,932333094467485835),(1334,8523422688884410425519),(1335,932341891634380959),(1336,14315123807345938333762),(1337,136353804435486),(1338,1139547611231617208),(1339,2892079),(1340,3394597262067920928800),(1341,7084265876919165763648),(1342,1085473625686343855),(1343,309519165923766793321067053073),(1344,3383631),(1345,2892111),(1346,3416411),(1347,1040449725382910094),(1348,1139547611231748312),(1349,2744607),(1350,24181431293125797785845777),(1351,9187528005075795230806),(1352,1085473625686253728),(1353,16644874454),(1354,62871780463815627174445190),(1355,1035945575462789254),(1356,127558852591791),(1357,127005338452110),(1358,123617277192009961460531234),(1359,1134992872366907451),(1360,1089973374874558525),(1361,12550651934),(1362,874060931337305936670510252112),(1363,15503745190),(1364,12885770304),(1365,2398328957551801262094),(1366,1135041812513890484),(1367,932347939015483531),(1368,166578159345678),(1369,1771099121151472033806),(1370,1094503366003351690),(1371,74962293209726508034556072),(1372,8633913992245169733770),(1373,106114617516174),(1374,16242098279),(1375,8486340030308973068315),(1376,16711983288),(1377,132505715417264),(1378,1080978823158759568),(1379,8855414550312466382990),(1380,3481969),(1381,9187564043225576104141),(1382,131955691233424),(1383,1040445877024571527),(1384,94905289007684416478355482),(1385,11806208971939372072977),(1386,34156139382775536758947882),(1387,7084382987553988771984),(1388,37783211921949166198521888),(1389,9298010295746184970396),(1390,94904624852840169098043423),(1391,1135037413930401964),(1392,136905573728361),(1393,2028404384168011861222355525255174),(1394,11142315338119445266446),(1395,19647258394225192691040270),(1396,37783101309053561758679057),(1397,977398780709625990),(1398,32340979549718945017839630),(1399,1139516820946133137),(1400,5111763965556690314089785361506460),(1401,76171218835662161023672476),(1402,9150422825756194070571),(1403,76171514204269011489194164),(1404,1058466322848465038),(1405,103915594293390),(1406,932341341543014539),(1407,109411771653779054783848495),(1408,1085497268072218825),(1409,1080943079768596527),(1410,14020088508102268911676),(1411,12885639232),(1412,13577366650333239574576),(1413,1040449725315760270),(1414,114363102093451),(1415,7084252354570109820987),(1416,936862535503962271),(1417,1085485721589465289),(1418,986407080080007366),(1419,8855301946026721869968),(1420,74962293209726508034818248),(1421,12885917760),(1422,1116998273120706712),(1423,7084387452663326171179),(1424,5111783787408652626005325860470984),(1425,136903694680169),(1426,7969961822627082592394),(1427,1058442130840731787),(1428,113812541137055),(1429,106115020226720),(1430,777492239024432028772729323570),(1431,9187573055923462799573),(1432,932353984919879819),(1433,1657386792527913033),(1434,8154384215269987958920),(1435,4612095894375949926431),(1436,414379546377445402),(1437,3394610777814538125343),(1438,127007620407462),(1439,1292566082363932698),(1440,2213875024315052974106),(1441,4169450597799847788561),(1442,11806479192865420607517),(1443,264946673646399610962649014289),(1444,4169378540207890579470),(1445,13356005721448725102666),(1446,869298094524833945),(1447,12765628834200219279389),(1448,76171219020335037466517712),(1449,32342381650910976496230442),(1450,72846525415409622799892653),(1451,157785824821280),(1452,3246987262537337356302),(1453,15235014794),(1454,1288061931168718877),(1455,1558314196654440474),(1456,62871780463815627778539664),(1457,136354878406714),(1458,986376289995956366),(1459,3246987288378746650656),(1460,396360749821452314),(1461,1657386792527921231),(1462,1121515068766748853),(1463,132506655146153),(1464,1585333594590093344),(1465,41210936224579895984766403265508278406),(1466,869295894494970001),(1467,9187573052624927908041),(1468,1035925232752582790),(1469,1139516820946149533),(1470,9298244509318174605513),(1471,869297544769020057),(1472,5111783787106199801156788100366530),(1473,309517654212968340240143351840),(1474,37782916774043986778587161),(1475,963854442158932054),(1476,932332544577454225),(1477,106114483200145),(1478,118761685926023),(1479,113813011087441),(1480,1589788262728417294),(1481,4169450606598894059600),(1482,69521204589670402503540930),(1483,13577312604387052888111),(1484,1035929081311772840),(1485,190771442090016),(1486,106114818842790),(1487,136904701657257),(1488,37783212016548400826384464),(1489,8855486620551492485288),(1490,70126220951341723301773506),(1491,1121523863249158325),(1492,1121530463808970968),(1493,76473745663680668939780273),(1494,226505569992736),(1495,4612208484366701273105),(1496,9298280515572252156073),(1497,1080992019110232231),(1498,12765561280205473407007),(1499,1117012019029639368),(1500,9150553451042149302470),(1501,27808245686013319186735121),(1502,10588913033502559690766),(1503,1121530461929537689),(1505,1040450275608510671),(1506,1121528814205984976),(1507,10551893412126692425745),(1508,136905573990593),(1509,309519165813032273038830600224),(1510,18136064235223208608129038),(1511,616566985867709920896671514656),(1512,14631510227),(1513,1058460275534053515),(1514,136904768684225),(1515,111611974123661),(1516,8117414157133615824923),(1517,72846525446943617089863874),(1518,56220806410612453339824159),(1519,1558295504352665629),(1520,623997044324487282064988283088),(1521,1657452763560935472),(1522,101167016583337),(1523,76473745650164369412497576),(1524,106113609998385),(1525,128457555785481739334975536),(1526,114857140314817161924935740),(1527,69521130771167260804972683),(1528,14161338506),(1529,7158129430352400441490),(1530,2434149150677748508063339809095720),(1531,37782289566731082144284704),(1532,72542670448848202592682128),(1533,1085473625619144864),(1534,13577366650333239771216),(1535,562998336295403549),(1536,34155991687204313848217632),(1537,106115489833113),(1538,106115489857585),(1539,1950108670390173727),(1540,235851418894416),(1541,202866069995552),(1542,37782289530702285125320736),(1543,1441253589946695712),(1544,104580053358429769665429575),(1545,8929206035155875692742),(1546,1085494518957662409),(1547,1085473625686147217),(1548,1121523315976626377),(1549,1085473625417687185),(1550,132506990485680),(1551,1089984362675576847),(1552,623997044361353740367232049351),(1553,454634856505781752285016908601761049657410),(1554,136902151209136),(1555,1589839395187032124),(1556,4612172451171568713757),(1557,1950160347839463456),(1558,616566985757421333402327842989),(1559,9187505488733838868674),(1560,14020088505352482938909),(1561,1585335794150318160),(1562,70126220951343373106135234),(1563,9187505488733100589209),(1564,1121502421899804825),(1565,76171514204260216671240372),(1566,11806479192865622130720),(1567,11806479192865622065184),(1568,139104932921525),(1569,100953275899650754803785802),(1570,136905506881717),(1571,194073399132191),(1572,136904768684201),(1573,136904701575337),(1574,7084346957107501006992),(1575,9150670557827942441133),(1576,616566985867709920896671506464),(1577,11585037196439035723823),(1578,27808651554918638796890143),(1579,132506990280785),(1580,1044962122311327951),(1581,9039931532844889342146),(1582,9298244509318174679241),(1583,932325396946477102),(1584,136904768684185),(1585,309519165923712737481087778833),(1586,8929206035155875651785),(1587,936862535503929483),(1588,123616834470152191827386402),(1589,113808983597131),(1590,114363102478351),(1591,2810221962777334153381595411492172216010014751),(1592,136902151209120),(1593,544986136809275417),(1594,123615100291544634567647238),(1595,114859759342597481028821024),(1596,117269494144196338226946082),(1597,37781330205425513064038426),(1598,122407096840658888262115334),(1599,11806208973589042167833),(1600,122105197422654854925770786),(1601,3357703783264471457818),(1602,1085463728873414798),(1603,37782289530702285125312529),(1604,1085463729074946190),(1605,932356186829086859),(1606,981904030141407378),(1607,1855531430357508127),(1608,3689722642101707309096),(1609,12685058214),(1610,1085463728604979342),(1611,70730204160228680669446282),(1612,3394610785512663367712),(1614,869291496448450713),(1615,869295895300276381),(1616,932341891634348177),(1617,94905289007702009469853725),(1618,10551947455322220896270),(1619,86871888756769),(1620,616564265785070718623065587905),(1621,309519165923766777377276010522),(1622,68916852369334729495330955),(1623,106664641511558),(1624,38884584370724171464149310769110007942),(1625,8633913992245169840270),(1626,3367548648892260790728930442054176270729756678),(1627,8080619775119255486618),(1628,7158124910807975280774),(1629,72844311567401956903420048),(1631,1040455773166624934),(1632,37783101309035418944249882),(1633,15369437304),(1634,8855432564711244300430),(1635,125908511481958),(1636,1085481873164558512),(1637,1044962121573064870),(1638,8929210533806894891142),(1639,8855139785649448001595),(1640,127008760782983),(1641,96718677547955175890878481),(1642,10671439958),(1643,873799493921005706),(1644,1121528813870399654),(1645,23021327195925401102024948132041019428605318660127),(1646,5111736730875826035722638203281564),(1647,5111783787106126014170596113776812),(1648,576949579437753854169768378502),(1649,827014676888993628745944915982),(1650,1035947225669755014),(1651,720663362090942603),(1652,927828394320977935),(1653,13577312602188029493265),(1654,105563720646689),(1655,7600896314770914394139),(1656,8855274911783164182555),(1657,1585335794216992797),(1658,1504264403250921486),(1659,7600923336362504347663),(1660,1089968428347293712),(1661,16242229462),(1662,8412584591307564245127),(1663,8929093425371431690386),(1664,564559297937638673671957897362),(1665,579413066993516285054074077322),(1666,70729134154481968390389898),(1667,8412526042313250930856),(1668,837768498281513018),(1669,810742502202261534),(1670,864790096045736000),(1671,7084337941660231131200),(1672,9298244509318241452204),(1673,7158151948349799022735),(1674,72844938756707060769087634),(1675,8523413693231168536710),(1676,1094503917571063974),(1677,16979836958),(1678,995415378779332754),(1679,6862977020473640075402),(1680,131955220938833),(1681,138553096110173),(1682,96218677100679),(1683,1116978479696125980),(1684,1117012564556595289),(1685,1860030631871332366),(1686,91284746525813397331984424),(1687,12322906976431257542726),(1688,12322906976431257542670),(1689,788217355763310608),(1690,9187532497135450030186),(1691,4462605538603907146411177665495180),(1692,623993114466906199243822956684),(1693,12550602776),(1694,7195099482442733838508),(1695,1121502421899878560),(1696,4464621031972453687313),(1697,11812593799),(1698,8892141388779454971934),(1699,9187577558973266985127),(1700,5111783787408652626005323712725159),(1701,8043492043707663343646),(1702,12765628834750780792858),(1703,8892357580805304238225),(1704,9003105606939157668018),(1705,1135028616763703505),(1706,1135026963468754974),(1707,1121523315976298665),(1708,8043694749126906568850),(1709,136349643120727),(1710,932349038459986065),(1711,136353804386393),(1712,106114684625056),(1713,9298212923638247186507),(1714,963883580156223566),(1715,134702523916454),(1716,118208104316958),(1717,70428415467721786926940354),(1718,1053925882802675799),(1719,133051108237399),(1720,1139516820946280621),(1721,96768768655499),(1722,1089973376754548902),(1723,15771877406),(1724,7121294485151041167390),(1725,8892199937224012447774),(1726,1089975026021990566),(1727,128104850071694),(1728,8634058125027780444298),(1729,37782289530702285125320733),(1731,1121514518809747640),(1732,1044952773643403353),(1733,136904567341208),(1734,616563056305749694893415399605),(1735,119311374590104),(1736,9187568539678377894089),(1737,126456320155706),(1738,18112759891526742782501747786997104674),(1739,235851418894368),(1740,1932112965524520989),(1741,139101174407344),(1742,76472970675214403706912936),(1743,1135020365459718225),(1744,927827294809628700),(1745,8744810635517526139046),(1746,133601266712606),(1747,106115490029744),(1748,5111781311226231937892171847663784),(1749,708163969013848120570935509023),(1750,599232499222458924788706820264),(1751,16175112368),(1752,15705333939),(1753,37783101309053563033845792),(1754,133603548414016),(1755,9187577558970179903655),(1756,864787346394046528),(1757,4746653365566915461945481910894726),(1758,69521130766643865874161798),(1759,54408008319316225365721222),(1760,4624867291615836426895226102235270),(1761,864776894657339417),(1762,16242204843),(1763,100953829121771254420463630),(1764,9298276032309361516649),(1765,981863889845329936),(1766,136355750281306),(1767,936862535235526801),(1768,1103480874954039442),(1769,8929075413172146806953),(1770,8929061902373264695465),(1771,869295895300268189),(1772,7158165459148681134218),(1773,873794545648779402),(1774,7637740263321761865758),(1775,114363102257287),(1776,873799493920833670),(1777,128658095644851),(1778,86441553765684210439553055),(1779,4624869764775942602002249773301894),(1780,8412584591307564245134),(1781,69521647212432485109850214),(1782,9150611980242568675448),(1783,1116991675178483832),(1784,869296444787777656),(1785,1020136041698753625130843766832),(1786,8671005660219421343883),(1787,113811198828682),(1788,37783101309051361862877201),(1789,72543556027690973073178768),(1790,13355924648408021327914),(1791,15237492543926395592746),(1792,9298244509318241714317),(1793,1135012665455501376),(1794,1049431082355728518),(1795,72845492303137862524829848),(1796,68915893012529460567990440),(1797,1121528811319943341),(1798,16242204859),(1799,1589814102325461023),(1800,133052987965608),(1801,124806650757288),(1802,9150666051479267565736),(1803,1026923531391565992),(1804,564559297457987292910505246854),(1805,8412526040113757872262),(1806,869297544769167533),(1807,1135041812513841332),(1808,9150566931049000927325),(1809,2515266397298923014271456770277404),(1810,1121502422705234089),(1811,842272647530389643),(1812,8412584595155989176465),(1813,23021416398906859838515406732702988012574224932889),(1814,18777373889419200718953653516160606242),(1815,1089998116705755302),(1816,8006783231187412467846),(1817,139104932995265),(1818,103366643761299),(1819,118208103432216),(1820,8855148803289835233310),(1821,127005942497455),(1822,623997044361412274516124926121),(1823,10604068894),(1824,136904432885932),(1825,9298262528113656627335),(1826,15771828248),(1827,10201415704),(1828,87421376086040),(1829,1053941280395296874),(1830,1026919682631098536),(1831,927840490828922958),(1832,225322920576877649162462814222),(1833,68916815309192502525001821),(1834,4169378535257940426783),(1835,133055537971293),(1836,85772108693537),(1837,136355682918425),(1838,711654509138894875),(1839,6862891406993494630427),(1840,8412526040113757683728),(1841,1589797059895312398),(1842,11806425149670160719904),(1843,8892393620597305114769),(1844,2914801762269296590879),(1845,2398328957002045448209),(1846,8855301942176215605295),(1847,109412398870107956040917039),(1848,8929061902373264679081),(1849,9335016373882610393174),(1850,6936696433977169379421),(1851,86441553675605619815735313),(1852,104576031414278396255363103),(1853,14942425704639981224002),(1854,1441218405574606873),(1855,15053106169082238533698),(1856,13578388967448719728672),(1857,1002846284386229907804389965890),(1858,50180425894263872336332128754988285986),(1859,788217906391629969),(1860,13577312604388663779376),(1861,264946977058585754074440089626),(1862,12987070839973459787793),(1863,932341891634380939),(1864,70729798237268071574225031),(1865,720663362090967179),(1866,986404330764066983),(1867,14020088512499308765244),(1868,986402681496150155),(1869,117570471193471488694116358),(1870,1121530463808970936),(1871,7896044218846057586715),(1872,129206978297942),(1873,7708172341677700124820318760296474),(1874,30226429398166052790698002),(1875,7896075762190894997590),(1876,96768768655375),(1877,2535548816574497813501294384840738),(1878,9298262498974652268700),(1879,173175161962510),(1881,1121529912375124149),(1882,1121502422235340957),(1883,37782289566727782803955729),(1884,4611951758295341195293),(1885,4612095889977903415327),(1886,264946977058585738679398146062),(1887,871584749913196883003438268433),(1888,66498926925102680015872140),(1889,1657386792527462417),(1890,9335016377732847435862),(1891,72846193342493847952310448),(1892,1085495067438227601),(1893,13577366650333239771184),(1894,1711436585662898236),(1895,111225787599529898594918417),(1896,122406174417886809864421391),(1897,911232676665532739478851264552),(1898,1292559484488859662),(1899,7896075760540889260118),(1900,69293027771475730904177011535785713690),(1901,616566985757421325704538464401),(1902,16644980823),(1903,1135043460169924701),(1904,594273484366512379374302658591),(1905,297140974678057501441261060148),(1906,123314123327853821482778641),(1907,238046415151118),(1908,7140032174809371055856117673746464),(1909,2398346971400554930193),(1910,9039881945960323194897),(1911,1121528813870096557),(1912,932341341542989959),(1913,409875946750074909),(1914,1121523314097201318),(1915,1002758937318736161087940681743),(1916,106393515834313753359548433),(1917,9187577548526832779416),(1918,37783101309035418944266257),(1919,1121528812259319953),(1920,788225053955334286),(1921,1000285777286411091199117246489),(1922,1288072927291637791),(1923,96218610016398),(1924,1139547609419391129),(1925,1139543210835968173),(1926,23878683284360327426474001),(1927,873799492578656390),(1928,7600923328665922953231),(1929,34156139315207796238442528),(1930,4169450606598893985824),(1931,62266763971508573785415695),(1932,4169432585602442068000),(1933,12765709907790410670106),(1934,1135026962529230864),(1935,8855419025868774957083),(1936,32342123337914710390710286),(1937,3394610784961363705887),(1938,37782289526198685497942033),(1940,8929264565456276455593),(1941,1121528813870317752),(1942,15571148995),(1943,73148055569713327677636639),(1944,69521647185413086167531688),(1945,76472675437228434505547921),(1946,133051376967773),(1947,9187564043222958579883),(1948,981886983952621703),(1949,1139547609419653304),(1950,5050884553629555034765209422168200),(1951,264946673867810079443064709137),(1952,4612095893826194112543),(1953,614090803558148197280254673103),(1954,9150639005139001606187),(1955,8855491110951476633678),(1956,8412526040113757782044),(1957,126454441386014),(1958,136354878177310),(1959,1080962878159519856),(1960,539769061058762446553242501160),(1961,594245071879327059109264850984),(1962,9298244509318241558704),(1963,1135035763588415581),(1964,41875144472763757057525538908229812372),(1965,1121529913448792245),(1966,12359732910583863271455),(1967,864776894657339423),(1968,864776896603971648),(1969,1085495066498629805),(1970,1026919682966642856),(1971,5801279225698446264863704062746656),(1972,2810231495004106035717845487293424088199200799),(1973,9150639005135377129515),(1974,3357667726979594690574),(1975,8633913975194752737296),(1976,85771570913311),(1977,9335169500120178032760),(1978,6369300612288459218998474782474287),(1979,6369300612286688061334925932847151),(1980,37783101236988820022624287),(1981,747786513489713412628992614414),(1982,8855491099955487432747),(1983,7160314568089719796987066285555726),(1984,1080963428250927248),(1985,1085473625417654417),(1986,579418203895141869166713495590),(1987,7600896314764337471503),(1988,41875550106091177529371455989481717774),(1989,37783101182928031301492765),(1990,5111761493604513712769083923234847),(1991,8855364976073895190575),(1992,5111761493604587513293013900451872),(1993,157234122448925),(1994,136353804828750),(1995,873790147199582342),(1996,4868238866329340970683740094455835),(1997,15200680128819680215100),(1998,74960263707514004272578591),(1999,1085473625686343853),(2000,105563317084191),(2001,86871619674145),(2002,389324238247498315707290765818194368397343),(2003,1589796509132775441),(2005,981883686357368922),(2006,74961444299150664669593631),(2007,85772107784223),(2008,86871888822305),(2009,72844901921771755282858136),(2010,4169360520859430944799),(2011,1117005967486820430),(2012,1116994972370542650),(2013,9150395803062139297817),(2014,106394622638973023098208288),(2015,963853892805378081),(2016,810742502202146832),(2017,86446239720610822038487071),(2018,1135043455740772441),(2019,106696853877668159787753504),(2020,1135043456009175133),(2021,1135020366264770638),(2022,86749725698260771028008992),(2023,871585959134110393705593700384),(2024,1135024764043100249),(2025,7121253957702868148336),(2026,596758433196655324194147631256),(2027,1121502421430018193),(2028,869295894964707473),(2029,343044507442803163979251694224286714953759),(2030,46528334626506628647488815721619783686),(2031,106394622792125097779626016),(2032,86871619411985),(2033,86871620321313),(2034,41210936227030990205973649263390228512),(2035,126458468679770),(2036,138553901891708),(2037,1035911484024758359),(2038,136354073329754),(2039,117658214146076),(2040,136353804419100),(2041,6369300612288459219013869958823983),(2042,927827295346475041),(2043,136355549724784),(2044,343045836853395114363707731077360903643183),(2045,1089975026156241062),(2046,75264635363109005222748328),(2047,940910601039015841510602686524),(2048,3813548622129476497587247121686557),(2050,14698528846),(2051,66498041350774506225090708),(2052,927847637990088785),(2053,5111707018199041587292855255433247),(2054,5050926655379319643185665229209793),(2056,75264672153005564112576664),(2057,1950102072515100703),(2058,6789212565475876470904),(2059,869295894763380881),(2060,8043649714780571410522),(2061,9298140900131283918875),(2062,594277112176844778403193421855),(2064,539798077492114552888376950815),(2065,5111781304273026537839844261101599),(2066,9298280541963685470377),(2068,15436914809),(2069,9150620987442293211304),(2070,343045836670828669129023845887417606463513),(2071,41875712444610678248726768179235520543),(2072,5111781304273764560759814455820319),(2073,623980117333645615077564547217),(2074,7140032177227444056014260604764185),(2075,616567893005273936077256016039),(2076,75264672216062556972400838),(2077,9187573050424830730424),(2078,343045836792533020598587152872026237296665),(2079,596757829619378413292138127536),(2081,7140032177227444110098141754425369),(2082,8117414155483744403483),(2083,66497856833785376934101131),(2084,2709868612209265796431837778812153978477232285),(2085,596757829619378413292070903953),(2087,4624867290104531573915252033724550),(2088,4462595625713938082924102200590367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b2c5ea83e9185d 0x297a08ac5eb022a 0x22f41f28ebb0956 0x1c8e45581eb14b6) (w 0x4c0818481200d 0x19c426b8acd03b6 0x2c2c04b805317f2 0x454391846914be)) (q (w 0x11bc08e84991b22 0x6bc09485ff0d96 0x206c560817d0afe 0x11be1a782951732) (w 0x24d466d85eb1951 0x14945ea4499869e 0x281a5e0c5eb1436 0x22d43fd8253011e))) (q (q (w 0x29440094c9b9156 0x21b2654c2950ce2 0x25947e58cef1956 0x39a465ec8ff12d6) (w 0x3e2c43b4cef9f0a 0x36164db89631362 0x159c255813b16d1 0x311c2ca4eb1891a)) (q (w 0x3ac42b48b35188f 0x148c617846300d2 0x369c1948bc90a56 0x118e00a82070c82) (w 0x3df412985571225 0x1c845648743053a 0x176c65e808f0332 0xabc6c2846315ee)))) (q (q (q (w 0x326c654904f19de 0x47460c80411782 0xa545cc8ac10932 0x1b442d3820f069e) (w 0x3302231c81b0062 0x20a476b886f1d3e 0x25d43e289771dfa 0x126614a897d1202)) (q (w 0x7ac5e485231959 0x135c56683fb0b46 0xc41a78a950ce2 0x15f409f8caa8c83) (w 0x1fd43fd87f7166b 0x2c2a60cc8ab14b6 0x413c60c8467012e 0x4745e0841f0c82))) (q (q (w 0x1b4423188e70932 0x2e64018846f0b4e 0x6bc09482951036 0xd3c560817d0afe) (w 0x20a475b8ea088c7 0x240475c886f03ae 0x75c69c446f92fa 0x183433880690196)) (q (w 0x3a740ff8c2f0c2e 0xd3c5608aa70bb2 0x66224cc6cb1792 0x195454a8ce91f9a) (w 0x1b2c24c8ffd05da 0xa5423781250a4a 0x2f24295834f0d6a 0x19c42f58cfa88df))))) (q (q (q (q (w 0x240475c886f03ae 0x12661a7829512fa 0xa642cc84b31edd 0x1d0c3d88f7b1953) (w 0x33a40cc87210e36 0x3ff41768655152a 0x126409285250bb2 0xabc295846f0b4e)) (q (w 0x30946388bc90d6a 0xccc184831b063e 0xd3c23182fb01ce 0x15fc0d78129052a) (w 0x2cdc4b6446382fa 0x25f44808d5f0d96 0x126672d859488df 0x348c0cc871b0f62))) (q (q (w 0x40bc8188c1b011e 0x2d5a59bc1af0252 0x1e425581992046 0x11a45abcb0b14be) (w 0xabc7ec47238e46 0x40c459b8e691ed2 0x83c3658723205e 0x47414a83351732)) (q (w 0x5f4231846f024a 0x1c8e09481af0afe 0x1262655cb8b1c21 0x1c6c3d88cab1a46) (w 0x40bc818808f0332 0x2d5a24cc1af0252 0x2d5e3658cbf0c2e 0x202c46c856f1f55)))) (q (q (q (w 0x2a5420c85170bf6 0x165407684ab0ad2 0x1c443d8812f0b32 0x2c62405c71f0e36) (w 0x26846f684ab0c72 0x14ac29f902318ca 0x3f0a632c1af0252 0x202e0d782951016)) (q (w 0x2adc2fd86131625 0x202c1768ec91b5e 0x1b2c24c8b5718ca 0x126634581af0252) (w 0x184e7b48cab205d 0x3f0c38d87b12085 0x1a444d5480b835e 0x38445c58fad18cb))) (q (q (w 0x2d5c4058e5b197b 0xcc424c86cb0c26 0x4943918337068a 0x15fc0d7812908de) (w 0x163a24cc46302fa 0xf441eb81db0756 0x33a455982af1b5e 0x184e7bb89b48b1f)) (q (w 0x1654391cf351381 0x294c3d886130a7e 0x306c6d5871d0e36 0x1bbc08e8c9b0b1e) (w 0x163e0be81af0252 0xf5c7ea83ab1b81 0x2a5432a865107a2 0x47420f8c59198e)))))) (q (q (q (q (q (w 0x15fc094829512f2 0x16ec018817d0b4e 0x2b7c22e84a09017 0x19741e885cf051e) (w 0x202c26582ed1d92 0x118c0be86d10b1e 0x3eea22ec031041e 0xa543388ee114a2)) (q (w 0x26e22c7c1af0252 0x3f7c2cc8fcb0962 0x29466d5871b0f62 0x1c7429f8a531eed) (w 0x326e6c28dab14a2 0x4742c7899d209e 0x15fc0d7812919b6 0xc4107817d08c6))) (q (q (w 0x107c5b98c588b1f 0x297a5b9c2950dde 0x236c29488850ac6 0x1bbc20f8c59198e) (w 0x16ec22e858f0da2 0x118c14a83351732 0x11760be84990b4e 0x12ac28b8b550cb9)) (q (w 0x38442cc80ed05c6 0x12522c7c68b025e 0x10342c78fb70b16 0x30542da8aa70bb2) (w 0x336e2b481290baa 0x63c56185650a51 0x197c14885fb087e 0xeac1718209156e)))) (q (q (q (w 0x367c2be8da10acb 0x38442cc80ed0956 0x15a466d8e5b025e 0x1c443c687b11f7a) (w 0x66438f87210e36 0x4a43778e2b19d2 0x12642d38463035e 0xcc41a2833702fa)) (q (w 0x32fc4bc4cdb88ba 0x12ac2b24d398b4e 0x16542cc80ed0ad2 0x1c6c38887b1025e) (w 0x1b8c0cc40ed8e3e 0xf540ed80ed0acb 0x8241718ab7051e 0x396c0d781291c22))) (q (q (w 0x336c3688d390dde 0x5f424c84630afe 0x11741988345066e 0x16542b4858e81db) (w 0x1c7c38d87110f62 0x6bc7088b8b1b56 0x66452a86128b1f 0x3edc6f6808f1716)) (q (w 0x17642da858f0a7e 0x4a42ea8aa7114e 0x184a2c7c5a7035e 0x36ac38e8a5318ca) (w 0x1bbc2c78e111716 0x2b0c58a458f835e 0x32fc2fd8b130832 0x163c76486d10dde))))) (q (q (q (q (w 0x169c23180ed05da 0xd1419b817d0932 0x40f2076c45d0662 0x1a4441b458f8252) (w 0x1ec42cc8ebf13e6 0x3b845b985650e36 0x6bc37781250b1e 0x32ac528458f8b4e)) (q (w 0x39545c58fc88bf7 0x3edc4eb89a11bda 0x6bc09485fb0a7e 0x2afc34889be8bf7) (w 0xa4067461396d2 0x19c30984ab0946 0x2e2c60c8467012e 0x396c7088cbd05c2))) (q (q (w 0x47409285fb197e 0xcc4076858f0dde 0x12642d3845d068a 0x118c0be81af0252) (w 0x145c5ed8b1881db 0x12ac54a83e30832 0x396c2ca85990ad2 0x3f0c5ab871b0f62)) (q (w 0xa5417686cb166e 0x3da222ec1af0252 0x12660d781290d96 0x12941f2846903dd) (w 0x32c06181d70932 0x11bc092845d0ce2 0x15fc0d78129052a 0xc7418f820b08c6)))) (q (q (q (w 0xccc64983d31b4e 0xcbc0be80e70612 0x396c654445d81da 0x1c6c3a187b11ef6) (w 0x6bc67481990e42 0x5842b3446f82fa 0x106429381ef08b6 0x15a42558a9507c6)) (q (w 0x116e07385950b32 0x12663de87250ac9 0x49424c8e5b08b5 0x11bc69c86d10dde) (w 0x4a414a8fb305da 0x82c197857f035e 0xccc6498da7055e 0x116e0be80e70612))) (q (q (w 0x11be0d781291935 0x11bc65f87cf2059 0x30c0eb81251832 0x116c33886ef0196) (w 0x369c1e9845d0b4e 0xcbc19983091926 0xa5423180ed01ce 0x2bda061c17d0252)) (q (w 0xd3c18d8dad0bd6 0x259c259883481db 0x23fc7b3895a88b7 0x262c75b883688bb) (w 0x118e63289111386 0x16542cc84b11f95 0x26d477e89ba88df 0x126648889c3106e))))))) (q (q (q (q (q (q (w 0x26da2b2c4c11069 0x259a2c7c91304a6 0x23c4b345fb8962 0x184e3de87250332) (w 0x2f0c20e8e9514bd 0x316446d89f7110a 0x17f42dd841f198e 0x1b8e1018f28883b)) (q (w 0x2bdc68886cb08c5 0x8041018d75047e 0x4a4819817d0dc6 0x118e061834b05d2) (w 0x3524442cc65137d 0x35d43718463040a 0x30c1a5817d0406 0x8fc5ea89be88c7))) (q (q (w 0x118c295853f1aea 0x5f406182030696 0x10f45e085508187 0x3a7450d8bd50a1a) (w 0x3842231c34f0bd6 0x22941e88a518732 0x2d541494a5585da 0x3fc12e80670a2e)) (q (w 0xe6c5c581fd0b0a 0x1a2c7088aa70bb2 0x36bc52a83450662 0x3054092811d05da) (w 0x169c23186ef205e 0x1b34367812902fa 0x3c8207fc1af0186 0xcc44054463811e)))) (q (q (q (w 0x5f4366857f1a72 0x412c4bc45178186 0x15fc07f85170d9e 0x3fe061817d0d9a) (w 0xd3c5608e0b1e61 0xa5407f88850a2f 0x256207fc0c302fa 0x1aba345c9771f6a)) (q (w 0x256a405ce171c52 0x654047886d0282 0x16543de87250332 0x206c82786cf1a46) (w 0x1a2c092811d1016 0x202e1a78ac11dc2 0x31c40cc81d711c9 0x21bc3de839d0e4a))) (q (q (w 0x25b42b78ef30b2a 0x121482248e592fa 0xe745b481030902 0x76c2558acd09ae) (w 0x29565fc867116c2 0x102c5e185070d6d 0x12a426283e5185e 0x1c940cc8079094e)) (q (w 0x413c69185950f7a 0x32fc092811d14aa 0x239c36788e5083e 0x2b0436685a71016) (w 0x2292405c295069e 0x259a472ce171c52 0x413c3678d2313ce 0x23964ce88e5066a))))) (q (q (q (q (w 0x23944f3c3310bf9 0x3b843458125023a 0x4a40d7857f1016 0x30c36685a701fe) (w 0x16d42e9468b82fa 0x295620e86ee91cb 0x1a2c58ac6cd0b4e 0x15fc0d781291016)) (q (w 0x1a2e07f80c302fa 0x17e420084491875 0xd3c5cc82ff15ee 0x1a2c14a88851017) (w 0x1a2e061817d01fe 0xf44101821d1af9 0x38f258cc34b05d2 0x221459bc34b0406))) (q (q (w 0x184c2374b559632 0xb9c1e8839d1372 0x32fc377446f9dc2 0x1b342d3846f0c27) (w 0xd2c101821d06be 0x11be6be8c2486bf 0x2d5e1018bb11a92 0xd7c5b9c34b040a)) (q (w 0x2d541af888516aa 0x6bc0be80c30d16 0x1ec42598d2a86bf 0x25b47bc89768d17) (w 0x304a5aac97d1aca 0x4c40d86890b9e 0x1adc5ea8ac11c2e 0x57c0c74bc1869e)))) (q (q (q (w 0xa24288851503b6 0x1abc2d18c7105c2 0x19b45e082070736 0x1b3c5aa8125023a) (w 0x57e1a7852b0d6e 0x39542b786cf1a51 0x26ec7db85159f8a 0x5f40d7812902be)) (q (w 0x15fc1af853f0186 0x22437a415f81fe 0x6540cc8149029a 0x204425b87250efa) (w 0x18842b786d71742 0x25bc4ba896d12ee 0x19b64be88b71266 0x107c5e185071825))) (q (q (w 0x19d4367866d116f 0x2f5435b86cd0bb6 0x57c58a866d869e 0x14ac061817d035e) (w 0x15fc1af853d0a72 0x202c4df415f81fe 0x5f414a80ff02be 0x3fe1af853f0186)) (q (w 0xd7c0be8b371cb5 0x383465f415f81fe 0x357c4dd851512d2 0x1456295821d143a) (w 0x57c28a8b73137d 0x30c1af853f01fe 0x30e0d7812902fa 0xdba07fc3ad1f3d)))))) (q (q (q (q (q (w 0x24447a2887d027e 0xabc3d5898882bf 0x1b047d983d115de 0x8340068e1882fb) (w 0xea46be835f8026 0x16d458c80ff02fa 0x315c5b440ff8792 0x11540a788cc82fb)) (q (w 0x259c4d98989011e 0x17642068613121e 0x169c71980ff0662 0x221436086bd0d7e) (w 0x6bc06186bd1c66 0x3fe06186c30252 0x23c7c3814f12b5 0x394a28ac199032a))) (q (q (w 0x30a309c3af075a 0x17ec2cc47ab8d7a 0x14544dc871b0f62 0x3fc06181af0d82) (w 0x2bbc41445fb8f56 0x3bcc157886f168e 0x25d4762896d184a 0x2f4479d496f9202)) (q (w 0x2bbc08044f589ea 0x4061d48671065a 0x2c2c338c3e513f5 0x184c2ca4aef883e) (w 0x1c6c15787b1184a 0x2bbc03c81991566 0x2f0c81c85430202 0x32fc107833309ea)))) (q (q (q (w 0x2b044b7841f023a 0x1afc2d382950d82 0x169c3718a550dc6 0xd2c4f341018d7e) (w 0x1afc2d38101069e 0x15fc0d781290bf6 0x4063d580ff0186 0x304c1578e691ac9)) (q (w 0x1b7c10785cf184a 0x1a1c34286c11aea 0x13d62958bd50d6e 0xf441578ab1142d) (w 0x3edc7b989b5011e 0x4a437184f51f72 0x13d629f86bf035e 0x23c6948bbd1f49))) (q (q (w 0x26d425886c11f6e 0x13d41a789d71f6e 0x14fc35f81af0252 0xb845a3882889eb) (w 0x25b445c8c25055e 0x22dc36f890112ea 0x1b0435f86b70d0e 0x10746af45fb8dc6)) (q (w 0x169c37185fb0c27 0x184a2fdc52b0d7e 0x13d42fd834f0696 0x4a435f85a70202) (w 0x3fc061857f035e 0xd3c44241018f56 0x3ff4343830889eb 0x1b7c61245fb9732))))) (q (q (q (q (w 0x184e6ba8d470472 0x17ee08e85fb0406 0x25e24b7cd970eb5 0x13d444282950bf6) (w 0x30c2bf87ab0202 0x30e06186c301fe 0xd3c2f5900d1d39 0x3fc34a889881ff)) (q (w 0x227c28c80c3111a 0xd3c81d40ff8186 0x13d66cc875a8203 0xdfc6bc8c5310c2) (w 0xbec1808d7b184a 0x226c1a782951732 0x3dfc77c457f8d8a 0x33a4449837f0cea))) (q (q (w 0x1b1c61286b51032 0x15fc17485f72066 0x228c44381290202 0x30c07f8891069e) (w 0x40ca07fc0c3113e 0x12cc3c188190696 0x3f1c2ca85991aaa 0x2ee22fdc0c30252)) (q (w 0x23427b8497081a 0x1f0c3cb86f309c6 0x13642ce81e9182a 0x1564305815302a2) (w 0x2a0452688131a9a 0x355422a85950f62 0x222c2dd86c71126 0x3d2c12988911102)))) (q (q (q (w 0x228444386c51136 0x30c44780ff0bf6 0x2182046c0c3113e 0x30a41578e391fb2) (w 0x3fe44e86211612 0x228c443834f1c7e 0x30c447889d0962 0x7a4159877082a3)) (q (w 0x39bc5848a21144a 0x1a446bb889b0c42 0x2b2440481511142 0x1ec43db87b31026) (w 0x23444e84b10b32 0x221c45188951102 0x35e2046c0c3111e 0x54e60d8c170696))) (q (q (w 0xace6388fd71af1 0x138e1e990331af1 0x342a2fdc0c30252 0x1dc61a2834b1716) (w 0x3f8440c80c30bf6 0x4a404681a31f62 0x3ac5ca408d8186 0x17dc2fa85eb1732)) (q (w 0x3e241db8d548bf7 0x12c471c8ce91e32 0x5421dbc88f113a 0x227426987b71592) (w 0xd3c5ea86b70bf6 0x14cc448853f1142 0xa54446808d0a56 0xaca0a8c0c3111e)))))))) (q (q (q (q (q (q (q (w 0x21841db82b383ae 0x176c45181510afa 0xd3c5ea86b70bf6 0x14cc448853f1142) (w 0xa54446808d0a56 0xacc40c41518186 0xede7d88fe10567 0x23429f88a102a2)) (q (w 0x1f12046c0c30252 0x14342a882e9098e 0x4545ea8f6319be 0x4561a785eb1d3a) (w 0x228c36290250afd 0x4a414a8115113e 0x30c443888d112e 0x13041594151811a))) (q (q (w 0x2b2465180ff10c2 0x16543de87b70dfe 0x1b1c44d88931aaa 0x22741a788a30d8a) (w 0x30c0a88887113e 0x2e6408e868e81ff 0x1adc5ea81150bee 0x13143204115869e)) (q (w 0x158c40d840b14be 0x22dc5e1868f09ca 0x28742f8903b083e 0xd3c35b8bd5082e) (w 0x3a346d24151822a 0x193c3f68a41113e 0x228c71c88190982 0x45444e8bd50bb6)))) (q (q (q (w 0x3fc29585331122 0x225c446808d076e 0xace06182950252 0x2e642fc80eb1b0d) (w 0x4540a882b32066 0x14cc5ea86b71122 0xd3c1db80ff0a56 0x223444b8129052a)) (q (w 0x4122075c08d0186 0x4946bd8a950602 0x107c44b8d7907a2 0xba42f78d1081ff) (w 0x194434641158402 0x272c28787c10bae 0x2f0c0928331023a 0x342c81f8a2309ce))) (q (q (w 0x45407f83451af6 0x107c37f8ca310c2 0x35542ca8a730f7a 0x1b14363889b1126) (w 0x221c4468897052a 0x3ac450853f1146 0x30c44f808d0186 0x1b1c8258a7281ff)) (q (w 0x23407f889f0d8a 0x22847a580c301d6 0x206207fc0c301d6 0x68c7d88fe102a6) (w 0x3fe061812901fe 0x2c1436b838b0cf1 0x2b244048e6f144a 0x1ec43db87b31026))))) (q (q (q (q (w 0x3d0a0a8c6210b2a 0x5446aa8a7309da 0x220444b86c51136 0x227445088a3112a) (w 0x14fc44f8f4b0b76 0x1dc427141519142 0x68c7d88fe11032 0x23407580ff02a2)) (q (w 0x23606188870252 0x23435e80c3113d 0x3ae59b8516811b 0x2360618aa30119) (w 0x23646848f411171 0x4547b186811f56 0x4042f58e9d0d8e 0x15f480040c38d8a))) (q (q (w 0xb840eb88531076 0x214a07fcc2518e2 0x2cd441d9017074e 0x216477e881501fe) (w 0x234421885f10ae 0xe3403f8aec81ff 0x26c467888791066 0x161a0a8c9bd121a)) (q (w 0x20c409f807f1722 0x205a0a9c90b10ee 0x18845a1881f166a 0x1fc73185868567) (w 0xacc489883904a6 0xabc0ec815102a6 0x5465a68c2518e2 0x54e1ab83ab1e9d)))) (q (q (q (w 0x33c443c84f515a1 0x26f448689b102a6 0xd5c1d58e4a876f 0x1ef43928f9289c7) (w 0x138c43b857d0b2a 0x206a27ac90b136e 0x342b1c01703d6 0xeac009820d10d6)) (q (w 0x1b1c646457f86ae 0x1a0464990370212 0x17ee08b8c450602 0x3e6440f8cc1102d) (w 0x2bb2159c2b3057a 0x20e409f807f057a 0xace159891310fe 0xee41438c3903b2))) (q (q (w 0xedc27a857f0bf6 0x2b0407f815106fe 0x2baa061c0c30d8a 0x1ad207fc0330a4a) (w 0x17cc40d86418cca 0x15fc40a4651843a 0x68c63881b31ee2 0x214c1d38fb08cf3)) (q (w 0x15fc2fd83b88d1b 0x31c41eb82870d1a 0x1dc63288ac10346 0x30e04686510186) (w 0x20543c1ceb7109d 0x20ea3cbc2ed0d8e 0x3bf459a881503ae 0xf4c1e8879710b2)))))) (q (q (q (q (q (w 0xdba3cbc6c510ae 0x15bc0a7859513e2 0x1f16363884e8f57 0x94c3cb837f0f56) (w 0x234421885f10ae 0x348c81048b78d8a 0x7645a686c71173 0x94c3d54a2587a6)) (q (w 0xeac80c8d0911b2 0x3fca3d5c37f06ae 0x16543de86ff022e 0x13d406187ab1a46) (w 0x1b1c36288b7144a 0xdfc03f8bcc8f57 0x40cc1298797102a 0x1b14421885f10ae))) (q (q (w 0x1e5e10e833505f6 0xba417386c71fb5 0x28941dc81d507ae 0x87419a82fb0f2e) (w 0x2343d582030402 0x40cc34647978d8a 0xf4c1eb8287102a 0xd5c730468d8346)) (q (w 0x1eae0d98f71105a 0x1fbc408858d1611 0x342446c825311ee 0xdfc1ab84e302a6) (w 0xf4c1eb8287055e 0x45c7f741538346 0xbb40a944e390fa 0xf4c1eb82870f56)))) (q (q (q (w 0x1a4c41441538346 0xba41738499022e 0xf5c34684e302a6 0x1e5c0d181a90366) (w 0x30e36280c3011a 0x26ec4da8b3510f9 0xf3e1dc83ce82a7 0x2054421878310bd)) (q (w 0x309463882ed0266 0x3a745ea8af70652 0x1a3459c44e38bd6 0x213c2b78eb7029e) (w 0x1636046884310be 0xa545fc81d51171 0x1e433884a88f07 0x15342e781991b56))) (q (q (w 0x1ef45e486b50e4a 0xee42ca83291926 0xf5c2bf82871a46 0x2b043c181d918e2) (w 0x1b2c04684e30b1a 0x21ea271c0c30dc6 0x68c0d48c710afe 0x1b8c560858d09c6)) (q (w 0x3842271c6cb0186 0x16361ab8b4d0756 0x216c338c1170ddd 0x138e06184e3011a) (w 0x2bdc194813318e1 0x1e0e2f58e9d17aa 0x23442d87978ce2 0x214a45cc0c3116f))))) (q (q (q (q (w 0x405c0eb8a25993e 0x3bf459a88151076 0x210c42f885910ae 0x2b042bf8b4c94ab) (w 0x306465686d09563 0x173c08484f319de 0x2f2435a81170a9a 0x324c194820f044a)) (q (w 0xf5c15782e10772 0x13d41db82b303b2 0x2ac4560815106fe 0x23427188b914aa) (w 0x21ea0a8c0c30dc6 0x295455881510352 0x30c37184e31172 0x19c452a4151811a))) (q (q (w 0x138c45c8151011a 0x2f52061c0c30dc6 0x1be41e841518bd6 0x2d1c73b82af0e3a) (w 0xace0a782530366 0x412c69384631f6d 0xacc34688151836 0x210c42b884f1abe)) (q (w 0x118e08b8ea6876f 0x342446c856f1e46 0x2d341d590190f56 0x3e744c544e386ae) (w 0xacc48044f58a62 0x1be64ba882912da 0x138c653811709ea 0x1b1c08a83b71f06)))) (q (q (q (w 0x14ac0a8808d0d8a 0x14c423143b78186 0xd5c5a683ab1bde 0xede1db88b688c7) (w 0x138e38e8a5315a1 0x118a27ac08d1c89 0x118e36286e31562 0x22de7c083291849)) (q (w 0x2b345b08f2f1f21 0x22dc6ba85a30b9e 0x1b8c04682950cf2 0x1adc5ea8ac10d8a) (w 0x118c3658d230a56 0x22e606183b709ea 0x30e463882871d59 0x1adc45c8aeb83b2))) (q (q (w 0x30c27a84630a56 0x22e608b897888c7 0x13d436284630ce1 0x20ac77e890288c7) (w 0x2f7480e898d130a 0x295455886c71a46 0xedc061852b143a 0x1dc6046877108c6)) (q (w 0x2bb64be8efd1201 0x2a3e54789751052 0x40ec5ea85bb0ee2 0x1dc6061852b08c6) (w 0x31c4577c2e10771 0x31143b881d91872 0x14ac50e8a551562 0x23423183b70186))))))) (q (q (q (q (q (q (w 0x2acc0c28f8e8ee3 0x2d845478ce91a42 0x83c2e78117159a 0x19e445b8d750b46) (w 0x1adc56082950b76 0x14ac50e8a5517aa 0x23423183b70186 0x29545588aeb0ee2)) (q (w 0x14ac0468a1d0d6e 0x19e623183b70186 0x216442b8efd1029 0x25da3b8c84310be) (w 0x28764ba882915da 0x12642988771022e 0x12648198a548933 0x30c1db84630cf2))) (q (q (w 0x1a7436c4a55811a 0x94c47b86211022 0x342446c8f4f1bde 0xdfc15782e71c96) (w 0x7641ab8b4d07ae 0x54c488469da02e 0x2cd448041539386 0x25d44bb886f12fa)) (q (w 0x1a7408b81530a62 0x30c046849914aa 0x30e33c8463076e 0xc7c5e4854b19f5) (w 0x3b461282e3202a 0x1a643628b371732 0x2b046a48d7481db 0x2fe40998bc882a7)))) (q (q (q (w 0x1b140a98203116e 0x30c14a84f501da 0x214c1d38c7081db 0x3ae441d901703ae) (w 0x1a348198b9905f6 0xede05b884310be 0x15fc1dc831b1731 0x30e463882e705c2)) (q (w 0x2b0407683b703b2 0x3b6061808d052a 0x3b41dbc6c51109 0x37541eb40ed8186) (w 0x20ea24ccbf908c7 0x40cc51244f59f26 0xf3a298c1d7202e 0xf3e101820105ce))) (q (q (w 0x89e5cc82271ae9 0x1f1233cc3cf0f31 0x215c42188150566 0x234298808d01da) (w 0x13d409f84e28567 0xacc42d44e39076 0x210c42f885709c6 0x21aa159c0ed011a)) (q (w 0xeac81544e3a052 0x3bf441744f5969a 0x26a448489af134e 0x2e6418084f48a63) (w 0x2872346c2951562 0xba429881170d2a 0x1a340ea83d70a63 0x2ac427a8b988d1b))))) (q (q (q (q (w 0xa541ab83d705ce 0x138c80a44f583aa 0xa545cc830109c7 0x30c27a868c8d3b) (w 0x21d227ac2b301da 0x1a3648489af1d72 0x45c34a8c6f1439 0x1a3418082b301da)) (q (w 0x329c14a8b9905f6 0xf42346c0c309ea 0x80c10083b90a62 0x30c076868d0a63) (w 0x1a72346c4f50566 0x7641e983d7050e 0x13d434681d9079e 0x26ca1e7c2b30186))) (q (q (w 0x80c23144f58c42 0xf3c15981d50b1a 0x2f2409983d288c7 0x2e64113831f0636) (w 0x3b406182950a62 0x221423183cf0566 0x19e2076c3cf0186 0xf3c23180ed03b2)) (q (w 0x30e06182950566 0x1fbc076c4c11611 0xb9c47b889d1032 0xdfc6bc82af1af6) (w 0x94c1ab8b4d07ae 0x228c046883d03aa 0x30c44386c51136 0x5447768e9c8567)))) (q (q (q (w 0x227471c8ae8879f 0xf3e2be8819079e 0x31c461c85fb15dd 0x1b1444d83cf03b2) (w 0x228c4438861071a 0xf3c08b8a72879f 0x30c046883d0566 0x2242159c0c3113e)) (q (w 0x226408b83cf8d2a 0x30c159808d107a 0x114c06f87928187 0x2a1456e8b5f0ab6) (w 0x14dc29d871d14a6 0x3adc0a78e771e46 0x20540d187c50ade 0xb8c5c5885707aa))) (q (q (w 0x217441e88510d8a 0xeac421885f069e 0xd341a5834510a6 0x1dc2159c08d0186) (w 0x214c41e86c51716 0xd34159834b068a 0xd3442d808d0186 0x1652159c08d0186)) (q (w 0x1d5452088071d2e 0xe342be8ad10eb6 0x3ebc41d813f1c8e 0x210c42f885d0566) (w 0x30c1a6834f107a 0x1af442d40c3811a 0x30a159c0c3011a 0x300c42d84638d7a)))))) (q (q (q (q (q (w 0xebe04680c3075e 0x3d22298c2bd11d9 0x262229bc3a905ce 0x39ca29dcf2f0ae2) (w 0x21ec29d86f903b2 0x1afc1a686c1022e 0x23c25881848b1b 0x21c20c2c9b912ce)) (q (w 0x16322fdcb5d13b2 0x30c1d782b308c6 0x21cc1d6853688c7 0x6a47b883d307ae) (w 0xebc06184630346 0x30a159c2b3069a 0x34ec061c2b31a36 0x1b243cb42b3811a))) (q (q (w 0x6147c643af869a 0x156a0c2c0c306c2 0x10c4526866d09f2 0x19d436b8ba1100e) (w 0x14ac5ea86b70bb6 0x25b431081411de6 0x14ec4be897712ea 0x21ec0c286cf1a46)) (q (w 0x45c06183610d9a 0x1b241d78671069a 0x30a0c2c0c30566 0x2d5c40543af8d92) (w 0xd3414a8ac101d6 0xacc1d789bf0186 0xe746384185830a 0xebe0d18faf10ba)))) (q (q (q (w 0xe641cd8bb11e91 0xd845608c711872 0x2dfc43e4463869a 0x6a41d7834d08c6) (w 0x30c04681850346 0xacc3648670811b 0x236061808d0d32 0x61610e82430ba9)) (q (w 0x26ea1d7ca290531 0x232231c8371d86 0x30c55180c30d86 0x16540918fbe811b) (w 0x3a746f7853f0d26 0x1ef440886db0cea 0x392c2b7825311ee 0xabc684885311b2))) (q (q (w 0xf5c1bf83ab2032 0x2340e68dd707a6 0x30e36281150d8e 0x40462e867f0aa1) (w 0x40636281511d3a 0x348c7f98d5f12dd 0x1b1c0618e59022b 0x40404686c50246)) (q (w 0xba42718b988187 0x375c1e983d70756 0x25d2080c295039a 0x364a271c9a70d2a) (w 0x48c2718b2d18a6 0x12ac2cb87bd0dfe 0xa3c363865d1a46 0x40541718c2506fe))))) (q (q (q (q (w 0xc0417d8e590d32 0xa54362810119ba 0x283229bc08d0186 0x48c08a453b8246) (w 0x14dc29d458d8d8e 0x2bc229bc08d0186 0x337418085370402 0x23414a80c30202)) (q (w 0x2c043068a1a8187 0x48c2a88445087a 0x4060a88e9d0a1a 0x14de1f284691e1d) (w 0x48c04681010ddd 0x1542080c08d0186 0x3174336c50d0a4a 0x169c0a88e9d1436))) (q (q (w 0xf942338f0e8ce3 0x40433886ee8cf3 0x40604681230186 0x30c046812319f5) (w 0x19bc0c240c38202 0x2fe410e83d7173a 0x2340e682950186 0x1a363108d408203)) (q (w 0xaf43278593175d 0x26c44188877071a 0x333a2c9c90b136e 0x1a7612988f71612) (w 0x1be642c853312ed 0x26c441884c10b25 0x205c26088788b27 0x1e5e58289868ee3)))) (q (q (q (w 0x24323cccca3071a 0x1dc43cc881f0982 0x205c15e88788f8b 0x1e6637f869d0f32) (w 0x1e6440f8ecf1219 0x1d2a3ccc6ff0f8a 0xa5c312822d061e 0x193c270837106de)) (q (w 0x51415e84c10c9a 0x21fc4be89bd17be 0x244c41c858f131a 0x20242c987991346) (w 0x1d1c37f8a4d1592 0x1ef43d887b70f66 0x3482270cd231dd2 0x25d23e2c4ab094e))) (q (q (w 0x20243cc88539ada 0x1ef43db87b31592 0x67c2e787c50b2e 0x362435b8665066a) (w 0x348c270852b1fa2 0x19445fc86c72076 0xa5406186c5011a 0x232270c1011cb2)) (q (w 0x357a2c6c6c50b1a 0x13842c646518246 0x29aa080c1011cb2 0x190450644e182ae) (w 0x90c11c8b9d0246 0x2340e683d717f2 0x163614a80c30202 0x19064d4869512ed))))))))) (q (q (q (q (q (q (q (q (w 0x199643a869510dd 0x1e6642185331201 0x190434a8a7f1051 0x1dc42be838d09c6) (w 0x1884614496f93e6 0x138c320866512ef 0x24324b7c96f143b 0x25bc40f890b1bf2)) (q (w 0x314c271496f9fd2 0xe3436d88110dfe 0x21ba512c58b0ee2 0x2872514c83b0a66) (w 0x1e6435b8675144a 0x39644b7852b1fa2 0x337417d80c30246 0x23408082950b1a))) (q (q (w 0x357c4b74a1d8d8a 0xaf434e496f9cb2 0x1a7640b887710f2 0x1a3243bc691135d) (w 0x242c4868911057a 0x25ba346c843103e 0x16340618a1d0246 0x406362808d0202)) (q (w 0x12622c6c7e904cd 0x23414a81cd1bae 0x14c224cc1010186 0x26e441a867515c2) (w 0x202443d838d0db6 0x270469185950f66 0x67c3e247e9921e 0x1b6c4078a410b2e)))) (q (q (q (w 0x28a43cc8e59071a 0x19d445b8d750b9e 0x14ac7e88d890d6e 0x396404681230fd2) (w 0x30c08086e317f2 0x1f1624c8d23052a 0x1f1437781230119 0xf423e2c1010d96)) (q (w 0x54c66e8f810636 0xa543e287e9910a 0x126408080c3011a 0x2bdc45b86b48f8b) (w 0x205c298887892df 0x164c58289b8902f 0x1edc3d98ac91012 0x164e2be838d0b2a))) (q (q (w 0x287641c85311379 0x164c40f85311219 0x20a22c9c817143a 0x165c26088150a66) (w 0xe3436d880f1482 0x3f4437c8a290afa 0x173c28390390f32 0x19d445b8d750b46)) (q (w 0x176c2c9852b0d6e 0x169c72c829512de 0x40406184990f8a 0x1a763b8869c8b27) (w 0x1a741c684f50db9 0x1edc3d98ac91012 0x26e439185950f7a 0x19444e08e590d1a))))) (q (q (q (q (w 0x12643e2808d0b26 0x12643f480c30202 0x23414a80c30202 0x26f46e48a1c8187) (w 0x46408f8f0e8203 0x375c173820c8933 0x405c749849907ae 0x17c42a8459383a2)) (q (w 0x311435a90370a06 0x1bfc7f946518602 0x1a3625585910f7a 0x2840d0816f161a) (w 0x357c08a8ff91fea 0x1944363816f9a46 0xca466e86c50246 0xbb41dc83011926))) (q (q (w 0xa541e983d705c2 0x30c2c9811903a2 0x59c0d04593811a 0x89466b41678126) (w 0x24c42046519e1e 0x46474987ea8d3b 0x23406181d1023e 0x1a7451b47238b26)) (q (w 0x1014787864502ce 0x17c42e6855107fa 0x337435b86b50246 0x163418d8c930652) (w 0xf5c17082ed0772 0x74408c811f18e2 0x59c09186ee82cf 0x23406185930e46)))) (q (q (q (w 0x30e046810f052a 0xd3c3fc869319a9 0x59e04681190186 0x144c1d58a930025) (w 0x55c0d081230096 0xd2c1a7834d068a 0x59a18dc1cd0232 0x234061831b023e)) (q (w 0x3964363811482cf 0x30c1a6834f02ce 0x45604681230d8a 0x37ba0b3c6911369) (w 0xc6e5c58ea70d26 0x348c147868d0cb9 0x305c6af831b15b6 0x1b14363812305da))) (q (q (w 0xd2c1a7834d068a 0x23408a81d10186 0x2e2c6df85fc8637 0xd1408c8e9303e2) (w 0x74408f834b069e 0x34422380408b1b 0x7c42fe40cd819a 0x23408f81190662)) (q (w 0x30c1a7834b0636 0x111c008816e888f 0x163436381d1069a 0xc6c362808d022a) (w 0x23409180c3069e 0x30c1a7808d0a76 0x48c061834f0dde 0xeac5484115811a)))))) (q (q (q (q (q (w 0xcc455381fc82df 0xd3c377431b8232 0x3ac3668670888f 0x4643f5458d869e) (w 0x191660f88348b27 0x1b240e7858d0ddd 0x48c0468115052a 0x9247024671811a)) (q (w 0x131e35e84c68493 0x39b2346c0b11bb9 0x43c724469d852a 0x1dc61738fd28e47) (w 0x37aa3e2ced708ad 0x72c74947e99322 0x9ae073826a902f 0x2cda420c1231ad1))) (q (q (w 0x36bc55b49919c66 0x189e2d68626944b 0x18c2317c5af0c5d 0x6c477546318b5e) (w 0x29560d88e6a946f 0xc6a2c0c5af0b01 0x7cc769431b823e 0x29ae1048c2c83e7)) (q (w 0x352253fc2091db5 0x5409a4a8f9582 0x2a466d78cde826b 0x3b1a01ec1e50079) (w 0xb9453f4a939b5e 0x2a8e0d48ef294ff 0x3db23ddc1bf0f75 0x4cc09a4ab18352)))) (q (q (q (w 0x16343c180ea826b 0xd1470840eb869e 0x16363648bfb1632 0x2c642c68a5107a5) (w 0x4543388bfb0d92 0x19c625984928b1b 0x221221cc4010871 0x45436480eb0b1a)) (q (w 0x47c2c940eb852a 0x47c08c81ec8b1b 0x1b7427a89b88f07 0x20dc2608fe489eb) (w 0x193c2ee89a6956f 0x177655b85651612 0xdfc1e882af1372 0x1ecc564880909ea))) (q (q (w 0x357c2ca81010f6e 0x8fc23744f59a46 0x25bc40582031762 0x7440e681a309ea) (w 0x23407586c9039e 0x45436786cd052a 0x13d6310883088df 0x2b244dc85310c96)) (q (w 0x202e2ca8a1d0f6e 0x192c27ac4c109e9 0x13d436b4a1d8c9e 0x1f9c52088090b2e) (w 0x2f2433a8a1d0fda 0x202c2958fd10df2 0x1b240e781d10346 0x1b3c69180eb0d9a))))) (q (q (q (q (w 0x13d604681cd022a 0x229461283990025 0x362c2c684f5055e 0x1b342d38b9f039e) (w 0x11bc369896f0bb6 0x74407581150d92 0x20d2237c295011a 0x1edc56485dd057a)) (q (w 0x111c23741018202 0x374a223c1150d92 0xf4c1eb8bf90732 0x111c0758115052a) (w 0x684049859288df 0x58c3f544f5823e 0x58e08f84f502ca 0xde61e9837909e9))) (q (q (w 0x11ba27ac0130ca1 0x111c08a808d06f2 0x4021bcc1150d92 0x348c77489b913ce) (w 0x4062d38d5f1cb2 0x144c1ea828905e5 0xd2c0ac839d0232 0xa54080834d068a)) (q (w 0xd341a7834b01d6 0x45422386cf06f2 0x4540468163011a 0x1b2408a86cd088e) (w 0x3ae0468123022a 0x372a080c2851c99 0x1b0c07541158982 0x58e0a28c8282b3)))) (q (q (q (w 0xa1640f81c31085 0xd3c10186e30c25 0x46427a42f39c66 0x191414d4379841a) (w 0x34842cc87bd0e8e 0x129c56284a8888f 0x1aec342855088df 0x45450244f58d6a)) (q (w 0x1d1452085950b32 0x173c23780790536 0x111c47386c109ea 0x73c0e88b7b10f6) (w 0x35d41078e330b4e 0xde41d683d1055e 0xa540ac82f3044e 0x1bbc1a7808d1582))) (q (q (w 0x1594327411581d6 0x94c14b89e90fca 0x1be46c485db10a6 0xf4415781150f32) (w 0x89c1078379075a 0x7441a78ac11aea 0x1bbc1798e33039e 0xa5404680eb02b2)) (q (w 0xea47c08da6822b 0xbcc35f811485e7 0x38cc046829503a2 0x89a08ac0eb0dde) (w 0xeb46ba823906f2 0x2b0463883d70752 0x68c08a42f3869e 0xa540ac86ef05e6))))))) (q (q (q (q (q (q (w 0x20da08ac0eb011a 0x35820acc8290d26 0x1af408a42f385ce 0x236046812301d6) (w 0x2b3a08ac6c9103d 0x6ac42743798056 0x37ba1d4c8931056 0xf4c1ea834505c2)) (q (w 0xe6c52842e185e6 0xeb60d28b5c8737 0x158a223c3a71bdd 0x83480a800d0026) (w 0x2b0434c83991762 0x260a237c287069e 0x188426a44118822 0x13d625a877689ab))) (q (q (w 0x4c00b81eb1a2d 0x259a2b1c20d001a 0x13543f445658102 0x884553875689ab) (w 0x164e6d48a248b1b 0x384c536834507a5 0xb3c16a8e150b66 0x184e0548df48bbb)) (q (w 0x884369c66f0669 0xb545068e151017 0x2343778023079a 0x25be2b78594914b) (w 0x276438d87b11abe 0x298c4d28fed14e6 0x1d5c136834d0636 0x1b1c55382a71ae6)))) (q (q (q (w 0x68c4528a0d0442 0x23436480230d8a 0x1b1c71048a58dde 0x135472549e79862) (w 0xabc16a82cf074e 0x111a26ac3d707a6 0xf5c1e982d5059e 0xf546b98d04888f)) (q (w 0x2834502c5dd0442 0x1b2401186c5114a 0x164a452c6ef011a 0xb7453e8af3147e) (w 0x164c11f897a943b 0xb746a145939a22 0x29cc0a78a56944b 0x63c2b489a51fda))) (q (q (w 0x3f5451180f701ca 0x1e0c51281ed016a 0xa0c1ea81a3018a 0x197413684ab0502) (w 0xa9c5538d730556 0xb741108daf1b46 0x283436386c90046 0x1bbc45286c5011a)) (q (w 0x28741d5859281ef 0x1b2401182dd14fa 0xb742c64a1d8d8a 0x3dc1a68a1d0046) (w 0x3de04686ef114a 0x2ee2452c08d11e5 0xa9251fc3e307fa 0x1b244424a51812a))))) (q (q (q (q (w 0x17842ef8a5c956f 0x4946b98cae94bb 0x260a562c219066a 0x2c14568c6c70ade) (w 0x1b5c1c58eaa95c3 0x1a6c2f285e30db2 0x1a444c789411186 0x1b1c4c145e59442)) (q (w 0x20ba574cc310ae6 0x7540eb88551a82 0x23de12988f695d7 0xe9c3f48aed8046) (w 0x21d457583d306fe 0x179432587ef15d2 0xabc31086911212 0x12ec01b87e28bcb))) (q (q (w 0x20bc092811d10aa 0x23dc01182db022e 0x263c4a088c3071a 0x2bb201bc713055e) (w 0x2bac1e984d506fe 0x1a84351803710ea 0x2034564864b1612 0x242415785e51022)) (q (w 0xde34889a70c42 0x33cc4f981d913a1 0x68c48488751852 0x27442c3882e8977) (w 0x290425d81d503ae 0x68c1bf8ae1101e 0x188401b83d707a2 0x3dc34889af134e)))) (q (q (q (w 0x8a01bc885156e 0x1a444d444bb811a 0x12ea01bc03709ab 0xdc1a286910fd2) (w 0x2ba451a8cf28bcb 0x178c74181f88fd3 0x20243248a210d36 0xb243db87b31592)) (q (w 0x20bc4f98ebf0586 0x1fa443a8aeb03ae 0x263c4a088c313a2 0x1a4448481a30d22) (w 0x6ec3f442c38c42 0xeac43a885513a2 0x188416183d50ac2 0x1a444d78909134e))) (q (q (w 0xd144428ab70bca 0x135401b834b069a 0xb0e4f3887c806f 0x270c0d18e8d1b99) (w 0xd2c6f78b8b106e 0x9341b745e3868a 0x28c4c58e5d0552 0x20dc36382db03a2)) (q (w 0x30a447a8fdf0982 0xe344dd80c31f92 0x68c48889c310fa 0x3ba061c0f7022e) (w 0x38844c5885d036e 0x45c12888370e96 0xb6c2f0830b0d8e 0x192c1dc836f06da)))))) (q (q (q (q (q (w 0xabc143813f02be 0x48c1e983d71142 0x21f41c6899f0186 0x2b2440886ff0e32) (w 0xb0c4078a41101a 0x24444dd89b50c42 0xaaa061c0f71386 0x3f7c41b80a30662)) (q (w 0x3f2461484c111ea 0x270c43e89bb011a 0x18841e681a3069a 0x24444e189bb136a) (w 0x20dc6ae82e081df 0x30a426088f51fbe 0x270c0468fc90376 0x3bc42e887d1376))) (q (q (w 0xd141a6834b1bde 0xb0c4078a410186 0x26ec4da86211222 0x290481a40c39386) (w 0x2c245a187ed0d8e 0x13044e18621055e 0x3732077c9bb106e 0x37ba0afcb050ade)) (q (w 0xf441d583a7158a 0xacc42e88f501de 0x68c0eb81cd03aa 0x39ba077c95301ee) (w 0x23dc3ed87ef1d12 0x111c1bf82af0046 0x244407783d307ae 0x3be4e189bb0c42)))) (q (q (q (w 0x1b5c2ad84fd0ef5 0x7e42b7814f08a6 0x16f41c4898b1696 0x19240af86c70592) (w 0x2b2440484631666 0x1ecc2608a4d1026 0x178c45087b10f6e 0x267c4a888d3039a)) (q (w 0x270c4dd89b50c42 0x37bc5c5883704de 0x12ea0afc3450696 0xeac0af83d51be2) (w 0x3bc1a2834b1bde 0x26b448889b50186 0xedc55b8885006e 0x30e1018e70806f))) (q (q (w 0x3be1d582cf07a1 0x316465f823f0839 0x6de367898882bf 0x2a9c1a581850ead) (w 0x169c45282211c2a 0x13d211fc0370d9a 0xd2c3714251857a 0x5140bc871c8567)) (q (w 0x243c43d8b5d0ae6 0x27042d38d771432 0x29b41e681231aea 0x169c30c86cb054e) (w 0x22941108e150b66 0x8fc15981a301ee 0x4fc1b64179806e 0xb542fe423f871a))))) (q (q (q (q (w 0x2a9c19a87570cde 0x35cc0c042c38442 0xd2c1e68e150593 0x5e425d82210586) (w 0x2b6a0bcc03701ee 0xf5415383770502 0x12ec11085dd07ae 0x1d5a0bcc03702f2)) (q (w 0x371a170c34b05aa 0x40c43d88f191502 0x2da21bbcfcf1a42 0x107669083b7829e) (w 0xddc48689d7130e 0x12c0c785691aee 0x60418e80a900a6 0x7340ea83351aea))) (q (q (w 0xf341e582db0346 0xa9c03c82af0bba 0x186436686cb1536 0xb8470a81790b4e) (w 0xdc07b8221154e 0xf3416441798976 0x168436482c3140a 0xb8470a81790587)) (q (w 0x3dc25d8221154e 0xb0c4df8179806e 0x12ec11082e10bfa 0x3dc01b817912a6) (w 0x5e61a28c9e806f 0x85a161c34d07ad 0x1c9c3a587350006 0x16bc3a7400383ce)))) (q (q (q (w 0xc3c11480030b56 0x2b741b7829d04f2 0x1f4c3a18253142e 0x53c38e872114a6) (w 0x79e1a580c28007 0x164c62783311b45 0x221436286c9143a 0xdc25d82dd052a)) (q (w 0xb2608e81ec8453 0xa9c5538d73144a 0x12ec16e82290442 0x12a201bc0f7006e) (w 0xf8c00a83e50166 0x2f945cc40f7801e 0x1be037848c8453 0xdde01b86bd1149))) (q (q (w 0xdc1e6c6bd1109 0x134c5278d4c888f 0x3792231c1450ae2 0x1b9a27ac08f0006) (w 0x79c70a459388aa 0xddc35e86c30b4e 0x16ae01b84470d7e 0x7f424e811d0849)) (q (w 0x35cc1558f0b005e 0x366c6838aa70bb2 0x17b41bb82dd0442 0xf2458c85a70b6a) (w 0x111c35f85ab0d7a 0xf9c51f4037806e 0xbfc680437787f2 0x88419a87570606)))))))) (q (q (q (q (q (w 0x3a344f68a0e8793 0x16ae10c8d72888f 0x17767d08fa31111 0x34c067806503b9) (w 0x178e0e1882083bb 0xa7614b8f170539 0x179668781c71a65 0x17b647c81c51085)) (q (w 0x21541c38ad118e5 0x2d8c34889af1246 0x192655b8885006e 0x19de2b786771d99) (w 0x37d238cc6911245 0x2b4434f474b812e 0x1d3e5b183870d22 0x6d4348810f1131))) (q (q (w 0x1fa43a788768fd3 0x192455b88850e32 0x205c3fa4649806e 0x1fa601b89288e9f) (w 0x2e1a406cb291971 0x43c38a48a5822e 0x1cfe39f83c48e2b 0x193a47bc76f1405)) (q (w 0x25c5e9410b8216 0x1ef435188f69353 0x23de15d85990216 0x1a9432786fb1405) (w 0x2112352c2bb0d42 0x43c0fd85e38bc6 0x1af463249d78346 0x1c5441f46498c92)))) (q (q (q (w 0x43c0dd884493cf 0x22224f6c15710d2 0x43c41d4a059ebe 0x13f422c4a1982ae) (w 0x193a50ec55d0ab6 0x20fa351c3c70d46 0x74c0c34a21822e 0x7fc0948364944b)) (q (w 0xddc5108f0f01ea 0x28867b0891c86ef 0x28140df81b510c1 0x24640da888e940b) (w 0x248c0da8898947f 0x279e0e289e6949f 0x1f02562c691149d 0x26fa568c8af036a))) (q (q (w 0x1b144da4adb8d92 0x270c022888515c3 0x24441e6899f12a2 0x26ec47a80371256) (w 0x28321e6c64915b6 0x1c944ed4adb823a 0x295a574c5950f7a 0x22840a78b3b18d6)) (q (w 0x2972575c98b1222 0xf1432783830702 0x2bb635e89c294bb 0x48c577caeb0ade) (w 0x283455b83cd0152 0xf36324898b110a 0x2972578c4b114ad 0x1c6c3b287211592))))) (q (q (q (q (w 0x14f463f8e2c94bb 0x2bdc08b885c95ef 0x234c38d876514ba 0x12c44d6899f12a2) (w 0x24ac5b489db12d2 0x15ac2b684b1006e 0xf344b4814f15e2 0x244450681231142)) (q (w 0x19244c589bb156e 0x1fe21e6c8850d8e 0xf3632483cd15b6 0x22123c5c78b1a5d) (w 0x205c3fc485d8d8e 0x21f441b88a10232 0xf340df81c7036a 0xf3601b86491256))) (q (q (w 0x1926126861f0c11 0x319a4d6c6c31381 0x2546424af780ba 0x2c560c7887a9603) (w 0x26ba58cc1df0315 0xe1c34f4b2d8d7a 0x2cb459bc56f166b 0xdc5b186911246)) (q (w 0x16aa55bc885156e 0x113c5c745ab85b2 0x2adc34889829673 0x2d561c2836e956f) (w 0x128242ec85d156d 0x278c3de4ab79446 0x14c37549e38552 0x71440a4b5780b6)))) (w 0x43c0fd8815838e 0x22ba0fdc1a313ae 0x64c08c81fb13ce 0x3f7)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,710609925079028620164107329550),(2,36271648864107700828045351),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(17,1425454),(18,70427603630808318149271692),(19,109962371203209),(20,109412682498185),(26,118761685573767),(27,2031809),(30,24846642993039092099235815724867576661325478240270),(34,2535581007247792619714919440703520),(36,827043686533867342118183862342),(55,71334740861516989502693515),(59,918845935957803149),(62,12322888955985366491143),(70,1581103),(77,792729752825897095),(97,1089973376754507945),(102,435805674616520401644369838214),(113,544757697290793403921059741836),(117,16913014831),(118,13577366650333239312401),(119,869295894897729693),(122,873791246241448070),(123,932352336927637648),(127,14564311239),(128,1067478468093370536),(130,66801121396443998319747208),(133,4169432583403485921312),(138,133600326926352),(154,616563056342517056409456197771),(161,1121528814205796553),(168,1121528813870317761),(169,623997044361407791257596919988),(170,1338782645162543749576811622776838),(172,136353804320784),(174,6936818042713054355603),(175,74962330121229603585056975),(177,3357703783266283421725),(179,136355146186855),(180,878304192523108507),(181,981886983952629915),(182,125903880405126),(183,1085473624679514269),(188,106115020095645),(190,72846488287666113760976922),(192,15235473546),(194,127008761061545),(219,16241877082),(238,4219216619733198953004432920502408),(243,1089977225179422889),(244,23757373539),(245,873790146729820294),(246,873792345753075846),(247,873796743799586950),(248,124804368777350),(249,111234457600773039487164461),(250,17780493412830554714585628074362396706),(252,14905419600110310195234),(253,864778549965406241),(254,873793445264703622),(255,873797843311214726),(262,107214464712872),(265,2089335797133173826439968242941962),(266,1324083581899038726),(267,1324114368224616454),(275,73148498426729669305155752),(276,1035929081311797422),(285,1053944579802652841),(286,127008761307271),(287,11585118260681968443421),(290,109413823348873),(292,128103306305670),(293,70124486732194071539032209),(296,309519165923708230582120095758),(298,10994736881380184383498),(307,837765199746654346),(308,1053944579064430763),(309,846779545961201811),(310,1053944578930204810),(314,131955422773392),(322,837753103238774817),(334,747778050492341194612722188326),(345,1089998116370202793),(353,106114684551321),(356,968380583989297286),(358,2271877479334687806636249575604240),(368,1040438179503923369),(377,106114214789265),(378,1080969475564880016),(379,12885426234),(382,168228769128466),(388,1089973376486105234),(390,777456570030584210928213245992),(392,170161124152283496592122683575818258866208),(396,63140865398122214537117884574230708290),(397,1040433230359289994),(403,2974049),(413,11806479223652350337056),(427,106115020071065),(431,1026919682631073959),(432,1121502422637977753),(443,9150553440042737549446),(444,127007553347719),(461,1089977225380847784),(463,1139516821147680944),(468,8043492068451037167649),(470,1288061931101593625),(471,14508844018487257410519054),(474,1135012671898730652),(475,3357703782166771793951),(484,69823878671846889527640239),(486,136355549855878),(487,117658348216350),(505,1504253408134668358),(507,14794739153262386675778),(520,8486484108109022879815),(522,12027736546106405347334),(523,1040450275608486035),(526,594273483849764854530989883423),(528,968388282986668167),(530,963883583378350214),(531,1035941177416278150),(532,69521130771167260737863874),(540,117112015798416),(544,1121528813870252208),(546,136903225057464),(547,309519165333322333386386317326),(555,117660630597718),(556,262473514573395310948597170186),(557,133054732566609),(558,5801308950768048777645503533146144),(559,1058459725644046478),(561,34156102417216048789192733),(565,1053962173263995018),(567,9298280515572386455729),(588,106664977227914),(605,1581230),(611,133606837706953),(617,1585329197416046624),(618,131956831363184),(621,2028466291749516060052333485178886),(624,932333094467510411),(625,128658297241706),(632,981902380739747986),(633,1089988771796639890),(634,264949999373134790096815652895),(639,127008761045097),(649,465519862336850895076083253388),(650,708167596529302829295919693855),(651,75264524637588223847415976),(655,136905573990553),(664,4169432583401271197713),(667,8670902071379134398598),(669,16644882591),(674,8412692696941886718105),(676,616568195236737835388193980446),(679,136904701452441),(683,13577366650333239771215),(688,1035926881885814886),(689,571997215260455925765106925736),(690,1089984361601835023),(699,15052993575241854238749),(701,309517351944682983435171766286),(703,75264044855606920887902361),(704,307042983687456028022492430370),(706,138553297944732),(707,1585329197147226129),(710,127005942481071),(711,9298212957725321977899),(713,264946674421302474197661204494),(717,309519165923766793322409361440),(719,1058442130840871051),(721,1135041812513849524),(722,1062978720112394410),(723,16242262243),(725,132502896582795),(750,105563720712225),(753,864774701003046945),(754,7084337941660231131169),(756,13282196222757367775272),(758,864793393237540897),(764,1080992019110232232),(765,10552519480646496944159),(766,9150666051479267508390),(770,1630361895557636173),(777,8671005660219421614219),(778,1085496716772638891),(787,297137347494716228791800496162),(791,277331515939597768003812868140),(792,307042076882487431396084695084),(793,1085494517279621265),(800,131956832125040),(801,1135037413930541228),(802,1089984369185382415),(804,1630433368712503370),(808,8523269561547263983754),(809,1139547611231748280),(818,126458199769116),(821,70428415436174596618125454),(822,1103501219140788376),(824,1504245711217238030),(827,4612208486017848016928),(828,8080606261020428746886),(829,540496282352246802),(830,981870484633411611),(833,8966135550450710519986),(837,1589814104137277454),(838,932341339932188702),(839,134702658117778),(843,224308425965654),(846,1080969473349263407),(847,4612231004564197179424),(849,911220587444230069240163860512),(850,36574175408367542557073440),(851,940940819941246109653683372112),(852,124523824041323385426673696),(855,1121502422638133421),(873,133605897994406),(880,1085495067438088337),(881,1089998115900424361),(882,134706416558269),(883,24181431311148993462222862),(884,14351864145614343323654),(885,8486466158039661658246),(886,14499438098204019736582),(887,16644980950),(888,14315123789751604543522),(889,14942159955973048975366),(890,15089733908562725388294),(891,15089887040847405711394),(892,1080981568514555993),(893,3023169),(894,3514655),(895,3547451),(896,1860046026913169450),(897,3318025),(898,3318029),(899,3350797),(900,3318031),(901,3481873),(902,3547409),(904,3449113),(905,3547417),(906,84121901645854),(907,3416349),(908,126456723087424),(909,3383583),(913,10671439896),(914,3547423),(915,14499591230488700059682),(916,14647165183078376472610),(917,14794739135668052885538),(918,14499591248083033849922),(919,297136440726627609514198237250),(920,788217906391629963),(921,3186983),(924,3186987),(925,3219755),(927,19647258394225192691089440),(929,3481903),(931,3547439),(932,118211460325511),(933,8671005660219421368459),(935,72541415948638605697663088),(936,16711983320),(938,3383611),(939,1040438178899951791),(942,3121467),(945,80273610948675),(951,3547457),(952,869293696008462448),(953,2028448957264014187361744988487686),(954,215512332943446),(955,309519165923712734181814820878),(956,222109402710102),(957,14942313105852063088706),(958,15052993570294320398402),(959,4612208486567603830816),(960,3318087),(961,106664104812682),(962,16617053857906804223007045228454756369),(963,3219787),(964,34156139369251542462447686),(965,12802522322347705884742),(966,3481935),(967,3514703),(969,30226318708694410943070226),(970,176477790994464),(971,940906973449409311594649436220),(972,963872585039945786),(973,2810177),(974,3449175),(978,2842945),(979,2842911),(981,58337017233056073467043871),(983,80273610948709),(988,3023201),(989,562998336295469085),(991,3219811),(992,711649014735487006),(994,963872585375948886),(995,3383655),(996,86871082803233),(999,986402681496125579),(1000,114363101986951),(1001,3416427),(1003,32342381650910976496189482),(1008,1441187618913452057),(1009,1035908187906162790),(1012,16644980800),(1013,133050705985670),(1016,36272091504896278249619508),(1017,584376614251204040031361687691),(1018,1080944184179867760),(1019,702641815480746012),(1020,1116972981198831736),(1021,1053922586415644778),(1022,15705358563),(1023,3449209),(1024,7896143326083057836171),(1025,2213875024314985848857),(1026,396360199998488593),(1028,3416445),(1029,1094501718279258287),(1030,62568368241635472765436038),(1033,3383659),(1034,83572547919905),(1035,87421711687819),(1037,136902151127206),(1038,1121528812326559913),(1055,684627416971264024),(1056,14429536286),(1065,1053959970750283865),(1070,136354877874208),(1073,9298244509318241714379),(1074,127558852665479),(1077,1026919683100868776),(1083,138553901154425),(1089,1085489020191482032),(1090,16644980966),(1106,84121901645910),(1107,127008761258150),(1109,837749804301860922),(1111,864771402066083904),(1112,72845935029523422786298017),(1113,109411771653769707727052827),(1114,927821796849270862),(1115,75264672256576809394880656),(1116,16241598550),(1118,981864992377716826),(1119,34156139261156903793066016),(1120,64080595611984007657504902),(1122,1562766664964194318),(1124,24181431311140196295327758),(1126,23879015370781403396653070),(1128,87971600752655),(1130,70730683825120790760251596),(1132,1135006073687965820),(1133,74962256293719262833090758),(1136,32342160285471893740584991),(1137,1121523315305160857),(1138,127008962789574),(1139,1121523315976560841),(1140,136905574113449),(1141,1589832797848731696),(1142,4169432583401338306577),(1143,27808651491857247890653210),(1144,297140974198442139580014854178),(1147,36574175403863942929702944),(1182,8634058125577939419334),(1207,1585335794418778144),(1211,37783101309046964621672477),(1213,8633913992795529773222),(1224,1121529364297031849),(1234,136353804664890),(1236,1058460275534078091),(1238,16241877116),(1250,13429788191944845393964),(1251,864786795631353905),(1252,1504264403250921542),(1253,1026942225639678146),(1254,113813011112078),(1255,2629919),(1256,1117019161626460249),(1257,3357703773920434716701),(1258,1292568831210160160),(1260,1288079525166710815),(1261,86447346669393529881428033),(1262,6420237140058287759494),(1263,932357836364718222),(1264,932357836364963985),(1265,106694160707106829351976992),(1266,1292568830941724704),(1268,3383599),(1269,1585315452715278367),(1270,7084265881866699538465),(1271,194065950040078),(1272,2892091),(1273,1080990364070625361),(1274,1080950781651853342),(1275,74962256293719262832951494),(1276,932356186828841099),(1277,68916778559838786648817806),(1278,3481963),(1279,8412670175645416308881),(1280,68916594069877852527411339),(1281,11806425149669892284448),(1282,105563720744993),(1283,1734183115005916078094),(1284,114363101986887),(1285,1585329197147168785),(1286,16644882646),(1287,10551947470165694996494),(1288,10551947473466041819150),(1289,1139547609419415733),(1290,596757225045801650684908077250),(1291,11142315338119512449038),(1292,716157562231423000),(1293,1121528813870399686),(1294,470970237928200221631537325737655631298570),(1295,11806479192865622130736),(1296,981890282352779328),(1297,8892357580805304344770),(1298,56825306493165181198278796),(1299,9298244509318241714380),(1300,963856092365529116),(1301,19647258443765338347929626),(1302,1121528814205984944),(1303,127558852821167),(1304,1121523864993988761),(1305,2398346971950310744078),(1306,3121505),(1307,292766964282286097),(1308,932341340871843994),(1309,963850593868234838),(1310,76168193357941247314985006),(1311,927847086958428193),(1312,3514721),(1313,2892097),(1314,176477790928928),(1315,2744623),(1316,157786093256736),(1317,3121473),(1318,3383643),(1319,1035933478015516705),(1320,6494042137350181625995),(1321,3416379),(1322,292764765259030545),(1323,414375148330934298),(1324,3394561233270834855965),(1325,1134987379708313724),(1326,26216945751939740300780551935304179265296927047712),(1327,1040449725382910154),(1328,3383639),(1329,138555109851260),(1330,792729753295634571),(1331,2892119),(1332,297135834677144667480610062360),(1333,75264524556531677361733805),(1334,8523422688884410425519),(1335,932341891634380959),(1336,14315123807345938333762),(1337,136353804435486),(1338,1139547611231617208),(1339,2892079),(1340,3394597262067920928800),(1341,7084265876919165763648),(1342,1085473625686343855),(1343,9187564032778806075537),(1344,3383631),(1345,2892111),(1346,3416411),(1347,1040449725382910094),(1348,1139547611231748312),(1349,2744607),(1350,24181431293125797785845777),(1351,623997044361407791257462669479),(1352,623997044324478254521815269548),(1353,8892326058356624605360),(1354,62871780463815627174445190),(1355,1035945575462789254),(1356,127558852591791),(1357,127005338452110),(1358,123617277192009961460531234),(1359,1134992872366907451),(1360,1089973374874558525),(1361,50033684897821),(1362,874060931337305936670510252112),(1363,15503745190),(1364,12885770304),(1365,2398328957551801262094),(1366,1135041812513890484),(1367,932347939015483531),(1368,409871548636438542),(1369,1771099121151472033806),(1370,1094503366003351690),(1371,72846193301955953345216706),(1372,8633913992245169733770),(1373,106114617516174),(1374,16242098279),(1375,8486340030308973068315),(1376,16711983288),(1377,132505715417264),(1378,1035933478015672353),(1379,8855414550312466382990),(1380,3481969),(1381,9187564043225576104141),(1382,131955691233424),(1383,1040445877024571527),(1384,7084261373319203307553),(1385,11806208971939372072977),(1386,34156139382775536758947882),(1387,7084382987553988771984),(1388,37783211921949166198521888),(1389,16644882579),(1390,94904624852840169098043423),(1391,1135037413930401964),(1392,136355750281322),(1393,2028404384168011861222355525255174),(1394,11142315338119445266446),(1395,19647258394225192691040270),(1396,5030577379783623014628861904691232),(1397,5030577386131516756438068585267232),(1398,136355750314104),(1399,41210997034670505318422337201019510816),(1400,4169378535256933785626),(1401,76171218835662161023672476),(1402,9150422825756194070571),(1403,114363102224523),(1404,1058466322848465038),(1405,103915594293390),(1406,932341341543014539),(1407,109411771653779054783848495),(1408,1085463728873414795),(1409,1080943079768596527),(1410,14020088508102268911676),(1411,12885639232),(1412,13577366650333239574576),(1413,1040449725315760270),(1414,114363102093451),(1415,7084252354570109820987),(1416,936862535503962271),(1417,1085485721589465289),(1418,73148129500838899546685468),(1419,8855301946026721869968),(1420,4462605538603796479458634070392976),(1421,12885917760),(1422,1116998273120706712),(1423,7084387452663326171179),(1424,5111783787408652626005325860470984),(1425,136903694680169),(1426,7969961822627082592394),(1427,1058442130840731787),(1428,113812541137055),(1429,106115020226720),(1430,133606098829414),(1431,9187573055923462799573),(1432,932353984919879819),(1433,1657386792527913033),(1434,4612231004564197171232),(1435,4612231004014441357344),(1436,113812741693515),(1437,3394610777814538125343),(1438,127007620407462),(1439,1292566082363932698),(1440,2213875024315052974106),(1441,4169450597799847788561),(1442,11806479192865420607517),(1443,264946673646399610962649014289),(1444,4169378540207890579470),(1445,13356005721448725102666),(1446,869298094524833945),(1447,12765628834200219279389),(1448,76171219020335037466517712),(1449,32342381650910976496230442),(1450,11584848044703789326362),(1451,8486466158036507517062),(1452,3246987262537337356302),(1453,15235014794),(1455,1558314196654440474),(1457,136354878406714),(1458,986376289995956366),(1459,3246987288378746650656),(1460,396360749821452314),(1461,1657386792527921231),(1462,1121515068766748853),(1463,132506655146153),(1464,1585333594590093344),(1466,869295894494970001),(1467,9187573052624927908041),(1468,1035925232752582790),(1470,9298244509318174605513),(1472,5111783787106199801156788100366530),(1473,309517654212968340240143351840),(1474,37782916774043986778587161),(1476,932332544577454225),(1477,106114483200145),(1478,118761685926023),(1481,4169450606598894059600),(1482,69521204589670402503540930),(1483,13577312604387052888111),(1484,1035929081311772840),(1485,190771442090016),(1487,136904701657257),(1488,37783212016548400826384464),(1489,8855486620551492485288),(1490,70126220951341723301773506),(1491,1121523863249158325),(1492,1121530463808970968),(1493,76473745663680668939780273),(1494,226505569992736),(1497,1080992019110232231),(1498,12765561280205473407007),(1499,1117012019029639368),(1500,9150553451042149302470),(1501,27808245686013319186735121),(1503,1121530461929537689),(1505,1040450275608510671),(1506,1121528814205984976),(1507,10551893412126692425745),(1508,136905573990593),(1509,309519165813032273038830600224),(1511,616566985867709920896671514656),(1512,14631510227),(1513,1058460275534053515),(1514,136904768684225),(1515,111611974123661),(1516,8117414157133615824923),(1519,1558295504352665629),(1520,623997044324487282064988283088),(1521,1657452763560935472),(1523,76473745650164369412497576),(1524,106113609998385),(1525,128457555785481739334975536),(1526,114857140314817161924935740),(1527,69521130771167260804972683),(1528,14161338506),(1529,7158129430352400441490),(1530,2434149150677748508063339809095720),(1531,37782289566731082144284704),(1534,13577366650333239771216),(1535,562998336295403549),(1536,34155991687204313848217632),(1538,106115489857585),(1539,1950108670390173727),(1540,235851418894416),(1541,202866069995552),(1542,37782289530702285125320736),(1543,1441253589946695712),(1544,104580053358429769665429575),(1546,1085494518957662409),(1549,1085473625417687185),(1550,132506990485680),(1552,623997044361353740367232049351),(1553,454634856505781752285016908601761049657410),(1554,136902151209136),(1555,1589839395187032124),(1556,4612172451171568713757),(1557,1950160347839463456),(1559,9187505488733838868674),(1561,1585335794150318160),(1562,70126220951343373106135234),(1563,9187505488733100589209),(1564,1121502421899804825),(1566,11806479192865622130720),(1567,11806479192865622065184),(1568,139104932921525),(1569,100953275899650754803785802),(1570,136905506881717),(1571,644065330154700831),(1572,136904768684201),(1573,136904701575337),(1574,7084346957107501006992),(1576,616566985867709920896671506464),(1577,11585037196439035723823),(1578,27808651554918638796890143),(1581,9039931532844889342146),(1582,9298244509318174679241),(1583,932325396946477102),(1584,136904768684185),(1585,309519165923712737481087778833),(1588,123616834470152191827386402),(1590,114363102478351),(1592,136902151209120),(1593,544986136809275417),(1594,123615100291544634567647238),(1595,114859759342597481028821024),(1596,117269494144196338226946082),(1597,37781330205425513064038426),(1598,122407096840658888262115334),(1599,11806208973589042167833),(1600,122105197422654854925770786),(1602,1085463728873414798),(1603,37782289530702285125312529),(1604,1085463729074946190),(1605,932356186829086859),(1606,981904030141407378),(1607,1855531430357508127),(1608,3689722642101707309096),(1609,12685058214),(1610,1085463728604979342),(1611,70730204160228680669446282),(1612,3394610785512663367712),(1614,869291496448450713),(1616,932341891634348177),(1617,94905289007702009469853725),(1618,10551947455322220896270),(1623,106664641511558),(1624,38884584370724171464149310769110007942),(1625,8633913992245169840270),(1626,3367548648892260790728930442054176270729756678),(1627,8080619775119255486618),(1628,7158124910807975280774),(1629,72844311567401956903420048),(1631,1040455773166624934),(1633,15369437304),(1634,8855432564711244300430),(1635,125908511481958),(1636,1085481873164558512),(1637,1044962121573064870),(1638,8929210533806894891142),(1640,127008760782983),(1641,96718677547955175890878481),(1642,10671439958),(1643,873799493921005706),(1644,1121528813870399654),(1648,576949579437753854169768378502),(1649,827014676888993628745944915982),(1650,1035947225669755014),(1651,720663362090942603),(1652,927828394320977935),(1653,13577312602188029493265),(1654,105563720646689),(1657,1585335794216992797),(1658,1504264403250921486),(1659,7600923336362504347663),(1660,1089968428347293712),(1661,16242229462),(1662,8412584591307564245127),(1663,8929093425371431690386),(1664,564559297937638673671957897362),(1665,579413066993516285054074077322),(1667,8412526042313250930856),(1668,837768498281513018),(1669,810742502202261534),(1670,864790096045736000),(1672,9298244509318241452204),(1673,7158151948349799022735),(1674,72844938756707060769087634),(1675,8523413693231168536710),(1676,1094503917571063974),(1678,995415378779332754),(1679,6862977020473640075402),(1680,131955220938833),(1681,138553096110173),(1682,96218677100679),(1684,1117012564556595289),(1686,91284746525813397331984424),(1687,12322906976431257542726),(1688,12322906976431257542670),(1689,788217355763310608),(1690,9187532497135450030186),(1691,4462605538603907146411177665495180),(1694,7195099482442733838508),(1695,1121502421899878560),(1697,11812593799),(1698,8892141388779454971934),(1699,9187577558973266985127),(1701,8043492043707663343646),(1702,12765628834750780792858),(1703,8892357580805304238225),(1704,9003105606939157668018),(1705,1135028616763703505),(1706,1135026963468754974),(1707,1121523315976298665),(1708,8043694749126906568850),(1709,136349643120727),(1711,136353804386393),(1713,9298212923638247186507),(1715,134702523916454),(1717,70428415467721786926940354),(1718,1053925882802675799),(1719,133051108237399),(1720,1139516820946280621),(1721,96768768655499),(1722,1089973376754548902),(1723,15771877406),(1725,8892199937224012447774),(1726,1089975026021990566),(1727,128104850071694),(1728,8634058125027780444298),(1729,37782289530702285125320733),(1731,1121514518809747640),(1733,136904567341208),(1734,616563056305749694893415399605),(1735,119311374590104),(1736,9187568539678377894089),(1737,126456320155706),(1738,18112759891526742782501747786997104674),(1741,139101174407344),(1742,76472970675214403706912936),(1743,1135020365459718225),(1745,8744810635517526139046),(1747,106115490029744),(1751,16175112368),(1752,15705333939),(1753,37783101309053563033845792),(1754,133603548414016),(1755,9187577558970179903655),(1756,864787346394046528),(1757,4746653365566915461945481910894726),(1758,69521130766643865874161798),(1761,864776894657339417),(1762,16242204843),(1766,136355750281306),(1767,936862535235526801),(1768,1103480874954039442),(1771,869295895300268189),(1772,7158165459148681134218),(1773,873794545648779402),(1775,114363102257287),(1776,873799493920833670),(1777,128658095644851),(1778,86441553765684210439553055),(1779,4624869764775942602002249773301894),(1780,8412584591307564245134),(1785,1020136041698753625130843766832),(1787,113811198828682),(1789,72543556027690973073178768),(1790,13355924648408021327914),(1791,15237492543926395592746),(1792,9298244509318241714317),(1793,1135012665455501376),(1795,72845492303137862524829848),(1796,68915893012529460567990440),(1797,1121528811319943341),(1799,1589814102325461023),(1800,133052987965608),(1801,124806650757288),(1802,9150666051479267565736),(1803,1026923531391565992),(1805,8412526040113757872262),(1806,869297544769167533),(1807,1135041812513841332),(1809,2515266397298923014271456770277404),(1810,1121502422705234089),(1811,842272647530389643),(1815,1089998116705755302),(1816,8006783231187412467846),(1817,139104932995265),(1818,103366643761299),(1819,118208103432216),(1821,127005942497455),(1823,10604068894),(1824,136904432885932),(1825,9298262528113656627335),(1829,1053941280395296874),(1830,1026919682631098536),(1831,927840490828922958),(1832,225322920576877649162462814222),(1835,133055537971293),(1838,711654509138894875),(1839,6862891406993494630427),(1842,11806425149670160719904),(1843,8892393620597305114769),(1844,2914801762269296590879),(1850,6936696433977169379421),(1852,104576031414278396255363103),(1853,14942425704639981224002),(1854,1441218405574606873),(1855,15053106169082238533698),(1856,13578388967448719728672),(1858,50180425894263872336332128754988285986),(1859,788217906391629969),(1860,13577312604388663779376),(1861,264946977058585754074440089626),(1862,12987070839973459787793),(1863,932341891634380939),(1864,70729798237268071574225031),(1868,986402681496150155),(1869,117570471193471488694116358),(1870,1121530463808970936),(1873,7708172341677700124820318760296474),(1874,30226429398166052790698002),(1876,96768768655375),(1879,173175161962510),(1881,1121529912375124149),(1882,1121502422235340957),(1883,37782289566727782803955729),(1884,4611951758295341195293),(1885,4612095889977903415327),(1886,264946977058585738679398146062),(1888,66498926925102680015872140),(1893,13577366650333239771184),(1894,1711436585662898236),(1896,122406174417886809864421391),(1898,1292559484488859662),(1900,69293027771475730904177011535785713690),(1902,16644980823),(1903,1135043460169924701),(1905,297140974678057501441261060148),(1906,123314123327853821482778641),(1907,238046415151118),(1911,1121528813870096557),(1912,932341341542989959),(1914,1121523314097201318),(1915,1002758937318736161087940681743),(1917,9187577548526832779416),(1919,1121528812259319953),(1920,788225053955334286),(1921,1000285777286411091199117246489),(1922,1288072927291637791),(1923,96218610016398),(1924,1139547609419391129),(1926,23878683284360327426474001),(1927,873799492578656390),(1928,7600923328665922953231),(1929,34156139315207796238442528),(1930,4169450606598893985824),(1932,4169432585602442068000),(1933,12765709907790410670106),(1934,1135026962529230864),(1935,8855419025868774957083),(1937,3394610784961363705887),(1938,37782289526198685497942033),(1941,1121528813870317752),(1942,15571148995),(1945,76472675437228434505547921),(1947,9187564043222958579883),(1948,981886983952621703),(1950,5050884553629555034765209422168200),(1951,264946673867810079443064709137),(1952,4612095893826194112543),(1954,9150639005139001606187),(1955,8855491110951476633678),(1958,136354878177310),(1959,1080962878159519856),(1960,539769061058762446553242501160),(1961,594245071879327059109264850984),(1962,9298244509318241558704),(1963,1135035763588415581),(1964,41875144472763757057525538908229812372),(1965,1121529913448792245),(1966,12359732910583863271455),(1969,1085495066498629805),(1970,1026919682966642856),(1973,9150639005135377129515),(1978,6369300612288459218998474782474287),(1982,8855491099955487432747),(1987,7600896314764337471503),(1991,8855364976073895190575),(1994,136353804828750),(1995,873790147199582342),(1997,15200680128819680215100),(2001,86871619674145),(2003,1589796509132775441),(2005,981883686357368922),(2010,4169360520859430944799),(2012,1116994972370542650),(2015,963853892805378081),(2016,810742502202146832),(2017,86446239720610822038487071),(2024,1135024764043100249),(2026,596758433196655324194147631256),(2027,1121502421430018193),(2030,46528334626506628647488815721619783686),(2033,86871620321313),(2035,126458468679770),(2036,138553901891708),(2037,1035911484024758359),(2038,136354073329754),(2040,136353804419100),(2043,136355549724784),(2045,1089975026156241062),(2047,940910601039015841510602686524),(2048,3813548622129476497587247121686557),(2050,14698528846),(2052,927847637990088785),(2053,5111707018199041587292855255433247),(2056,75264672153005564112576664),(2057,1950102072515100703),(2058,6789212565475876470904),(2061,9298140900131283918875),(2068,15436914809),(2083,66497856833785376934101131),(2088,4462595625713938082924102200590367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27b40df81c51431 0xdc0fd8ac493af 0xddc50641fb90ba 0xdde01b89d70232) (w 0x21724ebc6350b49 0x7ec1bb8037158a 0x42456841fb90ba 0x225c0da892086ef)) (q (w 0x225e0fd89be90bb 0x275a4f3c4cb1d31 0x26d412689c308d2 0xae45a383af0622) (w 0x267c4a8864700fe 0x275e450814f036a 0x275c41b809715dd 0x24444c588a1036a))) (q (q (w 0xad41878c9093af 0xdbc56e855f04f2 0x26d47a28455142e 0x23c488814f133e) (w 0x2a143a186c511ea 0x379438e872114a6 0x1b2448889d712d2 0x22840da83cd1316)) (q (w 0x1fe401b892b0a76 0x1b1c44b81fb11ea 0x2a4575430f912e 0x20da47ac8a1036a) (w 0x1c941268bc71602 0x353422a87ad11de 0x23d44b48ae1029e 0x22840da898b0ade)))) (q (q (q (w 0x244435e89c3070e 0xf340fd80371256 0xc3c44b86c90d8e 0x2b6c29d81fb0ff2) (w 0x225e36585a6861f 0x176247ac21f1d21 0x1b244bc49d78b4e 0x2036058880c93db)) (q (w 0x4a562c057094d 0x1a0a532cde914ca 0x40c0c746838602 0x2b8636089c095b7) (w 0x2bae1f183e50941 0x2bbe1f383e30a51 0x3d4787810f06c9 0x16dc32b4b4783fe))) (q (q (w 0x190c32e4b5d8b6a 0x236e47288da96c3 0x2d1c1fc83e313ed 0x2f4a0b6c1f102da) (w 0x7c465f48e5814e 0x105e20f8417164a 0x1c02592cc631205 0x70442c4701849a)) (q (w 0x19d456c4b739066 0x2dee35d86b3066e 0x242a5bfc5eb1869 0x14443394b878c42) (w 0x11ac2544b8f8a0a 0x2e76165881e9723 0x164a5d7cbe91611 0x25ac4c6858f0106))))) (q (q (q (q (w 0x35322c9c9b71072 0x35344c6478b8f16 0x26125d8c9b712d6 0x368c32e47978f2e) (w 0x22d447088bc977b 0x1b1409287c10ff6 0x53c2ad4bc1823a 0x2f4e4ec87a7179b)) (q (w 0xb4c3f8830b1c9d 0x2fdc011853d0a72 0x197456c82af0622 0x11b42408487066e) (w 0x141433185830d6e 0x2dec62885f71ad6 0x212c1c38c7312d2 0x2574497895b1232))) (q (q (w 0x2dee32386bd0ad2 0x215c5edc38718e5 0x354a5eec925136a 0xbb45b04be58872) (w 0x30446974b6182de 0x2fe622a8a81149a 0x205c090811b14b5 0x48c08b81de97f7)) (q (w 0x160c45886b69807 0x2f846b585050cc6 0x1b1435e8b5d16a2 0x1af45f28c03006e) (w 0x22845ed883c9163 0x2cd448e4c039112 0x2f7460188e11316 0x304608b8ced0d8a)))) (q (q (q (w 0x225444583111111 0x2aac48e431197a6 0xcdc67483111126 0xb4c35b82af0046) (w 0x1364282866314d6 0x17dc6228d6b0026 0x2dec608869917c2 0x15a46768bc1022e)) (q (w 0x2d745a881230c8e 0xc4636286bd17ca 0x392c7d582531ca1 0x304617482af1af6) (w 0x3f8c1ab87ab1af5 0x5e460847ab85d2 0xb740118ce90f56 0xc440b786430cba))) (q (q (w 0x2f9409185851162 0x19c2188c6c50d7a 0x20e422a80811eba 0x228c4db896b131a) (w 0x1b1435e85690622 0x6d449243118246 0x304e0da891c9163 0x29fa3c5c14f0f15)) (q (w 0x35ac6858c178a0a 0x300c5f085f7188a 0x2d745a881170ad2 0x213a60cc6c50d7a) (w 0x2f6e4c5891d17b6 0x45c3628bdd11c2 0x35ac60b8012983f 0x307c5f085f7188a)))))) (q (q (q (q (q (w 0x45c2b48bc116f6 0x1b1435e8b5d16a2 0x177409183111832 0x2dea5aec123022e) (w 0x300c5ed878b147e 0x103408b8ba917ba 0x14142888529172a 0x12ac24084cf0b06)) (q (w 0x1b1435e856916ba 0x2302288c3110246 0x30744358481171e 0x5c0068e130026) (w 0x190c688824716c2 0x306c0eb8daf1656 0x1b1435e82ed1716 0x11540da8b3a9657))) (q (q (w 0x26dc4b5898d125a 0xc4459585111146 0x161436285690246 0x2fe45d643118d7a) (w 0x2d765fc8f9a8a23 0x3ffc5b0cc071021 0x223c4ad8919070e 0x12c4470889c96f7)) (q (w 0xe1c6134b8f8a22 0x261c48e84d30c42 0x53c5784bad971e 0x2eb444d89851362) (w 0x2bc636286bd16f6 0x6d444e84b116b9 0x16fc3134b5d870e 0x9c4119842f0712)))) (q (q (q (w 0x155c30486a7160a 0x27f43d888071612 0x1ea4526878b1592 0x22b45da84b10c42) (w 0x11545ae8889124e 0x9c660988928467 0x8cc353c8b11135 0x48c5788a3f04e2)) (q (w 0x8ce18886c50ad2 0x6d441c8bfb1145 0x24b42588511038e 0x26dc4b5898d137a) (w 0x161436285690466 0x1dda119c3110d7a 0x348401180791f1e 0x55c40b873119ce))) (q (q (w 0x1dde4b18965116a 0x946011807904a1 0x1d3e258874f1a41 0x261c3108aa5006d) (w 0x393a458c5970a22 0x2e2c0eb817905e6 0x223c4ad8ebb1a42 0x22d62b48b8e82f3)) (q (w 0x22d44c384b11161 0x12c475d48b18ad2 0x226c4c289b1116b 0x1b1409181791162) (w 0x1dda0bcc6bd0b0a 0x1dde362811b0242 0x41601f835d0209 0x209c1ab8b8b1c9e))))) (q (q (q (q (w 0x223c0d781b31096 0x21621aec1a30eee 0x205c41981110386 0x2fa458247778fea) (w 0x1f94403864d1163 0x9444154aa58c42 0x55c40b8ce70e62 0x4845528bf9117a)) (q (w 0x4440e1885684a3 0x9443fd88171062 0x46c090874f0eee 0xb0a128c6c50346) (w 0x216441983570ee2 0x68c44e81af0366 0x12c45fc8aa48eef 0x2dd2578c1a30eee))) (q (q (w 0x2e2c7d58b5d869a 0x6cc427882b06ae 0x68c5788893035e 0x2e2c0828e4a95e3) (w 0x6cc42b883106ae 0x944578889b035e 0x15a40bc81a306ba 0x41635e85850d8a)) (q (w 0x20e451e82bd0b25 0x48452d881719ce 0x1b2436286bd0236 0x2e2c5ae88d882f3) (w 0x6cc42f883906ae 0x68c0bc88a3035e 0x26344de84b10a22 0x8cc08289b712d6)))) (q (q (q (w 0x161436285690622 0x48445541058d7a 0x71c2884179902e 0x46c0bc42338966) (w 0x1ffc35541798d92 0x165457487b50682 0x35ac29c84fd17c2 0x15640a484d90f26)) (q (w 0x115448285191a9a 0x2d442ed84af095a 0x221c0da85110956 0x1614119881f02f2) (w 0x15a448188ff1216 0x210c36286bd120e 0x3422128c6c9020a 0x35ac2828c4514fe))) (q (q (w 0x16547dc8be10bee 0x2d441288a4d0f62 0x221c0da85110956 0x207c0e9890702f2) (w 0x23fc362890b0466 0x41436485691206 0x32188c6bd0b0a 0x3ee42fb8a7f188a)) (q (w 0x2e3426c85051932 0x14442558b5108aa 0x241c2b488ff1216 0xd7636486c50d7a) (w 0x414364831111f1 0x1eb480980228623 0x2d44012825105be 0x6d428884ab120e))))))) (q (q (q (q (q (q (w 0x1941888179110e 0x242c47c8233103e 0x15a448188ff0d8a 0x1af42c281050d92) (w 0x47408b835d1156 0x207c0bc8887036a 0x16142b488f90466 0x1b1448588ff1206)) (q (w 0x9636486bd020a 0x190c68482e90cb9 0x68c142816f06ae 0x207c5f284b30a22) (w 0x16142b480251656 0x1b1448588ff1206 0x9636486bd020a 0x2c2458283bf11f1))) (q (q (w 0x68c3f28807154a 0x2434258851117f2 0x23fc4858913004a 0x1af42b481051206) (w 0x3532012c6c90d8a 0x2a04526849311a2 0x694444410588aa 0x20ea0bcc869108a)) (q (w 0xe3447741a5835a 0x94622a8233828a 0x375c1ab86b10aa5 0x12043d58a92850b) (w 0x16142c18b2b02de 0xba60d1850b0d7a 0x217a188c10f0aa5 0xcfc19e89c30a96)))) (q (q (q (w 0x2ec41b486090b02 0x1dbc5268813078e 0x1ef43d883830702 0x26dc295859514f2) (w 0x12c42cd433f91ae 0x23c21aecbf7124e 0x232c4cb84fd0c52 0x2c1476686dd045e)) (q (w 0xefe1c38c77187a 0x249c58286211165 0x11542ac835d077e 0x29343de876f1a9a) (w 0x1ecc40487b11026 0xe1c3cb435d8b2a 0x302440743bf923a 0x261c1df84b109fb))) (q (q (w 0x246451f8bf68a0b 0x2222288c96b12b6 0x30fc48e89251cf2 0x1ef43d8876f149a) (w 0x45c2ee45818b2a 0x144436285810b27 0x160635e852b055e 0x228c22a81b5067d)) (q (w 0x16044db898d125a 0x191c54982af0a22 0x11b429586c50ad2 0x9428585830902) (w 0x2dea19fc1230d7a 0x2222288c96b147e 0x11541ae8bb5166e 0xd762ca87b1149a))))) (q (q (q (q (w 0x1c941ae89d91135 0x2c121aec5950f7a 0x6d444e84b109fa 0x12c462a44fd870e) (w 0x13f449388890b03 0x14141ae86a708aa 0x228c22a858086bb 0x13f64db898d137a)) (q (w 0x48c19f851106ba 0x14ac36286bd0ad2 0x20c373433f804a 0x1154129801b0966) (w 0x392c00680170026 0x8c1428e4f1f56 0x5bc12182af05ba 0x1b145958b511526))) (q (q (w 0x160c240840707fe 0x1af42c281cd0a16 0x393c1ac896882df 0x166c32590090d36) (w 0xf4c1ea8241055e 0x20247ff86d706fe 0x16543db87b31592 0x258c4b2896b1e8e)) (q (w 0x3ad47eb8e4e86bb 0x212c0e188271716 0x15a41ae80370a96 0x1d3a282c1cd0a56) (w 0x34840d080990236 0x29346a681050276 0xdfc602859a8133 0x2644c387970962)))) (q (q (q (w 0xeac638411b839a 0xdfc33a86768a23 0x34d22c0c3d30d6a 0x176c01b85810a22) (w 0x14464d881cd1e32 0xeac1a68d350aa5 0x144415783d707aa 0x1ecc404811b130a)) (q (w 0x73429585950f62 0x1dc464e8f4e8237 0x3d3a1a6cb8b06ae 0xd342a98eb51fae) (w 0xd362588d211716 0x2644c38baf0f2d 0x3f5c72543ab839a 0x215c0e188311716))) (q (q (w 0xeac01b854b1d6a 0x1edc56487b10236 0xd342c887b31012 0x2644c6411b8a56) (w 0x16443d8811b136e 0x7340b78505069a 0x161429586c50ad2 0x142c35e858307fe)) (q (w 0xcb208dc33f004a 0x1ab41e9817f0602 0xe9c1ab85530d62 0xb740118ce91822) (w 0x2cac5a88a9305c6 0xffc2c286c505d2 0x1af42c18481080e 0x46c19f80250a16)))))) (q (q (q (q (q (w 0x5fe1578c2482df 0x34842a98ac90c9a 0x60c0eb81d50f6e 0x14ac2b4835d0b2a) (w 0x142c2c183ff0b0a 0x7564b2896b1e8e 0x393c01f82e701a9 0x209c4258b8b06ae)) (q (w 0x7540d181b3035e 0x12242408585111e 0x227206ac50b0b06 0x2c220eac9871cf2) (w 0x60c0eb8d2102fe 0x2eba0bfc7b71592 0x754582817f0962 0x2b243d88a4d006e))) (q (q (w 0x16543d988090f6e 0x3420bfc5690a56 0x20c4068c2db03ae 0x283c5e3802300f2) (w 0x226c4c2814f1bca 0x16543de872502fe 0x2c220bfc52b0ad2 0x1ecc56488091162)) (q (w 0x1ddc25885910f6e 0x152c01b41838346 0x60c44d81af10ae 0x13f4295856902fe) (w 0xcfc08d816f01aa 0x16142c184810912 0x14ac36286bd0ad2 0x55206ac0250a16)))) (q (q (q (w 0x12cc338807d00f6 0x205c0908cae80f7 0x2424339807b103e 0xc445f086ad0ffa) (w 0x2a04526855d01ba 0x165464c87b109b2 0x22a4285852b0ad2 0x242c0c9845511f6)) (q (w 0x1b1435e8b5102e6 0x1ee36489071396 0x2e7203ec1110bd9 0x264258859b0396) (w 0x165403d87b1121a 0x16142c183ff00fa 0x94285852b0ad2 0x23fc362890b1206))) (q (q (w 0x1af406a891311f2 0x11245db407b8d92 0x266169802280fb 0x19cc18085152016) (w 0x1f45f086ad0ffa 0x32643de84d90e4a 0x2a4c12181b50b2a 0x142c295856916a2)) (q (w 0x115401289071396 0x23fc362890b1206 0x35444386bd11f2 0xaa203ec6c900f6) (w 0x1e43d882af0e02 0x2d24269859b0046 0x18840da84b11e26 0x1ec443807d121a))))) (q (q (q (q (w 0x94295856911f2 0x240c22a86bd1226 0x35447f86c51216 0xa142c2407b8d92) (w 0x112412182e31a12 0x1b1435e8b511526 0x1b2448389cb0a16 0x12c40828aa480fb)) (q (w 0x1f44868585039a 0x1af448989030ad2 0x1f636286c91216 0x2043388a830b29) (w 0xba454982ed103e 0x241c4e5852b0ad2 0x1b14485890308aa 0x23fc03d807d110e))) (q (q (w 0x41606a86c9004a 0x20401180d1103d 0x12245a480791f0e 0x41448685850b06) (w 0x115403d807d110e 0x240c47f890b1396 0x14ac28580d5120e 0x1b1435e8569004a)) (q (w 0xfec2c140258d92 0x9635e802507fa 0x20c03dc68b0b2d 0x1a045d4407d8966) (w 0x3563d38d4c81a3 0x8c3b2871b1bc9 0x41615782df187e 0x46e2598a49178d)))) (q (q (q (w 0x220a090c33717d9 0x17dc62441558902 0x5fe38c892a82df 0x60e0da8b9b1769) (w 0x2bfa0d2c1a70349 0x12c44c341d58c42 0x11545a5428592b6 0x59e0b389a685c7)) (q (w 0x2682173c4d51375 0x20542f142e9a052 0xc461298b5285db 0x69441e81b910c1) (w 0x17dc28b417982f2 0x292c73241a597aa 0xcb62598bba8373 0x65a04dc2230135))) (q (q (w 0xbac68440d581aa 0x77c289422385ca 0xd3640b883e867f 0x2c1210dc21b1de9) (w 0x6cc19641b98372 0x101c2048582865b 0xaec7c3829886af 0x21a475e892486bb)) (q (w 0x2041658aaa8757 0xfee388876887ab 0x226a240c1b51141 0x9045d544899a96) (w 0xb2609282c889ab 0x259a27ec02b1a49 0x1972282c989169e 0x26e464282df0c92)))))))) (q (q (q (q (q (q (q (w 0x15c42cb84d30956 0x23c41a802308aa 0x1ec46528bc700f2 0x1ea4526872513fa) (w 0x5040d385050f5a 0x8a0d3c9671312 0x1e404185058552 0x145e1ac8b6c8a23)) (q (w 0x2dfa2a9c3012029 0x8ca2aeca1b07c6 0x8ce22a82530ae6 0x23ba2c0c2ab0045) (w 0xc7c11345e3828a 0xd3c0a88bc91732 0x226440188748c87 0x25d2324c8551212))) (q (q (w 0x397a33bc45519c6 0x662345c19513b2 0x9f4313469b8102 0x1ac6327864d0d57) (w 0x2992380c07f0331 0x2b844c447198a2e 0x1da62b8857d0e9f 0x1ada3b8c7250d35)) (q (w 0x1940c447778656 0x14e429e877c8f2f 0x2704361890e8f57 0x15c436089888f6b) (w 0x26240e58b648fff 0x200e2be856f10f6 0x1b9e22a82530dcd 0x1662413ca770b31)))) (q (q (q (w 0x273c61e484b9486 0x6943214861941e 0x1d5c01141a582de 0xcdc441c2af0c87) (w 0xabc15e86429163 0x399445883c28c87 0xc4c53448b1878a 0xf141e3827d0456)) (q (w 0x1d0c3b2864b0536 0xaec390871b1592 0x35cc16482a69167 0x359c35b48d1929e) (w 0x96c2d348f18692 0xb4404d82a71a2e 0xd4c16b875692eb 0x8844a789751c22))) (q (q (w 0x1a1c3618d7492eb 0x26742228b211766 0x38ba222c6bb0d6e 0x12524d0c2250846) (w 0x25c25349a7948e 0x23c5438966947b 0x30bc6c64a4780f2 0x77438c81a494d3)) (q (w 0x49408e82490fd6 0x30bc2058123022e 0x17d42f5894f133a 0x9a0d2c65f0bee) (w 0x922013c8f1022e 0x3844013854b024a 0x694245863f019e 0x197c2fb85f50cba))))) (q (q (q (q (w 0x1c6608e81ea834b 0x2a0e04682bb1251 0x254543c11d0fd5 0xa0c0674a938056) (w 0x1aea122c2451c22 0x33c1a48027089a 0x2a1c12c804f1c22 0x3c1c15482ab006a)) (q (w 0x146c3c940279526 0x2fac390403589f2 0x15bc4d6444d832a 0xc4c11a86aa89f3) (w 0xf1c1e2864d0c9e 0x1ef43db876f1592 0xd8449484f90b2e 0x53c0a0890f10f6))) (q (q (w 0x190c0d988cf089a 0x3cac4dc84c1129e 0x2b3c666436186aa 0x8dc5fa44f9894a) (w 0x193c05f859708f2 0x2b2438587b10c9a 0x6cc0cc87210e36 0x19e465b42378982)) (q (w 0x2b342798b3d09ae 0x1642b28cfb09f2 0x2a6c19a8113195e 0x1e403f80230442) (w 0x190c1b08989046e 0x25344cd894f106a 0x33ec1aa8f2b1372 0x345c13185a6846f)))) (q (q (q (w 0x2a6c19a8113195e 0x259c04780230442 0xcd21b0ccfb129e 0x1aec35b85cf0d1e) (w 0x13ce23384a90d9e 0x16c4ef456599f6 0x38443428f330816 0x3c2435b8c4b0a9e)) (q (w 0x15bc43d89c103a6 0x253c4ce85690ae2 0x23c46ba45cf86aa 0x2a0c76589c08c87) (w 0x1ea447986851592 0x15644d98a9b0816 0x113c29b805d08c2 0x14de3f5894f133a))) (q (q (w 0x23cc5648a830c9d 0x97c2ac8a9b0f52 0x188431589b308b2 0x1a1470889c11742) (w 0x12ac262840b0d12 0x176c33a8537094a 0x1aec35b8c4b0a9e 0x26e44cd894f133a)) (q (w 0x10c24783551e56 0x14de08987eb0b9e 0xfc1d083a31c21 0x19407d8139030e) (w 0x4ec0a0887b03a6 0x13142648a570816 0xfe4a7899d0956 0x1fac2b285371311)))))) (q (q (q (q (q (w 0x33ec1aa851b0226 0x3b746b7852d046e 0x146434a86930a5e 0x15fa09cc52b113e) (w 0x24a443d8b4d05e6 0x26740d181b50352 0x29b401141a986aa 0x764638808d1872)) (q (w 0xf14732888283b3 0x243c61f89c085e7 0xb5c7088e171e12 0x1d5c19a82af05a2) (w 0x24a41aa894f0442 0x1ac21d0c99d03b2 0x8b40028313096e 0x2a0c55988b31406))) (q (q (w 0x1d9417983a111e6 0x664390871b1592 0x26e4467899b129e 0x24a40d483551e56) (w 0xd820d4c99d03b2 0x8dc0d480790272 0x1a4c34a889f0a56 0x33ec29685330a5e)) (q (w 0x3b746b783550a32 0x165c23c864c8273 0x6a625b87b10fca 0x4e66b781090271) (w 0x2ecc35d41d99172 0x17045e58ae0845b 0x12dc02f824d052e 0x29c434b806508ce)))) (q (q (q (w 0x3a6c63a887b1312 0x25344cd83ad13b2 0x20d40448079119e 0x4ec047896700fe) (w 0x23449481b5032a 0x165c2b681b6846f 0xbce25b87ed1482 0x188c4e086bf1365)) (q (w 0x12dc179864d0c56 0x1ba40a481b685e7 0x8dc48782f314e2 0x27a408e81950fd6) (w 0x233c4a6899b0e36 0x1a640468929036a 0x494042808910b6 0x192a0dbc979113e))) (q (q (w 0xcf40fc827d1646 0x39943bd83370672 0x1d943f281a91406 0x24a4467894d1336) (w 0x6dc0cc4237811a 0x76442d82370e36 0x24a40da81390a56 0x216a0ecc89f011a)) (q (w 0x26fc29f8237822e 0x4e44bc81d905e7 0x4e4179897883b3 0x1adc2fa8c5a86c3) (w 0x18fc03743a18d76 0x1a1c1378e1080df 0x2a7435b86f71382 0xf1419b8339067a))))) (q (q (q (q (w 0xe8e467899b078e 0xb944b384cb0349 0x384441a8079011e 0xcdc1a48a551556) (w 0xeb60468929036a 0xb9420586891c21 0x132c25281dd08c2 0x267403c808f12ce)) (q (w 0x77223cc89f129e 0x132c04b8e1105ca 0xe842058d6b0d12 0x1d941d1877d08da) (w 0x267423c81990e36 0x6d44a6899b129e 0x5bc44f808d1252 0x17d435b8f2b10b6))) (q (q (w 0xe8c77245378d76 0x1c6c3858765017e 0x29540cc812b0e42 0x92429b883500fe) (w 0x4743f583ad0d76 0x23449481b5024a 0x216c295816f113e 0x7644dc8361022e)) (q (w 0x266c4a6813912f2 0x1e8c1d1854083b3 0x25344cd83f70efa 0x2aba1d1c6990a56) (w 0x1fac6b58e1105a6 0x243c08e86891c86 0x102c34289c1187e 0x17d41d1846d0742)))) (q (q (q (w 0xcdc79586bb0d6e 0x14ac4a7899d078e 0x6d40cc43a392f2 0xe8c3b2871b113e) (w 0x8c09c889f036a 0x45c0ed43a383b2 0x3bc147865d018a 0xca41eb8e1115f6)) (q (w 0xd3c5e48a7d05ba 0x25e429583a31252 0xbcc0ec80230272 0x2aaa179c13912f2) (w 0x1aea1d1c1b5066e 0x129c2dd84190bf2 0x259c3bd80a30ef2 0x266c25584b1096e))) (q (q (w 0x1a644dc8979129a 0x6a46ca864c87ef 0x1c6c19c833d1592 0x6645558a330e42) (w 0x25344cd8537836a 0x227c17989b9119e 0x13041fb88348a83 0xe8c09c852b0a82)) (q (w 0x8c17989b906c2 0x25e411b889f03b2 0x35c470842378272 0x20d467c802686c3) (w 0x2b2432784ab0982 0x216c0d781990e42 0x176c0468023022e 0x190a013c92917aa))))))) (q (q (q (q (q (q (w 0xe8e67d82210792 0x8c4a7899d004e 0x9e494834f011a 0x68c35a85db11d9) (w 0x29b46ba8c71063e 0xf2419a82af19f2 0x253c4ce82210eae 0x24a41a7808d0046)) (q (w 0x259c3b887bc8793 0x33e41508ac71416 0xc7c612881b05b6 0x24a404680230652) (w 0x152c42d81af0c8e 0xfde29583c919f6 0x227c1fb83611559 0x17e435a81230a4a))) (q (q (w 0x14ac1e48cfb0a8e 0xd3c323808d0046 0x30c70843619252 0x2340118d71073e) (w 0x387c5578d6a87ef 0x1fac67f83f702a6 0x8c4a78125023a 0x2f545e4834f011a)) (q (w 0xfdc67f875687ef 0xd3c0468023129e 0x129c4b343f7823a 0x33e415080270102) (w 0x3094222843f055e 0xca428b82211766 0x48c44f83f711e2 0xd3c323808d0046)))) (q (q (q (w 0xe8c4948bd51792 0x234011894f133a 0x76a013c929069e 0x494657837314a2) (w 0xcd4099839d0246 0x34fc0618e2519f6 0xd841e4821905aa 0x253c1a780270a56)) (q (w 0x1fa4494808d0046 0x76c26681a4804f 0x2f2408b8c2f0246 0xa047088329074e) (w 0x33ec1eb899d0546 0xe6c7fd894f0eae 0x26e416e8c251322 0xd3c0468023004e))) (q (q (w 0x7aa0d2c9290fd2 0x47409181db1602 0xb741eb83a7022e 0x67c0ed42a3843e) (w 0x1b6c33a8bc90a96 0x3142cb87b31012 0x21ec32e87690956 0xa8c70880ef051e)) (q (w 0x68c7fd81a50552 0x27041bf839b19f6 0x2644612875707ae 0xb743f4834f1c66) (w 0x23401180271372 0x622013c94f1252 0x1da435b887b1ba2 0x16642cb852b0ad2))))) (q (q (q (q (w 0x12c3d8845b03be 0x2fcc38d8b010152 0x45c08e819903d6 0xeec091889f036a) (w 0x253c3ab8cfb004e 0x6961548079043e 0x14e4238878505e5 0x12542cc8597081e)) (q (w 0x1c6c3c687b10ce2 0x45c0cc885b0e42 0x9c467894d1336 0xa8e44f8cfb1356) (w 0x20d4676845b12ce 0x7ac6898b010152 0x253c3ab80270776 0xaa403c821f0432))) (q (q (w 0x33ec08e81a50616 0x5f20d2c94f0eae 0x2624368814f0c76 0x30bc29181550ace) (w 0x6d4487894f133a 0x1da458a417d804e 0x102c1c3877f02aa 0x1a1c19586891382)) (q (w 0x1adc2fa86750652 0x33ec4ce817d0d76 0x6d4487894f0eae 0x1da4800417d804e) (w 0x102c0aa818f10f6 0x1a1c19586891382 0x1aec35b85f50652 0x227c0da817d0a56)))) (q (q (q (w 0x16402e890f0246 0x7ac1308263009e 0x33ec013899d023a 0x69410f894f0eae) (w 0x384412c871882ab 0x86410f81a502aa 0x23444a7875719f6 0x5564a7875719f6)) (q (w 0x1ec405f812b0b31 0x1c6c16583d50e16 0x20d422d89670e42 0x1e404a80a90332) (w 0x170c30240bf804e 0x31a452e412b87e6 0x1ec42cb812b0f56 0x1c8438d87d30f1a))) (q (q (w 0x4ae25885390e3a 0x1f9424885bf16d5 0x18243ec88130f1e 0x31d43be862308a2) (w 0x4ac0cc81950116 0x4ae29c853d0962 0x4ac4b38ba30d75 0x233c4a6899b0a56)) (q (w 0x9344dc89ab004e 0x1aea095c30b00ba 0x12a45d1817d8a4a 0x864154805d034b) (w 0x1fac4dc80bf1ae6 0xeec2ee8125023a 0x227c08b885b004e 0x1d5c0aa8cfb0246)))))) (q (q (q (q (q (w 0xe1c57042f3929e 0x1c3a682fd06d6 0x1bfc4c481990116 0x1ef40a781470e4a) (w 0x259c25889eb16d2 0x3844185812b05e6 0x98c12c890f1366 0x864154824d04c2)) (q (w 0x10c467894d1ae6 0x49408e87eb017e 0x216c01383bb0bba 0x33ec091889f022e) (w 0x5544dc894f0eae 0xbe406581a08257 0x355c68b8b110bd6 0x9fc02c805d145e))) (q (q (w 0x2942cf82ad0b4e 0x47c67d87eb0442 0x9c1dd81230232 0x32c79e41558256) (w 0xbe440089e10192 0xc7445381271d3a 0xc242d38b0b063e 0x984131805d0dc6)) (q (w 0x88454d833504fe 0x4ac1dd894f133a 0x44004802702aa 0x149435b40c98152) (w 0x17418484a9063e 0x4419a82ad04c2 0x31c17c42f38152 0xa2602f84a50512)))) (q (q (q (w 0x11846c88c2f0459 0x253c4ce82890cf2 0x4400480270776 0xa7c10c8cfb0152) (w 0x3644534422d8256 0x253c4ce867908c2 0x5f2144c0110012 0xa2425284a90cd6)) (q (w 0x86405482d31c22 0x32467d82f3053e 0x16c0d2417d8256 0xbcc10c817d045a) (w 0x32605480c919f6 0xeda0bec125150d 0x128c48789890956 0x169c30d8e1715f2))) (q (q (w 0x13f410d85d904fe 0xcd4657802b0846 0x25e467d81390442 0x253c4ce80c902fa) (w 0x55444f81b50256 0x37142ec40c9804e 0xcd4657803309fa 0x253c0be8cfb0442)) (q (w 0x116c38d8c8e834b 0x2a6c03c80950332 0x88468b85a704c6 0x6d44bc8cfb0272) (w 0x86e0048027113e 0x17ac79585251531 0x176429288f0845b 0x98413183090b4e))))) (q (q (q (q (w 0x8b44dc80bf1536 0x227c0da8221066a 0x45c42d8011004e 0x55406481a50436) (w 0x8b606c8fdc817f 0x177c0fc86f30e06 0xc4c19e808b04fa 0x66434d864d0c9e)) (q (w 0x1c4c56483c5078e 0x1ef43db876f0e4a 0x12c40da8b6913d6 0x1943bb818e8513) (w 0xdfc0ba813b10f6 0x1c9470883c5032a 0x1fbc2b482d10ede 0x2043278f19106a))) (q (q (w 0x1aec29b85db0486 0xa2429585390a7a 0x233c4a6899b0962 0x227c0da812b055e) (w 0x216c0218967004e 0x3240d2821b022e 0x69605f89ab02aa 0x3844040830b0545)) (q (w 0xb4c16c883508b6 0x2fc0d289b905be 0x6d409580c912ce 0x2fe0138155113e) (w 0x2fc1a480a312e9 0x3cdc4dc40c999f6 0x20d415782cb054e 0x227c03c80c91556)))) (q (q (q (w 0x5f467d831b1a3e 0xd4c1a48e11066e 0x2fc1aa885b038a 0x15a43ca40c9804e) (w 0x32419880be8257 0x144c43d41558d86 0x12c22d81df1562 0x9c1dd8079012a)) (q (w 0x4405f83550692 0xcc415641a5913e 0x2940d2421b817e 0x262410d80a900a6) (w 0x38440aa82590d82 0x69605f83530692 0x2a405281a7113d 0x1afc360821b1366))) (q (q (w 0xd247088259004e 0xec443d80bf06a6 0xd247088155034a 0x8da0aac0bf06a6) (w 0x18405d80b90246 0x1fc438380f302f6 0x1b742cb84770f56 0x1db438b88091482)) (q (w 0x14f429c8ad90ece 0xe543dd857d168a 0x9c0e2894d1336 0x130464489b880c3) (w 0x2e478088348173 0xd4c1a48e1104b2 0xa1c0c740b9817e 0xcc427282a50206))))))))) (q (q (q (q (q (q (q (w 0x1ac12c80110a52 0x100461040bb82c2 0x17c23380bb084e 0x15a42b7898902c2) (w 0x26742cc85970a56 0x1ac0048027038a 0x2a6c67d806110f6 0x5544e0804304b2)) (q (w 0xcdc1aa885b04de 0xd4c1a48e110d32 0xcdc4f180b9017e 0x9c1aa885b038a) (w 0xd4c1a48e1104b2 0xdfc2894061817e 0x7145a283c310f6 0x1a6a035c02710b6))) (q (q (w 0x1ac05cc7650e36 0x20d40ef8967113e 0x2a4029804b014a 0xeec0088061012a) (w 0x216c0e28349066e 0x270401380bf06aa 0x66444f406182aa 0x9c0e280ab00d7)) (q (w 0x2ee3b2871b00f2 0xd5442d81c500d5 0x1c6c03c8027017e 0x2ec3f581190eca) (w 0x18405f835510b6 0x2ee181815c80d7 0x2ec3f5802d054d 0x21ec487837f04ae)))) (q (q (q (w 0x2d1461e83c3055e 0x384419b806b078e 0x216c0e283530692 0x270401380bf06aa) (w 0xb610d806102aa 0xb412b83310191 0xd4c1a48e1100c2 0x904061402d817e)) (q (w 0x216c1a08aaa80c3 0x48c08b889f0bba 0x26fc37780270776 0xa9c1578a9b00f2) (w 0x1ae01688850442 0x45c44f85dd1555 0x2ee01383bb0246 0x20d205fca410b31))) (q (q (w 0x38544b3808105be 0xabc58583411556 0x216c2ee80610b4e 0x98c6b9805d113e) (w 0x48c08b805504c2 0x26fc110806b02fa 0xeec01688850dde 0x3b540cc402d804e)) (q (w 0x2dba064c07f00d7 0x48c1328cfb0b4e 0x35d4064889f19ae 0xbd456b8c4d0406) (w 0x9c1dd894f106a 0xabc126802d11e6 0x9942d340f384fe 0x5561a986e3030a))))) (q (q (q (q (w 0x5761a48d671d39 0x1bbc0aa8e1105e2 0x253c3c1812319f6 0x9fc01680270776) (w 0x259c04780ba82ab 0x17442d8b0b0682 0x1bbc4df817d022e 0xb4479802702ba)) (q (w 0x2704082898882c3 0x27ec35f86cb12ce 0x150c292890f04d2 0xd245cc88f105fe) (w 0xbc40b08cfb110a 0xeec4a7899d1c22 0x9fc157802d004e 0x3ce0798155113e))) (q (q (w 0x9046ba837b0669 0x1aa079c0f30406 0x55444f80f300f2 0x93401688f3055e) (w 0x40451689b881e7 0xcdc1a483531406 0x33ec37783350eca 0x6640be8caf0e36)) (q (w 0x267403c80550056 0xb44798027129e 0x97458e8d74820b 0x28b4377817d022e) (w 0xeec4ce8e110202 0xd040984155804e 0x85c42d801f0a7e 0x1bbc4df8733022e)))) (q (q (q (w 0x266c185815d0de2 0x7e2dd8027119e 0x12ac0b0c49512cd 0x175c32d8e67081a) (w 0x2dbc2f785a70c22 0x7e079801f02aa 0x1964548863b185d 0x8042fb835302de)) (q (w 0x26cc31b8c2e82ab 0x187c080860711e2 0x5ee126894f133a 0x197425584cb02c1) (w 0x171c2e2815502f6 0x7c4d58cfb110a 0xad415888351372 0x1e3414c82b91506))) (q (q (w 0x1c843e987110e86 0x664503871d0e3e 0x23cc013894f133a 0x7e079824d005a) (w 0x1fb40db85df0c9d 0x2a0c34a8a410f62 0x7620aac02d11e6 0x5560aa85990a7a)) (q (w 0x26e42058a8309ee 0x273425584cb098a 0x45c02e885b15ee 0x26ac67d888502fa) (w 0x1fc41a894f133a 0xb4479808f12ce 0x1745854161913e 0xfc487417b82fa)))))) (q (q (q (q (q (w 0x26245b4814f0b9e 0x4d457b84f30956 0x24008812706aa 0x4e4377889f133a) (w 0x378201fc17b12f2 0x175c1e38033066e 0x42c3de85db0ede 0x186c2d341358b32)) (q (w 0x9120d2c4a30bb2 0x42419a834906a6 0x69401981ed195e 0x6960bd86ef129e) (w 0x132c4dc8a830269 0x4e401f81a50956 0x259c0b0817b12f2 0x7c03f808f106a))) (q (q (w 0x9c4a7889f020a 0x7e079802d11e6 0x8ac19c83911d09 0x2a0c5018e65052e) (w 0x2e24265887b1372 0x23cc01388cf1336 0xdec4874105805a 0xce419a8e850706)) (q (w 0xf1414b83370456 0x41441a82b915a6 0x16643de876f0e8e 0x233c4cd8af70956) (w 0x93401688f3004e 0x270209acabd00b2 0x72c35f887b17fe 0x1b8c4dc80cd1506)))) (q (q (q (w 0x97c1328a2d1c82 0x191468b85a70c22 0xb44798027026a 0x13c02a811f01e6) (w 0x1bbc67d894f0f06 0x25e40878d6f10b6 0xa6209ac01f0246 0x26e454184b1104e)) (q (w 0x345c2d38611145a 0x93401688f312ce 0x20d20d2c6ef19f6 0xa6408281a78572) (w 0x16643de876f0e8e 0x4d40d28af70956 0x25e455e885b1ade 0x1e0c091810f00b2))) (q (q (w 0x253c079801f023e 0x93401688f3004e 0x4140d38296803f 0x16643de876f0e8e) (w 0x23cc0138af70956 0x3ce02c824d005a 0x3cac31990110201 0x20d44dc8a2d1d3a)) (q (w 0x267415782b91506 0x33ec01688f3004e 0x310408041058dde 0x26e44e085eb178a) (w 0x12ac22d84b11006 0x1d1452085990b2a 0x3cc4b38105052e 0x1bbc42d8d6f043a))))) (q (q (q (q (w 0x1544bc8abd19f6 0x26743c18123021e 0x93401688f3129e 0x15600f8331041e) (w 0x63c141826b04cd 0x7b2079c01101c2 0x15a443d80f315ee 0x165409d81750956)) (q (w 0x1bf452081950b32 0xa5c39f874506fe 0x4e40188027129e 0x259c0b0817b12f2) (w 0x227c5038079011e 0xb4479801f041e 0x3e5a079c055049a 0x3cc1578105007e))) (q (q (w 0x20d44b3817b043a 0x1e403f808f02c2 0xc402a889f140e 0x253c00f820f0662) (w 0x7e126802d11e6 0xfe0048011024d 0x71444f810f10b5 0x3a1202ac027036a)) (q (w 0x3ce189833d04fa 0xf1200fc055003d 0x1dbc3a383c701e6 0x13e440b8e5681e7) (w 0x12ac258809312ce 0x161c2cc8595106a 0x24438487368127 0x2d0c5cb80211a5a)))) (q (q (q (w 0x1d1c07982970532 0x863b783c7067a 0x21ec5508bff1359 0x18c0604091804e) (w 0x130431383f10072 0x205c41a40398a62 0x1c1404881730072 0xcf4010827303f2)) (q (w 0x2b241e383c50626 0x1ef43db876f0e1a 0x233c4cd8a830126 0x15401688f3004e) (w 0x10c42d8cfb157a 0x1a4c08c811f0fd6 0x43c09189791ade 0x1ffc4e04021913e))) (q (q (w 0x21ec0488bff14f2 0x25e46b78055004e 0xe644f8123021e 0x239417785a70309) (w 0x116c32f8bc50516 0xb401383bb0956 0x87417740638bd6 0x10f40a185d70516)) (q (w 0x14342a88ac30886 0xf1c19b8e9d1e56 0x18c2cc87bd0ede 0x9c1dd8039102e) (w 0x47c3f58055005a 0x43c4bc8d6f0232 0x33ec01089b90bd6 0xe644f81230dde))))))) (q (q (q (q (q (q (w 0xcc431a86391521 0x10945d285d70b4e 0x197c41a84cf0996 0xe415782b9145a) (w 0x1bbc01089b90bd6 0x227c08f812319f6 0xb44798027129e 0x259c70785988043)) (q (w 0x23cc32f86e10956 0xe60108055005a 0x4cc24584870321 0x259a031c5510816) (w 0x2acc73480790946 0x174c2eb860f041e 0x2f14031843d16fa 0xcac5ff887b1a9e))) (q (q (w 0x3cac4e083290d12 0x38441a48c411d3a 0xe415782e505d6 0x9c4a7899d0bd6) (w 0x33ec02a802d11e6 0x64c4bc81390dde 0x37429040398042 0x1ac40fc842f1da2)) (q (w 0x42c326823504fa 0x137429040638626 0x1e043bd8ed1082a 0x136c29040918112) (w 0x13e420689890127 0xcf442d8109094e 0x2443e681f303f2 0x21403184bd096e)))) (q (q (q (w 0x66418980790112 0x2b241e383c5032a 0x1edc3b7872514c2 0x25344cd87bd0f62) (w 0x2a0c3498027119e 0x64c09c8fb512ce 0xb447980550042 0x13ec06e87728183)) (q (w 0x3ce504896681bb 0x35c0a484f91311 0x4d61158296820b 0x7cc1cb81f906d2) (w 0x3b443af87cb1cfe 0x41400386ed0dea 0xf1c1e2831302ea 0x1e7c3b787471592))) (q (q (w 0x37407985210f42 0x66403c8089010a 0x233c4a6899b032a 0x259c5418693004e) (w 0x165401688f31f6a 0x3042cc84b7097a 0x15401081930272 0x26245518396800f)) (q (w 0x1b544e284f904a6 0x216c32582970212 0x7e419e82350456 0x1d843e687df03e6) (w 0x25344cd80790122 0x3ed44b38693119e 0x166425b84bd0b2a 0x840c981390182))))) (q (q (q (q (w 0x1d0c564871f0f3a 0xf141e383130e42 0x2a0c003871b0eca 0x9c02a802d11e6) (w 0x271412983968123 0x1f743258e7b0aee 0x189c0fc86f70ebe 0x8ac139872b0e52)) (q (w 0xc4c0488ab300d6 0x2b243b283c7078a 0x12dc00387210e36 0x3042cc8595097a) (w 0x9c467894d1336 0x64c09c869300aa 0xb44798a830042 0xf140318198800f))) (q (q (w 0x1c945308ac9078e 0x1ef43d887b70ede 0x1c255859916d2 0x4e401c89b91506) (w 0x25e455e8cfb0d26 0x9c467894d1336 0x64c02a802d11e6 0x31f422640078042)) (q (w 0x1a6461783310ef2 0x26242d3815f197e 0x16ec585846708d2 0x233c4a6894f133a) (w 0x1e40be851900aa 0x8404789670112 0xb447989b91506 0x26ac0aa88848073)))) (q (q (q (w 0x102c54184f70072 0x132c26484c51372 0x1544a7899d0956 0x1c08b885b0326) (w 0xb4479808f12ce 0x14e40ec40398042 0x18e01688f30a7a 0x9cc1b4813d1c45)) (q (w 0xa5c5848313196a 0x1d1c56483c7078a 0x1edc2e085e10ede 0x16645b4810b0f7a) (w 0x1c0c1168ed08123 0xe4c3da40c18112 0xcf406081f90706 0xf1c1e281950626))) (q (q (w 0x266c3b787250e26 0x23cc01388cf129a 0x18c05b8055005a 0x64c003811710b6) (w 0x3a2430340c18042 0x1d3a06ec24f0c4a 0x25344cd8c7d1cf6 0x3643b940f3919e)) (q (w 0xfec09741058a02 0xce4781413d9406 0x266c0798105027a 0x10c01388cf129a) (w 0x1ef42ca808902fa 0x23cc54180630182 0x1c08b885b005a 0x3ce02a80210326)))))) (q (q (q (q (q (w 0x1dec01d80f10259 0xcf40fc87031da2 0x1c443b283c70672 0x3cc0ca871f0e36) (w 0x3043ed87ef01ba 0x18c04884bd096e 0x233c4a6899b1506 0x2dc0c98055004e)) (q (w 0x26cc044811710b6 0x1c0be80391352 0xb4479808f12ce 0xeb435b403b8042) (w 0x14940ee8479055e 0x3bfc2538d910082 0x221401d89b913ce 0x64c01383bb1356))) (q (q (w 0x1e408b812502fa 0xb4479808f12ce 0x291c01c80070042 0x8401688f30072) (w 0x2a0c0314039800e 0x12ac26585991372 0x23cc04b841f094e 0x216c0be8193005a)) (q (w 0x1c6c3d88007022e 0x8402a80390332 0x24629c872e8077 0x165c238853f0a7a) (w 0x242060c4930b32 0xc5c64040918a7e 0x39f405d80dd825e 0x9c46787790682)))) (q (q (q (w 0x1c7c388802d11e6 0x12bc25680910eca 0x1e3438d87b10182 0xe401081990e42) (w 0x16ec01d896700aa 0x1c28c811710b6 0x1d3a078c99b129a 0x1dec73d80f38ad6)) (q (w 0x12b4048859501e2 0xec4b380c1095e 0x14644a6899b0b76 0x1e34003811710b6) (w 0x66438d87b10e42 0xee01080550072 0x16542b585750e9d 0xe40cc871b0f62))) (q (q (w 0x1aa048c0550042 0x32040fc8a3304e6 0xf0a060c339067a 0x266c06080bb01ba) (w 0xb44798027119e 0x1c44003811710b6 0x66438d87650e3e 0x2ee01080550072)) (q (w 0x102c35b86851381 0x262423085250ade 0xcdc4f384a5147a 0x259c09889b9012e) (w 0x10ac2578435097a 0x11d404880bb0ef6 0x26742cc85950956 0x5f44a6899b129e))))) (q (q (q (q (w 0x1c44003811710b6 0x66438d87b10e3e 0x221401080550072 0x39fc36d40918076) (w 0x11b420586851382 0x1bdc3bd85f50cea 0x3041de86bb0d6e 0x253c4ce83370672)) (q (w 0x2024467894d1336 0x15401c81990e3a 0xad429c853d0a56 0x2a0c4dc80270562) (w 0x45c42d809100c6 0x23cc0108193000e 0x2ee01d8885005a 0x25c32f824903b9))) (q (q (w 0xeec25584ad12ce 0x279c4b340c1804e 0x15b423889890926 0x4940be80c10b2e) (w 0x1c6c3d887210f1a 0xabc02a80390332 0x2440318a831372 0x64c003811710b6)) (q (w 0x30601688f30042 0x384431e80670525 0x1bdc54e830b1382 0xf0c1bf80c10f56) (w 0xac44dc816f0176 0x18c1578a83056a 0xec44280910a56 0xe40cc871b0eca)))) (q (q (q (w 0x1c0be811710b6 0x9c467894d1336 0x7c02a802d11e6 0x1df2003c0210326) (w 0x165425f8e7b01e6 0x45c42d80630b32 0x7e437b8193129a 0x2954559822b0626)) (q (w 0xae40648273119e 0x1ec44cd8027146e 0x20d403f81990e36 0x15401688f3000e) (w 0x106c2a8401f8042 0x175c286812908b6 0x3cac74e83430b32 0x1bbc34981390bd6))) (q (w 0x64c00f897919f6 0x1c6c3d8820f066e 0xc4c39387530332 0x295403f8ab30456) (w 0x15415c80c904e6 0x840038835146e 0x233c01688f3004e 0x1f9336))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,710609925079028620164107329550),(2,36271648864107700828045351),(3,1982609),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(15,16242319436),(16,1982494),(17,1425454),(18,1094496220117393614),(19,1982528),(20,109412682498185),(22,1982639),(26,3689749680743579713554),(27,2031809),(30,24846642993039092099235815724867576661325478240270),(31,117658348617867),(34,2535581007247792619714919440703520),(36,827043686533867342118183862342),(42,1982497),(48,1089973376284745897),(49,1089957977215336473),(53,1771099123350495289358),(55,72845898136035275971076235),(59,918845935957803149),(61,27808245686013319186620430),(62,3394556734618204373009),(70,1581103),(73,465522895143708307142464802077541291606022),(76,132503030833198),(77,1040428282691068039),(92,1445698913242963985),(95,235851150393376),(97,1089973376754507945),(100,1771099123350495289361),(102,435805674616520401644369838214),(104,9187573055923462799541),(106,264946977058585738679398121486),(113,544757697290793403921059741836),(117,16913014831),(118,13577366650333239312401),(119,869295894897729693),(122,873791246241448070),(123,932352336927637648),(127,14564311239),(128,1067478468093370536),(133,4169432583403485921312),(138,133600326926352),(141,3394556711527386398737),(144,114857140314784724117061689),(149,176486448037920),(154,11142090152090762821673),(168,1121528813870317761),(169,623997044361407791257596919988),(172,136353804320784),(174,1121528813870031014),(177,3357703783266283421725),(179,136355147202666),(180,878304192523108507),(181,981886983952629915),(182,614090803557986034703689400454),(183,136905372663977),(188,864778000343957537),(191,136354878455872),(192,15235473546),(193,27808651518886542639063071),(194,127008761061545),(212,1855545174051389472),(220,309519165923766780676683456544),(234,896306371543924372040243961903),(236,73145841658678908444606511),(243,1089977225179422889),(244,23757373539),(245,873790146729820294),(246,873792345753075846),(247,873796743799586950),(248,124804368777350),(250,17780493412830554714585628074362396706),(252,14905419600110310195234),(253,136354877980793),(254,873793445264703622),(255,873797843311214726),(262,107214464712872),(265,2089335797133173826439968242941962),(266,1324083581899038726),(267,1324114368224616454),(273,8892168412026620747834),(275,73148498426729669305155752),(276,1035929081311797422),(281,37782879876059936313434141),(285,1053944579802652841),(286,127008761307271),(287,11585118260681968443421),(293,70124486732194071539032209),(296,309517351981630540618521722909),(298,10994736881380184383498),(308,1053944579064430763),(310,1053944578930204810),(312,981890282486972449),(314,131955422773392),(322,1080983771161509969),(334,747778050492341194612722188326),(345,1089998116370202793),(353,106114684551321),(356,118210520506506),(358,2271877479334687806636249575604240),(368,1040438179503923369),(369,109412398870107956041179215),(371,136355549855856),(372,16644882661),(374,105563317993505),(379,12885426234),(390,777456570030584210928213245992),(391,16644882566),(392,264948790484262719457119920175),(396,63140865398122214537117884574230708290),(403,2974049),(406,414374601393692689),(413,11806479223652350337056),(415,31905285437549639969314025406152704140),(422,48060594291948071934803992),(427,138553834840282),(430,6125797787819870336855373083172906),(431,1026919682631073959),(443,7084261377167494004769),(444,127007553347719),(463,1139516821147680944),(464,616566985757439349450776002744),(468,8043492068451037167649),(469,38883813485617791311710777597212483598),(471,14508844018487257410519054),(474,1135012671898730652),(479,7707909931336695836263705259753531),(486,136355549855878),(487,117658348216350),(520,8486484108109022879815),(523,69823436044572409723961478),(526,594273483849764854530989883423),(528,968388282986668167),(530,963883583378350214),(532,69521130771167260737863874),(540,117112015798416),(544,1121528813870252208),(547,309519165333322333386386317326),(555,117660630597718),(556,262473514573395310948597170186),(558,5801308950768048777645503533146144),(559,1058459725644046478),(561,34156102417216048789192733),(565,1053962173263995018),(567,9298280515572386455729),(576,1116979577060073505),(580,8634058098081557733406),(588,106664977227914),(605,1581230),(611,133606837706953),(617,1585329197416046624),(618,76473745663680668939722921),(624,932333094467510411),(625,128658297241706),(632,981902380739747986),(634,264949999373134790096815652895),(638,11745443975),(639,127008761045097),(642,96768432914478),(648,792726998207307791),(649,465519862336850895076083253388),(650,708167596529302829295919693855),(655,136905573990553),(664,4169432583401271197713),(669,16644882591),(674,8412692696941886718105),(676,616568195236737835388193980446),(679,136904701452441),(681,8965946380572113043576),(683,13577366650333239771215),(686,75264524642109967430238414),(688,1035926881885814886),(689,571997215260455925765106925736),(701,309517351944682983435171766286),(704,96768164479022),(706,138553297944732),(707,1585329197147226129),(710,127005942481071),(711,9298212957725321977899),(713,118210386182177),(717,309519165923766793322409361440),(719,1058442130840871051),(721,1135041812513849524),(722,1062978720112394410),(723,16242262243),(725,132502896582795),(750,105563720712225),(753,27808651491857247890653213),(754,7084337941660231131169),(756,13282196222757367775272),(758,864793393237540897),(764,1080992019110232232),(765,10552519480646496944159),(766,9150666051479267508390),(777,8671005660219421614219),(778,1085496716772638891),(787,297137347494716228791800496162),(791,277331515939597768003812868140),(792,307042076882487431396084695084),(800,131956832125040),(804,569508638951760779114038394922),(808,8523269561547263983754),(809,1139547611231748280),(818,126458199769116),(821,70428415436174596618125454),(822,1103501219140788376),(824,1504245711217238030),(827,6774904233079173723743311811403790),(828,8080606261020428746886),(829,540496282352246802),(830,981870484633411611),(833,1094498968560877749),(837,10552375365460568571935),(838,932341339932188702),(839,134702658117778),(843,224308425965654),(845,1288072926284996625),(846,1080969473349263407),(847,4612231004564197179424),(849,911220587444230069240163860512),(850,36574175408367542557073440),(851,1053947876525031457),(852,124523824041323385426673696),(855,1121502422638133421),(873,133605897994406),(882,134706416558269),(883,264946674421302480245042307086),(884,14351864145614343323654),(885,8486466158039661658246),(888,14315123789751604543522),(889,14942159955973048975366),(890,15089733908562725388294),(891,15089887040847405711394),(892,1080981568514555993),(893,3023169),(894,3514655),(895,3547451),(896,1288055334098952209),(901,3481873),(905,3547417),(906,84121901645854),(909,3383583),(913,10671439896),(914,3547423),(915,14499591230488700059682),(916,14647165183078376472610),(918,14499591248083033849922),(920,788217906391629963),(924,3186987),(925,3219755),(927,19647258394225192691089440),(929,3481903),(931,3547439),(932,118211460325511),(933,8671005660219421368459),(936,16711983320),(938,3383611),(939,1040438178899951791),(942,3121467),(945,80273610948675),(951,3547457),(952,1950102071508459537),(954,215512332943446),(957,14942313105852063088706),(958,15052993570294320398402),(963,3219787),(964,34156139369251542462447686),(965,264946977058590268120166260767),(966,3481935),(971,66496823744058005491163275),(972,963872585039945786),(973,2810177),(974,3449175),(978,2842945),(979,2842911),(981,15052993573043099418649),(983,80273610948709),(988,3023201),(991,3219811),(992,711649014735487006),(994,963872585375948886),(995,3383655),(996,86871082803233),(999,986402681496125579),(1000,114363101986951),(1001,3416427),(1003,32342381650910976496189482),(1008,1441187618913452057),(1009,1035908187906162790),(1016,36272091504896278249619508),(1017,584376614251204040031361687691),(1018,1080944184179867760),(1019,702641815480746012),(1020,1116972981198831736),(1021,1053922586415644778),(1022,15705358563),(1024,7896143326083057836171),(1026,396360199998488593),(1028,3416445),(1029,1094501718279258287),(1030,7637740263871517638790),(1033,3383659),(1034,83572547919905),(1035,87421711687819),(1037,136902151127206),(1038,1121528812326559913),(1055,684627416971264024),(1056,14429536286),(1061,176477522493472),(1065,1053959970750283865),(1070,125906967576609),(1072,309512515282083774287235506190),(1073,9298244509318241714379),(1074,127558852665479),(1077,1026919683100868776),(1083,138553901154425),(1099,16242204891),(1106,84121901645910),(1109,837749804301860922),(1111,864771402066083904),(1112,96722588838692842268753952),(1114,37783101236988820827930655),(1115,75264672256576809394880656),(1118,981864992377716826),(1119,34156139261156903793066016),(1120,64080595611984007657504902),(1122,1562766664964194318),(1124,24181431311140196295327758),(1126,23879015370781403396653070),(1130,70730683825120790760251596),(1132,1135006073687965820),(1133,9150666051479267909830),(1136,32342160285471893740584991),(1137,1121523315305160857),(1138,1058460275534192779),(1139,1121523315976560841),(1140,136905574113449),(1141,1589832797848731696),(1143,27808651491857247890653210),(1144,136903694655654),(1146,8634008573885262413959),(1147,36574175403863942929702944),(1182,8634058125577939419334),(1207,1585335794418778144),(1211,37783101309046964621672477),(1213,8633913992795529773222),(1224,1121529364297031849),(1232,1089998117309735047),(1234,136353804664890),(1235,1364634672860545038),(1251,864786795631353905),(1252,1504264403250921542),(1253,1026942225639678146),(1254,113813011112078),(1255,2629919),(1256,1117019161626460249),(1257,3357703773920434716701),(1258,1292568831210160160),(1259,1089999768187879590),(1260,1288079525166710815),(1261,86447346669393529881428033),(1262,6420237140058287759494),(1266,1292568830941724704),(1268,3383599),(1269,1585315452715278367),(1270,14362828886),(1271,194065950040078),(1272,2892091),(1273,1080990364070625361),(1274,1080950781651853342),(1275,74962256293719262832951494),(1276,932356186828841099),(1277,68916778559838786648817806),(1278,3481963),(1279,8412670175645416308881),(1280,68916594069877852527411339),(1281,11806425149669892284448),(1282,105563720744993),(1286,16644882646),(1287,10551947470165694996494),(1288,10551947473466041819150),(1289,1139547609419415733),(1290,596757225045801650684908077250),(1291,11142315338119512449038),(1292,716157562231423000),(1293,1121528813870399686),(1294,470970237928200221631537325737655631298570),(1295,11806479192865622130736),(1296,981890282352779328),(1297,8892357580805304344770),(1298,56825306493165181198278796),(1299,9298244509318241714380),(1300,963856092365529116),(1301,19647258443765338347929626),(1302,1121528814205984944),(1303,127558852821167),(1304,1121523864993988761),(1305,2398346971950310744078),(1306,3121505),(1307,292766964282286097),(1308,932341340871843994),(1309,963850593868234838),(1310,936862535235281035),(1311,927847086958428193),(1312,3514721),(1313,2892097),(1314,176477790928928),(1316,157786093256736),(1317,3121473),(1318,3383643),(1319,1035933478015516705),(1321,3416379),(1322,292764765259030545),(1323,414375148330934298),(1324,3394561233270834855965),(1325,1134987379708313724),(1327,1040449725382910154),(1328,3383639),(1329,138555109851260),(1330,68915892971990466314748043),(1331,2892119),(1333,75264524556531677361733805),(1334,8523422688884410425519),(1335,932341891634380959),(1336,14315123807345938333762),(1337,136353804435486),(1338,1139547611231617208),(1339,2892079),(1340,3394597262067920928800),(1341,7084265876919165763648),(1342,1085473625686343855),(1343,9187564032778806075537),(1344,3383631),(1346,3416411),(1348,1139547611231748312),(1349,2744607),(1350,24181431293125797785845777),(1351,623997044361407791257462669479),(1352,623997044324478254521815269548),(1354,62871780463815627174445190),(1355,1035945575462789254),(1356,127558852591791),(1357,127005338452110),(1359,1134992872366907451),(1363,15503745190),(1364,12885770304),(1365,2398328957551801262094),(1368,409871548636438542),(1369,1771099121151472033806),(1370,1094503366003351690),(1371,72846193301955953345216706),(1372,8633913992245169733770),(1373,106114617516174),(1375,8486340030308973068315),(1376,16711983288),(1378,936862535571259531),(1379,8855414550312466382990),(1380,3481969),(1381,9187564043225576104141),(1382,131955691233424),(1383,1040445877024571527),(1384,7084261373319203307553),(1385,11806208971939372072977),(1386,34156139382775536758947882),(1387,7084382987553988771984),(1388,37783211921949166198521888),(1389,4462655056206179551408873255616652),(1390,94904624852840169098043423),(1391,1135037413930401964),(1393,2028404384168011861222355525255174),(1394,11142315338119445266446),(1395,19647258394225192691040270),(1397,13960339651),(1398,136355750314104),(1399,14497276099),(1401,76171218835662161023672476),(1402,9150422825756194070571),(1403,114363102224523),(1404,1058466322848465038),(1405,103915594293390),(1406,932341341543014539),(1408,1085463728873414795),(1409,1080943079768596527),(1410,14020088508102268911676),(1411,12885639232),(1412,13577366650333239574576),(1413,1040449725315760270),(1414,114363102093451),(1415,7084252354570109820987),(1417,1085485721589465289),(1419,8855301946026721869968),(1420,4462605538603796479458634070392976),(1421,12885917760),(1422,1116998273120706712),(1423,7084387452663326171179),(1424,5111783787408652626005325860470984),(1426,36225235722844402671085378305479933969),(1427,1058442130840731787),(1428,113812541137055),(1430,133606098829414),(1431,9187573055923462799573),(1432,932353984919879819),(1433,1657386792527913033),(1434,4612231004564197171232),(1435,4612231004014441357344),(1436,113812741693515),(1437,3394610777814538125343),(1438,127007620407462),(1439,1292566082363932698),(1440,2213875024315052974106),(1441,4169450597799847788561),(1443,74960559017586157566378118),(1445,13356005721448725102666),(1450,11584848044703789326362),(1451,8486466158036507517062),(1452,3246987262537337356302),(1453,15235014794),(1455,1558314196654440474),(1456,1715921489766907935),(1457,136354878406714),(1459,3246987288378746650656),(1460,396360749821452314),(1461,1657386792527921231),(1463,132506655146153),(1464,1585333594590093344),(1465,8855121781696299016225),(1467,9187573052624927908041),(1468,1035925232752582790),(1470,9298244509318174605513),(1471,616566985868164853188513087682),(1472,5111783787106199801156788100366530),(1473,309517654212968340240143351840),(1474,37782916774043986778587161),(1475,8633913964753821999162),(1476,932332544577454225),(1480,70730204160229230425260170),(1481,4169450606598894059600),(1482,69521204589670402503540930),(1483,13577312604387052888111),(1484,1035929081311772840),(1485,190771442090016),(1487,136904701657257),(1489,8855486620551492485288),(1490,70126220951341723301773506),(1491,1121523863249158325),(1492,1121530463808970968),(1493,76473745663680668939780273),(1497,1080992019110232231),(1500,9150553451042149302470),(1502,72846414644858892733243558),(1503,1121530461929537689),(1505,1040450275608510671),(1506,1121528814205984976),(1507,10551893412126692425745),(1508,136905573990593),(1510,12765561280206010277919),(1511,616566985867709920896671514656),(1512,14631510227),(1513,3394610782212584636447),(1514,136904768684225),(1515,111611974123661),(1516,8117414157133615824923),(1519,1558295504352665629),(1520,623997044324487282064988283088),(1521,1657452763560935472),(1523,76473745650164369412497576),(1527,69521130771167260804972683),(1528,14161338506),(1529,7158129430352400441490),(1531,37782289566731082144284704),(1534,13577366650333239771216),(1536,34155991687204313848217632),(1539,1950108670390173727),(1540,235851418894416),(1541,202866069995552),(1542,37782289530702285125320736),(1543,1441253589946695712),(1546,1085494518957662409),(1549,1085473625417687185),(1550,132506990485680),(1553,454634856505781752285016908601761049657410),(1554,136902151209136),(1556,4612172451171568713757),(1557,1950160347839463456),(1559,9187505488733838868674),(1561,1585335794150318160),(1563,9187505488733100589209),(1566,11806479192865622130720),(1567,11806479192865622065184),(1568,139104932921525),(1569,100953275899650754803785802),(1570,136905506881717),(1571,644065330154700831),(1576,616566985867709920896671506464),(1577,11585037196439035723823),(1582,9298244509318174679241),(1583,932325396946477102),(1584,136904768684185),(1585,309519165923712737481087778833),(1588,123616834470152191827386402),(1590,114363102478351),(1592,136902151209120),(1594,123615100291544634567647238),(1595,114859759342597481028821024),(1596,117269494144196338226946082),(1597,37781330205425513064038426),(1599,11806208973589042167833),(1603,37782289530702285125312529),(1604,1085463729074946190),(1605,932356186829086859),(1606,981904030141407378),(1609,12685058214),(1610,1085463728604979342),(1611,70730204160228680669446282),(1612,3394610785512663367712),(1616,932341891634348177),(1617,94905289007702009469853725),(1623,106664641511558),(1624,38884584370724171464149310769110007942),(1625,8633913992245169840270),(1628,7158124910807975280774),(1629,72844311567401956903420048),(1631,1040455773166624934),(1633,15369437304),(1634,8855432564711244300430),(1635,125908511481958),(1636,1085481873164558512),(1637,1044962121573064870),(1640,127008760782983),(1641,96718677547955175890878481),(1642,10671439958),(1644,1121528813870399654),(1648,576949579437753854169768378502),(1650,1035947225669755014),(1651,720663362090942603),(1652,927828394320977935),(1653,13577312602188029493265),(1654,105563720646689),(1657,1585335794216992797),(1658,1504264403250921486),(1659,7600923336362504347663),(1661,16242229462),(1662,8412584591307564245127),(1664,564559297937638673671957897362),(1665,579413066993516285054074077322),(1667,8412526042313250930856),(1668,837768498281513018),(1670,864790096045736000),(1672,9298244509318241452204),(1674,72844938756707060769087634),(1675,8523413693231168536710),(1676,1094503917571063974),(1678,995415378779332754),(1679,6862977020473640075402),(1680,131955220938833),(1681,138553096110173),(1684,1117012564556595289),(1687,12322906976431257542726),(1688,12322906976431257542670),(1689,788217355763310608),(1691,4462605538603907146411177665495180),(1694,7195099482442733838508),(1697,11812593799),(1698,8892141388779454971934),(1699,9187577558973266985127),(1703,8892357580805304238225),(1704,9003105606939157668018),(1706,1135026963468754974),(1707,1121523315976298665),(1708,8043694749126906568850),(1709,136349643120727),(1711,136353804386393),(1713,9298212923638247186507),(1718,1053925882802675799),(1720,1139516820946280621),(1721,96768768655499),(1722,1089973376754548902),(1723,15771877406),(1726,1089975026021990566),(1727,128104850071694),(1728,8634058125027780444298),(1729,37782289530702285125320733),(1731,1121514518809747640),(1733,136904567341208),(1735,119311374590104),(1736,9187568539678377894089),(1737,126456320155706),(1741,139101174407344),(1742,76472970675214403706912936),(1743,1135020365459718225),(1747,106115490029744),(1751,16175112368),(1752,15705333939),(1753,37783101309053563033845792),(1754,133603548414016),(1755,9187577558970179903655),(1756,864787346394046528),(1757,4746653365566915461945481910894726),(1758,69521130766643865874161798),(1761,864776894657339417),(1762,16242204843),(1766,136355750281306),(1767,936862535235526801),(1772,7158165459148681134218),(1773,873794545648779402),(1775,114363102257287),(1776,873799493920833670),(1777,128658095644851),(1778,86441553765684210439553055),(1779,4624869764775942602002249773301894),(1780,8412584591307564245134),(1785,1020136041698753625130843766832),(1787,113811198828682),(1789,72543556027690973073178768),(1790,13355924648408021327914),(1791,15237492543926395592746),(1792,9298244509318241714317),(1793,1135012665455501376),(1795,72845492303137862524829848),(1796,68915893012529460567990440),(1797,1121528811319943341),(1801,124806650757288),(1805,8412526040113757872262),(1806,869297544769167533),(1807,1135041812513841332),(1809,2515266397298923014271456770277404),(1811,842272647530389643),(1816,8006783231187412467846),(1817,139104932995265),(1818,103366643761299),(1819,118208103432216),(1821,127005942497455),(1823,10604068894),(1824,136904432885932),(1830,1026919682631098536),(1831,927840490828922958),(1838,711654509138894875),(1842,11806425149670160719904),(1850,6936696433977169379421),(1855,15053106169082238533698),(1856,13578388967448719728672),(1858,50180425894263872336332128754988285986),(1859,788217906391629969),(1861,264946977058585754074440089626),(1862,12987070839973459787793),(1863,932341891634380939),(1869,117570471193471488694116358),(1870,1121530463808970936),(1873,7708172341677700124820318760296474),(1874,30226429398166052790698002),(1876,96768768655375),(1879,173175161962510),(1881,1121529912375124149),(1883,37782289566727782803955729),(1884,4611951758295341195293),(1885,4612095889977903415327),(1888,66498926925102680015872140),(1894,1711436585662898236),(1896,122406174417886809864421391),(1900,69293027771475730904177011535785713690),(1903,1135043460169924701),(1905,297140974678057501441261060148),(1907,238046415151118),(1911,1121528813870096557),(1912,932341341542989959),(1915,1002758937318736161087940681743),(1917,9187577548526832779416),(1919,1121528812259319953),(1920,788225053955334286),(1922,1288072927291637791),(1923,96218610016398),(1926,23878683284360327426474001),(1927,873799492578656390),(1928,7600923328665922953231),(1930,4169450606598893985824),(1932,4169432585602442068000),(1933,12765709907790410670106),(1934,1135026962529230864),(1935,8855419025868774957083),(1937,3394610784961363705887),(1938,37782289526198685497942033),(1941,1121528813870317752),(1942,15571148995),(1948,981886983952621703),(1951,264946673867810079443064709137),(1952,4612095893826194112543),(1954,9150639005139001606187),(1955,8855491110951476633678),(1958,136354878177310),(1960,539769061058762446553242501160),(1961,594245071879327059109264850984),(1962,9298244509318241558704),(1963,1135035763588415581),(1964,41875144472763757057525538908229812372),(1965,1121529913448792245),(1969,1085495066498629805),(1970,1026919682966642856),(1973,9150639005135377129515),(1978,6369300612288459218998474782474287),(1982,8855491099955487432747),(1987,7600896314764337471503),(1994,136353804828750),(2001,86871619674145),(2003,1589796509132775441),(2005,981883686357368922),(2012,1116994972370542650),(2015,963853892805378081),(2016,810742502202146832),(2017,86446239720610822038487071),(2024,1135024764043100249),(2026,596758433196655324194147631256),(2035,126458468679770),(2036,138553901891708),(2037,1035911484024758359),(2038,136354073329754),(2040,136353804419100),(2043,136355549724784),(2045,1089975026156241062),(2050,14698528846),(2058,6789212565475876470904),(2061,9298140900131283918875),(2083,66497856833785376934101131),(2088,4462595625713938082924102200590367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161c26080630079 0xc4c06481931336 0xae4559822b146e 0x1c84385802714aa) (w 0x1fc0cc871b0f62 0xb44798007106a 0x166201cc02100aa 0xfc41fa84b903b2)) (q (w 0x1ec401c89b9003e 0xae403f81990e36 0x840c98007106a 0xb4479802700aa) (w 0x7e2fa865e800f 0x8742f783510495 0x1ef43b78ad28043 0x2f141458440805b))) (q (q (w 0x1ef46158e9c8073 0x12ac51185990a1a 0xf635288f68077 0x3a1202ac2350c4d) (w 0x3640ca4063826a 0x2f5401b4091825e 0x3060528c888177 0x1fba020c44b0081)) (q (w 0x15bc2ac40d99dce 0x3c605481ee81bb 0x325c25440f39de2 0x1ee259807a820b) (w 0x135a094c2210bb1 0xc9c171412d8196 0x4e63d3855e826b 0x4f6009800d1bcd)))) (q (q (q (w 0x9b400480a91b79 0x207435d414384d2 0x57e2f58f2c82ab 0x58613e827706dd) (w 0x2f1a0bacaef1269 0x2e920bdc4931516 0x6962f5817d9e5a 0x69e0a78139141d)) (q (w 0x240a0dbc0a70f9d 0x174a0ecc5fb0d16 0x19320eecba50876 0x96c78041f38596) (w 0x8b60d681948437 0x2d211bc6770925 0x91655d82191ae6 0x115a124c4cb0cb9))) (q (q (w 0x41c51d424b8586 0x246a12bc10d102e 0x95c448425b837e 0x95e0e281b5109a) (w 0x8c42682db0495 0x1f14437808d0376 0x96c0ddc9ed0346 0x92c12b886e8497)) (q (w 0x22420ddc1bb1236 0x3efc41481b3021e 0x115419641bb8376 0x95e2f7865e8497) (w 0x23f449c84630fed 0x644a58931128e 0x9761908ba684b7 0x165a12fc3591eb5))))) (q (q (q (q (w 0x12c42cc42658982 0x3b616580ec84cf 0x9a6296852f0ef9 0x2b8a0bdc08102f5) (w 0x8c400e8279062e 0x4c41e38091025e 0x1b144dc401d8332 0x2a1476c40919362)) (q (w 0xe34507871d14a6 0x1b1436489b1121a 0x348422a817a84d7 0x5ee41989b112ca) (w 0xf0a13bc6c91371 0x25417c401d803a 0x1fd213ecd73055a 0xbc2144c11d024a))) (q (q (w 0x2432145c1fd01ea 0xa5a149c987029e 0x11bc1eb42a38576 0x3822161c34f18e2) (w 0x4fc75742f18432 0x9840a1423f847e 0x24091861319c2 0xbce10380b11bee)) (q (w 0x80c17ac4490bf1 0x2e5a17ec1530d6a 0x2ce452b42ff8df6 0x3992181c14f1676) (w 0x3ee413342ff85fe 0xc2e08988a48613 0x2aca18dc08f092d 0x6c4380432180fe)))) (q (q (q (w 0xd0e3638d50865b 0x21aa075c0eb0045 0x292c766435185a6 0x155c4514359878a) (w 0xd8644d888f113a 0x1da1b4c2bb1611 0x30dc093407788fe 0xc14003436b985e)) (q (w 0x3c14545831a860b 0xb0e36182c286e7 0x128a1bdc525152d 0x19c066438d890a) (w 0xd546c540678012 0x29240cc40cd9582 0x2c9c05480791a42 0xe5e28e84948723))) (q (q (w 0x92a1cdc4551191 0x13546ba424b8ade 0x2bac498439d8472 0x1b2479188f88747) (w 0xeb644480070ade 0x65a1d8c6c5000d 0x12521dbc14f0006 0x10cc02a43bd896a)) (q (w 0x95431083690c96 0x1cd439e82170002 0xe3c11587270e52 0x280c732806b1566) (w 0x1d943908ac90576 0x1a000c1990e36 0x3d6c70942178d92 0x1b4c720821d0b9a)))))) (q (q (q (q (q (w 0x1b4c003421d9c82 0x7402386068793 0x1c9438988130332 0x16543de87b10ede) (w 0x23ec454856f0f32 0x11e3108843120a 0xcdc2f583d5921a 0xd5419b804687e3)) (q (w 0x1c2d0890b0792 0x221c34989110b3a 0xeb410b86951212 0x1c4c00e40478a32) (w 0x1ef40a6876f0e4a 0x15bc3cc859714ae 0x22a428c80390956 0x76421890511f6))) (q (q (w 0xd5400e80471219 0x221c1d683c9066e 0x24243498911043a 0x11e00382170d2a) (w 0xcdc1aa801d07a9 0x242c2ce8887075a 0x1a4c488821d0b42 0x85c4848519000e)) (q (w 0x302c1b4401d8d2a 0x1e42b784a70956 0x1a4c45486950002 0x242c4438023120a) (w 0x1a5448480070b42 0xb8c77387da8793 0xf2444388ff1f0e 0x1c2d0890b0b3a)))) (q (q (q (w 0xf2601186951212 0x288c3de8ce91dcd 0x19fc29589eb1a9e 0xe474e8f2b0956) (w 0x8c00e83c9121a 0x9bc02382210ba2 0x24241d68007043a 0x244444388fd0d2a)) (q (w 0x7610b89070d26 0x77462280391a11 0x2dbc2f588fd16fe 0xd243408e9c808f) (w 0x1e6415c803a843b 0x130c40f8b2f186e 0x342401c84cb1446 0x28bc0118047043a))) (q (q (w 0x241c47e85eb16de 0x11e362890a8077 0x12f404943c98b36 0x22404283c9096e) (w 0x1ef43d88ee714c2 0x2414454856f0b2a 0x8c15d85d3081a 0x244401d890d145e)) (q (w 0x1c34a89090d26 0x221c29580938a32 0x24c63087988793 0x244428c88870792) (w 0x35c45540938d26 0x2b3c25286f508c2 0x403c8089010a 0x23ec454869304d2))))) (q (q (q (q (w 0x11b434a8909120a 0x192c22f8b868003 0x207c7738ac900f2 0x165429887bd0f6e) (w 0x3782000c2bb0002 0x8c11088011bbe 0x1a5448485190002 0x311c68f43c991fa)) (q (w 0x8844008d090f32 0xf24011834906aa 0x221c47e840b0002 0x1c01d890d120e) (w 0x24445cf88e70a32 0x15bc34a89090d26 0x13dc3bd40018bb6 0x12ac25b84bd0002))) (q (q (w 0x23ec2b787991726 0x244401d890d120a 0x1c34a89090d26 0x7a43e185db0a32) (w 0x1b14485862107e2 0xec486888706aa 0x1a4c4888519000e 0x634a8909145e)) (q (w 0x9fc65780a91535 0x9bc0008757066a 0x8842ec842311fa 0x3112000c6951212) (w 0x342418086810686 0x24445cf80070002 0x634a89090d26 0xc043408d511889)))) (q (q (q (w 0xf263568d508687 0xaec7c380d90c95 0x14bc77140d9910e 0x25bc2cb86d70a5a) (w 0x2024458838f0ade 0x1fb43f3876f1482 0x1a54484864b0fde 0xaec47d869311fa)) (q (w 0x188402343d5921a 0xf540008022808f 0x146401d890d008e 0x1a5448480930bb6) (w 0x600386931222 0x345c0048cd11a3d 0x11c06c43d58442 0x342400083d50046))) (q (q (w 0xd0c04985db0be6 0x244400e803b121a 0x1c28c82171212 0xeb42aa86930d2a) (w 0x1a547a088988003 0xee0af894a803b 0x2a6a023c0e51471 0x48c6ed861304c6)) (q (w 0x27ea049c0b11652 0x36635a8ce50a1a 0x2ea1eac00916ad 0x2c459482f301b2) (w 0xd3c6fb80091582 0x2a6c5ab40d9806e 0x38c456343f180b2 0x364467043f38266))))))) (q (q (q (q (q (q (w 0xb6c1f980bb1642 0xdc01882210542 0x67c11f888e87eb 0xbec19982a500f2) (w 0x1b1c2fd888e847f 0x20444ac87250246 0x36dc33a86d90d2a 0x1b147a3823f1036)) (q (w 0x68c4b0837f0502 0xf440a9896b10da 0x35c407783d70b1a 0xdc1a78207059e) (w 0x1a04003423f91fe 0x8646db8e4f07ef 0xfee11f8037069e 0x256c0cf841d111d))) (q (q (w 0x169c6e286cb1536 0x68c22485f90bb2 0x31c429580ff0d6a 0x154c64988f1063e) (w 0x1a6416d82d51a02 0x39c498834f1582 0x256a20ac0371036 0x223c6908ebb0d8e)) (q (w 0x25ac1dc81d7039a 0x3fec35e81a311fe 0x10541eb83d11926 0xd3c47f823f07f6) (w 0x8644bd423f806e 0x210444843fb9a0e 0x107645281da882b 0x1a547f3801d135d)))) (q (q (q (w 0x68c20e8519003b 0x26f42b9826a883b 0x22744c38f1f10f2 0x474480426b8d8e) (w 0x107448488ab0d2a 0x2bec53780a30152 0xd0c1fd80ef0502 0x1b1435e86c70ffa)) (q (w 0xf5c6a1858d1582 0x107601b834f07a2 0x36dc36f832902a5 0x16341e8841d1ff6) (w 0x36220ec037069e 0x33944fd40d98246 0x1bac67083e50176 0x109e01b834f1582))) (q (q (w 0x2ec1fa86791745 0x364213811d07e6 0x54c194868918e2 0x8846db829f0542) (w 0xdc1a78ac10062 0x2bda05dc2d505b6 0xcc20f81ed1bf6 0x36609982ad158e)) (q (w 0x2a9c06c802b01e1 0xc7c35a82fd0892 0x35d40738c7111e2 0xd3c05d881b1ff6) (w 0x49a05dc2db006e 0x32fc06c80330162 0x11242fc8aa70bb2 0x31c44788c410266))))) (q (q (q (q (w 0x206c7fd8d7501ce 0x1afc2d38037069e 0xa843438de881b3 0x2b0405d80d91b6e) (w 0xb5416d8037069e 0xa843408de88177 0x2ec2a9881b1b6e 0x8fc20e82d5059e)) (q (w 0xdc1a78ac10d32 0xf8c1f284a88177 0x12a423d84a681b3 0x20e406488a281e3) (w 0x1b1c003423f8b1e 0x2ee05d84ba87e7 0x30e1a586bd0185 0x97c40d84491765))) (q (q (w 0xf4a12fc3011d66 0x259a1a2c3451926 0x12ac558434b8d8a 0x2bec436865d00f2) (w 0xd0c68380ef051e 0x38cc6d7895b0da2 0x16341a587fd184a 0x12ec16e8037069e)) (q (w 0x3021e9d0050176 0x4646838dd90502 0x223c4b386c70686 0x36bc1a587fd07a6) (w 0xd3c2c68c251262 0x2ec01b84bb05ba 0x8042fb8a908697 0xdc1a78e330696)))) (q (q (q (w 0x24c405d84bb05ba 0xf4e1a780368697 0x76a20ecd711b39 0x4cc1bd8e071b9e) (w 0x87c2fa82f31792 0x324c12e8329074e 0xf4c2c683d714fa 0x1fda179c03705ba)) (q (w 0x22342b388bd1562 0x16241f3801902d2 0x24e20b4c54d186e 0x19fc51188fd0606) (w 0xc0e3688d230a92 0x159c1fe80e517e5 0x1b1c70f85a30dca 0x16940b48bc90606))) (q (q (w 0x12ac261849b093a 0x2a4057865d1faa 0x2bec1478a6f00f2 0x341c0778f630502) (w 0x36bc20e803705e6 0xf5c0d1858d14fa 0x35f20b4c2dd07a6 0x80410c83fb0d8a)) (q (w 0x29f46d781690406 0x12ec1a582dd07a6 0x5a636180bb8176 0xfd44b340eb81d6) (w 0x1b3c71a837d033a 0x369c12f8689053e 0x87c1108e1b0732 0xc1419a82191b6e)))))) (q (q (q (q (q (w 0x2b0416180eb1c3a 0x2ec0b48037069e 0x5a6182881a81d7 0x19b20cec6c90175) (w 0x3a7450d8c5d0266 0x29f411485a702a2 0x386c1cc8da70d9a 0xc14018819d1322)) (q (w 0xb0c71981691c16 0x3ac05d834f1582 0x70c39140bb806e 0x3ae004882119da) (w 0x197a0a8c3050669 0x16dc080419d8bee 0x13bc27681268203 0xa7e51e8a948453))) (q (q (w 0x1c8a179c1130e29 0xbac01043039432 0x30612c80c08043 0x19a128c57304a1) (w 0x335420a40678402 0xdee5778b948697 0xf4e5f78aeb0851 0x46a1fac1930a29)) (q (w 0x3cb40ee411b8366 0x4f6106813c8367 0xfc20eec3e70741 0x2414f420d80a6) (w 0xe860588cb0853f 0x28721f8c7511641 0x1a640fd43fd8b62 0x836004820c83f7)))) (q (q (q (w 0x91220ac34917cd 0x27540cb424585aa 0x32216ac07f0572 0xabc75440c98572) (w 0x109e3338528883b 0x8dc24a841112d9 0x156409d8e74846f 0xd3c1ce44118abe)) (q (w 0xaca1cec203006e 0xdc1a785f30ca6 0x40541af83348567 0xdc1a786991986) (w 0xace159839c8853 0xd3c6b880c30851 0x3fc4eb40c3806e 0x80c50984150602))) (q (q (w 0xd3c40d80bb091e 0x186455c439d806e 0x10a2217c4fd0bb2 0xdc3578c250732) (w 0x10ce3648a8e8733 0x10542148d71044d 0xdc1a78bab0566 0x10a435f839c882b)) (q (w 0x12ea1cecd710442 0xd3c6cd839f0186 0xd3c1ce40c3806e 0x30c20a82b3006e) (w 0x10ba061c6c30976 0x2a9c657802b0066 0xd3c1108e3b02d2 0xbf447842b3806e))))) (q (q (q (q (w 0x1b146a18de90d1e 0xacc06186991986 0x206c07381690976 0xbf601b834f0056) (w 0xc7c47882f50d69 0x30c1a7815303ce 0x5a440d84bb0566 0x340c6124153806e)) (q (w 0xac17e8cfd03cf 0x5a41a786991986 0x12ec159815304be 0x5a40f342f5806e) (w 0xb3c69e41e7806e 0x2d40eb87f685fb 0x79c0d1819f1852 0x12c431082fd07ae))) (q (q (w 0x296c45587f50ff6 0x97c17a86c51e1e 0x206c0b480e702a6 0xdc1a780bb091e) (w 0x39e25d82b30186 0x12c43d88a81046d 0x3c3c135811d09a6 0x1b1c691825b033e)) (q (w 0x68c1fd8a8f01de 0x30941eb83990652 0x1a6466180790542 0x86405d848f0186) (w 0xd3c0738d47043e 0x54e01b84bb0566 0x10a41678afb1849 0x39c10c803704be)))) (q (q (q (w 0x54e0a984bb0566 0x18845a1852b07e1 0x1fd43fd801b07f2 0x33ea0f3c1eb14b6) (w 0xabc16d81e7023a 0x1a2463883d10346 0x30c0a98a8f0652 0xdc159834f1a8e)) (q (w 0xec425d80e7043e 0x55c39884ba81cf 0x24020a9c0e7039a 0x3fa20f3c9090d2a) (w 0x199436284e312ee 0x34840f38cfb0c82 0x48c05d848f0186 0x1dc43c8415382a6))) (q (q (w 0x155c4c642378176 0x3d5c35d84550bb6 0x1ec413382650a56 0x664390871b1592) (w 0x1c362823719ea 0x30c01b834f07e6 0x5ea12dc0bb0102 0x1c4c382930d8a)) (q (w 0xfcc12d80bb091e 0xfcc75d882a82f7 0x123c690817b1072 0x34ba0bdc0c30176) (w 0x1b141b0889b0b7e 0x1edc0038a811592 0x355444985970f62 0xfcc06180bb091e)))))))) (q (q (q (q (q (q (q (w 0x34840a9817b1132 0x240a0bdc0bb091e 0x1b1c67a890b08aa 0x243400382370d8a) (w 0x221c05d881f0102 0x3c620a9c15302f6 0x348c09986bb0bb6 0x389c15786cf03b6)) (q (w 0x387410c84290732 0x30c25d826104ee 0x54416180bb01ce 0x5ee01b834f02a6) (w 0x8641be83cb0731 0xd3c0a88261060a 0x39c0b280370586 0x8dc45b8432846f))) (q (q (w 0x54c0a88d4702f6 0x54e0618037069e 0x12ec10c82db0731 0x54c01b834f02a2) (w 0x8de1948a6482f7 0x1a646618d470432 0xb6c61280e7012a 0x8660a98037069e)) (q (w 0x324c15282590771 0x30941eb81d70432 0xdc1a782db012a 0x5ec0a980e70186) (w 0x8e411b40c38976 0x330c6a38b790542 0x12ea0a9c0090d32 0x54c40d83451a02)))) (q (q (q (w 0x30c0d18c7107ae 0xdc1a786991986 0x30e0738011002a 0x15a478c83911139) (w 0x2c9c1b5804b091a 0x169c30686170b3e 0x68c07f85db0bb2 0x31c413a88f10d6a)) (q (w 0xb6c680868f0aa6 0xb8415782cf14da 0x206c0b484bb0b1a 0x1a6466180bb091e) (w 0x540048037069e 0x39e06180e70022 0x30c07382210975 0xb741788a7c8187))) (q (q (w 0x54406186991986 0x39e25d8037069e 0x4fc07fc57d0235 0x25f4448882910de) (w 0x20bc07f8874827f 0x3fe4d78abf1132 0x3fc34a813f1201 0x197406281db022e)) (q (w 0x2ec0778afb051e 0x16341eb8a7d1c66 0x39c046802305ba 0x3be0618037069e) (w 0x3fe52d8cf30fed 0x4744be8cf310dd 0x66438d87b101fe 0xf5c0d18e330696))))) (q (q (q (q (w 0x30c046802305ba 0xdc1a7802b00f2 0x1b1428c8cfa81ff 0x14642a8840515be) (w 0x254062865d01fe 0x2f24295813303b6 0xee412e83290bea 0xf5c53e858d1c66)) (q (w 0x39c046802305ba 0x3bc0618037069e 0xe9c1228428818b 0x123c01580c51836) (w 0x2340118a7d0176 0x3bc01b834f0186 0x30bc26680ce818b 0x3fe00a803f009e))) (q (q (w 0x1ef439281d9113d 0x1b143658d230b2a 0x1040ed80ff04da 0xca45e4852b0266) (w 0x2aec10f8e4d074e 0x3bc06282ab0552 0x29f471986991986 0x8c16e83d70346)) (q (w 0xd3c06180e7011a 0x2b7c32e4041806e 0x154420284390c2a 0xca42fa8bc90246) (w 0xaa457d8e4d04ba 0x1a6466180bb091e 0x2bcc0e781d114fa 0xb741eb8041039a)))) (q (q (q (w 0x38cc073808d0046 0x67c0618037069e 0x8c16e83d70082 0xdc061834f011a) (w 0x1061e78898806f 0x81c11383070d1d 0x23677782011732 0x5c2033c05300cd)) (q (w 0x143c0c480670932 0xa1c2058c3709a2 0x19e10489cb051a 0x2ee40a810f0f91) (w 0xa1c12484cd00cd 0x1a5448d4067851e 0x33b405d81231246 0x3bbc01b81a300ce))) (q (q (w 0x25bc4f88c528177 0x24b448e892511f2 0x2fe05f875a8187 0x26dc4188c871309) (w 0x15bc53c40c598a6 0x244c40f89030572 0x364a05fc0bf018a 0x72c22b80c5803a)) (q (w 0x2fc53f80670a86 0x1b1436380bb0186 0x197425582fb06fe 0xc1c1da828f050e) (w 0x2e6410382270046 0x14ac01b8eef0402 0x19e2fa808d0d6e 0x314c2b78c090eb5)))))) (q (q (q (q (q (w 0x187436389471272 0xfa41f2895711fa 0x23435b852b00ce 0xdfc10382270046) (w 0x8045cc82fb0502 0xa1c32e84ab1dde 0x8045cc8375051e 0xa3c14386591dde)) (q (w 0xe9435e822680cf 0x3bbc100820700ce 0x23634a87e280cf 0x1b1c3fe83330791) (w 0xa9c32c8eef0d8a 0xa1c14780670502 0x1b1c7a088bc8177 0x644ab88fd02ea))) (q (q (w 0x2a45118ced111a 0x197401b8a6f0492 0x4646a780b4817f 0x2340ba40c38032) (w 0x1adc33f80c31e1e 0x198c1bd40c3843e 0x1b1c06240e78d6e 0x33b4073803708ae)) (q (w 0x2fc0618b010182 0xdc05d86b70cfe 0x87c60e8eef0412 0x19741408c89054e) (w 0xa1c14780670d7a 0x772033c0070d92 0x2ee008801506d6 0x14cc7e8856f109d)))) (q (q (q (w 0x2fe28c85990b2e 0x30e092811d03f9 0x247448c8a210755 0x3be462855a81cf) (w 0x3fe0d1818b02f1 0x5c40b5804d0321 0x4ce7ac818a809b 0x26dc4c684f51225)) (q (w 0x244209fc96b1146 0x22220a8c8430682 0x224c44388a3181a 0x68c02680fe82a7) (w 0x14e029817081ff 0x244c4db8455034d 0x5a64b588a3131a 0x5ae00580110169))) (q (q (w 0x24aa0b8cd631319 0x77c0c8417b8902 0x1f4c6fe419f8206 0x301c3ed41cd8e3a) (w 0x1ef439283f4839f 0x1a644818fb912de 0x2274165881883a3 0x25aa0a9c1531112)) (q (w 0xe5448941d78ade 0x63a0edca9f10ce 0x62a029c04b00a6 0x75c4ad404d809a) (w 0x75e701891c8317 0xab2103c2d906a1 0xae441540f381e6 0x89e1c38b828433))))) (q (q (q (q (w 0x424657826301e5 0x22ba079ce3b0442 0x123c08c8a7b19ce 0x21a467681a301d6) (w 0x2852075c821037a 0x115a0dec50b1396 0x12c448c4237806e 0x12c44864239924e)) (q (w 0x67616c819c848b 0x39fa124c26304f9 0x96e2ca8599095e 0x2c4a12fc1231c6d) (w 0x98620c8a23158a 0x98e36e875d06dd 0x240c0a08e5d10cd 0x12d40f941418cfa))) (q (q (w 0x228429a883c83e7 0x9ae295896e84cb 0x297c2538057082d 0x1b1c01242758e92) (w 0x9f60e3883684ef 0x20841c386bd1071 0x110208ac115006e 0x7a146ca2d0906)) (q (w 0x15200fc40b1446 0x287c2f6428f8b82 0x6fc42242a1878e 0xd1c68642a59076) (w 0x1b1c35e81d68567 0x12a40788ab483af 0x108c1128d190056 0x24a401b86951246)))) (q (q (q (w 0xb0e01b88af1236 0xb6e01b811f0bb9 0x3b9a16ec14f0abd 0x268467d42e180fe) (w 0xb8441742f18d92 0xbf60da889c85eb 0xbc468f80cd0019 0x336057821f0012)) (q (w 0xc1669181db14f1 0x8dc0ed86950c91 0x2f5c1c680748653 0xecc79c83290a26) (w 0xcc32981df15f2 0x18478388651bb2 0xdc06682430482 0x347c00582c3001e))) (q (q (w 0x93400482f11572 0x2bc10f82ab1de2 0x32c063818680c3 0xaac01b82f91bbe) (w 0xc746498203015e 0x1d610f8349066a 0x1d464a8efb1631 0xc7c6498d1f006e)) (q (w 0x2be479c8335063a 0x2bc10f8ab90066 0x3c03083491bb2 0x1d617880090016) (w 0x14cc3cc8eb91079 0x1d41828fd11452 0xaac15782370586 0x2c0078dd905b6))))))) (q (q (q (q (q (q (w 0xcc57c833505f6 0xbc455c80610692 0x1afc0578009043e 0x87c17880af1572) (w 0x2192030c1130012 0x12ac56740758bd6 0xaec43285db0216 0x8c004800b0586)) (q (w 0x1af400e40cd80c2 0x3343638193000e 0xbc411b8533000e 0xc1635e8006819b) (w 0x26f408985dd1e81 0x8dc01b8193060a 0x1d44c382f1121a 0x22740568104863b))) (q (q (w 0x346403a8009063a 0x2b600382250846 0x225a18ecb691139 0x60218fc23d0d8e) (w 0x12a211ec23d0012 0x11ac49e84d7013a 0x240898551080a 0x8f443285f10846)) (q (w 0x89468c8075063e 0x290405f42258846 0xaec32787ed0653 0x2c16188650bb6) (w 0x8c17882370012 0x44c01b85dd00c2 0xc721a2c31f047a 0xd1444e86f90526)))) (q (q (q (w 0x243288a750bba 0xbc401b800f0016 0xc7c11e8113044a 0xcdc600407580ea) (w 0xb6c43285db00ea 0x2c16182bb0226 0x8f403080230012 0x1d4255837880eb)) (q (w 0x1c18f823d015a 0x2b64e789d880eb 0xac3e84225987a 0x3160628236847b) (w 0x1dbc5698695105d 0x8f426580750f7a 0x8dc004800b0586 0xb6c030802305e2))) (q (q (w 0x215218ec1250226 0x1664299831f8d2a 0x8f42558075063a 0x44c16d82f1046e) (w 0x19fc67d431d824a 0x2cb21a2c52b0d6e 0x1c34a882f19a6 0x16643de876f1b26)) (q (w 0x288c18e8337068a 0x44c6c5802305b6 0xbc4161823700c2 0x8f425584cb024a) (w 0x1d4007800b0012 0xc7608f88988017 0x27cc2cc87bd05ea 0x3faa17ac0750016))))) (q (q (q (q (w 0x1d409282370226 0x49417842f585ea 0x8da17ac2f505e3 0x1a5400386c9024a) (w 0x33418e42f585ea 0x8dc34a88551212 0x1d409281130c82 0xbd4178809d0016)) (q (w 0x18609280608017 0x2e030800b0045 0x2c030c11305b5 0x20842c389268017) (w 0x33600488f480eb 0x17a16dc2bb0215 0x2c34230806915ee 0x714181405f812e))) (q (q (w 0x80e1018b1680d3 0xbc62ea82470bf9 0xbd608c811f0fed 0xc0e5018a4304cd) (w 0xc7644e8c631111 0x24444da8f451d15 0xd2e5218c3c868b 0x102c21d84271829)) (q (w 0x2a242058b77144e 0xa346178b2f1752 0xd3e2f5815f1b5e 0xd461af8e1319b1) (w 0x5521b0c0f10815 0x139c1bd41558bee 0x20e21b5c4010a86 0x30f41e389bd0596)))) (q (q (q (w 0x1fec02288ae86eb 0x296c3fa87af0ec6 0x107c663836086f3 0x7c40558ab886c3) (w 0xdf62998c9886f7 0x1fe21c6c8eb0b2d 0x3521c8c11d0152 0x262c450817b1dbe)) (q (w 0x1b1c488898b029e 0xdc45086c90d7a 0xe444b48079136a 0xaa40158123137e) (w 0xf141268af5055e 0x1c6c529876506de 0xdc49589b50e3a 0xaa6450819506ce))) (q (q (w 0x2bb21c8c14f1b99 0x22841c882a9070e 0x1cc2154c0371256 0x325465d439182ae) (w 0x17ac0d943958556 0x17408243998072 0x1746c0439d8952 0x2d7a1cfca970dd6)) (q (w 0x10921d2cc3f0f4a 0x26c54c82211942 0x7f40848b1c874f 0x36d2136c03704da) (w 0x246c35e892d075a 0x42442281ab023a 0x9c05780a9115e 0xdc46e80b11112)))))) (q (q (q (q (q (w 0x14c2bd88688757 0x1b1c13b892d123a 0x211401f81ab0d7a 0x4c6498323068e) (w 0x2d46b982d30d92 0x2084490888902d6 0xeb601b802b1232 0xeb21dac0371b71)) (q (w 0xeac1d88925048e 0x88401383b51042 0x39a123c03711ba 0x6ac13b86c700a6) (w 0xc8c1a38845007e 0xb4c36480131926 0xbc05a85ab1ae6 0xec449082471532))) (q (q (w 0x9c1da816b1112 0x20841d588dd0442 0xc04103402f806e 0xbc029ce3b0b1a) (w 0xdc01388dd1242 0x35cc6a188ae805f 0x2d601b88dd0442 0x1f945408d311b69)) (q (w 0x249c25a85db19d6 0x2a046f940e79042 0x39c54c840d077a 0x9c1d88925055e) (w 0xbc49384b511ba 0xdc41083ab1232 0x23741da816b016a 0xbe01b88210756)))) (q (q (q (w 0x2d60c282411015 0x2a6c13f802705f2 0x2374110802f0556 0x1a4c48d40e7806e) (w 0x61602e8b0b02d7 0x1c9409181991111 0x166434987bd1236 0xdc259853f0386)) (q (w 0x24ac41081851232 0x14c1a38845043a 0x39c16c8d0d1242 0xbc1558a9b04fe) (w 0xdc46e80270442 0x39c3648ab881cf 0xec446e8221005e 0x2462017c037004e))) (q (q (w 0x90415940e78102 0xdc0b541ab806e 0x343410e82f88387 0x24ac05a8207806e) (w 0x2a6c13f80270386 0x88401780790556 0x39a05ac03711ba 0x48c54c8889083e)) (q (w 0x1e415580370486 0x20444440e78442 0xb240c281231232 0x2d407382071256) (w 0x1e454d82ab04fe 0x88448b8821005e 0xbe013803711ba 0x246407f81cf1bf9))))) (q (q (q (q (w 0x1b1c5858277123a 0x23e454d824d00ba 0x6043648889012a 0xec44928123023a) (w 0x167419181ab1926 0x38ec1a4822105e2 0xb5c68680270602 0xdc46e82df05a2)) (q (w 0xd24495816b005e 0xb5c68683011c76 0x9c01b88dd05a2 0x1b241364095805e) (w 0x68c0c38178816b 0x181c3ed87250332 0x1af4493892d0c42 0x4041408283145a))) (q (q (w 0x249405a83491c82 0x222403c824d0b1a 0x4241d880e5076a 0xb2468b859d01c2) (w 0xa9c6b98027115e 0x88415580a3122e 0x237401780950136 0x1b2411d402f806e)) (q (w 0x9c04a858d005e 0x9e01b88dd0762 0xe001814f0335 0x21a2017ceef0765) (w 0x10041304095828a 0x38620f8274816b 0x30f2072c2fb1c75 0x1a073c3870242)))) (q (q (q (w 0x139c0034025804a 0x40668c800681ff 0xa9408f81190699 0x48640a8fa30776) (w 0x5ae41b808112d1 0x26da0bcc3050b1d 0x2a240034181860a 0x66e33f8006830b)) (q (w 0x1a0d5ca75000d 0x3441a841c38b42 0x48442240d18072 0x221c0e0831c839f) (w 0x20f444488a31032 0x20ac59289868383 0x81e48e898d0752 0x8ee0a7838706d9))) (q (q (w 0x1a121c30512d5 0xc04003424789da 0x9d6339800684c3 0x1a13bc669000d) (w 0x1984003427f8cde 0xa0e27480068503 0x1a152c4eb000d 0x2cbc00342b3860e)) (q (w 0xbc662280068593 0x1a180c4c7000d 0x87400343078d06 0x8a61148006843b) (w 0x1a18ec343000d 0x45400343438792 0x75e0eb8006822b 0x1a154c2a9000d))))))))) (q (q (q (q (q (q (q (q (w 0xdac003434d869e 0x14e0298006869f 0x2492003c0d1000d 0x247444488f915ba) (w 0xdae29586b881a3 0xdb616b82d10025 0x21a207ec0fd031d 0x946492891904a2)) (q (w 0xea610e87fd0639 0x4821d5c8090db9 0xeb66868121838a 0xeca1dac7b10b21) (w 0x20c3734287850e 0xeee1bf83c48773 0x21f21dec33715a5 0x24aa1e4c92b037e))) (q (q (w 0x964747427d84fa 0x25604a891c8797 0x51643e81451315 0x22f44558a110d19) (w 0x2b421e7c079115e 0x370a007c00f002a 0x4f21e8c1cf038a 0x16d40be43d79afe)) (q (w 0x71c457417d8806 0x58c43c43e58036 0x16cc0be4163921a 0xfc63cd8ad282fb) (w 0x3cac5d4832506a1 0x158a16cc2d905a6 0x5f41a983491c82 0x76c587892c82fb)))) (q (q (q (w 0x105640b88c0864b 0x260220bc0cd03f5 0x20b40e38c0d07e6 0x36bc25582af05be) (w 0x34342db85b50cae 0x82c104820511b2 0x21ca211c217120e 0x115412988ef17b2)) (q (w 0xd5c4ca856f1b06 0xe1c1f983b11302 0x82410288d91a1a 0x32c063895f0416) (w 0x12ac15782ef0996 0x16dc2da86571b5e 0x81410b89070766 0x108c011820b0412))) (q (q (w 0x4441d640c7860a 0x824105820510ba 0x165419b836a8223 0x203c3b78a41187a) (w 0x15bc0888b051022 0x1a544b883f31302 0x16d42dc856105d2 0x23641c380c71332)) (q (w 0x82c1028d0d060a 0xec44ca89070412 0x4462da85b3145e 0x3f0408c811f0829) (w 0x6fc0e3885d10e6 0x26540888023008a 0x241c18288d90762 0x16a420484070806))))) (q (q (q (q (w 0x814686893f1276 0x31c4cc82090416 0x2b42063c037042e 0x8fa088cced012e) (w 0x94c5738387060a 0x85c6bb8e3f110e 0x222440c81c70572 0x1a340118079006e)) (q (w 0x187c32541bf81d2 0x101405d8acc840b 0x147c53940bb818e 0x3a464684f10a0e) (w 0x2c539420987e6 0x82610480e9024e 0x27fc51e420b81fe 0x2d45008ab685d3))) (q (q (w 0x31c17440b5818e 0x27d418281c085d3 0x11a444d821705d2 0x82c05a8117006e) (w 0x149c07481250f82 0x12a205ac3e70412 0x82429380b5037e 0x25c4ff84a2837f)) (q (w 0x1f0410580b5037e 0xf9c10481250a4e 0x30fa05ac0c701d2 0xc141448a5b0576) (w 0x85c07f88ab156e 0x6b40cc871b0eca 0x25c62f88af107e 0x3a41f384a900f2)))) (q (q (q (w 0x31c08b8125006e 0x192c3108254837f 0x242437885c10e72 0x7060f18c3f120a) (w 0x26bc2d285c10409 0x12ac3264205847e 0x59c2d284a10c3e 0x8140d58b63142e)) (q (w 0x10c11582730382 0x2acc03583370626 0x280c73289dd0166 0x1d0c56482951606) (w 0x66438d87650e42 0xbe4153416780f2 0x2fc40f680f50186 0xdc07483e70152))) (q (q (w 0x3aec0bc40c3824a 0x1ac48e88f90762 0xdc25585dd02ce 0x2adc03c8117024a) (w 0x271c25080c7042e 0x26f20b3c023006e 0xb9c1c383370356 0x2dcc4868a331556)) (q (w 0x1e408b8167124e 0x2adc01b80230d3a 0x332a0b3c0c7042e 0x83c7be8ac917c6) (w 0x664559806b0e42 0x3841d885dd0956 0x45c10b822902ce 0x1a74291812500f2)))))) (q (q (q (q (q (w 0x6fc01b80c30046 0x31c1f38ab7016a 0xabc555406b81fe 0x30e78782a7066e) (w 0x4e2035c06b0951 0x207c7e180e1829e 0x119c10b81399056 0xa3a0b3c44f0036)) (q (w 0x10ac7be864f0d46 0xf9c07f840b1446 0x5e606381e50956 0x119445581a71179) (w 0xc8410b817908d2 0xc4c22784d90192 0x1c6c3b28ac914aa 0x1c8438580bd04f6))) (q (q (w 0xae4255807f065a 0x2f626c8167146e 0x1fc48e81a705ed 0x2f4457882108ce) (w 0x33b4227803709b2 0x2d425380f1006e 0x2f6035812501d2 0x67a070c0e113b1)) (q (w 0xc1407f831d0b06 0x1eb439281d916c6 0x10420b3c03719da 0x13642af814103be) (w 0x33b426c80e102ce 0xc141034167806e 0x261410b80ff1446 0x12ac01b811707ce)))) (q (q (q (w 0xc741af4179818e 0x3840b38b6315f6 0x31c26c803719da 0x1440788179042e) (w 0xab43fe84a715fa 0x119c234805d1536 0x3a409283e71972 0x113c08b80bd0046)) (q (w 0x2ca05ec0b500d6 0x2fc40f688af0186 0x33b405e807900ae 0x2d401b80e907ce) (w 0x7a059c06b024a 0x1fd432e80ff08fa 0x317c55582af0576 0x31c1f380790936))) (q (q (w 0x129c07f89fe803f 0x7c06380bd87ce 0x7fc41f8365035a 0x3a41f380f5115e) (w 0x45c09280b5006e 0x7e19b80b300d6 0x1ae48e80e111f1 0x2ce05980970179)) (q (w 0x2ca00fc0c7003e 0x49400f8f0f018e 0x283200fc0e907ce 0x7c07481270016) (w 0x44c046830a8167 0x2e42059c0e90166 0x2f627884050202 0x3c459e82830815))))) (q (q (q (q (w 0x31c01583e7047a 0x17640f8802b017a 0x2fc400f80e90166 0x119c08884a88057) (w 0x622059c009006e 0x44467680651662 0xdc50281a30012 0x14402d8188817b)) (q (w 0x13c428480bc8187 0xc3a059c0b31a3a 0x2bf433583310d72 0x244008a9b055a) (w 0x13c42838401191a 0x15c02e80e9003e 0x94c5aa40578056 0x24744c2890310e2))) (q (q (w 0x1c745298a850abe 0x1aa05ec1d90282 0x74c1bf8139146e 0x8c05e80c3031e) (w 0x11a4028805b00ae 0x2cc01b84d9089e 0x142468e80b5007e 0x7c015821709e2)) (q (w 0x4711405781d2 0x324189822b049e 0x28dc15c8a550642 0x23e448589f9103e) (w 0x8dc48189051152 0x247202dcc8b0046 0x94c06486950006 0x602001c02300fe)))) (q (q (q (w 0x8c001892519a6 0xe38d87651916 0x94c0a7811506dd 0x294c00188311056) (w 0x8dc01b8fc30e3a 0xdc02d8c8b0046 0xe1d889f902e6 0xc147ba83550175)) (q (w 0x8c0048693053e 0x76438e8a531916 0x15c27880030762 0xfc0598217046e) (w 0x2d401580e9003e 0xfcc015805713f2 0x260e987968007 0x3b7a00fc217046d))) (q (q (w 0x262c4d28bd3060a 0x5ec28384d90a3e 0x85c28380370a3e 0x13c400f8c8d0d26) (w 0xcc09380b507e6 0xe001852701d2 0xae19281db11f1 0x165a019c9db1255)) (q (w 0xc1445140579e3a 0x2634070891280b7 0xc091801e80d7 0xf2c1108142803f) (w 0x2ce0588a6f0556 0x200205ac3f309e1 0x2d42008405025a 0x85c10681a10166))))))) (q (q (q (q (q (q (w 0xf9c0588cb90126 0xc091811f01d2 0x2f6194876c8177 0x399437c8163130d) (w 0x23e44bb892c8187 0x2f2064c925124e 0x32443440bd87a2 0xc1401580bd0186)) (q (w 0x8c00f84d90506 0x27fc09182170956 0xdc40b83d107ce 0x31c05d8003021e) (w 0x2b3405a40bd8762 0xc09180e9017a 0x1a542ea87e2817b 0x14cc0e282db0bb6))) (q (q (w 0x1c8c5ad82c30fea 0x48c08f80e917e2 0x2ec011801f0006 0x2f625580bd0187) (w 0x3262cc8a670a41 0x211c42880451089 0x14cc42987991fa2 0xeec03a40e18df2)) (q (w 0x348c5c4818f0d3a 0x29843b787b10b2a 0xc1407085210f42 0x68402885090346) (w 0x129420684f11a3a 0x136425381b7161a 0x8c00f810f006e 0x3a40918217014e)))) (q (q (q (w 0x2ec00180bd11ca 0x34c0e5807680eb 0x129c2528029019e 0x30c260801b0142) (w 0x7f407a87f50516 0xf9c05d80bd00ea 0x47c087803701d2 0xcdc19a40758006)) (q (w 0x34c0e582f480ef 0x4bc157801b02ee 0x16541e387e115a6 0x29843b787130f62) (w 0xa424f85210f42 0x3d408784d9081a 0x7c299880d0046 0xf9c6578077038a))) (q (q (w 0x2fc439181230586 0xa60748003023e 0x7c01485d90119 0xc08f8bf116b6) (w 0xfc4290402981d2 0x1284050840d0036 0x8c26c8029094a 0x71400f8533101a)) (q (w 0xb0c1f38caf00ee 0x47c5f887230246 0x6a014c0e90006 0x12ac2658599005a) (w 0x14cc0e280770052 0x1c8c1618caf0046 0x3a41f3880d17e2 0x7c0018123023e))))) (q (q (q (q (w 0x2ea418f402980ea 0x140c2838d5f0a66 0xf9c2558a230b32 0x3142016c0c7038e) (w 0xf4c6af87990b16 0x100429080bf1fa2 0x129c278840d060a 0x2984520802d036e)) (q (w 0x29c26c87650eda 0x34da016c1c7042e 0x34740d080510a12 0x6dc58684a509e2) (w 0x30fc5314077814e 0xcdc18281dd02a2 0x288c2618503018e 0xf1c1e2837f00ee))) (q (q (w 0x2dc0e382b9005a 0x31c10b803707ce 0x5645d4882e805b 0x288c28185070d2a) (w 0x1de06383e70996 0x16546918b891e39 0x356c2908a610f62 0x141c0d183d31752)) (q (w 0x68420683050802 0x2c342538bd109e2 0x3a426c8077036e 0x1d400f8123021e) (w 0x1de0018029014e 0x119c3fe831d061d 0x357a050c4a91532 0x103454b80c91752)))) (q (q (q (w 0x200425586550142 0x2d420085030a0e 0x16ac06080b3027a 0x71c01680230126) (w 0x7c08f810f09b2 0xa410b80a700ea 0x1dc07480030246 0x380c1be402d818e)) (q (w 0x113c233891d060a 0x32203ac03709b2 0x28625484ab081a 0x21142998075094a) (w 0x1dc05b802d05da 0xdc26c8029014e 0xe00f8003021e 0x7e58487b91d19))) (q (q (w 0x7a014c1c90721 0xc294401f8982 0xec43fe8274805b 0x1de2fb8a3080eb) (w 0x1512059c0c70815 0x31c4fb40b5818e 0x2f60638be08177 0x4a00bc0c7002d)) (q (w 0x31c0064013818e 0x30e0638b80801b 0x30da064c0c7185d 0x31c43540cf818e) (w 0x3860638a2281a7 0x1fca074c0c71a0d 0x31c6a740f1818e 0x406063813c81eb)))))) (q (q (q (q (q (w 0x27fa088c0c71ec9 0x31c1fd4115818e 0x4b606381bc824f 0x14a09cc0c706a1) (w 0x31c0034053818e 0x4f6063836c800f 0xb620a1c0c707ad 0x3e40c340c7818e)) (q (w 0x59e0018bc282c7 0x5e656581778192 0xb720c0c3b11289 0x3720c3c3df07ba) (w 0x222a06ec3df07ba 0x25520c4c915036a 0xf745a5819f860a 0x2e6a0d0c94507c2))) (q (q (w 0x12ac17680dd0ade 0xd5409c800714fe 0x614795816f12aa 0xf642f5821d0592) (w 0x6161f98937006e 0x47454d8d331115 0x93446f81b5038e 0x1f5c188869f1266)) (q (w 0xf841ee856f0d26 0xe1c1f9893707be 0xc144aa8037122a 0x85c47d83b1128a) (w 0x6ae0c28951125e 0x24cc0c2869312a1 0x1f5a0c2c1ab02ce 0xf7c1f083dd0ade)))) (q (q (q (w 0x25141f9893712aa 0x251446f82530762 0x6ae10b88fb0762 0xf043b28a4d01b9) (w 0x14c5de8337055e 0x23ec1c381ab0442 0x255401b8915042e 0x6ae1d883f3126e)) (q (w 0x3742b78a4d0769 0x24dc4aa81ab0956 0xc140c2852b07e6 0x250434a8932830b) (w 0x1a444a041ab830a 0x39e13580e6835b 0x85c08b88fb0242 0x1ec440381ad12a2))) (q (q (w 0x15bc3d68a4d0ede 0x2454182895501ba 0x6141f98937006e 0x14cc5b340dd8356) (w 0xf741ed84b10242 0x3744a48037122a 0x6240d34121908e 0x2ae408c80791116)) (q (w 0xdc1ef83dd0ec6 0x85c47d83f3126e 0x96400941858016 0xc740c280a91536) (w 0x61611083f3173e 0x9dc290814306d5 0x1f5471d879d04c2 0x93412c860b1c82))))) (q (q (q (q (w 0xf741ed80a91536 0x1a544a083df07c2 0x69c0d888228287 0x46403c80a31116) (w 0x6140a187631572 0xf7411083b1128a 0x24dc01b891507be 0x2c10b88fb07e6)) (q (w 0x50e49986951282 0x143258621033d 0x204c3a387e5052e 0xf74129860b0fb6) (w 0xfbc1f583ed07c2 0x245415d821711f6 0x60406e8949006e 0x254434a814311be))) (q (q (w 0x48c49789330d26 0x3740d08948800b 0x61c3d489fd0762 0x85c47d80051116) (w 0x2722002c3f3126e 0xf6c0c387a90f1a 0x23ec1f9893707ba 0x3744a48005042e)) (q (w 0x24cc087812081bb 0x37444580050246 0xf1c20e8198800b 0x65a06ec76f0e4a) (w 0x37f2043c087029a 0x1e344fe831b0b86 0x24b2090c4550f52 0x53c090830516be)))) (q (q (q (w 0x115412989231112 0x47c40b88ae8243 0x1a5409182368287 0x50a0c2c9230303) (w 0xd9c0c241438232 0x3d432e41218242 0x94c1288b1a830f 0xf0a0c4c48f0bfe)) (q (w 0x65a0cfc195139e 0x132c21041a193ca 0x6b60cd85508357 0x54a007c019001d) (w 0x53c5a0415393ea 0x66477b81948363 0xb4c53541b7800a 0x6fe7f58972837b))) (q (q (w 0x7063c883970b31 0x26f20e3c5330b31 0x1c6c3d8830512de 0x76620f88da8393) (w 0xc320edc2fd124d 0x1bfc1e283c3045e 0x72c74341dd8ede 0x15bc5228c3c8397)) (q (w 0x7f610b829283db 0x8b20ffc1b51e81 0x216408e86f90392 0xdc49381b50212) (w 0x46444e83f3130e 0x81600286f28393 0x1dea103c0050de9 0x145384209800a)))))))) (q (q (q (q (q (q (w 0x836002877c8417 0x1ba2114c0050e59 0x1418c422d800a 0x8f600287f0845f) (w 0x31d211fc0051845 0x14109424f800a 0x7d600281f48427 0x39fa128c0050c5d)) (q (w 0x14022426b800a 0x9ce0028ed0808b 0x18c213bc0051d35 0x143d5427b800a) (w 0x9a600282688507 0x1fd2002c00504b5 0xd9c11b425b8152 0x5060c981408513))) (q (q (w 0x2d1a0a1c0370285 0x74144428b806e 0x5b601b816c803b 0x243448981b91215) (w 0xb54492428991f2 0x69a147c89b1062 0x91c0b441a789b2 0x406c466416989b2)) (q (w 0x2ae4011424782e2 0xae404182988587 0x576110815c8533 0x23641698331054d) (w 0x1a444e1834906a6 0x47452d42d5935e 0xd4c46c82d504b2 0x270c34a897d024a)))) (q (q (q (w 0x134216ac9af0d22 0x18fc0b48a6b1b0e 0xf2c0788079069e 0x19c2ee8c891602) (w 0x4c060825905a6 0xb5408e8f0f0b56 0x85c09281170752 0x1a544be895707e6)) (q (w 0x26bc34889c3006e 0xa6c2e3849480cf 0x1fbc3f287471502 0x16fc4d3829a81e3) (w 0x3c6078864f0b82 0x188c2f482090f99 0x5a6327864d046a 0x5960b281570055))) (q (q (w 0x3e609e80f91449 0x5861c581610db9 0x1c3c38d81fd0329 0x2272104c555035e) (w 0x3d4a0fec55503fa 0x9e4118856d0ad6 0x1d943d883c70b2a 0x67c21a871b062e)) (q (w 0x4bc0fe8b69032a 0x22740d782090262 0x4be01b89270a7e 0x2032098cb1f1249) (w 0xf8c05d40318062 0x6d444340bb87f2 0x6d449641af91f2 0x188478a41fd9146))))) (q (q (q (q (w 0x15bc5248a0e8413 0xc4c21b80548463 0x1ec41e283c704ce 0xbac12b40558eca) (w 0x95e54c8022846b 0x9e648e814f11f1 0x33b214dc2bb0045 0x3552167c2d1059e)) (q (w 0xdc67642d187e6 0xab4120811085a7 0x62449241118556 0x48c01b85928483) (w 0x2607d800885ab 0x3fc16cc19b00e9 0xb76051802281ff 0x25ba173c3830789))) (q (q (w 0x12ac5b442e98696 0x64c7a0800085d7 0xb242858ec085df 0x1c60388a7f1dde) (w 0x3c8a17ac19d0045 0x345a17bc9851eae 0xd542c6400d801a 0xbf615881dc85f3)) (q (w 0xc2e48e8de51231 0x5ae03c8c9502d5 0xc3e6b9826d054d 0x92c40f82df0136) (w 0x88402983b11216 0x26e0a7901b11fa 0x207c06a80791929 0x15bc1d8811b1216)))) (q (q (q (w 0x352188c9130442 0x123c4da8edf02d6 0xabc092830e82d7 0x23820d0c3370342) (w 0x20464a88311e3a 0x1a4c11b81a100f2 0x14c1d88aa702d6 0x26c1888221004e)) (q (w 0x74204dc295060a 0x406c48889a5022e 0x242a0b5c48f029e 0x3d5c59a41a19e36) (w 0x68427a8925136a 0x1c7454283b1027e 0x23c182816b032e 0x16ec0c9809b0046))) (q (q (w 0x1a4c0bd409b891e 0x64c04d82d50376 0x5ae04581988137 0x9ac0b5824f033d) (w 0x1db438d8a4116e2 0x14c19b83c30eca 0xe1c4c5897f1176 0xfd20b5c98d1206)) (q (w 0xcec0bdc7650e36 0x7743de8b711ea2 0x94c57382b50562 0x8c04783b1130a) (w 0x1a7c2ba857902d6 0x123c182898d070e 0x24744c5890312fe 0x26e0c9809b04e2)))))) (q (q (q (q (w 0x89411d833701c9 0x3964ec871d14a6 0x3de57584cb01ed 0x25a44b5818b0d3d) (w 0x24640b5c96b070e 0x686182809b11fe 0x746054839d1535 0x22aa112c0cd1156)) (q (w 0x8ee26581ab147a 0x207c17087bd12dd 0x14ac11280230476 0x244c0b3841f023a) (w 0x269418281a10762 0x4a40e881f0844b 0x69c5dc4129819a 0xffc202844f00f2))) (q (q (w 0x107c46a8a5f094e 0x53c0e8c2eb034f 0x6841d881670a56 0x1a4c4da41a1844a) (w 0x93e0ff8a628477 0x8dc1278f411259 0x68618282250342 0x4a620f811d0251)) (q (w 0x8964ad83b11fda 0x22f457381ab0431 0x8c253829f00f2 0x16647d3882a8357) (w 0x14ac0d584ab0996 0x64c0b3841f023a 0x94c7f68023123a 0xec44c282250046)))) (q (q (w 0x256c182898d070e 0x68448e89030136 0x24aa0d0c1b50137 0x6ec0d081ab8d26) (w 0x2d6204dc09b05aa 0x1c6c4ec41a180f2 0x2b605683c68433 0x64c42c8341025d)) (q (w 0x45c04d89bb130e 0x1ef2097c09b1fee 0x54418480dd81ba 0xf40118221022e) (w 0x23fc48889a50962 0x44b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,1728719),(2,123323420671525002253295648),(3,9187564043225643221160),(4,66498779098929819039178891),(5,16711803015),(6,571996610354788217590283305126),(7,107215269904417),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(14,76170813119897921514856480),(15,37783101309053011197427729),(16,1085494515131949201),(17,1425454),(18,121510666363086),(19,15502671918),(20,788217356501590155),(21,1135012671697158205),(22,118761685901510),(23,623997044324473749823011897524),(24,7637740268270436630666),(25,86447346669396830295670904),(26,3689749680743579713554),(27,193),(28,1121528813870252205),(29,136904701403248),(30,4464621016580431929376),(31,117658348617867),(32,126458199785502),(34,309519165923802809473635311648),(35,932341340871843987),(36,827043686533867342118183862342),(38,4462669911486872350414054800654482),(41,132506654802095),(42,560805281397815644977146876414283504435232),(43,106394770266964405961097232),(45,10604216350),(47,936862535705043083),(48,1105953),(49,50180425894265383641185104880162127906),(51,9298244509318107226236),(52,716157557265408028),(53,623987673119747942697870295071),(55,72845898136035275971076235),(56,616566985868020713807557140625),(58,134155855347890),(59,9187564034427402395801),(61,3394556734617197617166),(62,3394556734618204373009),(67,10551947481160811274251),(70,1035908187906162775),(72,16107044970),(73,129206509232287),(74,8043645193032022056987),(76,132503030833198),(77,74962293187201910412099615),(80,517521505785578177277721198624),(86,27505460738705563528200223),(89,116561924391106),(90,977399330331181209),(92,1445698913242963985),(93,1117024664487215299),(94,76171514199766513923891408),(95,106394770266968804477763616),(96,1085463729074856075),(97,623997044324487271618218393794),(98,76170813119897923394715680),(99,9187564043225642967215),(100,1121515618656944322),(102,1053956124741853319),(103,1121515617918664857),(104,6369256037378551627566080588136495),(105,98968060395688),(106,264946977058585738679398121486),(108,13893132430),(110,106694160689050099040649247),(112,1085484072456282306),(113,544757697290793403921059741836),(114,571981193266549708761354993695),(115,63145470000320874737934851022581620768),(116,810744701695393960),(117,932350685646159905),(118,13577366650333239451665),(119,27808651527870649867649038),(120,34155954793723862473629710),(121,581901641568037320047706972294),(122,1085484072456175761),(123,1085481322737418398),(124,3813531289156718643737033710862475),(126,66498779238556251163148428),(127,1121522765482598578),(128,810744151738220686),(130,8634058125027579117706),(133,4169432583403485921312),(136,833264898855452814),(138,954878033860771985),(141,414374598507970577),(144,569510450458629531428922548271),(147,8633913994994620162220),(148,70730683825120790692970671),(149,176486448037920),(150,8892375600152152965314),(151,614088082995276570712722645023),(152,8633941019883402027051),(153,5111711971772808855189187672096916),(154,106692315775975040398090319),(156,9187564043223227007144),(158,810745251450986635),(159,41875428490876228158385511651791462432),(160,981886983817388059),(161,87421711687744),(162,9150566931048664883227),(168,9150422813657874776121),(169,5111761497232619485844655166455838),(170,1121528812863619241),(172,136353804320784),(174,1121528813870031023),(175,136905372786883),(176,114859537981668596111482906),(177,56826191963904516446953612),(178,9298023791699646570557),(179,127008090284239),(180,500915584819735427168524935864474682204208),(181,623996741244355966103909261344),(182,74962256293681324312576134),(183,136905372663977),(184,9298212975317508284491),(186,14497112150),(187,9187518998432672481474),(188,9187564043225576104130),(189,97024340732333909608759327),(190,9187518997882849403052),(191,136354878455872),(192,12483551335),(193,27808651518886542639063071),(194,1035933479895031872),(195,8892393609601316421777),(196,475416127140564098874016751663),(197,1135026966689980494),(205,16712114389),(206,1121528812326477993),(207,2398346976348357255194),(208,5276165165830753214490),(210,75264524642109967228846280),(211,337598992590224089833051922776634249445407),(212,1855545174051389472),(213,136352327458880),(214,9187582049927437025432),(215,864793393640194081),(216,3357577669831192477727),(217,8560329705974331482318),(219,122414291183444772698456095),(220,309519165923766780676683456544),(221,14362001441),(222,75264524556531677361725613),(223,1035945572240769113),(224,130576975418064995740811278),(225,15772475619),(227,1585314902959194137),(228,131951261253658),(229,788217356501598353),(230,10588913037351588585514),(231,105563317084184),(232,2765610947299115743912054840273148214665011226),(234,896306371543924372040243961903),(235,12885663808),(236,74962256293718162717466831),(237,1080969474289303585),(238,1072086299564976661790439325728),(243,126458200014906),(244,23757373539),(245,873790146729820294),(246,37782289530702285125386272),(247,873796743799586950),(248,124804368777350),(249,13577312604387052888081),(250,2170470387006001396708172106162210),(252,14905419600110310195234),(253,15436136569),(254,1135012669817847841),(255,4612095893826596986911),(257,1080969475833340048),(258,1823976541990764550),(259,1841990940500246534),(260,37783101309060160976183328),(261,1747451636638908488),(262,1837523629186318408),(265,255045873156951779398740230154),(266,1324083581899038726),(267,187),(268,1860036677842763807),(269,1058442131310518414),(270,136905372786869),(273,8892168412026620747834),(274,5030609572270306518717240078237727),(275,37782916774043986778521632),(276,1769969634775760968),(278,1751918947952836614),(279,7707625170669215641738023019315272),(280,37782289530698984778358798),(281,37782879876059936313434141),(282,1085494517749325969),(283,14362820694),(284,1080977173152145472),(285,136355146186839),(286,4427745545031283966004),(287,55497419007053436558229603100800909382),(288,579413972580693492851651600431),(289,13825441870),(290,1080966170586767418),(291,41875428490870181241535359303859560462),(292,594282250333222840224126910603),(293,4612167953620597465105),(296,33853944816845430664527916),(298,10994736881380184383498),(299,127558852591662),(301,72543186917134474973069424),(302,136904768463029),(303,14428651544),(304,1482931),(305,37782916774041237999403034),(306,9150296712869919252510),(307,1585329197147611168),(308,1837523629521952844),(310,614088988804170544002985181318),(312,981890282486972449),(313,14942074387581001416719),(314,134155586912434),(315,14351832620417824284678),(316,8043645209524696244251),(317,37480722275694266527842348),(318,1116998270368808993),(319,1859763),(320,2007267),(321,1837523629521862681),(322,1080983771161509969),(323,9298023808194401697969),(324,41875550224943700084874300167228350496),(325,9150458846308620910726),(326,1121528813870227632),(327,4746559263987459479714847820873754),(329,8855419042361449373723),(332,11142189240628413808657),(333,95665095450673),(334,747778050492341194612722188326),(335,7674777888649368551563),(336,792339660444858289422978187312),(337,11142342363015744405542),(338,14295916691),(340,74962034860694294258737184),(345,1466515),(353,8633913987295756763182),(356,1121528813870317781),(358,2271877479334687806636249575604240),(359,797233352923136033),(360,138549069062174),(361,10604380193),(362,1761313),(364,1121522765348356274),(365,34155991723241357808361504),(366,113809185431598),(368,1950084479322415121),(369,109412398870107956041179215),(371,11806208973588706730016),(372,37782289566731082144350240),(373,941300702779793434),(374,105563317993505),(375,7084112724291506929695),(376,16711876789),(377,10268786718),(378,1121528812326428718),(379,623992510003536959886460190751),(380,1121523312620855449),(382,8782530966036288813390028071059488),(383,34156139256653304165687328),(384,16174932169),(385,34155401386890355515187232),(386,253),(387,124259109847221),(389,5801308950768269715189291750260767),(390,777456570030584210928213245992),(398,136904366047413),(403,2974049),(415,31905285437549639969314025406152704140),(417,9187528011679979479218),(418,41210814413745933865844880046157168666),(422,1121528813870309552),(423,1121522765482598606),(428,37783211917445566571085856),(430,6125797787819870336855373083172906),(432,571993285735001815661434486886),(436,111225787599529898595065903),(441,2914918868504595922975),(442,792357796324364807038459904032),(443,7084261377167494004769),(444,41875550224943698609341980535320600608),(445,579424551788798115483334361226),(454,4169432585602509176864),(458,72844237739893265418879118),(460,75264524642109967228846253),(461,264946674421302465400494309390),(463,4746653365566915461945483857084550),(464,4746653365566915461932288912212102),(465,13960241230),(466,309512515614152190862112849946),(467,70126220897290829178462353),(468,1121528814071660725),(469,1878069771338743868),(471,14508844018487257410519054),(472,235),(475,264949999373044711506191835150),(476,264946674421302480245042307089),(478,11806749408842458857489),(479,7707909931336695836263705259753531),(484,1116998271174115361),(485,932341891634405515),(486,136355549855878),(487,47524322927169550086929464543115559046),(488,105563586494497),(489,8486466158589753491595),(490,1035945575932190859),(498,7084207329024163233825),(505,219),(506,86446239810705904330080287),(507,16712114357),(510,57491484122092335728539755907505143818),(523,8634112168222302527609),(540,117112015798416),(544,1121528813870252208),(547,309519165333322333386386317326),(556,262473514573395310948597170186),(558,5801308950768048777645503533146144),(580,8634058098081557733406),(617,1585329197416046624),(624,932333094467510411),(625,128658297241706),(632,981902380739747986),(634,264949999373134790096815652895),(639,127008761045097),(642,96768432914478),(648,792726998207307791),(669,16644882591),(679,136904701452441),(686,75264524642109967430238414),(704,96768164479022),(706,138553297944732),(707,1585329197147226129),(710,127005942481071),(711,9298212957725321977899),(725,132502896582795),(750,105563720712225),(753,27808651491857247890653213),(754,7084337941660231131169),(777,8671005660219421614219),(800,131956832125040),(818,126458199769116),(824,1504245711217238030),(829,540496282352246802),(838,932341339932188702),(843,224308425965654),(845,1288072926284996625),(846,1080969473349263407),(847,4612231004564197179424),(851,1053947876525031457),(852,124523824041323385426673696),(883,264946674421302480245042307086),(885,8486466158039661658246),(891,15089887040847405711394),(894,3514655),(895,3547451),(909,3383583),(914,3547423),(920,788217906391629963),(925,3219755),(927,19647258394225192691089440),(929,3481903),(931,3547439),(933,8671005660219421368459),(938,3383611),(951,3547457),(954,215512332943446),(963,3219787),(964,34156139369251542462447686),(965,264946977058590268120166260767),(966,3481935),(972,963872585039945786),(991,3219811),(992,711649014735487006),(995,3383655),(1001,3416427),(1009,1035908187906162790),(1018,1080944184179867760),(1021,1053922586415644778),(1022,15705358563),(1026,396360199998488593),(1028,3416445),(1033,3383659),(1035,87421711687819),(1061,176477522493472),(1072,309512515282083774287235506190),(1073,9298244509318241714379),(1083,138553901154425),(1109,837749804301860922),(1111,864771402066083904),(1112,96722588838692842268753952),(1114,37783101236988820827930655),(1118,981864992377716826),(1119,34156139261156903793066016),(1124,24181431311140196295327758),(1133,9150666051479267909830),(1136,32342160285471893740584991),(1137,1121523315305160857),(1140,136905574113449),(1143,27808651491857247890653210),(1207,1585335794418778144),(1213,8633913992795529773222),(1234,136353804664890),(1254,113813011112078),(1256,1117019161626460249),(1257,3357703773920434716701),(1260,1288079525166710815),(1268,3383599),(1269,1585315452715278367),(1271,194065950040078),(1281,11806425149669892284448),(1282,105563720744993),(1286,16644882646),(1299,9298244509318241714380),(1301,19647258443765338347929626),(1302,1121528814205984944),(1306,3121505),(1308,932341340871843994),(1311,927847086958428193),(1312,3514721),(1318,3383643),(1319,1035933478015516705),(1321,3416379),(1323,414375148330934298),(1324,3394561233270834855965),(1325,1134987379708313724),(1329,138555109851260),(1333,75264524556531677361733805),(1337,136353804435486),(1339,2892079),(1340,3394597262067920928800),(1341,7084265876919165763648),(1343,9187564032778806075537),(1344,3383631),(1346,3416411),(1350,24181431293125797785845777),(1357,127005338452110),(1363,15503745190),(1364,12885770304),(1369,1771099121151472033806),(1372,8633913992245169733770),(1380,3481969),(1382,131955691233424),(1384,7084261373319203307553),(1385,11806208971939372072977),(1386,34156139382775536758947882),(1387,7084382987553988771984),(1388,37783211921949166198521888),(1389,4462655056206179551408873255616652),(1394,11142315338119445266446),(1395,19647258394225192691040270),(1403,114363102224523),(1409,1080943079768596527),(1410,14020088508102268911676),(1411,12885639232),(1414,114363102093451),(1421,12885917760),(1428,113812541137055),(1433,1657386792527913033),(1434,4612231004564197171232),(1435,4612231004014441357344),(1439,1292566082363932698),(1440,2213875024315052974106),(1441,4169450597799847788561),(1452,3246987262537337356302),(1455,1558314196654440474),(1456,1715921489766907935),(1457,136354878406714),(1460,396360749821452314),(1461,1657386792527921231),(1464,1585333594590093344),(1470,9298244509318174605513),(1474,37782916774043986778587161),(1476,932332544577454225),(1492,1121530463808970968),(1502,72846414644858892733243558),(1503,1121530461929537689),(1506,1121528814205984976),(1510,12765561280206010277919),(1511,616566985867709920896671514656),(1513,3394610782212584636447),(1519,1558295504352665629),(1531,37782289566731082144284704),(1534,13577366650333239771216),(1542,37782289530702285125320736),(1543,1441253589946695712),(1556,4612172451171568713757),(1561,1585335794150318160),(1566,11806479192865622130720),(1567,11806479192865622065184),(1569,100953275899650754803785802),(1576,616566985867709920896671506464),(1577,11585037196439035723823),(1582,9298244509318174679241),(1585,309519165923712737481087778833),(1588,123616834470152191827386402),(1590,114363102478351),(1595,114859759342597481028821024),(1596,117269494144196338226946082),(1597,37781330205425513064038426),(1599,11806208973589042167833),(1603,37782289530702285125312529),(1609,12685058214),(1617,94905289007702009469853725),(1625,8633913992245169840270),(1628,7158124910807975280774),(1634,8855432564711244300430),(1636,1085481873164558512),(1641,96718677547955175890878481),(1644,1121528813870399654),(1654,105563720646689),(1657,1585335794216992797),(1659,7600923336362504347663),(1668,837768498281513018),(1672,9298244509318241452204),(1674,72844938756707060769087634),(1675,8523413693231168536710),(1680,131955220938833),(1681,138553096110173),(1684,1117012564556595289),(1698,8892141388779454971934),(1706,1135026963468754974),(1707,1121523315976298665),(1708,8043694749126906568850),(1709,136349643120727),(1711,136353804386393),(1718,1053925882802675799),(1721,96768768655499),(1735,119311374590104),(1743,1135020365459718225),(1752,15705333939),(1753,37783101309053563033845792),(1757,4746653365566915461945481910894726),(1772,7158165459148681134218),(1777,128658095644851),(1778,86441553765684210439553055),(1791,15237492543926395592746),(1792,9298244509318241714317),(1801,124806650757288),(1821,127005942497455),(1824,136904432885932),(1831,927840490828922958),(1842,11806425149670160719904),(1856,13578388967448719728672),(1870,1121530463808970936),(1873,7708172341677700124820318760296474),(1874,30226429398166052790698002),(1883,37782289566727782803955729),(1885,4612095889977903415327),(1907,238046415151118),(1919,1121528812259319953),(1923,96218610016398),(1926,23878683284360327426474001),(1928,7600923328665922953231),(1932,4169432585602442068000),(1934,1135026962529230864),(1937,3394610784961363705887),(1938,37782289526198685497942033),(1941,1121528813870317752),(1951,264946673867810079443064709137),(1952,4612095893826194112543),(1954,9150639005139001606187),(1958,136354878177310),(1960,539769061058762446553242501160),(1961,594245071879327059109264850984),(1962,9298244509318241558704),(1963,1135035763588415581),(1973,9150639005135377129515),(1982,8855491099955487432747),(1987,7600896314764337471503),(1994,136353804828750),(2005,981883686357368922),(2016,810742502202146832),(2024,1135024764043100249),(2035,126458468679770),(2036,138553901891708),(2038,136354073329754),(2040,136353804419100),(2043,136355549724784),(2061,9298140900131283918875),(2083,66497856833785376934101131),(2088,4462595625713938082924102200590367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404124 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15625880550c9d 0x15463482690d2d 0x1d9445883830702 0x1c8438d856d1592) (w 0x16ec4ec8a5716d2 0x25a4127c4b1029e 0x9ae4cf88d312a6 0xa9c6b985ff04d9)) (q (w 0x2dac110858d04f6 0xabc1608175024a 0x15ac29586a10046 0x2dc401e8ebb0d52) (w 0x8dc25884d304ce 0x1ec43908ac90d26 0x89413589d90e36 0x22c41c38242824b))) (q (q (w 0x49410c89310eca 0x3741334125844a 0x262c4278d290682 0xf40118221022e) (w 0x256c4c58fed050a 0x376097809b024a 0x14ac46d81c303a1 0xa4c7fb8167083e)) (q (w 0x2744554125921a 0x1304253829f103e 0x4a4011803d0956 0x107c08e88db0386) (w 0x4be48889a502ce 0x59a0e8c3051385 0x14bc0b441d983b2 0xb2c2608587015a)))) (q (q (q (w 0x1ec43908ac90b76 0x2b6791856b0e36 0x16402780f9007d 0x28c54d82ab1572) (w 0x4a411b80ad106e 0x26d44cf81930442 0x22c41c2887d06fe 0x2b64a9871b0eca)) (q (w 0xaec07cc0631405 0xe0405680231e8a 0x1d0c3b288b10706 0x267c2dd87210e36) (w 0xb6a056c95311a6 0xca0b4c4bd0bce 0x374092812f015a 0xce1d881930136))) (q (q (w 0x69c01184ab0079 0xcc34982370252 0x64c092812f0762 0x22f2019c0dd0136) (w 0xa7c253882b013a 0x8c01e84ab0982 0x47446d81c30252 0x261c7f68167083e)) (q (w 0x26c0c980331316 0x2bc12d403381ba 0x9c27a8aa8807b 0x246447c891d0b76) (w 0xbac253409d8066 0x70c49283b700f2 0x59c20f81d90a56 0x8da056c0270b76))))) (q (q (q (q (w 0x9e448e80ad0d26 0x26c019892b11f2 0x324c0b14033813a 0x4f402c8065007e) (w 0x8841558ab91536 0x26e0da803280b3 0x6aa02cc0a300b1 0xcc16a81bb0136)) (q (w 0x12b42bc85968067 0x1bdc14180048137 0x152002c09b0672 0x1563b282e70fca) (w 0x2ae204ec4ab0341 0xca051ca9b00ba 0xa8c465403387e6 0xe142f140ad83c6))) (q (q (w 0x105c01140af8ae2 0x744182887681bb 0x33401141258066 0x4be0198b62819b) (w 0x260a0b1c1930551 0x4bc0b18691166e 0x28341d881250066 0x1b62092c3f30066)) (q (w 0x5fa097c5b10b5e 0x2832092c033024a 0xce09282d50066 0x25ac41c901b1009) (w 0x3cac0638ad6824b 0x6cc1cc855d0882 0xac53c41638bd6 0x23c123417f9a46)))) (q (q (q (w 0x55400341a192d6 0x348c01583aa800f 0xc8c15081910ece 0xfdc12e86b5066e) (w 0xbc071817e82ab 0x380405e81df02aa 0x2f1430f8441055e 0xc141d88a27080a)) (q (w 0x2f6003852b0bd6 0x5561fb835b0d69 0xd8c74e82810349 0x2f42a581550272) (w 0x2df4003852b024a 0xec42f581930072 0x15a003c033060a 0x1c6c520845d0d36))) (q (q (w 0xf1c01187650eda 0x64c1a682af018e 0x6ca02bcf2b066e 0x17ac5d480570502) (w 0xcc00384ab060a 0x23fc125890a80af 0xabc61f881f1206 0x2cc3de828d0ede)) (q (w 0x14ac62e812513d6 0x1c255843900ae 0xcc1d8815f060a 0x8d410e8138800f) (w 0x15e00380330072 0x2f3a05ec2e502f9 0x4144063cd230056 0xe9c1488023027e)))))) (q (q (q (q (q (w 0x2f45168d111eaa 0x143c35a852b060a 0x66c16485430a16 0x15c25580f5099e) (w 0x17ac0af83b1000e 0x1e2dd80330326 0x24202bc24511fd 0x26f4072802309ea)) (q (w 0x258a048c5bb12ca 0x39401180450762 0x244258895d12d6 0x8a05ec28500ae) (w 0xd740e18f1909fe 0xe4c12a890b18d2 0x22c404382e318ee 0x1d1c39288131012))) (q (q (w 0x1ec43d981e90ede 0x165c3df873b0f7a 0x15bc00087750d2e 0x22a448988ff121a) (w 0x1a640c988fd120a 0x3032043c5bb0066 0x93a072c0e50536 0x25ac4d188d712ae)) (q (w 0x1a64043809101ca 0x2ff402440878066 0x1e1c114842d086e 0x82c13b81948093) (w 0x1dd40e0852f0116 0x165c04d85750092 0x2a045648a4113d6 0x1dac3b6876f0e36)))) (q (q (q (w 0x261c1c388b10eca 0x22ec4bf895b131a 0x2f404389031272 0x1c18285bb0d32) (w 0x28d41df40078066 0xbc468440498b2e 0x29fc074408782de 0x31dc63c4091833a)) (q (w 0x20243b28ab3045a 0x1c7438d85c70826 0x5340a483f506e6 0x2440118f8701aa) (w 0xea4485822308aa 0x12ac259881f0762 0x2424454890511fa 0xd3c489856f11fe))) (q (q (w 0x26e0c98305018a 0x2f60c98f871dcd 0x207c07a82df0121 0xec41d4890b0496) (w 0x165c3de80bd0046 0x64c062834f0136 0x244c2b788ff11fa 0x170c0e6409b860a)) (q (w 0x8c2c781a11bca 0x26bc4b589b700ce 0x6f205ec3050762 0x3960ce8fc1104a) (w 0x2ef40ba83330685 0x39416f80910cbe 0x58400240918752 0x294c40487b1067a))))) (q (q (q (q (w 0x45c463899310ae 0x218406a871d0e36 0x244011808f1bca 0xec42b7814f0236) (w 0x6f472740d5846e 0x6c2072c931033a 0x258c072802304a6 0xec41d4838701aa)) (q (w 0x3542558eba81ab 0x8dc1a783b10ffa 0x1c04d80bd1e82 0x12cc048409b8066) (w 0x3d404840bd8956 0x30fa06ac9391056 0x4cc0a040b98172 0x31fc7a840e58276))) (q (q (w 0x103c29c84710eca 0x2d64464811b0e36 0x40c0728197151a 0x77c05c82bf058a) (w 0x2f406a80b70102 0x240c0c98117109e 0x146401983a9131a 0x1408b884e816f)) (q (w 0x3564bf88bb0173 0x1ef406a817b1879 0x2b9c15a82b103ba 0x2dc011808f04a6) (w 0x260c012834f023a 0x26341c3895b12fe 0x26143fe8903060a 0x26c01980070762)))) (q (q (q (w 0x1c0c98305018a 0x26e7a08fe8804b 0x8242cb85bd0269 0x242c18289130ade) (w 0x242447f890d00ae 0x13643c68c4280af 0x14ac4ec806b0e42 0x26f410c87b104ce)) (q (w 0x23844d8406b82e2 0xc14035856f116a 0x2d84582406b80ae 0x25944b5818b070e) (w 0x15c035830512c6 0x8dc182809a80d7 0x1c1d8805700d6 0x3c1c0804057804a))) (q (q (w 0xaec078406b8436 0xc5411e408f811e 0x1d9436c8e81187a 0x1c8438d88091592) (w 0xe1c0cc89ef0e3a 0x1f1c30185c88137 0x1e243f787e503ba 0x177c2078b33042a)) (q (w 0x9dc102820b0e6e 0x22fc16082c7011e 0x26a047c1470296 0x1ec405c408b8116) (w 0x22ec0ca819f0e36 0x22c047838712fe 0x15d445f82c70582 0xe1c02486210af2))))))) (q (q (q (q (q (q (w 0x240c34c8305131a 0x25fc142895b130e 0xec44c289831176 0x9402b8fe70066) (w 0x65a003c3f3000e 0x150c1b04025967e 0x12606c85bb02ce 0x2ea02bc19b177d)) (q (w 0x57c0bc408b87d2 0x106405a802c811f 0xc4659402d8166 0xc651c80b1008e) (w 0x11e11e81f704a1 0x207c04dc2bd003d 0x59c4e840b59206 0x2c41ca40b78a56))) (q (q (w 0x2dc6af40b98046 0x2ee10f8022816f 0x8a055c0ab0045 0x88401140d5855a) (w 0x296052802281d3 0x8a04fc09f0045 0x2c401140a98152 0x3c616b80228163)) (q (w 0x8a092c2590045 0x2ca401141339972 0x4fe6a28022826b 0x8a0a3cd150045) (w 0x376401141498d1a 0x53654d80228297 0x8a0aac3a10045 0x1cc4011416f9e0e)))) (q (q (q (w 0x5e6309802282eb 0x8a0bdc5ab0045 0x404011417f9aae 0x30606080228203) (w 0x8a0c5ca390045 0x38ec0114127824e 0x65e14a829e8327 0x8a049c0930045)) (q (w 0x92401140f381e6 0x67e14a8344833b 0x8a0d0c37b0045 0xa4011405380a6) (w 0x4f609e80228053 0x8a0d2c3cb0045 0x179401141a7879e 0x6c665980228357))) (q (q (w 0x8a0d9c97b0045 0x19c01141b58396 0x5760ae802280cf 0x8a088c1110045) (w 0xbe401141bd859e 0x2f605e80228383 0x8a07bc29501ed 0x1ac011403d807a)) (q (w 0x246048802280d7 0x8a051c0a30045 0x4a401140318062 0x8e02c80228253) (w 0x2ca02cc2d50375 0x384c00641bb8bea 0x1d9440380e6801b 0x39e3ad87551482))))) (q (q (q (q (w 0x33c02b81bb0d75 0x70e128822e8377 0x43608681070fc5 0x31420a9c03702a5) (w 0xd6c09c41cb8ade 0x57c0678f2b11c6 0x6ac08382ec819f 0x794056409f813e)) (q (w 0x12d43008492815b 0x20e14c81f30106 0x1a083c15b0369 0xb446d9415b806e) (w 0x26dc04188388357 0x6d620d80b28107 0x29aa014c0290219 0xfcc138410d8132))) (q (q (w 0x2fc2a682c8839b 0x191c01d84ab01c2 0x7c40f58cd88077 0xcc06e88a083a3) (w 0x3341e640dd806e 0x4a453941d98762 0xcc0ec83b107e6 0x212c1e241e3806e)) (q (w 0x2b34081818f06fe 0x32c0f08cc50406 0x62c1578d5f0956 0x48c087804f15ee) (w 0xb0c0d880a30b02 0x3a40138119029a 0x7641d881e30162 0x7c40f41e3806e)))) (q (q (q (w 0x49a0f2c2af027a 0x79448141e9834a 0x796485890d1226 0x7ae6918a5910fd) (w 0x63c0ef80fb0059 0x11840c18569031a 0xdc2278d5900a2 0x45c0ef80e2805b)) (q (w 0x331456684d7090a 0x7ac01689cd094a 0x24b44c688390982 0x2472016c0d9006e) (w 0x7e4928821003e 0x38e4c280ed1055 0x2c14239843107f9 0x2fdc6068359044e))) (q (q (w 0x38c2b7814f074a 0x1dac52688091592 0x30fc1c387650ece 0x123c01b802d003e) (w 0x89a00fc1530086 0x15bc1d28c7b0c02 0x26c44c389bd0526 0x54c01b801f124e)) (q (w 0xabc143813d03ca 0xdc08e813303d2 0xfcc18e80d9060a 0x78c1d887fd0016) (w 0x7e18283f3018a 0x22ac016c11d0189 0x296c223801a81c7 0xb7403c803d117a)))))) (q (q (q (q (q (w 0x38c016801b8152 0xb7405483f302a6 0x78c0058305003e 0x66c2c18ada803f) (w 0x43c199807503c2 0xa1c09e80d50006 0x7a402e805108c2 0x55400883d502ea)) (q (w 0x1ff418e81230dd6 0x2c18283f30762 0x78c01b801f0162 0x5dc1ff80488023) (w 0x244c0008902803f 0x9fc0bf4001806e 0xd540c9826101a6 0x5341618125007e))) (q (q (w 0x3a41d883f30252 0xdd2016c1e30022 0xcdc0cc871b0eca 0x54c00d82b30326) (w 0x4016807905ba 0x4a411b80270016 0x78c18283b107e6 0xa1c0c7401b8022)) (q (w 0x80c66281e10206 0x2bdc02780cb159a 0x160416180a30316 0x43c08c81b101aa) (w 0xc141d8801b0162 0x4601b801101d2 0x18400dc3770bb9 0xb5401b81790126)))) (q (q (q (w 0xf540ba402d8022 0xf616a81a30062 0x694282839f0209 0xfcc18e8101037a) (w 0x1ff467682dd02de 0xdc01681d9007a 0xb6008806105aa 0xb74035834701e5)) (q (w 0x2a9c0308ced0bba 0x2812024c09301d2 0xb540d18ced0046 0x62a011c0370092) (w 0x8c04f80518362 0x68c01680e90092 0x412008c0370022 0x9fc0c9402d9b76))) (q (q (w 0x14605880508093 0x7a202ec3b101b9 0x440bd80130132 0xb408e813280d7) (w 0x3a8c5a0402d81b2 0x53c2b78a851012 0x296c45e871d070e 0x5240d388ab115e)) (q (w 0x1d618280370ff6 0x5a04cc2a505b1 0x264070810d05ea 0xfcc1d480190566) (w 0xb403a80198762 0xec41f983a900d6 0x176008805d0016 0xc0400183070165))))) (q (q (q (q (w 0x1ac09186eb08c2 0x3343fe83f3005a 0x4d405880110762 0x9944b7400380ba) (w 0xc14451889305e6 0x1ac1a3803e805b 0x30f43b68a41005a 0xcdc01388871146)) (q (w 0xfcc094823700a6 0xdc01983b1060a 0x3f2016c0030022 0x357c05c83c70256) (w 0x43c15780e11926 0x444161804f0316 0x6c42c080a3094a 0x4a401680b101aa))) (q (q (w 0x2a9c01383b107e6 0xc029833701d2 0x127401c402d8022 0x336472082570222) (w 0x14c01685eb02ba 0xe008800301d2 0x24c450806103f5 0xb401e80dc805b)) (q (w 0xb601b80330006 0x3a402880030046 0xc0d1802d0762 0x8c00c8ad0805b) (w 0xfcc1d4806b0062 0x68c016800b0762 0xe01b80110006 0x4601b80331e99)))) (q (q (q (w 0xf3200cc0370261 0x14ec0084023823e 0x228c6aa8b348023 0x222445083f3060a) (w 0xb601b8033110e 0xb4018c2d514e5 0x18a016c0370066 0x43c05b403d98fe)) (q (w 0x13e01680110b76 0x25bc5fb82fd0f79 0x298c7f68387009e 0x24ac7b5830507e6) (w 0x8dc4d28693133e 0xc01b83b10246 0x43c1e8404f805a 0x176075814300a3))) (q (q (w 0x5b414584cb0745 0x14408c84e107ca 0x13c0d1811f091e 0x4601b8011005a) (w 0x13e2b780e706dd 0xb54005874b06ed 0x26ba030c5dd19da 0xadc0fc406b808a)) (q (w 0x84c572829704e6 0x37c52980d080eb 0x23e40ca8bd30e3a 0x24e01b891d04f2) (w 0x165459984530069 0x29043f2855b16be 0x1d043a289e9150a 0xe2c1c4809300ea)))))))) (q (q (q (q (q (q (q (w 0x24b4310856f04c6 0x4744578043060a 0x9e448e8695046e 0x249c49189250032) (w 0xdc47c88ad123e 0xfcc00180110016 0x171456a40198762 0xd615d82a30b82)) (q (w 0x202404cc22f0b29 0x1f9c25e84b71482 0x27e325838d0fda 0x262051c71b036d) (w 0x28c3d888070352 0x27c2f085df03f2 0x15bc1448393071e 0xaec18289130c42))) (q (q (w 0x242c48689091206 0x1a6401b88a9120a 0xff204cc0030022 0xd6425e84b7149a) (w 0x3034021814f0eca 0x3d5c4c28c3f070e 0x2f3204fc9b70ff6 0x834542856b09be)) (q (w 0x42c0ca84bd0e3a 0x1bdc08b885f0506 0x1d431185c10422 0x235c02180350546) (w 0xd615d82531346 0xd43a286fd13b1 0x263451583810706 0xc12982bb2036)))) (q (q (q (w 0x16c41ac897e806b 0xde401a8045070e 0xaec008800b006e 0x1aa01ac11d0006) (w 0x47404f8035131e 0x123c15d8305018a 0x264008800b0006 0xd61d883f30032)) (q (w 0xc144de8387009d 0xd47be89870526 0xc1f980190132 0x16a00cc3b10022) (w 0x222444e889b008a 0x6401ac887112a 0x6600183b1006e 0x7c11b82ef1635))) (q (q (w 0xfcc48e83b700f2 0xdc47c8917124a 0x16ec00183b10022 0x25c455404f8032) (w 0x8dc05a811d003e 0xfcc18280011226 0x4400588fd1216 0x600180190762)) (q (w 0x7c0cb852b0139 0x11202dc41f02ce 0x1ae0a7901b12fe 0x35645868fd10141) (w 0x1424026818f03a6 0x19411b84d909e2 0x129c02f81b4809b 0x2fa032c015022a))))) (q (q (q (q (w 0x12ac3058009064e 0x12a4253844f1ab2 0x1acc09b803e8013 0x242e885cb066a) (w 0x66c11b82750b3a 0x3e2004c01100ca 0x1d643aa87430eca 0x13400482fb06e2)) (q (w 0xe0c79188390ad2 0x1fc1bf802b0702 0x268c4c6823700f2 0x16c1d78a2b11ae) (w 0x94c00a806b18f6 0x123c01b809f06f2 0xaec2dd80110016 0x418283f30006))) (q (q (w 0x261d88019009e 0x15ac13481690419 0x3c8c10381f90ada 0x21413983810706) (w 0x235c4d1898d0112 0x1ac63d83af1456 0x47411b82f704a6 0xc141f9800901ae)) (q (w 0xc1d882bb0002 0x7fc11b4001809e 0xfcc149898700b6 0x24344a580110006) (w 0xfcc14981c88013 0xc144de80090fea 0x44005804f0002 0xec401b80350032)))) (q (q (q (w 0x1a5452740018006 0x200cc0590013 0xdc008800b0036 0x25c02b80648037) (w 0x17741aa8ced0036 0x6e01b80110002 0x94c310856f04c5 0xdc00d8018807f)) (q (w 0xcbc07f40018002 0x30c064819b0d6e 0x161408b833e8033 0x21c535806f050e) (w 0x12c3de896f0a56 0x2c3440f84a505c2 0x1014261805f08c2 0x31408e88ab0032))) (q (q (w 0x2c01b89131206 0x3dc18283f30752 0x400883b10006 0x3cfc02f88388037) (w 0x24b44c68a5b136e 0x8c475280ee8097 0x24c410807f1d6e 0x2474457856f00be)) (q (w 0x11b428c891f04f2 0x47400c84c30096 0x3dc1f9801b003a 0x2c00083050762) (w 0x13601b80030022 0x20ac157807f15cd 0x3eac129805f14d6 0x130c2028985117a)))))) (q (q (q (q (q (w 0x1fec02f828e809f 0xabc66484a480b7 0x94c0128c7b00f2 0x961c384c300b6) (w 0xd4c03b83b3067d 0x13c036805f0402 0x4ec0a78141117a 0x12c0268387004a)) (q (w 0x7408e80190986 0xec41f983a90036 0x440058037060a 0x6e000800301ee) (w 0xdc48982ef1205 0x9643184a4803b 0x3cfc03c8f1d0996 0x24b44c683b71e46))) (q (q (w 0x7417b8003006e 0x1367a0891c8097 0x14ac0ef80e516d1 0x153428784ab0996) (w 0x8740618a270592 0x12c0268c510ad2 0xdc182801d0b76 0xc07b83b107e6)) (q (w 0x442f5808f046e 0x2b9a027c01b0002 0x130c157886318da 0xe1c02785eb051a) (w 0xbdc129804b009a 0xec41f98305003a 0x16ec2f5808f046e 0x400180370036)))) (q (q (q (w 0x1e4573401b8022 0x118440c84a50572 0x6407087c100be 0xbec02080ff023a) (w 0xe1c44980e718a6 0xc1445183f31aaa 0x2c1d8889b04a6 0x44000800301ee)) (q (w 0x6c01b8889110e 0x224c0e588a28033 0x6400ec3f3060a 0xdc00d88871112) (w 0x2b4200cc0010022 0xea402f8a7f002e 0x1841f981bb00ae 0x17741aa80f70016))) (q (q (w 0x5e6768eff0996 0xcac039825d0321 0x3a7409680cf0272 0x17ac01c854f1e56) (w 0xd542658eff002e 0xdc2ee8a0519da 0x44000800301ee 0x612000c0190346)) (q (w 0x242200bc001006e 0x200cc0010302 0x15bc0dc401b8246 0x138c7f48fe7070e) (w 0x641f9801b0c82 0x5c1d883050006 0xdc1bc88aa802f 0xac04a803e8033))))) (q (q (q (q (w 0x247404d88210286 0x23e44938925125a 0xc1400083f3006e 0xa2200dc0030762) (w 0x2d42b788170056 0xdc489890b1206 0xfe1f980010006 0x1dbc3a3803d06e9)) (q (w 0x161c5a187bd0c4a 0x274c43f88171072 0x26dc0878fd110be 0x235c4d1898d0b1e) (w 0xfc00182bb07e6 0x11642ac403d8002 0x12f425b851b0a5a 0x26147ab8c0d17ee))) (q (q (w 0x2934404812f008a 0xe1c61f87650ece 0x123c15d803f007a 0x8dc1f980430006) (w 0x2f7c28d8cf2807b 0x77443c87ad0f7a 0x265c58182b1102e 0x18a47a9403f870e)) (q (w 0x14b4115831508ee 0x7d411383590862 0xfc6068bf70e7e 0x3df44d8856f070e) (w 0x232c4868987137a 0xfcc0008003007a 0x29c00f801b046e 0x41828019002a)))) (q (q (q (w 0xc1d880170b76 0x200ac0110016 0x248a00ac0150232 0x321c41740178d2a) (w 0x1f8c1e984ab0996 0x1a547f38fe91212 0xfcc0058037002e 0x48c11b80030602)) (q (w 0x440008015060a 0x411a00bc0010232 0x4c651886902ae 0x1ef4474850b0dfe) (w 0xec0cd82c90a1e 0x2474496815f01c2 0x22bc53d802507e6 0xc24788f9124a))) (q (q (w 0xdc01785eb0016 0x41f983a9060a 0x5c04782370762 0x3a7200cc011002a) (w 0x2b4c19b8f2b035a 0x1e642ca87bd0ede 0x5945c4810f103e 0x22ac2b78bcf0056)) (q (w 0xc01b89131206 0xc041f983050016 0x5400b808f0002 0x74200dc0190022) (w 0x1dbc1de401f82be 0x20e40cd87bd1d3a 0x57c26580e10076 0x3a743b78c0e805f))))))) (q (q (q (q (q (q (w 0xbc0cd87bd070e 0x29c01280e10076 0xc00c801b003e 0xfcc18283b10016) (w 0x8dc0af85eb0002 0x4400a8017011e 0x2e22001c0010232 0x46427083e500d2)) (q (w 0x47c028805d02e6 0xdc00080030346 0x9e41cd891c8003 0xe01b80011232) (w 0x15bc10485bf0f15 0xc1449683f3123a 0x249411c80271246 0x1c47c89271232))) (q (q (w 0x2e00083b1006e 0xc1445183870355 0x2224447889d1136 0xec401b800b110e) (w 0xfcc001400b8002 0x1c492823919ee 0x2c00083b1006e 0xdc1d8800b006a)) (q (w 0x8da008c1230017 0x248c00880158d2a 0x2a00bc037004e 0x37fc3d840198046) (w 0x1a4c7f68267136a 0x16740a6824d1f2a 0xa2c68b8d5b014a 0x22c1f9811f021e)))) (q (q (q (w 0x641d880e90232 0x4411b800b0002 0x2ac1a481108037 0x8e3f1814b0176) (w 0x318c3328107105d 0x258431084b11852 0x1a542718fe91212 0xc1411b80170002)) (q (w 0x961d8800b0022 0x25841c3856f1b65 0x138c7f48fe71212 0x41d880250d2a) (w 0x441828237002e 0x4947208048802f 0x345c0d080a5029a 0x3a408c83b1023e))) (q (q (w 0x4008801b002e 0x48455440178016 0x23e448c83f3123a 0x6e00b8001006e) (w 0x96000869512c1 0x30cc297851d047d 0x1db43158a4104ce 0xe1c61f8a8105fe)) (q (w 0x263c0228c0d00aa 0x1a547f489091186 0xaec01284b1060a 0x8dc00c86990036) (w 0x1b9a00cc0170022 0x6240a1869d1e22 0x258c02282428037 0x9600088ff12ba))))) (q (q (q (q (w 0x448c801b11f1 0x8e400b8aa9006e 0x2c1c00580370002 0x47ca401b806e) (w 0x94c1d8823a805f 0x2b4189838300c6 0x16b43b787471cca 0x99c16d81510f7a)) (q (w 0x12c40878d5b0606 0x642dd800b005e 0x6c15d8011046e 0xec4012402f802e) (w 0x210a012c0170036 0x1fb452081c7021e 0x244c1d8890b06d2 0x15201ac3050962))) (q (q (w 0x1e445408747015a 0x2144022403b8576 0xf62998fd11ada 0x30fc04188170055) (w 0x1dbc3a38ac91cca 0xf413387bd0f6e 0x47c08c810f06f2 0xec418282bb006e)) (q (w 0x16ec00580350076 0x6c01780250d32 0x5c00c8011046e 0x440918ff68023) (w 0x48c32040178016 0x64a00cc0110016 0x534092817d1b62 0x48c3fa8d17014a)))) (q (q (q (w 0xec400c80e9023e 0x2c08c8001002e 0x29dc14c40178022 0x25946908833038e) (w 0x261c22a80ae8033 0x6440b887907e6 0x21641d889b11efa 0x8dc08f810f0fea)) (q (w 0x4644b280170246 0xdc0088927121a 0xa005c00b0002 0x246441089250102) (w 0xe00080371112 0xdc47c830b1111 0xec412040118002 0xedc4924017923a))) (q (q (w 0x23e44448cf7123a 0x2a00cc001006e 0x6e01b80330062 0x9608c88170515) (w 0x16401b86930791 0x2c00d811f004a 0xbe349827c8037 0x6c0058059006e)) (q (w 0x16401b80088037 0xb4c00540318016 0x340ce8de28067 0x6f4078810903de) (w 0x7040c981131a2e 0xc416a800101d2 0xdc2ee83550066 0x345a006c01b0016)))))) (q (q (q (q (q (w 0x416a833504fe 0x1774018811306aa 0x6e00580370036 0x1d043e981d50399) (w 0x94c00d820f053a 0x28fc0d783b10d4e 0xc140fe800d0002 0x36005803703b6)) (q (w 0x73c1e881c50285 0x43c176401b821e 0x3400dc0370036 0xdc007400d8016) (w 0x2122018c00d0016 0x245c018810f038a 0x2e006800b006e 0xdc49181170029))) (q (q (w 0x56000815a801b 0x3d4048400d801a 0x2f413c811b0006 0xd3c1f981d70ffa) (w 0x248c34a82370762 0xb400080371232 0x70a001c0150016 0x58425684af0a72)) (q (w 0x294c40487b10b2a 0x1c6c090856f0462 0x4413c891d0e3a 0x191c182892d07e6) (w 0x247c47c86990016 0x344228cf71232 0xb40008003002a 0x9342884003806e)))) (q (q (q (w 0xb340ee8a810ce2 0x1ef43d8833d0672 0x165c0f68c0d04de 0x224c09f8127070e) (w 0xea40338d55017a 0xd3c1f987fd0912 0x221c32383b1060a 0xdc44488951102)) (q (w 0x20f428c8001111e 0xc016800b022e 0x14e42568046801b 0x7b45c28ad90a7a) (w 0x8f2008c38705d2 0xd6429e85390c5a 0xe1c1588a79044e 0xabc30f81868063))) (q (q (w 0x334c61f86dd1032 0x1ef43d9876f1012 0xcf419c8031000a 0x220432385ff0022) (w 0x19ea002c387112a 0xe1c1748ad90a72 0xce4018830c8023 0x23bc06d8011067a)) (q (w 0x226c244825318a6 0x224c6aa80e7000a 0xd3c451838707e6 0x22544438699060a) (w 0x444780371112 0xb4001800d04be 0xe00180410016 0x62002c015004d))))) (q (q (q (q (w 0x541f985bb0762 0x2222002c003000a 0xc0028887003a 0xe016800b006e) (w 0x87403880210271 0xb4c50285dd0012 0xb400181a300b2 0x3c32001c00b006e)) (q (w 0x47c012400584a6 0x48c00140098006 0x4629d8002801b 0x7b200ac2b90771) (w 0x3fb44d281590966 0x9c19b8f9514c6 0xc140008053001a 0xfcc004800b0022))) (q (q (w 0x1ec22a8aa88033 0x24b44108f110ade 0x401b8919123a 0x641f98009060a) (w 0x40b588fe803b 0x11542b7807c8043 0x240c4858913103e 0x20e46cf8014804b)) (q (w 0x3c7200ac98d136e 0x20da002cf57000a 0x1434f898b1e4a 0x840128015070e) (w 0x6400e83b10002 0x161f983050012 0x26946af89d31fe1 0x43c09182af1fda)))) (q (q (q (w 0x3a41d881470366 0xc0058119004e 0x23e400b8918802b 0x244a00bc001006e) (w 0x2ba00cc9110d3e 0x21fc4c681710b1e 0x262c0a2819e803b 0x8400c801d0d3e)) (q (w 0x348c00a80170762 0xc141f980050056 0xba002c011006e 0x1402c80370012) (w 0x14001803700a2 0x2464120891c800b 0x26000803711f2 0xdc00180270309))) (q (q (w 0x20840eb807c8023 0x247400484550286 0x2464492801107e6 0x6c1d88001006e) (w 0x205c04640098006 0x3040a54011823e 0xabc19b81270232 0x3a40a3817c802b)) (q (w 0x79a00bc0530232 0x205c00f4019801a 0xc002800b023e 0x140008016803f) (w 0x29e200bc00b0006 0xe1c0df82e9002a 0x3f9c7f480290ade 0x8dc34a80171212))))))))) (q (q (q (q (w 0x2400d800d060a 0xc1d883f30752 0x9200ac00b000a 0x23fc00c8305003e) (w 0x4641f9801b0762 0x660018001002a 0x25847868011105d 0x3fa434a8253070e)) (q (w 0xec4006823709c6 0xc1400c80090036 0xc00080150232 0x363c26880388023) (w 0x3a7462e835502fa 0x340b182811752 0x4641828011003e 0xc1d88001006e))) (q (q (w 0x4a008c00b000a 0x8a009c0c102f6 0x3411b86950232 0xec41f983a90026) (w 0x4e0058003000a 0x4e009800d002d 0x1a544b082331211 0x3f9c2718fe90cca)) (q (w 0xec4000800d046e 0x4c1f98011060a 0x244c00e896a801b 0xc14009800d018e) (w 0x6c00483f30022 0xc1d88001006e 0x2232001c00b000a 0x245c000800f000e)))) (q (q (w 0x250a000c003006e 0x409182370d2a 0x1a4c4a940058006 0x48c11b800502be) (w 0x85c001800b0002 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  intro h31 h48 h55 h57 h59 h75 h91 h112 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z906 82),(R u98 Z1736 98),Z2710⟩,⟨⟨Z309,Z3961,Z309,Z309⟩,(R u82 Z1107 82),(R u98 Z1942 98),Z2995⟩,⟨⟨(R Z507 u66 66),Z4054,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u91 Z1265 91),(R u34 Z2135 34),Z3341⟩,⟨⟨Z711,Z4126,Z711,Z711⟩,Z1501,Z2375,Z3649⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3903,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u91 Z961 91),Z1790,Z2755⟩,⟨⟨Z335,Z3979,Z335,Z335⟩,Z1161,(R (R Z2005 u111 111) u119 119),(R u59 Z3079 59)⟩,⟨⟨(R u75 Z556 75),Z4072,(R u75 Z556 75),(R u75 Z556 75)⟩,(R u82 Z1325 82),(R (R Z2192 u11 11) u47 47),Z3464⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4150,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,Z1532,Z2525,Z3724⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3922,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1007 82),(R u98 Z1829 98),Z2801⟩,⟨⟨Z379,Z4004,Z379,Z379⟩,Z1197,(R u48 Z2031 48),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z622,Z4091,Z622,Z622⟩,Z1413,Z2247,Z3538⟩,⟨⟨Z794,(R Z4166 u57 57),Z794,Z794⟩,(R (R Z1628 u31 31) u64 64),(R u59 Z2603 59),Z3767⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3940,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1063,Z1882,(R u125 Z2943 125)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4021,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1222,Z2077,(R u125 Z3211 125)⟩,⟨⟨Z653,Z4108,Z653,Z653⟩,Z1439,Z2311,Z3603⟩,⟨(R Z829 u112 112),(R u34 (R u1 Z1669 1) 34),Z2654,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z912 82),(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z317,Z3966,Z317,Z317⟩,(R u82 Z1114 82),(R u98 Z1949 98),Z3007⟩,⟨⟨(R u91 (R u75 Z541 75) 91),Z4059,(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,Z1286,(R u98 Z2152 98),Z3388⟩,⟨⟨Z719,(R Z4130 u57 57),Z719,Z719⟩,Z1507,(R Z2381 u112 112),Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3907,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z971 18),Z1796,Z2762⟩,⟨⟨Z342,Z3985,Z342,Z342⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2010 u111 111) u119 119),Z3091⟩,⟨⟨Z565,(R Z4076 u57 57),Z565,Z565⟩,(R u82 Z1332 82),(R (R Z2217 u111 111) u123 123),Z3489⟩,⟨⟨(R u48 Z781 48),Z4154,(R u48 Z781 48),(R u48 Z781 48)⟩,Z1539,Z2541,Z3738⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3927,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1012 82),(R u98 Z1839 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z398,Z4008,Z398,Z398⟩,Z1201,Z2044,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z631,Z4095,Z631,Z631⟩,(R u91 Z1424 91),Z2258,Z3546⟩,⟨Z804,Z1643,(R Z2617 u55 55),Z3793⟩⟩,⟨⟨⟨Z277,Z3946,Z277,Z277⟩,Z1071,Z1894,Z2947⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4026,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1226,Z2096,Z3317⟩,⟨⟨Z665,Z4112,Z665,Z665⟩,Z1455,Z2329,Z3616⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1695 65) 98),Z2671,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,Z924,Z1763,Z2733⟩,⟨⟨Z322,Z3970,Z322,Z322⟩,(R u82 Z1121 82),(R (R Z1979 u47 47) u55 55),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R u75 Z545 75),Z4063,(R u75 Z545 75),(R u75 Z545 75)⟩,(R u18 Z1297 18),(R u98 Z2160 98),Z3434⟩,⟨⟨Z723,Z4142,Z723,Z723⟩,Z1514,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3688⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3913,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u18 Z982 18),(R u34 Z1810 34),Z2778⟩,⟨⟨Z346,Z3991,Z346,Z346⟩,Z1184,(R u48 Z2019 48),Z3117⟩,⟨⟨(R Z590 u11 11),Z4080,(R Z590 u11 11),(R Z590 u11 11)⟩,(R u91 (R u75 Z1375 75) 91),(R u48 Z2229 48),Z3496⟩,⟨⟨Z785,Z4158,Z785,Z785⟩,Z1546,(R u34 (R u18 Z2561 18) 34),Z3758⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3932,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1032,Z1855,Z2897⟩,⟨⟨Z403,(R Z4012 u57 57),Z403,Z403⟩,Z1211,(R Z2059 u112 112),(R u125 Z3175 125)⟩,⟨⟨Z637,Z4099,Z637,Z637⟩,(R u91 Z1428 91),(R Z2271 u112 112),Z3561⟩,⟨Z811,(R (R Z1654 u95 95) u128 128),Z2636,Z3801⟩⟩,⟨⟨⟨Z287,Z3951,Z287,Z287⟩,(R u18 Z1077 18),(R u34 Z1910 34),(R u125 Z2957 125)⟩,⟨⟨Z463,Z4030,Z463,Z463⟩,Z1230,Z2112,Z3323⟩,⟨⟨Z670,Z4117,Z670,Z670⟩,(R (R Z1473 u31 31) u61 61),(R u48 Z2333 48),Z3620⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1719 34),Z2681,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3897,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z948 91),Z1777,(R u125 Z2744 125)⟩,⟨⟨Z331,Z3975,Z331,Z331⟩,(R (R Z1153 u31 31) u55 55),Z1985,Z3071⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4067,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,(R u18 Z1306 18),Z2170,Z3458⟩,⟨⟨(R (R (R Z749 u11 11) u31 31) u47 47),Z4146,(R (R (R Z749 u11 11) u31 31) u47 47),(R (R (R Z749 u11 11) u31 31) u47 47)⟩,Z1527,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3706⟩⟩,⟨⟨⟨Z159,Z3917,Z159,Z159⟩,(R u82 Z997 82),(R u34 Z1814 34),Z2783⟩,⟨⟨Z357,Z3996,Z357,Z357⟩,Z1190,(R u48 Z2026 48),(R Z3121 u123 123)⟩,⟨⟨Z617,Z4084,Z617,Z617⟩,Z1406,(R u48 Z2236 48),Z3517⟩,⟨⟨Z789,(R Z4162 u57 57),Z789,Z789⟩,Z1551,(R u98 (R u82 Z2587 82) 98),Z3762⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3936,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1052,Z1875,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4016,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1215,Z2064,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z647,Z4103,Z647,Z647⟩,Z1433,(R (R Z2297 u47 47) u61 61),Z3594⟩,⟨Z820,Z1659,(R (R Z2646 u119 119) u123 123),Z3808⟩⟩,⟨⟨⟨Z300,Z3957,Z300,Z300⟩,(R u18 Z1087 18),(R u34 Z1922 34),Z2978⟩,⟨⟨Z497,Z4050,Z497,Z497⟩,Z1234,(R u34 Z2119 34),Z3331⟩,⟨⟨Z694,(R Z4121 u57 57),Z694,Z694⟩,(R u125 Z1483 125),(R u48 Z2343 48),Z3637⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1730 98),Z2696,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z907 82),(R u98 Z1737 98),Z2719⟩,⟨⟨Z310,Z3962,Z310,Z310⟩,(R u82 Z1108 82),(R u98 Z1943 98),Z3001⟩,⟨⟨(R Z509 u66 66),Z4055,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u91 Z1273 91),(R u98 Z2145 98),Z3357⟩,⟨⟨Z713,Z4127,Z713,Z713⟩,Z1502,(R Z2376 u112 112),Z3651⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3904,(R u1 Z101 1),(R u1 Z101 1)⟩,Z962,Z1791,Z2756⟩,⟨⟨Z336,Z3980,Z336,Z336⟩,Z1167,(R Z2006 u111 111),(R u59 Z3080 59)⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4073,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,(R u82 Z1328 82),(R u75 Z2200 75),Z3465⟩,⟨⟨Z777,Z4151,Z777,Z777⟩,Z1534,Z2537,Z3729⟩⟩,⟨⟨⟨Z194,Z3924,Z194,Z194⟩,(R u82 Z1009 82),(R u98 Z1836 98),Z2804⟩,⟨⟨Z387,Z4005,Z387,Z387⟩,Z1198,Z2040,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z625,Z4092,Z625,Z625⟩,(R Z1418 u27 27),Z2252,Z3540⟩,⟨⟨(R u48 Z795 48),Z4167,(R u48 Z795 48),(R u48 Z795 48)⟩,(R (R Z1629 u31 31) u64 64),(R u59 Z2608 59),Z3773⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3942,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1065,Z1887,(R u125 Z2944 125)⟩,⟨⟨(R u65 Z437 65),Z4022,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1223,(R Z2088 u57 57),(R u125 Z3212 125)⟩,⟨⟨Z656,Z4109,Z656,Z656⟩,Z1440,(R u125 Z2319 125),Z3613⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1689 65) 98),Z2664,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z914 82),(R u98 (R Z1745 u66 66) 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z318,Z3967,Z318,Z318⟩,(R u82 Z1115 82),(R u98 Z1950 98),Z3013⟩,⟨⟨(R u75 Z542 75),Z4060,(R u75 Z542 75),(R u75 Z542 75)⟩,Z1288,(R u98 Z2154 98),Z3395⟩,⟨⟨Z720,Z4131,Z720,Z720⟩,Z1509,(R u48 Z2446 48),Z3682⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3908,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u18 Z972 18),Z1799,Z2767⟩,⟨⟨Z343,Z3986,Z343,Z343⟩,(R (R Z1180 u95 95) u119 119),Z2011,(R Z3097 u64 64)⟩,⟨⟨Z585,Z4077,Z585,Z585⟩,(R u82 Z1334 82),Z2223,Z3491⟩,⟨⟨Z782,(R Z4155 u57 57),Z782,Z782⟩,Z1540,(R u34 (R u18 Z2551 18) 34),Z3739⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3928,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1021,(R u98 Z1840 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z399,Z4009,Z399,Z399⟩,Z1202,Z2047,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z632,Z4096,Z632,Z632⟩,(R u91 Z1425 91),Z2259,Z3553⟩,⟨Z805,Z1646,Z2623,Z3794⟩⟩,⟨⟨⟨Z281,Z3948,Z281,Z281⟩,Z1072,Z1903,Z2948⟩,⟨⟨(R u65 Z452 65),Z4027,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1227,Z2100,Z3318⟩,⟨⟨Z667,Z4113,Z667,Z667⟩,(R (R Z1469 u31 31) u61 61),(R u48 Z2330 48),Z3617⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1714 34),Z2678,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,Z936,Z1765,(R u125 Z2734 125)⟩,⟨⟨Z328,Z3971,Z328,Z328⟩,Z1126,(R (R Z1982 u47 47) u55 55),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u91 (R u75 Z546 75) 91),Z4064,(R u91 (R u75 Z546 75) 91),(R u91 (R u75 Z546 75) 91)⟩,(R u18 Z1299 18),(R u98 Z2161 98),Z3439⟩,⟨⟨Z724,Z4143,Z724,Z724⟩,Z1515,(R u48 (R Z2457 u47 47) 48),Z3697⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3914,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u18 Z983 18),(R u34 Z1811 34),Z2779⟩,⟨⟨Z347,Z3992,Z347,Z347⟩,Z1186,(R u48 Z2020 48),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u75 Z598 75),Z4081,(R u75 Z598 75),(R u75 Z598 75)⟩,(R u91 (R u75 Z1381 75) 91),(R u48 Z2230 48),Z3498⟩,⟨⟨(R u48 Z786 48),(R Z4159 u57 57),(R u48 Z786 48),(R u48 Z786 48)⟩,Z1548,(R u98 (R u82 Z2577 82) 98),Z3759⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3933,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1038,Z1860,Z2898⟩,⟨⟨Z404,Z4013,Z404,Z404⟩,Z1212,(R Z2061 u112 112),Z3177⟩,⟨⟨Z638,Z4100,Z638,Z638⟩,(R u91 Z1429 91),(R Z2275 u112 112),Z3582⟩,⟨Z814,(R (R Z1655 u95 95) u128 128),(R (R Z2641 u119 119) u123 123),Z3803⟩⟩,⟨⟨⟨Z288,Z3954,Z288,Z288⟩,(R u18 Z1081 18),(R u34 Z1911 34),(R Z2962 u123 123)⟩,⟨⟨Z471,(R Z4031 u57 57),Z471,Z471⟩,Z1231,Z2114,Z3325⟩,⟨⟨Z671,Z4118,Z671,Z671⟩,Z1478,Z2339,Z3632⟩,⟨(R u18 Z890 18),(R u34 Z1720 34),Z2682,Z3849⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3899,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z950,Z1778,Z2745⟩,⟨⟨Z332,Z3976,Z332,Z332⟩,(R (R Z1154 u31 31) u55 55),Z1988,(R u59 Z3073 59)⟩,⟨⟨(R u75 Z551 75),Z4068,(R u75 Z551 75),(R u75 Z551 75)⟩,(R u82 Z1319 82),(R u59 Z2173 59),Z3460⟩,⟨⟨(R (R (R Z750 u11 11) u31 31) u47 47),(R Z4147 u57 57),(R (R (R Z750 u11 11) u31 31) u47 47),(R (R (R Z750 u11 11) u31 31) u47 47)⟩,Z1528,(R (R u48 Z2461 48) u64 64),Z3716⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3918,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z998 82),(R u98 Z1826 98),Z2793⟩,⟨⟨Z369,Z3997,Z369,Z369⟩,Z1191,Z2027,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,Z1407,(R u48 Z2240 48),Z3519⟩,⟨⟨(R u48 Z790 48),Z4163,(R u48 Z790 48),(R u48 Z790 48)⟩,Z1606,Z2594,Z3763⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3937 u57 57),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1053,Z1877,(R Z2908 u119 119)⟩,⟨⟨(R u1 Z423 1),Z4018,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1216,Z2065,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z648,Z4104,Z648,Z648⟩,Z1436,(R (R Z2299 u47 47) u61 61),Z3595⟩,⟨(R Z825 u112 112),(R u34 (R u1 Z1663 1) 34),Z2647,Z3809⟩⟩,⟨⟨⟨Z304,(R Z3958 u57 57),Z304,Z304⟩,(R u18 Z1093 18),(R u98 Z1932 98),(R Z2989 u57 57)⟩,⟨⟨Z498,Z4051,Z498,Z498⟩,Z1235,(R u34 Z2122 34),Z3335⟩,⟨⟨Z697,Z4122,Z697,Z697⟩,(R u125 Z1491 125),(R u48 Z2344 48),Z3639⟩,⟨(R u82 Z901 82),(R u98 Z1731 98),Z2697,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z909 82),(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z314,Z3963,Z314,Z314⟩,(R u82 Z1109 82),(R u98 Z1944 98),Z3003⟩,⟨⟨(R Z510 u66 66),Z4057,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u91 Z1274 91),(R u98 Z2148 98),Z3378⟩,⟨⟨Z716,Z4128,Z716,Z716⟩,Z1503,(R Z2378 u112 112),Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3905,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z963 91),Z1794,Z2757⟩,⟨⟨Z340,Z3981,Z340,Z340⟩,(R Z1176 u95 95),(R (R Z2008 u111 111) u119 119),(R u59 Z3081 59)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z4074,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,(R u82 Z1329 82),(R u75 Z2205 75),Z3467⟩,⟨⟨Z778,Z4152,Z778,Z778⟩,Z1535,Z2538,Z3733⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3925,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1010 82),(R u98 Z1837 98),Z2805⟩,⟨⟨Z388,Z4006,Z388,Z388⟩,Z1199,Z2041,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z628,Z4093,Z628,Z628⟩,(R u91 Z1421 91),Z2253,Z3542⟩,⟨(R u48 Z796 48),(R (R Z1630 u31 31) u64 64),(R u59 Z2609 59),Z3774⟩⟩,⟨⟨⟨Z275,Z3943,Z275,Z275⟩,Z1069,Z1892,(R u125 Z2945 125)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4023,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1224,Z2091,Z3222⟩,⟨⟨Z658,Z4110,Z658,Z658⟩,Z1446,(R u125 Z2321 125),Z3614⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1692 65) 98),Z2665,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R Z916 u66 66) 82),Z1746,(R u125 Z2731 125)⟩,⟨⟨Z319,Z3968,Z319,Z319⟩,(R u82 Z1119 82),Z1955,Z3016⟩,⟨⟨(R u75 Z543 75),Z4061,(R u75 Z543 75),(R u75 Z543 75)⟩,(R u18 Z1290 18),(R u98 Z2157 98),Z3399⟩,⟨⟨Z721,Z4132,Z721,Z721⟩,Z1510,(R u48 Z2450 48),Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3911,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z974 18),(R u34 Z1801 34),Z2773⟩,⟨⟨Z344,Z3987,Z344,Z344⟩,(R (R Z1181 u95 95) u119 119),(R u48 Z2013 48),Z3111⟩,⟨⟨(R Z587 u11 11),Z4078,(R Z587 u11 11),(R Z587 u11 11)⟩,Z1337,(R u48 Z2224 48),Z3493⟩,⟨⟨Z783,Z4156,Z783,Z783⟩,Z1541,(R u34 (R u18 Z2557 18) 34),Z3741⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3929,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1023,(R u98 Z1841 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z400,Z4010,Z400,Z400⟩,Z1205,Z2053,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z633,(R Z4097 u57 57),Z633,Z633⟩,(R u91 Z1426 91),Z2265,Z3559⟩,⟨Z806,Z1649,Z2624,Z3799⟩⟩,⟨⟨⟨Z282,Z3949,Z282,Z282⟩,Z1074,Z1905,(R u125 Z2955 125)⟩,⟨⟨Z459,Z4028,Z459,Z459⟩,Z1228,Z2102,Z3319⟩,⟨⟨Z668,Z4114,Z668,Z668⟩,(R (R Z1470 u31 31) u61 61),(R u48 Z2331 48),Z3618⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1715 34),Z2679,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3895,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z938 u27 27),Z1769,(R u125 Z2735 125)⟩,⟨⟨Z329,Z3973,Z329,Z329⟩,Z1129,(R (R Z1983 u47 47) u55 55),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R u75 Z547 75),Z4065,(R u75 Z547 75),(R u75 Z547 75)⟩,(R u18 Z1303 18),(R u98 Z2163 98),Z3445⟩,⟨⟨(R (R (R Z747 u11 11) u31 31) u47 47),Z4144,(R (R (R Z747 u11 11) u31 31) u47 47),(R (R (R Z747 u11 11) u31 31) u47 47)⟩,Z1516,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3703⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3915 u57 57),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R u34 Z1812 34),Z2781⟩,⟨⟨Z348,Z3994,Z348,Z348⟩,Z1187,Z2021,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u75 Z600 75),Z4082,(R u75 Z600 75),(R u75 Z600 75)⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2233,Z3500⟩,⟨⟨(R u48 Z787 48),Z4160,(R u48 Z787 48),(R u48 Z787 48)⟩,Z1549,(R u98 (R u82 Z2583 82) 98),Z3760⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3934,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1048,Z1866,Z2904⟩,⟨⟨Z405,Z4014,Z405,Z405⟩,Z1213,(R Z2062 u112 112),Z3197⟩,⟨⟨Z639,Z4101,Z639,Z639⟩,(R u91 Z1430 91),Z2276,Z3589⟩,⟨Z815,(R (R Z1656 u95 95) u128 128),(R (R Z2642 u119 119) u123 123),Z3805⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3955,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1082 18),(R u34 Z1916 34),Z2965⟩,⟨⟨Z472,Z4032,Z472,Z472⟩,Z1232,Z2115,Z3327⟩,⟨⟨Z681,Z4119,Z681,Z681⟩,(R u125 Z1480 125),(R u48 Z2341 48),Z3633⟩,⟨(R u18 Z891 18),(R u34 Z1723 34),Z2690,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3900,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z952 91),Z1780,(R Z2749 u119 119)⟩,⟨⟨Z333,Z3977,Z333,Z333⟩,(R (R Z1155 u31 31) u55 55),Z1991,(R u59 Z3074 59)⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4069,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,(R u82 Z1322 82),(R u59 Z2178 59),Z3462⟩,⟨⟨(R u75 Z751 75),(R Z4148 u57 57),(R u75 Z751 75),(R u75 Z751 75)⟩,Z1529,Z2488,Z3719⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3919,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z999 82),(R u98 Z1827 98),Z2794⟩,⟨⟨Z377,Z3998,Z377,Z377⟩,Z1192,(R u48 Z2028 48),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z619,Z4089,Z619,Z619⟩,Z1411,(R u48 Z2241 48),Z3521⟩,⟨⟨(R u48 Z792 48),Z4164,(R u48 Z792 48),(R u48 Z792 48)⟩,Z1617,(R u59 Z2596 59),Z3764⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3938,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1057,Z1880,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4019,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1217,Z2068,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z650,Z4106,Z650,Z650⟩,Z1437,(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨(R Z826 u112 112),(R u34 (R u1 Z1666 1) 34),Z2652,Z3813⟩⟩,⟨⟨⟨Z307,Z3959,Z307,Z307⟩,(R u18 Z1094 18),(R u98 Z1937 98),Z2992⟩,⟨⟨Z504,Z4052,Z504,Z504⟩,(R (R Z1259 u27 27) u57 57),(R u34 Z2125 34),Z3337⟩,⟨⟨Z700,Z4123,Z700,Z700⟩,(R Z1494 u95 95),(R u48 Z2345 48),Z3641⟩,⟨(R u82 Z902 82),(R u98 Z1732 98),Z2699,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3873,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z910 82),(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z315,Z3965,Z315,Z315⟩,(R u82 Z1113 82),(R u98 Z1948 98),Z3004⟩,⟨⟨(R u75 Z539 75),Z4058,(R u75 Z539 75),(R u75 Z539 75)⟩,(R u91 Z1277 91),(R u98 Z2151 98),Z3380⟩,⟨⟨Z718,Z4129,Z718,Z718⟩,Z1504,(R Z2379 u112 112),Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3906,(R u65 Z117 65),(R u65 Z117 65)⟩,Z966,Z1795,Z2761⟩,⟨⟨Z341,Z3982,Z341,Z341⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2009 u111 111) u119 119),Z3085⟩,⟨⟨(R u75 Z560 75),Z4075,(R u75 Z560 75),(R u75 Z560 75)⟩,(R u82 Z1331 82),(R u75 Z2211 75),Z3488⟩,⟨⟨Z780,Z4153,Z780,Z780⟩,Z1538,Z2539,Z3735⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3926,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1011 82),(R u98 Z1838 98),Z2859⟩,⟨⟨Z395,Z4007,Z395,Z395⟩,Z1200,Z2043,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z630,Z4094,Z630,Z630⟩,(R u91 Z1423 91),Z2257,Z3543⟩,⟨(R u48 Z797 48),(R (R Z1631 u31 31) u64 64),(R u59 Z2614 59),Z3784⟩⟩,⟨⟨⟨Z276,Z3945,Z276,Z276⟩,Z1070,Z1893,Z2946⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4024,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1225,Z2093,(R Z3229 u128 128)⟩,⟨⟨Z659,(R Z4111 u57 57),Z659,Z659⟩,Z1447,(R Z2324 u111 111),Z3615⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1694 65) 98),Z2666,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,Z917,Z1752,Z2732⟩,⟨⟨Z320,Z3969,Z320,Z320⟩,(R u82 Z1120 82),Z1958,Z3017⟩,⟨⟨(R u91 (R u75 Z544 75) 91),(R Z4062 u57 57),(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,(R u18 Z1293 18),(R u98 Z2158 98),Z3432⟩,⟨⟨Z722,Z4141,Z722,Z722⟩,Z1513,(R u48 Z2453 48),Z3686⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3912,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z981 18),(R u34 Z1802 34),Z2776⟩,⟨⟨Z345,Z3988,Z345,Z345⟩,Z1182,(R u48 Z2016 48),Z3112⟩,⟨⟨(R Z588 u11 11),Z4079,(R Z588 u11 11),(R Z588 u11 11)⟩,(R u91 (R u75 Z1370 75) 91),(R u48 Z2228 48),Z3495⟩,⟨⟨(R u48 Z784 48),Z4157,(R u48 Z784 48),(R u48 Z784 48)⟩,Z1542,(R u34 (R u18 Z2560 18) 34),Z3756⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3930,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1027,Z1852,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z402,(R Z4011 u57 57),Z402,Z402⟩,Z1210,Z2056,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z634,(R Z4098 u57 57),Z634,Z634⟩,(R u91 Z1427 91),Z2269,Z3560⟩,⟨Z809,(R Z1653 u95 95),Z2630,Z3800⟩⟩,⟨⟨⟨Z283,Z3950,Z283,Z283⟩,Z1076,(R u34 Z1906 34),(R u125 Z2956 125)⟩,⟨⟨Z460,Z4029,Z460,Z460⟩,Z1229,Z2109,Z3321⟩,⟨⟨Z669,Z4116,Z669,Z669⟩,(R (R Z1471 u31 31) u61 61),(R u48 Z2332 48),Z3619⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1716 34),Z2680,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3896,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z941 u27 27),Z1770,(R u125 Z2743 125)⟩,⟨⟨Z330,Z3974,Z330,Z330⟩,(R (R Z1151 u31 31) u55 55),(R (R Z1984 u47 47) u55 55),(R u59 (R (R Z3042 u27 27) u57 57) 59)⟩,⟨⟨(R u91 (R u75 Z548 75) 91),Z4066,(R u91 (R u75 Z548 75) 91),(R u91 (R u75 Z548 75) 91)⟩,(R u18 Z1305 18),Z2166,Z3452⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4145,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1525,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3704⟩⟩,⟨⟨⟨Z146,Z3916,Z146,Z146⟩,(R u18 Z986 18),(R u34 Z1813 34),Z2782⟩,⟨⟨Z353,Z3995,Z353,Z353⟩,Z1189,(R u48 Z2025 48),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u75 Z601 75),Z4083,(R u75 Z601 75),(R u75 Z601 75)⟩,Z1394,(R u48 Z2235 48),Z3505⟩,⟨⟨Z788,Z4161,Z788,Z788⟩,Z1550,(R u98 (R u82 Z2586 82) 98),Z3761⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3935,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1051,Z1874,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z406,Z4015,Z406,Z406⟩,Z1214,(R Z2063 u112 112),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z646,Z4102,Z646,Z646⟩,Z1432,Z2294,Z3591⟩,⟨Z817,(R (R Z1657 u95 95) u128 128),(R (R Z2645 u119 119) u123 123),Z3806⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3956,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1083 18),(R u34 Z1917 34),Z2977⟩,⟨⟨Z492,Z4033,Z492,Z492⟩,Z1233,Z2117,Z3328⟩,⟨⟨Z690,Z4120,Z690,Z690⟩,(R u125 Z1482 125),(R u48 Z2342 48),Z3635⟩,⟨(R u18 Z894 18),(R u34 (R Z1729 u2 2) 34),Z2691,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3902,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z960 91),Z1789,Z2753⟩,⟨⟨Z334,(R Z3978 u57 57),Z334,Z334⟩,Z1156,Z1997,(R u59 Z3075 59)⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4071,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,(R u82 Z1323 82),(R u59 Z2184 59),Z3463⟩,⟨⟨(R u75 Z755 75),Z4149,(R u75 Z755 75),(R u75 Z755 75)⟩,Z1530,(R Z2512 u57 57),Z3721⟩⟩,⟨⟨⟨Z184,Z3921,Z184,Z184⟩,(R u82 Z1000 82),(R u98 Z1828 98),Z2795⟩,⟨⟨Z378,Z4003,Z378,Z378⟩,Z1196,(R u48 Z2029 48),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z621,Z4090,Z621,Z621⟩,Z1412,(R u48 Z2242 48),Z3536⟩,⟨⟨(R u48 Z793 48),(R Z4165 u57 57),(R u48 Z793 48),(R u48 Z793 48)⟩,Z1620,(R u59 Z2602 59),Z3765⟩⟩,⟨⟨⟨Z244,Z3939,Z244,Z244⟩,Z1059,Z1881,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4020,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1218,Z2071,(R u125 Z3210 125)⟩,⟨⟨Z652,Z4107,Z652,Z652⟩,Z1438,(R (R Z2302 u47 47) u61 61),Z3602⟩,⟨(R Z828 u112 112),(R u34 (R u1 Z1668 1) 34),Z2653,Z3816⟩⟩,⟨⟨⟨Z308,Z3960,Z308,Z308⟩,(R u82 Z1103 82),(R u98 Z1938 98),Z2994⟩,⟨⟨(R Z506 u66 66),Z4053,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u91 Z1262 91),(R u34 Z2131 34),Z3339⟩,⟨⟨Z710,Z4125,Z710,Z710⟩,Z1500,Z2374,Z3644⟩,⟨(R u82 Z903 82),(R u98 Z1735 98),Z2700,Z3860⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
