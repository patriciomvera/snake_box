import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2546959 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 123155772080156) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628003282983) (lf 58829979607051) (lf 110016824881924623227781164)) (node (node (lf 25840603750407) (lf 16912449590) (lf 25840603750407) (lf 25840603750407)) (lf 26941189349391) (lf 132505178595529) (lf 16443580633)) (node (node (lf 118208171532435) (lf 16107044966) (lf 118208171532435) (lf 118208171532435)) (lf 7852236853) (lf 53332287348821) (lf 3473695)) (node (lf 87421577519247) (lf 139101174472877) (lf 12986944727638820388896) (lf 3391851))) (node (node (node (lf 10134610055) (lf 10604027934) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 1053955576194228362) (lf 16040943823)) (node (node (lf 113810124955783) (lf 12885729344) (lf 113810124955783) (lf 113810124955783)) (lf 35737416622125) (lf 8855446076609906933904) (lf 16846250203)) (node (lf 32437539397643) (lf 3691307031) (lf 1558296054712647706) (lf 3522863)) (node (lf 18143888220177) (lf 106115490054320) (lf 1876195) (lf 3187075))) (node (node (node (lf 2885902347) (lf 15033720928) (lf 2885902347) (lf 2885902347)) (lf 58827831861259) (lf 15906480269) (lf 1085498367919587504)) (node (node (lf 7674638256168252833928) (lf 13825261646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 1089990970954121427) (lf 1139548161054572732)) (node (lf 120407194820755) (lf 103916399648939) (lf 68725718605853) (lf 3547567)) (node (lf 106113677893777) (lf 1630279) (lf 15638012073) (lf 105562780467216))) (node (node (node (lf 9887797121271134789642) (lf 11677777966) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7315234859) (lf 53331750412365) (lf 2007157)) (node (node (lf 15944596496403) (lf 138553095848026) (lf 15944596496403) (lf 15944596496403)) (lf 32439284441139) (lf 14832803989) (lf 3383707)) (node (lf 121508719763613) (lf 68723570860061) (lf 123709890863261) (lf 3359067)) (node (lf 1859747) (lf 5973286921) (lf 131407411765419) (lf 13825064984)))) (node (node (node (node (lf 1204363) (lf 131951865233436) (lf 1204363) (lf 1204363)) (lf 88859811120682653817520134) (lf 120410416455883) (lf 139104127639757)) (node (node (lf 87420906365067) (lf 123157785346106) (lf 87420906365067) (lf 87420906365067)) (lf 1360112928808026126) (lf 132505178595473) (lf 16376463576)) (node (node (lf 117657878806662) (lf 133056611369066) (lf 117657878806662) (lf 117657878806662)) (lf 12685090997) (lf 123709622509781) (lf 3195173)) (node (lf 87421510402190) (lf 9298023808193998979228) (lf 123709622460577) (lf 3309933))) (node (node (node (lf 13355901063) (lf 131951999451166) (lf 13355901063) (lf 13355901063)) (lf 15637815465) (lf 5436448843) (lf 1974385)) (node (node (lf 7600842263877932630150) (lf 131954281152576) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 35737416622097) (lf 63228026216531) (lf 2072701)) (node (lf 50031738740763) (lf 35737953542169) (lf 121510733439131) (lf 3211577)) (node (lf 53328528777233) (lf 581699) (lf 7047274595) (lf 3416479))) (node (node (node (lf 13624254603) (lf 15704342563) (lf 13624254603) (lf 13624254603)) (lf 102816082665643) (lf 1504246261309063182) (lf 1990771)) (node (node (lf 5570224147) (lf 123159664394326) (lf 5570224147) (lf 5570224147)) (lf 132503030849681) (lf 1744981) (lf 2048238)) (node (lf 120409073868947) (lf 138001260044443) (lf 123709890978005) (lf 3211591)) (node (lf 864779649745649808) (lf 98531217821732469624815622) (lf 1630362445917470794) (lf 15369109520))) (node (node (node (lf 112711552966797) (lf 12885426230) (lf 112711552966797) (lf 112711552966797)) (lf 11879686315) (lf 53331750412305) (lf 16443662517)) (node (node (lf 116558702747794) (lf 128657893703776) (lf 116558702747794) (lf 116558702747794)) (lf 92487031319405306755432466) (lf 5973401671) (lf 3375377)) (node (lf 8117414157133615939724) (lf 68723570810909) (lf 9298167940976811344076) (lf 3539291)) (node (lf 1384611) (lf 15638012103) (lf 8781713157805590528170) (lf 1875992)))) (node (node (node (node (lf 1105927) (lf 10603642910) (lf 1105927) (lf 1105927)) (lf 95668720124038) (lf 120410282221707) (lf 132507057627309)) (node (node (lf 113809185431687) (lf 131953878499386) (lf 113809185431687) (lf 113809185431687)) (lf 131403384971431) (lf 132506252353737) (lf 15571026104)) (node (lf 31337759285257) (lf 16443220149) (lf 14564384969) (lf 3326245)) (node (lf 35736342749213) (lf 1441187618913452080) (lf 123709555343520) (lf 3408241))) (node (node (node (lf 40133852274697) (lf 1335350) (lf 40133852274697) (lf 40133852274697)) (lf 8560118009301034123400) (lf 14832738507) (lf 1657386792527724592)) (node (node (lf 82209907429036952849072136) (lf 15033172035) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446957) (lf 133605092925651) (lf 1711436585126035516)) (node (lf 102815008792731) (lf 12953526441) (lf 990912328639266970) (lf 3506491)) (node (lf 53330676293657) (lf 11953940565911115726914) (lf 6913024039) (lf 3383707))) (node (node (node (lf 11476885643) (lf 16241680498) (lf 11476885643) (lf 11476885643)) (lf 129205167055019) (lf 113813078204559) (lf 134706483716275)) (node (node (lf 10134659219) (lf 138552827412566) (lf 10134659219) (lf 10134659219)) (lf 106114751733905) (lf 14564368595) (lf 3227907)) (node (lf 8043618172539877081226) (lf 1126003273486385306) (lf 139103053766869) (lf 3359055)) (node (lf 1008911880453079184) (lf 117661570236615) (lf 131407546245347) (lf 133050571571216))) (node (node (node (lf 17043571204107) (lf 14630469686) (lf 17043571204107) (lf 17043571204107)) (lf 12685025453) (lf 62128917192777) (lf 16980549813)) (node (node (lf 17044108140563) (lf 1876070) (lf 17044108140563) (lf 17044108140563)) (lf 837768498751226002) (lf 119311441649815) (lf 3522841)) (node (lf 17044242358287) (lf 139101174472891) (lf 9298154428528259072156) (lf 3473761)) (node (lf 1482921) (lf 15638143177) (lf 1941613) (lf 16912449560)))) (node (node (node (node (lf 2617434119) (lf 113260301500446) (lf 2617434119) (lf 2617434119)) (lf 3825606697) (lf 129206509461643) (lf 9298240007367613317292)) (node (node (lf 96217938911371) (lf 113262583201856) (lf 96217938911371) (lf 96217938911371)) (lf 1071953480082866318) (lf 8855446076609906966728) (lf 16980598971)) (node (lf 32437673631771) (lf 3825655831) (lf 1794139) (lf 3359023)) (node (lf 53328528793625) (lf 11806208974138999439392) (lf 133056209641634) (lf 3539313))) (node (node (node (lf 109962438246537) (lf 13825761358) (lf 109962438246537) (lf 109962438246537)) (lf 58827831877675) (lf 15906513101) (lf 132507057856689)) (node (node (lf 7674566190327676371080) (lf 119860592590926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783085) (lf 133605361377491) (lf 139104664395965)) (node (lf 102814874558603) (lf 1414163272303001642) (lf 1810525) (lf 3408193)) (node (lf 123705863954589) (lf 1745101) (lf 62129454243881) (lf 10939924496))) (node (node (node (lf 1155085) (lf 105564793733166) (lf 1155085) (lf 1155085)) (lf 8633859947400709554314) (lf 1071971074416656526) (lf 1126034063570518194)) (node (node (lf 12013756563) (lf 14630568026) (lf 12013756563) (lf 12013756563)) (lf 7084346957107568115856) (lf 14832836821) (lf 3350935)) (node (lf 103914654638235) (lf 35738222026797) (lf 139103053766813) (lf 3342673)) (node (lf 417827) (lf 7047028807) (lf 130307900334251) (lf 1335320))) (node (node (node (lf 43432789811215) (lf 835638) (lf 43432789811215) (lf 43432789811215)) (lf 15906349229) (lf 123709085573325) (lf 942135)) (node (node (lf 47832447000599) (lf 16108003440) (lf 47832447000599) (lf 47832447000599)) (lf 3825639475) (lf 972895731106496662) (lf 3490077)) (node (lf 1288046537603203086) (lf 139100906021021) (lf 12986944727638820388896) (lf 3211625)) (node (lf 1876149) (lf 50033081294923) (lf 68727060930637) (lf 102265050841116))))) (node (node (node (node (node (lf 1138823) (lf 15369207836) (lf 1138823) (lf 1138823)) (lf 30239724199943) (lf 99739700883462732043010058) (lf 139104396091627)) (node (node (lf 43432789794823) (lf 105565599039546) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899417126) (lf 114912858284177) (lf 16443580601)) (node (node (lf 118208171532423) (lf 16241279078) (lf 118208171532423) (lf 118208171532423)) (lf 12416622771) (lf 53332287348809) (lf 3490079)) (node (lf 87971601793174) (lf 139101174472861) (lf 123709890961617) (lf 3457387))) (node (node (node (lf 11208351879) (lf 15369224222) (lf 11208351879) (lf 11208351879)) (lf 15637749927) (lf 1053962173263995018) (lf 16040943791)) (node (node (lf 113811198697607) (lf 15369502784) (lf 113811198697607) (lf 113811198697607)) (lf 26941189365777) (lf 8855446076609772716176) (lf 16846250171)) (node (lf 50031738724379) (lf 11437233557518980268054) (lf 1558296054712582170) (lf 3162419)) (node (lf 35736342732825) (lf 106115490054304) (lf 1908965) (lf 3219847))) (node (node (node (lf 9597722763) (lf 1876131) (lf 9597722763) (lf 9597722763)) (lf 90067113590792198824411146) (lf 8707854109071898132620) (lf 1085498367919390896)) (node (node (lf 1204243) (lf 128656685744206) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 981902380739747986) (lf 1139548160517701820)) (node (lf 102815008776331) (lf 103916399648923) (lf 68725987057749) (lf 3178821)) (node (lf 123705863938193) (lf 56630151028807) (lf 1080992018976014504) (lf 113259361976336))) (node (node (node (lf 86321394720907) (lf 131953073193006) (lf 86321394720907) (lf 86321394720907)) (lf 4094042157) (lf 53331750412361) (lf 13724904574675183108148)) (node (node (lf 29139004497941) (lf 15033213024) (lf 29139004497941) (lf 29139004497941)) (lf 32439284424723) (lf 9003002018649834406036) (lf 3195149)) (node (lf 6936696433977169445004) (lf 68723839311925) (lf 139103322218653) (lf 3391835)) (node (lf 434217) (lf 99135754527527676485877768) (lf 138004481532075) (lf 14362001432)))) (node (node (node (node (lf 1335435) (lf 138548935098396) (lf 1335435) (lf 1335435)) (lf 96218610196615) (lf 129206509478091) (lf 139104127639725)) (node (node (lf 113809185431691) (lf 15369453626) (lf 113809185431691) (lf 113809185431691)) (lf 97318524510351) (lf 132506252353741) (lf 16376463544)) (node (node (lf 117658348609670) (lf 138554169589866) (lf 117658348609670) (lf 117658348609670)) (lf 12416622741) (lf 14564384981) (lf 3227941)) (node (lf 1318945) (lf 1581121) (lf 123709823844560) (lf 3342701))) (node (node (node (lf 13356032135) (lf 138549069316126) (lf 13356032135) (lf 13356032135)) (lf 12416524425) (lf 7315529805) (lf 62129722499121)) (node (node (lf 7600842271574581174410) (lf 138551351017536) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 62126769446959) (lf 63228026183699) (lf 1711436585663037532)) (node (lf 85231410240267290920763402) (lf 35737953443865) (lf 121510733373595) (lf 3359035)) (node (lf 53330676293661) (lf 614467) (lf 7047274567) (lf 3473789))) (node (node (node (lf 10403045515) (lf 15704809578) (lf 10403045515) (lf 10403045515)) (lf 96218878664843) (lf 1504246261309030414) (lf 64329148424243)) (node (node (lf 3422773267) (lf 14362132566) (lf 3422773267) (lf 3422773267)) (lf 106114751766673) (lf 5973385299) (lf 3162371)) (node (lf 120409073868939) (lf 846779546229620890) (lf 123709890977997) (lf 3342663)) (node (lf 1008894837821505680) (lf 118211393167559) (lf 1630362445917470762) (lf 9664512016))) (node (node (node (lf 774704907479523466) (lf 548918) (lf 774704907479523466) (lf 774704907479523466)) (lf 12684992683) (lf 62127843434513) (lf 139104664576213)) (node (node (lf 116560313360530) (lf 131956428636256) (lf 116560313360530) (lf 116560313360530)) (lf 133603213615283) (lf 5839151175) (lf 3490065)) (node (lf 8117414155484147122316) (lf 106115557187765) (lf 8265136760400524181660) (lf 3318163)) (node (lf 1417379) (lf 13490512009) (lf 9224444023324234301610) (lf 835608)))) (node (node (node (node (lf 1543626759) (lf 102265185058846) (lf 1543626759) (lf 1543626759)) (lf 1384489) (lf 129206375243915) (lf 9298240007368016167084)) (node (node (lf 96217938927759) (lf 133053390143546) (lf 96217938927759) (lf 96217938927759)) (lf 792729753094504590) (lf 123709085524113) (lf 16980599027)) (node (lf 84628054252200188107210772) (lf 9002857885867424759956) (lf 15101272277) (lf 3162407)) (node (lf 53328528793629) (lf 1441187618913452064) (lf 1013430876934635680) (lf 3457393))) (node (node (node (lf 92918464454791) (lf 12483584058) (lf 92918464454791) (lf 92918464454791)) (lf 1400875) (lf 15906480331) (lf 1657386792259289136)) (node (node (lf 114908697059469) (lf 835651) (lf 114908697059469) (lf 114908697059469)) (lf 35737416572945) (lf 118211795902611) (lf 14020088509751603462204)) (node (lf 120407194837147) (lf 105565532881064) (lf 1126020867820241050) (lf 3522875)) (node (lf 53330676293649) (lf 1679561) (lf 6912794663) (lf 9663873040))) (node (node (node (lf 13624369291) (lf 16912449571) (lf 13624369291) (lf 13624369291)) (lf 129205167022219) (lf 131405532717199) (lf 134706483585203)) (node (node (lf 10403111059) (lf 123159932829786) (lf 10403111059) (lf 10403111059)) (lf 132504104607913) (lf 14832804051) (lf 3260675)) (node (lf 1286173) (lf 1126002723126591642) (lf 121510733455517) (lf 3408207)) (node (lf 1008911880453062800) (lf 113263121064070) (lf 131407546245323) (lf 138548129792016))) (node (node (node (lf 17043571204103) (lf 15033172022) (lf 17043571204103) (lf 17043571204103)) (lf 11879686285) (lf 53331750363153) (lf 9298262528114529304756)) (node (node (lf 17044108140551) (lf 15704342629) (lf 17044108140551) (lf 17044108140551)) (lf 1089970077883973778) (lf 118211661586583) (lf 3244315)) (node (lf 1288047087694594070) (lf 139100906021045) (lf 9298167940976408625308) (lf 3490145)) (node (lf 1876137) (lf 14564270217) (lf 68727060930667) (lf 86871887822876)))) (node (node (node (node (lf 9597689991) (lf 117658348077086) (lf 9597689991) (lf 9597689991)) (lf 7046832169) (lf 129207314768011) (lf 16175194347)) (node (node (lf 113810124955787) (lf 117660629778496) (lf 113810124955787) (lf 113810124955787)) (lf 1071953480082833550) (lf 8265082710607389065360) (lf 16846315755)) (node (lf 50029859676187) (lf 30239992635415) (lf 51133398212635) (lf 3408175)) (node (lf 35736342749201) (lf 106115557171361) (lf 860261) (lf 3309941))) (node (node (node (lf 1138699) (lf 14630469667) (lf 1138699) (lf 1138699)) (lf 32438747488267) (lf 14027432077) (lf 132507057660081)) (node (node (lf 7674638247921714299016) (lf 123159127523406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524526737) (lf 120410953375891) (lf 139104127525053)) (node (lf 120407060603019) (lf 1414163272303001626) (lf 53332555817037) (lf 3473729)) (node (lf 106113677910161) (lf 1876173) (lf 13282128667113555558440) (lf 95667175669776))) (node (node (node (lf 15944059559947) (lf 113261375242286) (lf 15944059559947) (lf 15944059559947)) (lf 8633913990596238000266) (lf 1071971074416623758) (lf 1126034063570387122)) (node (node (lf 14161240211) (lf 128657491050586) (lf 14161240211) (lf 14161240211)) (lf 8855234388183685070992) (lf 16443449557) (lf 3482023)) (node (lf 121506840682651) (lf 35738222026781) (lf 139103322218709) (lf 3162451)) (node (lf 1368227) (lf 5973352521) (lf 138004616011947) (lf 442392))) (node (node (node (lf 43433863553039) (lf 15704342582) (lf 43433863553039) (lf 43433863553039)) (lf 15906218125) (lf 132505178595533) (lf 843863)) (node (node (lf 47830836371475) (lf 16242221170) (lf 47830836371475) (lf 47830836371475)) (lf 7852171315) (lf 118761685827734) (lf 3522845)) (node (lf 88521357615255) (lf 106115557138589) (lf 1585320401323098144) (lf 3309929)) (node (lf 1026919682631073954) (lf 58829979623499) (lf 68727060930605) (lf 105563585773596))))) (node (node (node (node (node (lf 1204359) (lf 10469818396) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 99740291179273090748661770) (lf 132507057873101)) (node (node (lf 43433863667727) (lf 113262180548666) (lf 43433863667727) (lf 43433863667727)) (lf 1360113478899417102) (lf 132506252353743) (lf 16443449529)) (node (node (lf 86871553228934) (lf 16912449638) (lf 86871553228934) (lf 86871553228934)) (lf 12685058227) (lf 53332287332377) (lf 3522847)) (node (lf 87971601793166) (lf 9298023808194401697964) (lf 123709890961569) (lf 3178861))) (node (node (node (lf 13355835527) (lf 10604036126) (lf 13355835527) (lf 13355835527)) (lf 12416589993) (lf 1053962173398212746) (lf 16040714415)) (node (node (lf 113811198828687) (lf 12885737536) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622121) (lf 1728595) (lf 16846119099)) (node (lf 50029859659795) (lf 1515577) (lf 1558295504352788506) (lf 3309875)) (node (lf 53328528777241) (lf 106115489988768) (lf 1941733) (lf 3375485))) (node (node (node (lf 10403029131) (lf 835619) (lf 10403029131) (lf 10403029131)) (lf 90068884478223274941366282) (lf 1695823) (lf 1085498367650955440)) (node (node (lf 1812127763) (lf 131955220676686) (lf 1812127763) (lf 1812127763)) (lf 106114751783057) (lf 1089988771796639890) (lf 1139544861982818492)) (node (lf 120407194820747) (lf 103916399583387) (lf 68725987057741) (lf 3293509)) (node (lf 123708011454621) (lf 56630687948871) (lf 1925227) (lf 119856431841296))) (node (node (node (lf 112709673787531) (lf 138550143057966) (lf 112709673787531) (lf 112709673787531)) (lf 7315267629) (lf 62127843434569) (lf 16980549875)) (node (node (lf 46731190542357) (lf 15369764960) (lf 46731190542357) (lf 46731190542357)) (lf 63225878470707) (lf 1761367) (lf 3326221)) (node (lf 8117288054694580748428) (lf 68723839311917) (lf 139103053717661) (lf 3473755)) (node (lf 434221) (lf 14027399367) (lf 9224444023324234498250) (lf 14630469656)))) (node (node (node (node (lf 1335443) (lf 10603487262) (lf 1335443) (lf 1335443)) (lf 95668787273890) (lf 113813212455051) (lf 139104396091597)) (node (node (lf 87420906365063) (lf 12483084346) (lf 87420906365063) (lf 87420906365063)) (lf 131403519221931) (lf 123709085556881) (lf 16376332472)) (node (node (lf 31337759301653) (lf 138554572243056) (lf 31337759301653) (lf 31337759301653)) (lf 16443187381) (lf 123709622509769) (lf 3260709)) (node (lf 18144022470681) (lf 35738221944865) (lf 123709823844512) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 11678277678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637881001) (lf 7315628109) (lf 1657386792527921232)) (node (node (lf 44533509398541) (lf 13825065027) (lf 44533509398541) (lf 44533509398541)) (lf 62125695688721) (lf 102158438002440724053245970) (lf 1711436585663037500)) (node (lf 87421711769747) (lf 11511025036863824265240) (lf 120410684874907) (lf 3391803)) (node (lf 35736342700049) (lf 680003) (lf 7047274535) (lf 3506557))) (node (node (node (lf 11476787339) (lf 16107044899) (lf 11476787339) (lf 11476787339)) (lf 129205167038635) (lf 1504245711217672206) (lf 138005152948435)) (node (node (lf 5570256915) (lf 131955757547606) (lf 5570256915) (lf 5570256915)) (lf 132504104607917) (lf 7852433491) (lf 3187075)) (node (lf 8043492070650799079562) (lf 1126003273486450858) (lf 139103322218715) (lf 3375433)) (node (lf 1008911880453079196) (lf 118210990497927) (lf 1630362445917274154) (lf 128652524994576))) (node (node (node (lf 918828891648401546) (lf 13825065014) (lf 918828891648401546) (lf 918828891648401546)) (lf 11611234445) (lf 62128917192781) (lf 139104664576181)) (node (node (lf 116560313417877) (lf 138553498501216) (lf 116560313417877) (lf 116560313417877)) (lf 133602810945683) (lf 119311441748167) (lf 3522833)) (node (lf 8117414157133615890572) (lf 106115557187757) (lf 9298167940976811344028) (lf 3375457)) (node (lf 1482915) (lf 14564335817) (lf 9224435015574619766954) (lf 15704342552)))) (node (node (node (node (lf 2617368583) (lf 105563719991326) (lf 2617368583) (lf 2617368583)) (lf 3825541159) (lf 129207314800843) (lf 8855504637150434525356)) (node (node (lf 113810124972175) (lf 138550948364346) (lf 113810124972175) (lf 113810124972175)) (lf 1071953480082866342) (lf 132505178546321) (lf 16980599019)) (node (lf 84628054252200188107210760) (lf 3825655859) (lf 15101272265) (lf 3244331)) (node (lf 18144022437905) (lf 1441187618913386528) (lf 1859683) (lf 3482023))) (node (node (node (lf 109960827576454) (lf 12885426211) (lf 109960827576454) (lf 109960827576454)) (lf 32438747504683) (lf 13758980237) (lf 132507192107185)) (node (node (lf 97317584773263) (lf 15704342595) (lf 97317584773263) (lf 97317584773263)) (lf 62126769446953) (lf 133605361361107) (lf 139105067245757)) (node (lf 102814874558611) (lf 1531963) (lf 1126020867820175514) (lf 3350935)) (node (lf 88521357631633) (lf 1745097) (lf 1908841) (lf 85771570872336))) (node (node (node (lf 13624500363) (lf 16912769148) (lf 13624500363) (lf 13624500363)) (lf 6862972516324592599178) (lf 1071971074416656582) (lf 133605898215603)) (node (node (lf 12013723795) (lf 14630559834) (lf 12013723795) (lf 12013723795)) (lf 132503030800529) (lf 16443416787) (lf 3293443)) (node (lf 85837127663781805736280084) (lf 1548349) (lf 139103053766861) (lf 3457359)) (node (lf 319523) (lf 117661167575174) (lf 131407546245291) (lf 10469212184))) (node (node (node (lf 43431850270727) (lf 827446) (lf 43431850270727) (lf 43431850270727)) (lf 15906250925) (lf 62128917192721) (lf 942183)) (node (node (lf 30238650343447) (lf 15705350250) (lf 30238650343447) (lf 30238650343447)) (lf 1089973376418857106) (lf 118761685926086) (lf 3375389)) (node (lf 1288047087694594062) (lf 103916399599773) (lf 1843297) (lf 3514795)) (node (lf 1482925) (lf 15638012041) (lf 68726792478797) (lf 10940022812)))) (node (node (node (node (lf 10134560903) (lf 119857371365406) (lf 10134560903) (lf 10134560903)) (lf 7046897705) (lf 1053962173398221003) (lf 16175194319)) (node (node (lf 113811198697611) (lf 119859653066816) (lf 113811198697611) (lf 113811198697611)) (lf 1071952929991475342) (lf 8855378520966094717072) (lf 16846315739)) (node (lf 32437539397651) (lf 3691405351) (lf 1558296054712647754) (lf 3457327)) (node (lf 53328528793617) (lf 106115557105825) (lf 893029) (lf 3342709))) (node (node (node (lf 1812062219) (lf 14631067738) (lf 1812062219) (lf 1812062219)) (lf 58827831894059) (lf 15906611405) (lf 132506789224625)) (node (node (lf 7674638256168252850316) (lf 13825253454) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849709) (lf 133605092909203) (lf 1139548161054703836)) (node (lf 120409073885339) (lf 1414163272302936090) (lf 68725987057755) (lf 3506497)) (node (lf 123705863954577) (lf 1876181) (lf 16175145161) (lf 9664118800))) (node (node (node (lf 24740957921293) (lf 123156980039726) (lf 24740957921293) (lf 24740957921293)) (lf 3288703019) (lf 1071970524325265550) (lf 1099011914909499570)) (node (node (lf 14161436819) (lf 131956025983066) (lf 14161436819) (lf 14161436819)) (lf 8855301943827363070096) (lf 14564368533) (lf 3514795)) (node (lf 103914654638229) (lf 68723839311931) (lf 123709890928797) (lf 3277139)) (node (lf 1400995) (lf 7047094345) (lf 131407411962059) (lf 12482723864))) (node (node (node (lf 25840603750411) (lf 16107044918) (lf 25840603750411) (lf 25840603750411)) (lf 8707709976289488486540) (lf 114912858316945) (lf 843831)) (node (node (lf 47832447049751) (lf 16913309820) (lf 47832447049751) (lf 47832447049751)) (lf 4094107701) (lf 118211594469526) (lf 3359007)) (node (lf 88521357615247) (lf 139101174472885) (lf 1585320401323032608) (lf 3342697)) (node (lf 1368103) (lf 58829979639883) (lf 110016382146554406048989228) (lf 113260167282716))))) (node (node (node (node (node (lf 1335431) (lf 128653330300956) (lf 1335431) (lf 1335431)) (lf 56628003266567) (lf 99740291233316286277107722) (lf 132507057873069)) (node (node (lf 81605370723237347941498886) (lf 119859250413626) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1360113478899384334) (lf 123709085573265) (lf 15638143161)) (node (node (lf 117658348609682) (lf 131957099724906) (lf 117658348609682) (lf 117658348609682)) (lf 16443154611) (lf 53332287234073) (lf 3178789)) (node (lf 87971601760398) (lf 9298010295745849426076) (lf 123709890896033) (lf 3244397))) (node (node (node (lf 11208417415) (lf 128653464518686) (lf 11208417415) (lf 11208417415)) (lf 11879653513) (lf 1679437) (lf 1080995317913600174)) (node (node (lf 7600770206283894702214) (lf 128655746220096) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 26941189333009) (lf 63228026200147) (lf 9298289549712696230074)) (node (lf 50029859659787) (lf 35737953558553) (lf 121510733439179) (lf 3359031)) (node (lf 35736342732817) (lf 106115221553312) (lf 2007269) (lf 3391869))) (node (node (node (lf 11476770955) (lf 1335398) (lf 11476770955) (lf 11476770955)) (lf 90068884532266470469812234) (lf 1504246261309063238) (lf 1085497268139327664)) (node (node (lf 3422740499) (lf 138552290541646) (lf 3422740499) (lf 3422740499)) (lf 132504104607919) (lf 1089990970819895442) (lf 2056431)) (node (lf 120409073901723) (lf 102816351084699) (lf 68725987057693) (lf 3342661)) (node (lf 123708011454609) (lf 56630151012359) (lf 59930564976683) (lf 123154966773776))) (node (node (node (lf 112710479126669) (lf 12482723894) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 62128917192783) (lf 16443662549)) (node (node (lf 117108525670547) (lf 15033221216) (lf 117108525670547) (lf 117108525670547)) (lf 92487031301390908245950482) (lf 5973401683) (lf 3244303)) (node (lf 8117414157133615939732) (lf 68723839311901) (lf 139103053652125) (lf 3490139)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 9224444023324234498218) (lf 15033171992)))) (node (node (node (node (lf 89070240874630) (lf 10940039198) (lf 89070240874630) (lf 89070240874630)) (lf 92370185240710) (lf 129207314784459) (lf 139104396091565)) (node (node (lf 96216999387271) (lf 128655343566906) (lf 96216999387271) (lf 96216999387271)) (lf 96218744414351) (lf 132505178579089) (lf 134155989614776)) (node (lf 48932092846103) (lf 12685058197) (lf 15101272279) (lf 3309861)) (node (lf 18144022470673) (lf 11806208974138999439392) (lf 123709823778976) (lf 3375473))) (node (node (node (lf 13745036271623) (lf 442403) (lf 13745036271623) (lf 13745036271623)) (lf 15637749897) (lf 14027432139) (lf 1657386792527921200)) (node (node (lf 82209907429036952849072140) (lf 14630469699) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416605713) (lf 120410953392339) (lf 1711436585662906428)) (node (lf 87421711769739) (lf 12953526453) (lf 1126020867820241098) (lf 3473723)) (node (lf 53328528744465) (lf 696393) (lf 6913024071) (lf 3539325))) (node (node (node (lf 13624270987) (lf 16107462768) (lf 13624270987) (lf 13624270987)) (lf 102816082649227) (lf 131405666967695) (lf 134706483716307)) (node (node (lf 5570453523) (lf 133055269191766) (lf 5570453523) (lf 5570453523)) (lf 132503030833297) (lf 7852466261) (lf 3195139)) (node (lf 8043618171440365453450) (lf 1126003273486450842) (lf 123709890977949) (lf 3162443)) (node (lf 8265006124671624773776) (lf 118211393151111) (lf 1630361895557480490) (lf 131951059927056))) (node (node (node (lf 1171471) (lf 14362001462) (lf 1171471) (lf 1171471)) (lf 15906218155) (lf 53331750395921) (lf 16980549845)) (node (node (lf 1237015) (lf 835685) (lf 1237015) (lf 1237015)) (lf 133603213598867) (lf 119311441748119) (lf 3211543)) (node (lf 1302559) (lf 106115557187741) (lf 9298167940976811278492) (lf 3408225)) (node (lf 1417385) (lf 15638077641) (lf 9224444022773874507946) (lf 16107044888)))) (node (node (node (node (lf 4764852231) (lf 10603749406) (lf 4764852231) (lf 4764852231)) (lf 7046766631) (lf 120410416439435) (lf 9298226494919463764140)) (node (node (lf 113811198713999) (lf 12885450816) (lf 113811198713999) (lf 113811198713999)) (lf 8781442908838841073806) (lf 132506252353681) (lf 16980599003)) (node (lf 1269787) (lf 3825655847) (lf 1008925627905638600) (lf 3309867)) (node (lf 35736342749209) (lf 1441187618644951072) (lf 128658163130530) (lf 3506545))) (node (node (node (lf 109962438189190) (lf 12886237248) (lf 109962438189190) (lf 109962438189190)) (lf 58827026571307) (lf 14832771277) (lf 132507192074417)) (node (node (lf 114909770817679) (lf 117661569302606) (lf 114909770817679) (lf 114909770817679)) (lf 62126769446929) (lf 133604958691475) (lf 139104664527037)) (node (lf 120407060603027) (lf 33539064422427) (lf 1126020317460381850) (lf 3375425)) (node (lf 106113677910173) (lf 1876169) (lf 62129454243913) (lf 86871082516496))) (node (node (node (lf 7453250302387237781643) (lf 11677384750) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8633913991695816810658) (lf 936862535504150670) (lf 1126034063570518226)) (node (node (lf 14161207443) (lf 15369715802) (lf 14161207443) (lf 14161207443)) (lf 132504104607889) (lf 14295916693) (lf 3326211)) (node (lf 85837127663781805736280076) (lf 35738222026805) (lf 121510733389981) (lf 3490127)) (node (lf 352291) (lf 1646665) (lf 130307900334283) (lf 10603446296))) (node (node (node (lf 25840603766799) (lf 1876022) (lf 25840603766799) (lf 25840603766799)) (lf 12684992653) (lf 101553310987325458780586000) (lf 942167)) (node (node (lf 47830836387863) (lf 16107044965) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 118761685926038) (lf 3391773)) (node (lf 1288047087694561294) (lf 139100906021037) (lf 1585320401323098192) (lf 3539297)) (node (lf 1876141) (lf 1663051) (lf 68726792478765) (lf 10469425180)))) (node (node (node (node (lf 13355786375) (lf 123155906297886) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 981897982156300426) (lf 16175194287)) (node (node (lf 96217938911367) (lf 123158187999296) (lf 96217938911367) (lf 96217938911367)) (lf 1450033) (lf 8855446076609906966672) (lf 16846315707)) (node (lf 50029725442067) (lf 3691405335) (lf 12765561280206010400794) (lf 3506479)) (node (lf 53330676293663) (lf 106115288670369) (lf 958565) (lf 3252619))) (node (node (node (lf 5033287691) (lf 15033172003) (lf 5033287691) (lf 5033287691)) (lf 58827026554891) (lf 14832738445) (lf 1085498367919587536)) (node (node (lf 7674638256168252850312) (lf 15369617486) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783081) (lf 133605361344659) (lf 1139548161054703804)) (node (lf 102815008776339) (lf 1414162721943142426) (lf 53332555816989) (lf 3522881)) (node (lf 123708011454623) (lf 125358554317000) (lf 16175145129) (lf 102264245534736))) (node (node (node (lf 9887797121270329483274) (lf 15369355310) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 4094009387) (lf 1712209) (lf 1126033512673722546)) (node (node (lf 7748434236364146507923) (lf 133055537627226) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 16443482325) (lf 3547567)) (node (lf 103914654638221) (lf 68723570860085) (lf 139103322218701) (lf 3342675)) (node (lf 1466531) (lf 7047159881) (lf 131407411962027) (lf 12885426200))) (node (node (node (lf 43432789794827) (lf 16241279030) (lf 43432789794827) (lf 43432789794827)) (lf 1433647) (lf 123709085573321) (lf 712759)) (node (node (lf 84023517546404981246148614) (lf 15704342630) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7852204085) (lf 1777753) (lf 3408159)) (node (lf 88521357582479) (lf 106115557073053) (lf 1585320401054597152) (lf 3359083)) (node (lf 30239724216359) (lf 50033081278475) (lf 110016824868412175078228012) (lf 119857237147676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2172487c4b909e9 0x17fa42ec7c7055a 0xadc42c45ff8b3a 0xaac3e04859855a) (w 0x111a3ddc8590f76 0xfb41df485988ce 0x244e3d886fc9223 0x245e0b989158e6e)) (q (w 0xe5248cc7b10e6d 0x4a40b9491b922a 0x247e23e8458923b 0x1cf239fc6df0e7d) (w 0x248638183970dba 0x1c62491c117069d 0x244c3b649258f62 0x1caa494c177124f))) (q (q (w 0x11d43e5472b8f62 0x246438c492b9202 0x24be20a852e925b 0x2442498c02108b5) (w 0x24d622d8933885e 0xefa49bc7b10f1d 0xefa23ec47d0906 0x1b7c3824939881a)) (q (w 0x1e5c3ba86ea8e0b 0x24ee128829c8dd7 0x1e3a49ec23306a1 0xaac1cb493f924a) (w 0x1c743ca87009283 0x11d40d7857e9287 0x251e0948174928b 0x24d422e4949833e)))) (q (q (q (w 0x252e11e8284926b 0x25360cf819b0f8d 0x253e0ef82ef001d 0xb9c38387a10e45) (w 0xd741c8472383ce 0x191421c864092a3 0xfb427d49538d8e 0x250c0ba495587ca)) (q (w 0x248e1aa892292af 0x25660cc80f502ed 0x1afa4adc30305e1 0x1cda4aec26b04de) (w 0xe4c19c895f8e56 0x61a4b0c19f06ba 0x180c31f4963837e 0x1b6c38e828692cb))) (q (q (w 0x25a60bb870112cf 0x163c4b5c4d11265 0x25b629a85330b1a 0x5da4b7c6650cb5) (w 0x1dba48ac395122a 0x16424b8c7a70f52 0x2940c24973890a 0x25de04c800e92eb)) (q (w 0x21924bcc8571062 0x1e924bbc85512ee 0x1dd43b9497b8dc2 0x15f44bfc73d12fb) (w 0x1d563ca87549303 0x1d5a4c1c4910b21 0x112c3abc71f0eea 0x25ec37e4985850e))))) (q (q (q (q (w 0x25ee493857c8dfb 0x261e3d387a90e71 0x1db44c4c7b10ec1 0x263636e87309317) (w 0x1bfc4c7c7a90e59 0x26364c687669323 0x1e9241ec83d001d 0x215400749939312)) (q (w 0x20de41b800e932b 0x3a420c841001d 0x9c41c348339066 0x1d1a4cbc3a3074e) (w 0x266638883b10db2 0x156c4cdc47f077d 0x26762c685910abe 0xefa4cdc54b1335))) (q (q (w 0xe922afc55f0ab6 0x102429a499f84ea 0x268e4bf83949343 0x1cea38ec6db0e39) (w 0x26c45d496792ce 0x1c6414349a59082 0x11e41df47198dc2 0xefc421800e934f)) (q (w 0x1c9e3d887269087 0x1af24d4c2df0675 0x206a4d5c5a50b4e 0x20c400749ad8cfe) (w 0x1c8636f87209063 0xefa4d7c2b90749 0x1ea43d349b18aaa 0x1b7636e87028f4f)))) (q (q (q (w 0x612381c22303f5 0x26d60a189b38136 0xec24dbc0a50531 0x169c35f49b98e86) (w 0x21540fd49bb8b4a 0x1b64388485591fa 0x2640c246d983ce 0x26f6332868c8e23)) (q (w 0x1a442d386690e05 0x1962381c1db0d1a 0xdc41a749bf8b4e 0xa1c492876c9383) (w 0x50c09f883c9387 0x2640c449c5828e 0x9442f549c78286 0x2940c449c98d46))) (q (q (w 0x273616383a09397 0xe524e7c6650cb1 0x5040c149d192ce 0x1d463d8875093a7) (w 0x275e22589d58eda 0x116a4ecc7a90ec5 0xb1c48649db8796 0x1994344486590ca)) (q (w 0x277e3aa870093bb 0xb341d249e18896 0xd741ad880a93c7 0x279e490817693cb) (w 0x3a416c82d001d 0x169c32b48399072 0x12cc27b49e98b42 0x19ec33a88ce8967)))))) (q (q (q (q (q (w 0x168c2d3868a919f 0xfb41f8864493d7 0x27be36d879293db 0x2004476854111a5) (w 0x9ac13c85ea93e3 0x169421c861893e7 0xed41dc84a293eb 0x1ec63d8877e8947)) (q (w 0x27de1b0823d0679 0xe5a4fcc2a9072d 0x24fc31749fb92ce 0x27fe217842293fb) (w 0x172c31789370efd 0x190421c8616926f 0x28060f9822d0c8a 0x14cc29b84310841))) (q (q (w 0xb62502c0a51407 0x8841064a07844a 0x28264c38392841b 0xcea505c5a50c2d) (w 0x1b2a506c39312be 0x43838a0f8f42 0x8dc11f8a1183ce 0x271404687c49427)) (q (w 0x8f41444a15828e 0xa144968394942f 0x1b3436580009433 0x1b361f283d48d97) (w 0x1e423bfc77f0b99 0x1b843bf4a1b8f4e 0x2876014845a8eff 0x1b3622e86cd08b1)))) (q (q (q (w 0x1c6a50fc26904b5 0x15ca396c72d0f52 0x257c1c94a2189a6 0x28964af833c9447) (w 0x7c416983870741 0x51c299438783de 0x28a60db83a2944f 0x1cca515c481077d)) (q (w 0x17c435846df8dbe 0x7842d085988e67 0x28b639587a48b33 0x17ba517c41508b9) (w 0x1cea518c04d009e 0x1af236dc7930db6 0x1340c247938c06 0xc9c3f34a3380a2))) (q (q (w 0x15462a889b0946b 0x60a4d8c9fd0509 0x14a41a849fd81ae 0x28e63ca8782946f) (w 0x28ee13582710531 0x173210fc21f0531 0x1ea43c04a3d847a 0x18ee31d86148f03)) (q (w 0x1d6a49fc93f0509 0x1d3a3adc7430f42 0x100c3a1874f8f42 0x6fc0c144038762) (w 0x266e2a4899a947f 0x302520c4850b15 0xdc436043f387e6 0x218c15487ce9487))))) (q (q (q (q (w 0x291613f82ab10c7 0x1ac2431c7bb10c5 0x14241df4a478be6 0x292627e84f70796) (w 0x13dc525c3e707a5 0xf2c27d4a4d89fa 0x12e429b4a4f8a1a 0x17cc3184a518d3a)) (q (w 0x29562a583be94a7 0x13f252bc3610ff5 0xefa52cc0270056 0x255427b8a5b89b2) (w 0xf2c22a4a5d886e 0x29860a0818894bf 0xefa4b5c96b09f5 0x14341df4a6389b6))) (q (q (w 0xf3c27e4a658a12 0x29a628a83be94cf 0x19ca535c4d3077d 0x19ce3448691061a) (w 0x1a22536c54914a9 0x1a42537c5b50cc2 0xcca538c3250b6a 0x8b42e14a738606)) (q (w 0x1a4253ac6890d1a 0xb741128a778452 0x29e614d829d0496 0x29ee3d58a390b99) (w 0x267a4d3c47f134d 0x11724cfc9f504f2 0x3a53ec625014a 0xc241d247d98fb2)))) (q (q (q (w 0x1e943584a7f874e 0xdc05c46e18dc2 0x22405e82d11503 0x450787429507) (w 0x384018802f0762 0x684089811501ca 0xbc418283a28227 0x188c2cb411592b6)) (q (w 0xb841718a108e87 0x7a60f4800e85c3 0x612171c491077d 0x10dc2c64a0f8112) (w 0x34c4b14a858b22 0xdb41a84963830a 0x26664cc81e6950f 0x2a262c783ed0b19))) (q (q (w 0x216a545c4db0d79 0x218c30e87c30552 0x2240de818490b7 0x165e2d08596951b) (w 0x15ea547c0d70211 0xee42b749a39346 0x11d42bf456d8ada 0x2a463ba87968adf)) (q (w 0x195a549c4b909ed 0x12d42998a9589be 0x17042888688952f 0x1a24116868c9533) (w 0x13f41f384f69537 0x2a7e03b87bc953b 0x10fc05d4aa190ae 0xb1414c4aa3886e))))))) (q (q (q (q (q (q (w 0x2a9e493857a954b 0x2aa629b84310a65 0x5d2555c7a90dfd 0x66c19d8aad9322) (w 0x12342c74aaf86ba 0x264419e4ab1838e 0x2ad628784f69567 0x14cc29780530841)) (q (w 0x2ade1b383928843 0x162c2c681c30939 0x185a55cc3b9076a 0x1b843b04617887a) (w 0xb4c32046e18a3a 0x2af62f985c89577 0x2afe00f83eb006d 0x24743b1caab0ec5))) (q (q (w 0x29a2555c1290a46 0x122c1714a698a26 0xff408d852285c7 0x18fc13a86168917) (w 0x1e543b24ac18c8a 0x249c2bf47838f06 0x1e4234879582ea 0x2b1608c81729587)) (q (w 0x1f52563c69f0d91 0x1af2564c7b3031e 0x6c01b4acb8d26 0x148a00dc0c1017a) (w 0x87c14e4acd8a7a 0x1162567c625043f 0x15ea568c0530096 0x2b562908ad39316)))) (q (q (q (w 0x6123b9ca910ee5 0x27542234a918266 0x218256cc57f15af 0x18b256dc8570cfa) (w 0xe0c1d14add88ce 0x2b863b7857a95bf 0xec227cc3d309f1 0x1a6c36447478e8e)) (q (w 0x2b9604d818895c7 0x1aaa573c9870d61 0x94c4a74ae992e2 0x249e493817295d7) (w 0x2bb63bb873f156d 0x2bbe27a802909ed 0x1152578c45f08a9 0x1172579c459004a))) (q (q (w 0x2bd653383cf0042 0xcea576caed0af5 0xb4c1d04af786c2 0x2bbc1e984f495f3) (w 0x115457983d495f7 0x2bfe233863095fb 0x29d2580c4ff0af5 0x143c2c54b038a1e)) (q (w 0x2c1e3108afc960b 0x2c2621e84390b15 0x1aaa585c61b0d91 0x2b2a586c62d1436) (w 0x1db42be4b0f8cca 0x2c4e31086c89623 0x14ba58ac129067d 0x170a58bc40f0a96))))) (q (q (q (q (w 0x19843574b198446 0x2c7609485229637 0x2a123a2c7450761 0x143c57d4b1f837e) (w 0x2c8e30d8ae29643 0x2c9622489d50af9 0x2c9e234819d00f2 0x15fa1d8c75b0761)) (q (w 0x1dd43b3475b93ae 0x275e0a585368ecf 0x2c4a3b0c9190ec1 0x142457d49198d36) (w 0x179402a841e9653 0x156c5654b2b8bce 0x2cbe03c8174965b 0x5d2598c327072d))) (q (q (w 0x107a4f0c07913c2 0x7842cb4b3380a6 0x8460ed82108b2f 0x952179c1df05e5) (w 0x77412b425583ba 0x96e0ee825a84af 0x83a12cc1dd04b1 0x77c17a420f83b6)) (q (w 0xbc60ef82f085eb 0x170a30ac5a50c29 0x169430c45c38b46 0x184e2d286128c33) (w 0x218a4adc1df12b5 0x76c10648638716 0x287e0ee8a1e841b 0x9123a1c1e10e85)))) (q (q (q (w 0xea41e4424583ae 0x101e1d584068793 0x91a202c3ab0809 0x166c2dd424783ae) (w 0x198e2cf86628b77 0xb9a174c1d905d1 0x167430042e783b2 0x17f62ce85fc8c03)) (q (w 0x90a256c3ad0959 0x754104424383ae 0x18ee2d2863a8413 0x45242dc38b10b5) (w 0x1a7454b411583be 0x1c8e0ec8722952f 0x284a55cc55d1571 0x26453c4a1383ae))) (q (q (w 0x1b5636a800094f3 0x236bc6d70001 0x1b4400046cf8d9e 0x636980008da3) (w 0x79a369c70703cd 0x1c2c0f347078e12 0x1c2e38681e68e13 0xf8a0f3c70f03cd)) (q (w 0x1ea437b43e38e9a 0x1be63ba86f88def 0x1bc2376c7410dd9 0x1d0437d46f18e82) (w 0x1c363d087128df7 0x1b3a371c7a30dc5 0x1e8c38346cf8f46 0x1b463cf86d08e0f)))))) (q (q (q (q (q (w 0x2384c79f0e11 0x1e3438540018f1a 0x1b563b586d48e17 0x1b92387c76b0e89) (w 0x1cd436b46e58e6a 0x76e0ed800e8daf 0x3a0f6c1ed001d 0x77400741e183c2)) (q (w 0x77e0ef800e83bb 0x3a0f5c1eb001d 0x211c0074713901e 0x1d06428800e8e6b) (w 0x3a3a2c84f001d 0x212c007474d8fea 0x3e3dc800e8ed7 0x7ea003c00703f5))) (q (q (w 0x340fd400b8016 0x7ee2d08742801b 0x24ba31dc4390c75 0x67456147438d42) (w 0x1e36218858a8eeb 0x2bda3cfc9d90ea5 0x1a4c36447a18246 0x2c00381de8f47)) (q (w 0x1ee61ad83928f53 0xe7c3fac43d0c85 0x211e0288258901f 0xd4c1a7826b04b1) (w 0x213e00480db1097 0x214635789230a41 0x1732491c73f0729 0x1b6c318492f866e)))) (q (q (q (w 0x171c3594ac3872a 0x27643d3833d0a46 0x1d8c0ba46b3931e 0x2cd62048afc95ef) (w 0x197a54ac4d31529 0x5d259bc65909aa 0x2cee2268b3993be 0x1bc59ec1170309)) (q (w 0x11540278422967f 0x9d45054b4188b6 0x14925a1c63f0c8a 0x9e430a4b458ec6) (w 0x1b62596cb2d0d82 0x264c2914b4786ca 0xd842a081230d62 0x2d2e1bf83a49693))) (q (q (w 0x18c25a6c5410915 0x35c2614b4f93de 0x2d4e06e84c296a3 0x3aa2cac5950cbd) (w 0x5940b480d1061e 0x70c2c740d18306 0x9625aac561091a 0x286c3564b57809a)) (q (w 0x2d6e14f839496b3 0x20b2556caad0679 0x20b6005800d000e 0xb7c5aec4a50cb5) (w 0x2ce659c844896bf 0x2ce25b0c005029d 0x16525b1c07908d6 0x14ba2cac2df094a))))) (q (q (q (q (w 0x1a7458284b9085e 0xd541d24b658a96 0x1aba5b4c29f16cf 0x1cfc1c94b6b8f4e) (w 0x2dbe4c9852096db 0x1bfa5b8c9870d5d 0xc9c55b4b6b96d6 0x17cc1fe86e096e7)) (q (w 0xcbc198882c96eb 0x1d8c2904b7790be 0x1ac42f8864296f3 0x2dbc3574b7b853e) (w 0x11325bec12316df 0x1cfc1cc4b7f8eaa 0x192c29043998f5e 0x1b02325c6af0f42))) (q (q (w 0x9bc30c4b8186f2 0x2e1607784fa9707 0x1dea5c3c02303b5 0x1c3c3c44b898e1e) (w 0x2e2e13387898bfa 0x26625c6c08d030d 0x1ab24ccc5fb0bf2 0xdb41d24b8f8f4e)) (q (w 0x17cc3164b91859a 0x2e5625284f69727 0x192e2a081230c95 0x2e5e1cb86db0c65) (w 0x2e6608d85410a41 0x13f25cdc29f0749 0x217c4164b9d804a 0xec61d884ac905b)))) (q (q (q (w 0x129442fc3fd0a39 0x2e8600b83c8973f 0xefa5d1c97d0aed 0x14725d2c5650ace) (w 0x1b643c54ba7894a 0x2a2e26c8a8a8f17 0x1aaa5d4c1b10725 0x129427a4bab8be6)) (q (w 0x131a5d6c51d0782 0x2ebe27d84f501ae 0x14822fec7870bf9 0xb5c1d24bb1894a) (w 0x190c1f786409767 0x11245d08446976b 0x1d743a484ad075e 0x606680010d9e))) (q (q (w 0x1a4c33584b10cad 0x1d263368658875f 0xe9a5d0c1c10749 0x101a5dbc1c105ae) (w 0xfe2258447007e 0x2592203c4350171 0x1b643be49658c36 0x2ee64b8857a8efb)) (q (w 0x25fc2bd4bbb8d5e 0xd745b68776977b 0x4ee09d8a5096db 0x2efe0a5841b0a69) (w 0x2f061a9837704b1 0x2f0e077870502e5 0xbca5e2c37106a1 0x2f1e1a98351060a)))))))) (q (q (q (q (q (q (q (w 0x25925e4c97b02e5 0xd4a5e5c3ed07e2 0x4e41a84bcd929e 0x163a5e8c253179f) (w 0x3744274bd385c6 0xdb41268350909f 0x2f4c284858c97ab 0xed41f28bae97af)) (q (w 0x2f6e35086c897b3 0x2f7637f89d91731 0x1e725bccb7902e5 0x154c1df4bdf8db2) (w 0x10f45c145538aae 0x1a2a5c1c5e50bde 0x1c541224be18cc2 0x1d3c4dc42458e12))) (q (q (w 0x25c43584715807e 0x2f8e2a383610afa 0xefa35ec60d0d79 0x142c1df4be58b7a) (w 0x14042bb4be78a22 0x10dc48845018a86 0xd741c9491189b2 0x2fae1ae839497d3)) (q (w 0x19ce1da83ef0ce5 0x27bc3558a6f0c59 0x29be3b787a70ee2 0x268a5f6c6a30d91) (w 0x1a543644bef86ba 0x2fce4c5852297e3 0x197a504ca090d5d 0x189c3644bf5897e)))) (q (q (q (w 0x2fe63b9857c97ef 0x14ba5fdc0f502e5 0x2c3a5fec43d0866 0x3bc27e4bff8aaa) (w 0x12e45fe8be69803 0xfa457d4bfd8d3a 0x301621b83be9807 0x196a5c9c4671725)) (q (w 0x2ffa603c66905d6 0x15aa5fecbe717fa 0x199458786bf06f2 0x18345874bff8d26) (w 0x2d4c32c460d877e 0xdb41d04b538cae 0x302e0c58a089813 0x192a606c0030209))) (q (q (w 0x6d40c2464b86c2 0x8a42e14c0f812a 0x304e04a81849823 0x2bf622a83e715f9) (w 0x13ea60ac62117e1 0x29d2498c3cf1262 0xefa60bc3b50cde 0x1d3c2024c1989aa)) (q (w 0x182c35f44059372 0x306e1f786889373 0x18c260ec62117b5 0x13422c4c1f8ee6) (w 0x308e1da856a9843 0x309615882b50db1 0x1c8a613c0fd02ed 0xfdc22c4c2985f2))))) (q (q (q (q (w 0x30b614f862e9857 0x30be34583a10b6a 0x1e6e387879b0cc5 0x1482618c43114b5) (w 0x2f7c3314c33972a 0xc04267879a97bf 0x30d61f484548603 0x195a61bc41908b1)) (q (w 0x30ee2588c398cce 0xc0635883010d55 0x12fe25f81490a6d 0x28aa48fc40b123d) (w 0x16f45a14a2b88f6 0x2d0e30e83bf0902 0x13da52fc48114bd 0x102c5834c3d897a))) (q (q (w 0x3544ad4b078766 0x2f2c54583be987f 0x8943224a8b8c06 0x310602981849797) (w 0x6dc1d24c4388ba 0xabc1598722988b 0x31261778352988f 0x1962535c43114d5)) (q (w 0x1dcc2bf4c4b85be 0x13442634c4d8c5a 0x314625e82f0989f 0x15bc629c7730c65) (w 0x12f427a4c5588ea 0x253c1a74c578796 0x316e534859098b3 0x263419e4c5d934e)))) (q (q (q (w 0x318634e86c898bf 0x318e25c83cb09e9 0x1b22632c6990d91 0x19c43464c678c3a) (w 0x20b4338868a98d3 0x20b616682d316ee 0x16442c785150abd 0xefc21e863e96ef)) (q (w 0x11e623c8a6898d7 0x1afa636c3310d21 0x10c0354c6f84ea 0x11d460f856e98e3) (w 0x307e09185208adf 0x76a639c2770179 0x62263ac02701ae 0x19ec4374c778206))) (q (q (w 0xde43fb4c7990f2 0x31ee29e853f1102 0x1f6a5f7c53d17dd 0x151c5764c7d835a) (w 0x31fe1b387f695db 0x12ec27e84510a6d 0x320e33a88789903 0x2faa642c25106a5)) (q (w 0x1f6a643c53d1302 0x68c3ed4c89834a 0x32361b086b09917 0xf3c27d84d11269) (w 0x2b9c5f5493594ce 0x323e33d887895cf 0x294a648c25306a5 0xbfc3574c938db6)))))) (q (q (q (q (q (w 0x2faa64ac3630726 0x1b5264bc35d144a 0x147a64cc125024e 0xefa28fc57d1316) (w 0x162c64dc5610aba 0xd5c1948392993b 0xa8415281e6993f 0x328e18283529943)) (q (w 0x2c4184ca586a2 0xd42653c877001a 0x1c6534ca9827a 0x136c2688656994f) (w 0x3de07b87da9957 0x321a656c2c90531 0x15da657c1b30552 0x130a5f9c12917e6))) (q (q (w 0x83c14e4cb189a2 0x136452a4acf959e 0xa6c50f829c94ab 0x32ce176865c943f) (w 0x1e4a65ac2c90535 0x6e40c247938d2a 0x2d4265cc131196f 0x262c28e44d189a2)) (q (w 0xd325a8c57b1317 0x4fc4184cbb85d6 0x27542244cbd8286 0x329e43b8ca693ab) (w 0x2d2a65fc4870b1d 0xbbc1a74cc18596 0x33161bd83a29987 0x2e405e8227157d)))) (q (q (q (w 0xdfc1bd8ca6957f 0x8bc1fa801a998f 0x88c1074cc98182 0x24404588308447) (w 0x20c44a78bf49997 0xbac334865897eb 0x61c01284fa999b 0x33460dd83a6999f)) (q (w 0x334e1a880d90699 0x15ea66ac0090211 0x9dc0364cd78eda 0x27da036c16502ce) (w 0x2b4441841678246 0x46c0ba4cd981a6 0xe6115803899b7 0xd844fb8a2d148d))) (q (q (w 0xf3c0488456945b 0xf3c048845a99bb 0x13d463a84fa8123 0x35401081de99bf) (w 0x275e35289d699c3 0x24fe529823d127d 0x2982671c42f0935 0x28941ca4a618202)) (q (w 0x339e182838899cb 0x313c27d4ce984e2 0x33b6081884099d7 0x3012677c0d503bd) (w 0x301629b853509a6 0x197c32b830705e1 0x27fe4ff845a99e3 0x33ce14e8051143d))))) (q (q (q (q (w 0x299c53e896b08b5 0x4044e9496b879e 0x33d625c865e93a7 0x12e432b83070cbd) (w 0x33e612f8a1099ef 0x12e467b82f10cbd 0x33f619387e099f7 0x2faa5e3c24f178d)) (q (w 0xa72649c2b71926 0x25aa67fc1dd03b6 0x25ae31280a50206 0x189422c8055159d) (w 0x310e04d8c429a03 0x340e08181011079 0xe52682c1b10fc9 0x21ca683c35b034e))) (q (q (w 0xdac1794a35946a 0x3426352835106a6 0x60a396c72d0671 0x4043ec4d0b8202) (w 0xc9c3ec4d0d8fc6 0x34462e1868a9a1f 0x117422c83e51809 0x34560a281849a27)) (q (w 0x13f267dc69d19f5 0x8045084ceb99d6 0x1dcc2c04201840e 0x10f42b5420794a6) (w 0xd0c2c0c6c10d7e 0x2d643174d178cb2 0x1a4434685b50cc2 0x34661558b3096b3)))) (q (q (q (w 0x1162496c92d0505 0xb346044d1b881a 0xfc41f484fa9a3b 0xc241cd83329a3f) (w 0x292a690c68d1536 0x292e27e84f7004a 0x103c29a843d0bd9 0x1a941a84d238d42)) (q (w 0x349e1558a189a4b 0x2faa694c3551431 0xc66a4d2b8552 0x2f065e0834e99ab) (w 0x239a615c45f1855 0x15744d34d2d840a 0x30c42c74d2f8b22 0x34ce1f383d49a63))) (q (q (w 0x284269ac12f0309 0x55202dc05b00ba 0x18fa02ec11f01c2 0x284630e811f8b7a) (w 0xc142f6834105e1 0x182456586bf0862 0x149c1a085ec9a6f 0x28da69ccacb0d7e)) (q (w 0x174c3644a378d76 0x1b041a185348ba7 0x17543644a37946e 0x256c69c85d3146e) (w 0x2f9c1f88b530d16 0x195c06e8d37077e 0x28de65586650cb2 0xbc435f83710665))))))) (q (q (q (q (q (q (w 0x7e40f985a513d6 0x196432b80dd146e 0xddc35f4a378cca 0xc0c2d187a90c16) (w 0x1a3454d868912b6 0x196432b80dd146e 0x10cc2f74a378cca 0x178436444338bce)) (q (w 0x26c615589b08bc3 0x226c69bc67b1149 0x2143db49b19362 0x1dc3e14d3980f6) (w 0x73269ccd391032 0x14d40338b530a1e 0x32ac55180bb017e 0x21a269dc06f1a72))) (q (q (w 0x207a69ec8a50cfa 0x23b446988011732 0x27643c7863308ce 0xaac142871b124a) (w 0x19f44604d3f9a7a 0x34fe69f8d4190da 0x20543ef895910d1 0x1c8438282850556)) (q (w 0x239a6a1c57b0eee 0x350c6a2c8730cfa 0x58c221818b0a72 0x29440758d3f00ce) (w 0x349a6a1c4ff0a1e 0x23b4400889f06ce 0x351e1e2844a9a4f 0x18ac44d8899114a)))) (q (q (q (w 0x1c843a882850556 0x349c2bd87770eda 0x10fc4d880c10316 0x14d429c854b0aae) (w 0x3742528d4316a6 0x7c42da84ff0cb2 0x170c11782291a76 0x195c65583f1077e)) (q (w 0x119c3e1462b8b46 0xb24d8c63308ea 0xf46287810707a2 0x1f1c6a1c46b0c65) (w 0x26c41e88d499176 0x1eec14289250f1e 0x196406e862b0156 0x2b6c69d8b190b6a))) (q (q (w 0xefc2e1822f0452 0x168c32b8cab07e2 0x21f433e89008c57 0x145a315c62b1a77) (w 0x40c26885350a96 0x352e2d183f1077e 0x14d42a585571a4d 0x227c68c87e69a4f)) (q (w 0x349c5a9850f10e6 0x249439b878f1362 0x16d469d87bb050a 0x1bc1f885a3077e) (w 0x60c0c58189011a 0x2b6c32b8cab1a96 0x1b2431085d50c56 0x2bac1a083a10bc2))))) (q (q (q (q (w 0x8cc1288253068e 0xbc41148687146e 0x3741f885c303e2 0x31322eac6590cae) (w 0x34ec6a285e188ce 0xe9c1c4462b9a82 0x62c3154c4d82ca 0x17c421e8441189a)) (q (w 0x34b669688729a4f 0x275623389d50afd 0x350469d8d4b9a8a 0x77c0c5802d00de) (w 0x10c421a8413189a 0x3ac69385ed07ee 0x2d4c28784ef09da 0x13fc51b8d2306a2))) (q (q (w 0x7bc58c86870b6a 0x7c41788229045e 0x188432c80dd0b86 0x32ac1f883bf0866) (w 0x279a626c5a30cae 0x227c51a80f50556 0x275440f88730fce 0x18ac2f885ed07ee)) (q (w 0x5f456d8d411a76 0x732691c4ff00de 0xb40f4814317a2 0x143c27784ed1a46) (w 0xbc41a18cab16a6 0x196432b80dd03e2 0xaac07e89149a47 0x200444f88c906ce)))) (q (q (q (w 0x23ac40f887311da 0xaac07e89689a4f 0x230444c88b7040a 0x34ec2f0881910da) (w 0x73c05d806f1a4e 0x226c68c87e2839f 0x5d448987370cfe 0x1bc69d8c79135a)) (q (w 0x110456d81cf07a2 0x4f42f681df0be2 0x12e42948bbf028e 0x13fc51b8d23081e) (w 0x195c06e81f105e2 0x10cc31086230cb2 0x163c28b41cf822e 0x73c5a983d18a52))) (q (q (w 0x7c417883430742 0x3134343865901ba 0x2c6411782290baa 0x195c65583bf0b86) (w 0x22de2da83f10b46 0x10d4209816d0299 0x18ac2f885ed0862 0x18aa209c4330c42)) (q (w 0x352c1fb85ed0be2 0x61c0378d411a76 0x12e427780eb0826 0x13fc0e788b70a1e) (w 0x18841178b190b6a 0xbc462683430742 0x8a432c80dd03e2 0x175421986870b86)))))) (q (q (q (q (q (w 0x195c65583f1077e 0x14f429041cf8b46 0x236447389050827 0x1c844c48287040a) (w 0x2202315c7990f1e 0x262443888730826 0x104e08b878f0c56 0x23aa45bc9b11a91)) (q (w 0x104c45b87cf0366 0x1bc0468d3d10c6 0x53403380c08827 0x12c0ef84130156) (w 0x18ac45b40678316 0x218c4a688291022 0x2fc0c38d3d1a72 0x2d4c28784ef00ce))) (q (q (w 0x45c65584a5146e 0x2b6c32c865701ba 0x6743e040678316 0xf42055c89f102a) (w 0x73c0c580670972 0xe84310822f0b6a 0x7c41788c4d0686 0x170c114865901ba)) (q (w 0x175421986230d0e 0x195c65583f1077e 0x19f447840678b46 0x21ba0e7c877017f) (w 0x21e21e8c67b0cfa 0x21b2209c8cb0cfe 0xf4420945d58cfa 0x22de32b84b90c57)))) (q (q (q (w 0x20740c18a15030d 0x62c3f289450332 0x26c60988182935b 0x1fc440581991056) (w 0x62c4d6853d0a7e 0x26b623385770afe 0xc0c5ea83310f51 0xaac0d88396942b)) (q (w 0x148408b8a1510d2 0x1ddc3b6873f1312 0x1f6c440853d135a 0x21c443e885710e6) (w 0x256c192887710da 0x22940d88d18977f 0x26242908117142a 0x26b43bb876d0e7e))) (q (q (w 0x240448287eb0a7a 0x2364473886111e2 0x188c5df867d1182 0x143c27786c91232) (w 0x1a2c4ad88b716a6 0x3742528a3700ce 0x32ac27f86590cae 0x21862a3857a80cf)) (q (w 0x95245bc3ed0a2d 0x1441a382f103ea 0x24cc21c85350bda 0x22dc2c181cf14d2) (w 0x196432b80dd0972 0x19c36486231956 0x313607a89e6916f 0x20943f582ab0362))))) (q (q (q (q (w 0x1bc04688e71202 0x2854016867d114a 0x13fc192820d177e 0x34fc69d420d8a1e) (w 0xb41d0806f011a 0x1a2c2da8b190452 0x3ac0b58033041a 0xd041a3824d0f52)) (q (w 0x129451b8ccd15d6 0x1b24311865901ba 0x128432b84ed09de 0x8cc21d84370776) (w 0x126421c842f0bda 0x32ac45b8b530a1e 0x83603383ed1232 0xbc44ad81f11a21))) (q (q (w 0x13b41068ada89db 0x19c1f686c90c46 0x2c2c32c865701ba 0x186c30385e680cf) (w 0x3044a680aa841b 0x309c46644ed8316 0x244c4f7862f10fa 0x22de1cb87370e76)) (q (w 0x179a575c67b1201 0x256c12685ef0ba6 0x2a6c34683030f52 0x37403386890b46) (w 0x22022e9c6590cae 0x18b25dfc9050cfa 0x19f447389011256 0x21f456e8872984f)))) (q (q (q (w 0x1c044f78c2710da 0x5b469c818b02ea 0x840a680eb0176 0x45c56d81050006) (w 0x19f44124c278ad2 0x309e6138d119022 0x162c2c8815b0ae1 0x309e1818c269a47)) (q (w 0x309c0a1810303bd 0x17c413c83511a46 0xdb41994c2792b6 0x16d451b8c2704fa) (w 0xed41d986210c46 0x347c25c83ef07ea 0x256c126820d14ea 0x2a6c34683030f52))) (q (q (w 0x168c32c865701ba 0x309e2e980670d12 0x9c42f68b3306a1 0x107a599c24d04ea) (w 0x309c13d85ed0092 0xecc31084b91666 0x93410685d314ea 0x1a3418187a912b6)) (q (w 0x196432b80dd1536 0x2cce03386890b46 0x9dc2f6852d06a1 0xcca13bc24d04f6) (w 0x168c181852d142a 0x2262296c0dd12b6 0x18b431784670556 0x205455b87f2942b))))))))) (q (q (q (q (q (q (q (q (w 0x1cfc38281751056 0x28565758a150f32 0x13b440a81ab0fe5 0x206c15588b6984f) (w 0x309c50a88cd1136 0x207c2768d269137 0x19ec46444ed9136 0x22de57588cc9137)) (q (w 0x5d422583c51035 0x1e643c787050ea2 0x226c45b846715ba 0xe94209818b0baa) (w 0xf1656d832509da 0xf1403780bb1a71 0x51c09e858b15b6 0x9d41a881170a52))) (q (q (w 0x14b42f685f104f2 0xfbc5998b5304ee 0x188453a83b507ea 0x93410685d30c46) (w 0xc0c2da85a30f52 0x1a3454d868912b6 0x195c06e8a3700ce 0x21440a40678cb2)) (q (w 0x1b5438b420d9132 0x1c3a042438486 0x1a13bc8fb0016 0x1ea21e2c2bf0572) (w 0x20ca1fac2bf0572 0x104e445800b000e 0x13b60a386a506a5 0x1122296c20f0525)))) (q (q (q (w 0x76c14a45d38f3e 0x1756005800703ba 0xa6414a804b170d 0x104e00684129137) (w 0xd441a5869f05e5 0x22de0a1835085e7 0x1752464ccd31135 0x23241a845d5801a)) (q (w 0x1c00587129193 0x2336411800d1046 0x69c2a08399148d 0x187c14a439986ce) (w 0x191421c8a0a942b 0x27c0f64aeb8c82 0xc241a64b338132 0x8941108294970f))) (q (q (w 0x349e26984c2984f 0x28ee1248a3b06a1 0xa4a5c3c303170d 0x231269fc2250442) (w 0x202a6a4c46908ea 0x18ca6a5c53d0a7e 0x7ec32c4bf997f2 0xb8c3224d4d8d8e)) (q (w 0xb428880389a9f 0x1a1432b402d89f6 0x1d44224403989ee 0x180e30186409aa3) (w 0x27c6a9c221041d 0x111a6aac299052a 0xff42244d5787fa 0x4b60968d0a9ab3))))) (q (q (q (q (w 0x342a6adc4bd1499 0x27c0c44d0b827e 0x28145304d5d8206 0x1a946ae81dd0976) (w 0x12ee128824f028e 0x14741e08b7f0ec9 0xcbc1988006940b 0x2dfe08181dc94c3)) (q (w 0x622692c1471a49 0x330a6afc103004a 0x151c4704cc38d3e 0xd426b0cd4b0ffe) (w 0x358e0a18185009a 0x165a675c69f19d5 0x2a142b84d658c36 0x1a8c12c4d678b1a))) (q (q (w 0x614670834e9ad3 0x35ae33286be99c3 0x35b61a580d505e5 0x1cca670cd6319c1) (w 0x6843de47338f4e 0x1b241a4829c9ac7 0x1b1c1468b868693 0x35c621e86149adf)) (q (w 0x2d7249dc6231275 0x27f45014b5d8cc2 0xed42b849fd8012 0x35844f84d738766) (w 0x35866b98a8893e3 0x1b026bac331074d 0x35de35f8d719ae2 0x35e627b8aef0209)))) (q (q (q (w 0xb04105808f0525 0x123424983be8583 0x84013829a9af7 0x17a434d85989afb) (w 0xfc458c4d7f8bd6 0x128258cc68b0d1a 0x126a24fc49f0766 0x119c2be44a18772)) (q (w 0xa6c026825a9b03 0x89411081ef184e 0x194632885988443 0x2092613c3710741) (w 0xc9c3eb4d838cea 0xdcc35f4d859022 0x191a6c3c6990ce2 0x6c43eb4d89844a))) (q (q (w 0x309e1988c269b17 0x7226c6c2e30b15 0xff42914d8f8592 0x364e24a83be9b23) (w 0x365609e86a50a65 0x131c5d7800507a5 0x36665f38cb09b2f 0x1cac142803d0679)) (q (w 0x20726cdc23d124a 0x6943eb4d9d8a7a 0x1c843b44d9f8fe6 0x121c04b84589b43) (w 0x369630e86449b47 0x337a4e7c693139d 0x12726d3c0030056 0x14c26d4c3b50772)))))) (q (q (q (q (q (w 0x13d2298c54b0822 0x13414a4c039806 0x2fc63118bf09b57 0x36b62528767183d) (w 0x36be1bf837b1199 0xa6a680c09d1a01 0xb344664dab9b56 0xcbc4664db185a6)) (q (w 0x1a6c0334db38662 0x3e607c87d680cf 0x2baa6dac10119fd 0x6345fd4db78b7e) (w 0x2c006876a97f7 0xcc419788f514c2 0x13d41f486909b73 0x35ae3498d6a9b77))) (q (q (w 0xd3c1a8824f19dd 0x1edc0d9881e9b7b 0xb34653494d929a 0x119c4364dbf85a6) (w 0xb446534dc190fa 0x153c4b64dc38596 0x37160ca87da92db 0x371e2c78509134d)) (q (w 0xb6a6e4ca650b21 0x21b216dc2e31af6 0x3dc4374dcb810a 0x3736233857e81ef) (w 0x29526e2cdc51021 0x9d431d4a558a1a 0x134627784d08c77 0x2f5230bc5a50c2d)))) (q (q (q (w 0x188c4e44bd58d46 0x2ae4a680aa9393 0x33d24a6c6251b45 0x1a8458b4cf58d3a) (w 0x2f463518bd0962f 0x312225fc69d097d 0x343d44c498d3e 0x333634f8ccc8f53)) (q (w 0x284251bc693146d 0x186c30144818902 0x28461f68bd88c07 0xec25ecc5111b75) (w 0xef460b43b1875a 0x2a2e34a8a8a982f 0x10123cdc59f0f35 0x189456744058756))) (q (q (w 0x34060018d00959f 0x2c62121c1d70485 0x5044fe4b1993d6 0x368e0f78db693fb) (w 0x2cd2541c0031505 0x16744cc4b358766 0x8060ea82009333 0x1b225fac69f17e9)) (q (w 0x1a4c5964db78c3e 0x345e34c8d16965b 0x41e08380050215 0x33da085c61d14bd) (w 0x1a645e24a5f8d3a 0x33ae3528cea978b 0x2a0a5e3c009178d 0xb1c4164a838376))))) (q (q (q (q (w 0xe6615b8398905b 0x21a67bc26f0c29 0x104a043c6d10dce 0x845ce44139116) (w 0x2e761b38a088dcf 0x2d826ddc027030d 0xac1114b618006 0x1ef423a88729b9f)) (q (w 0x15ea6e8c1bb037e 0x11a43e94dd392fa 0x9bc12d4dd5918e 0x2d226ebc2951b56) (w 0x178c14c4dd987fa 0x376e217841e8bc7 0x1902595c5a51655 0x13ea6eec5a30b4a))) (q (q (w 0x1e9c5234ddf87a6 0x129432f4de18ede 0x37960d287fa9bc7 0x379e40f81c70f6d) (w 0x16ea56fc1b715bd 0x6dc662477d8efa 0x37a6188868a998b 0x37ae3e3846b1175)) (q (w 0x37b631280a31439 0x18626f7c1af0fad 0x1b32219c5e70866 0x165a6f8c0030832) (w 0x37ce32e865b0d36 0x4123a4c6930e91 0x264c3574df581a6 0x17526fccb991bef)))) (q (q (q (w 0xd3a6fdc36d06d6 0x24069834b1ad2 0x16262c486468697 0x782375c6eb0161) (w 0x1684003800b001a 0x37f600681da9ad3 0xc4a15cc2b91811 0xafc1d040e981d2)) (q (w 0x194c6bc42bf8662 0x170c1f78c348627 0x30d631286c89813 0x1a8c12886231191) (w 0x384071805a9193 0x195a02dc15702aa 0x12e457740e18972 0x37866f08d809bff))) (q (q (w 0x275a700c0f30dad 0x2c6c34649d78836 0x291c50d8a529637 0x23e047829c9437) (w 0x1c4a701c6990d7d 0x1a8c2f347138096 0x13f41f38a5a8bcf 0x35c47014a5b89ee)) (q (w 0x13643464d718d32 0xfb43484e058cde 0x843894e0787de 0x14845ae86ae8e27) (w 0x14402a8a5096bb 0x382e199868c9c13 0x343627281031a19 0x1fa4005800d0fb1))))))) (q (q (q (q (q (q (w 0x196a706c7e9000e 0x1daa427c69f109e 0x23d4006800b000e 0x3400381dc9c1f) (w 0x2c00388389c23 0x21b2709c8bf001a 0x1cd270ac8c1040a 0x221270bc7410cea)) (q (w 0x1bc3df845900f6 0x38661418287047a 0x8f41728123067d 0x19f444688051206) (w 0x386670c871b131e 0x386470dcc8310fd 0x1ec22c88c09c33 0x1cbc38e894b00de))) (q (q (w 0x284c1728123067e 0x22cc3e5890311de 0x80c0ff888d100a 0x1cbe70c8e1b040a) (w 0x237c70cc67511b1 0x11cc202472f8e5e 0x15e411d84a708d2 0x25f419f8c1f0a46)) (q (w 0x1c6c38f898f13b2 0x116446144058246 0x1014143806f00f6 0x242446d82e5040a) (w 0x23cc447887b11d2 0x1cbc40387cd11fe 0xbd4074800685cb 0xbdc17244059c2e)))) (q (q (q (w 0x62c20280c3001a 0x1ffa172cadb09fe 0x5d44a384058232 0x224c33a888c894f) (w 0x35ac14f82e48e5f 0x18f429c86970d2a 0xefc2138ba51862 0x38144f5868b0b7a)) (q (w 0x161457c82d7059a 0xe8c36286bf0d1a 0xb964e68e030742 0x2400582f501d1) (w 0x1a2c2de8ba505ca 0x35ac3628e0513d6 0x2be41d082cd1c06 0x3a431c868a81d3))) (q (q (w 0x1a641a640e98742 0x9dc33c8dbe85cb 0x169c3328671001a 0xe841668af901d2) (w 0x1ddc390894a81d3 0x11a417285791066 0x774007884100f6 0x2c0038e0f1c26)) (q (w 0x19c427f87a9001a 0x1a4429c85850316 0x27ac1d1868b105a 0x18dc30e86350d86) (w 0xb3407486c70c36 0x2be41d0829f05ae 0xbd62da8be081d3 0x1ea44e7867904ed))))) (q (q (q (q (w 0xe044f5800d1ad2 0xe0465380e906fa 0x8c213bc0e906fa 0xd600280350422) (w 0xcec11e8119100d 0x129c37f898f0672 0xefc24780348423 0x2aec323861f1c0e)) (q (w 0x7cc34586b70cde 0x9dc16980e90b7e 0x15e6332868a806b 0x3a46ba83830395) (w 0x1a2a31ac27705a6 0x16fc30e86410d6e 0x18de13b82d301d2 0x18e645d83fd11a5))) (q (q (w 0xc02b817f1499 0x40c6af84fc8c7b 0x3014263863d03d2 0x19d4449463d83e6) (w 0x112a34bc98f067a 0x1d4c14486c38b66 0x1f4234bc6970e36 0x1a5e34b807b0cea)) (q (w 0x1a5c43c86791205 0x1a5c11e872e8d2f 0x242433a88fe8d2f 0x18f408b8d410d2e) (w 0x2b6c24d85170876 0x381c671869104ae 0x2aec323861f08be 0x1a2c35b86b50cde)))) (q (q (q (w 0xdc41aa86350c6e 0x3a46ba86030702 0x16fc2bc803505a6 0x123c1df403584ee) (w 0x1adc33786471c0e 0x16fc16981f301d2 0x16fc01a868b04ee 0x4a4202403584ee)) (q (w 0x1a4435b8588880b 0x16fc6ba80350d16 0xd6074827705a6 0x1c3a08679194d) (w 0x1ea44e7800b001a 0xcbc3078d690b4a 0x2aaa074c0350662 0xdc4172427787fa))) (q (q (w 0x145e33e873485cb 0xd41978331194e 0x180e33e8ca68b13 0x183e01a832f0662) (w 0x23c231ac3711c05 0xcbc2c480070c1e 0x2a2c4c0350662 0xcc46538589017e)) (q (w 0x23c205fc035065e 0xcc405f800d0c06 0x36aa01ac035065e 0x16260f580bf841e) (w 0x240a307c61f15b5 0x386c31bc6790cfa 0x3f407a87e28c7b 0xe046b5863c8d2f)))))) (q (q (q (q (q (w 0x232a01ac0e9006a 0x19f43f540e98cfa 0x1ade33e88d88d6b 0x1cbe33a867910f1) (w 0x1d06433823d10f5 0x21023a9c67910e5 0x1f46005800d000e 0x1c3a681a9001d)) (q (w 0x1eca416c00b001a 0x1fca0d4c1a9034a 0x1fe2449c1230252 0x1a5c07b48df8236) (w 0x21ec6ac886c81ef 0x6540cc87c68d2f 0xa144a189469213 0x1f4647287d09577))) (q (q (w 0x2c00680070e69 0x1d5c2244af991e2 0x1dc55d4757850a 0x357e6e9871e980b) (w 0x374e11e819d1809 0x12e45548a5b0a65 0xfa41f8890e9c0b 0xf941f6890e9c2f)) (q (w 0x77c20b8c029c37 0x137c6ff865b01aa 0x294470b83bf1862 0x1a742998aa91c0a) (w 0x2144944e1d8972 0x21422649299b02 0x38860dd83a49c3f 0x60a3a4c2eb0e91)))) (q (q (q (w 0xaac1ca4e238042 0x389e0cb87e69c4b 0x38a619381970725 0x85e2d682170b75) (w 0x279a715c08512d1 0x1a22716c2a900ee 0x22a2717c5a70b46 0x23fa522ca450f76)) (q (w 0xa1c4a5887b040a 0x21ec48c887e9c63 0xd9c2a08df89c67 0x38d606a84f69bf3) (w 0xe92656c0931959 0x317c2914e378596 0x38ee03b81749c73 0x6fc0c24e3d8252))) (q (q (w 0x301611e8c049c7f 0x2ea2720c5fb0da5 0xd8c5a34e438e7e 0x33866708182968f) (w 0x39162a285430e8d 0xa0a625c6611895 0x54104472d8e5a 0x15fa00ac283050a)) (q (w 0x826238862d07be 0x303a723c0f71035 0x119c2014c0f8262 0x82429e85450a86) (w 0x27bc4be8a4714a6 0x1ce439d873d0f4e 0x52104c5f3072a 0x61200ac6d30e1a))))) (q (q (q (q (w 0x14f42be44038126 0x392604e82988e1b 0xf2636b874b0791 0x283a3a5cb8f0e71) (w 0x6dc6704a0f825e 0x21ba5c7c36f0262 0x1c242fe40e981d2 0x21be14f89508bfb)) (q (w 0x392e302840b0bd5 0x622726c4870b21 0xadc6a14e4f822e 0x197c59b84c29ca3) (w 0x1ac42e38522966f 0x12943308b6e8b8f 0x2a961198aa496df 0x2d763d389d916b9))) (q (q (w 0x394e334832f0d19 0x3312386c4750e19 0xc641c94e55865e 0x396604f81089caf) (w 0x2f225d0c2c51741 0x58a72dc1290a7a 0x1d8c2454e5d84e6 0x398601182229cbf)) (q (w 0x398e48987371c51 0x307a732c9a70b15 0x16f46a74e678a7e 0x2f4c289858c9cd3) (w 0x1a4c33286c097a7 0xe4c18a833a9cd7 0x26de31289b69cdb 0x1b0436286950c75)))) (q (q (q (w 0xc7419c463b8b1e 0x21450c431d8506 0x2494395831c9cdf 0xc5418b872c863b) (w 0xd7418e873712a2 0x27b421e83be863b 0x3324323472d8c86 0x39c619783a293db)) (q (w 0xa12739c53d0d5d 0x29a44c14e75853e 0x15742b08c5c9cef 0x16442b08a6898bb) (w 0x1f436a4e798b1e 0x186c3214e7b8102 0x1cb626c872c9cfb 0x163273fc4850c89))) (q (q (w 0x250c1424e818abe 0x14f40948b5c9d07 0x3a1e1fe8e389d0b 0x17bc51880511a25) (w 0x4a44d48e849463 0x3a161fe8b1c9a27 0x17aa17ac2f50d59 0x1732744c26904ea)) (q (w 0x8f42f98d9b0412 0xaac1ca87370f62 0x18445f2420986ba 0x364a308c6430c8a) (w 0x2f96308848f891e 0x1e246c9c23d0671 0x133c3cd81e505f6 0x1e9c35886af0856)))))))) (q (q (q (q (q (q (q (w 0x1cdc39c83db0e56 0xd741ca8c8717de 0x32c61441e58a7a 0x1afa065c33d0672) (w 0x30423c4c30d0612 0x30464de857907e2 0x15e473583f11749 0x1e2c30043f1937a)) (q (w 0x1e2e1fe87568c03 0x2d726cdc085128d 0xff451e4e8b8a82 0x3a36534858c947b) (w 0x157a747c5ad050d 0x21455d4e918926 0x15741718e789d27 0x14f45538e3c9d2b))) (q (q (w 0x1ddc1aa8922954f 0x2f3a491c57f06a2 0x9ac1c44bcf849e 0xa2274bc34f06a6) (w 0x1bfa4a1c1771286 0x28c14d4e9996ba 0x3a7603b89149d37 0x19a047c251011d)) (q (w 0x1a4232ac6530caa 0x3a7274fc3bf0b82 0x119c3e74e9d8552 0x32626a4cd490f86) (w 0x19fc6474ea18102 0x1e2e03d878a991f 0x12242df82d50c89 0x372e6e588109d47)))) (q (q (q (w 0x3e627280f701f1 0x240a752c08502ed 0x2c70849038cee 0x169c2d28e029c23) (w 0xb3c16a87a89c07 0x3a9e4f488fa85ab 0x3aa6154807b1431 0x2bfa5a7cb4f0e01)) (q (w 0x1dcc6c04aff8556 0x1dcc56e4eab95fe 0xaac1064ead9b02 0x119c6298d809d5f) (w 0x190c21b849a98a7 0x36744154eb1976a 0x202408d88dc9b3b 0x36044bf89409d67))) (q (q (w 0x3ad672f8cda92ff 0x336a75bc5390af9 0x11a46574eb98e0a 0x1ff2657c7bd1102) (w 0xcf275dc8b90246 0x1cf439883950502 0x3af611982888503 0x1aac357842b1715)) (q (w 0xc002814c9717 0x8c42df89009d7f 0x1ea20fec1fd040a 0x140a84ec1860e) (w 0x4a44334ec38006 0xc5c18c8e2a9d8b 0x1cdc19087189d8f 0x3b2600183d28e33))))) (q (q (q (q (w 0x244c4c787371cd9 0xeac59d4e6d8dfe 0x18e447443a98752 0x1b44379812a9677) (w 0x360443e412b819a 0x1bce334868c8da3 0x2312765c2eb069d 0x592766c8c30be6)) (q (w 0x343a64ecf9222 0x232a768c00b000e 0x1d12465c8cf1206 0x233e0058007001a) (w 0x2baa481c1ab0ff9 0x256a769c64104f2 0x3b5632b865901ba 0x2c7276bc6690d15))) (q (q (w 0x64c3fd4ed98f3e 0x2c5611e8b149db7 0x1aaa76ec53f0ff5 0x9a47084edf9326) (w 0x3b8e04288c29dc3 0x1da2772c11902e9 0x46c5b14ee79d72 0x38f43e64ee987fa)) (q (w 0x35a2775c88f104e 0x336a776c38106fa 0x35da777c53f12f6 0x1962778c1f506fa) (w 0x252c4614ef38622 0x8f44834ef5910a 0x251c4154ef79122 0x3b9c5a64ef9912a)))) (q (q (q (w 0x221404288129dcf 0x231415687c29df7 0x1cce39986429dfb 0x3bfe3da8eef0f89) (w 0x291a775ceeb11b5 0xdb471b4f018f4a 0x36be6d783a29c6f 0x22a2553c19d154d)) (q (w 0x1f7a781c7ef0362 0x219a782c19f0332 0x3c1e43688711b36 0x1f6a6c5c19f1b15) (w 0x1c41e46b58d6a 0x2092784c00d0016 0x1f5240dc81b0cf6 0x367e6cf81990326))) (q (q (w 0x3c22467c8f9119d 0xb2c7104f0991ae 0x3c3670882e49e17 0x6a43ea81af0f69) (w 0x38340d28ed08353 0x3c461c08f0a9e1f 0x233a789c07702ed 0x35d278ac2cb05ae)) (q (w 0x336a78bc2d10382 0x3c6640588c7010a 0x1eca6f7c19d1bdd 0x3c6e6f787b70332) (w 0x2346468867b1209 0x3c7645c807b0f89 0x1f1478e82ad050d 0x6944014f1d91ba)))))) (q (q (q (q (q (w 0x1ac2787cf0f1c1a 0x364278fc8c71d9a 0x45c790c1750ec6 0x5a427080ea9e47) (w 0xb346a4416382c6 0x7045d941698596 0x3c963d489ce89c3 0x1a413d841f0bd9)) (q (w 0x3be4470406984da 0xdfc1cf8e5c84f7 0x3be621b85689cbb 0x1efa660c1c11981) (w 0x5cc03b87c50252 0xd547394f2782ee 0x3cae04289d49e53 0x3cb644a823d1215))) (q (q (w 0x35463b684691aa1 0x37f2797c6751209 0x35da6fec00b000e 0x134432b4c6f98de) (w 0x3cc63498665137a 0x2c621c0c3811371 0x224c19d49b98cca 0x1d4436182869e67)) (q (w 0x1b0e3cc878f0e42 0x18ca6a1c2ad1a86 0xab462a4f358f1e 0x2b1448e87fe98ab) (w 0x255e4ab82849e6f 0x255a401c8031da1 0x8f47434ed1855a 0x3ce652388dc9d0f)))) (q (q (q (w 0x2f8a4d9c12f1365 0x28cc12a4be38be6 0x34560448d149467 0x1b9a620c0891881) (w 0xdfc4f14f3b8972 0x2fb630d8bec93c7 0x2912070c69d01c1 0x6043894a4584fe)) (q (w 0x38762d18e1c8e27 0xe0278ac2d11e29 0x1a7c60343818d2a 0x32b630f8cac980f) (w 0x392a48fc621123d 0x18747514e4b8c42 0x283e0da8a0e9d47 0x37c21a5c0d50695))) (q (q (w 0x156c5964df18c42 0xede1db86728ab7 0x1df2339c6991781 0xbbc427477d8b36) (w 0x17f62ce85fc909f 0x3a72596c3b51cd1 0x66c7164bc18336 0x39a60c78ee89c5b)) (q (w 0xb82300c59d0c01 0x7dc30841d983b2 0x7de0fb8be485c3 0x16a2c4c1ef0b11) (w 0x6dc548405b8342 0x1c4e06987128c23 0x258a517c621145d 0x1a747024963837e))))) (q (q (q (q (w 0x23e311808e97cb 0xeda2adc66b0ab5 0x377439643b787da 0x7de16781f687db) (w 0x3bba167c1ab15d9 0x11a422441938326 0x12861da84a08cd7 0x3c32396c26f1c21)) (q (w 0x6bc3ee4aed8f52 0x17442cb4e058f7e 0x3ba613482589d3b 0x1f32777c23d12ad) (w 0x3c3611e8ef7055a 0x3c2a79eca0f1081 0x48c4054f3f86da 0x3d0e2a482e29e83))) (q (q (w 0x336a7a2c1950f69 0x23844058077031e 0x1f5a7a3c82b0fa6 0xdbc6544ac99592) (w 0x2b240c68f449953 0x351e2358d469e8b 0x28b27a4c46b127d 0xfcc00d4f4b8246)) (q (w 0x48c46c43f38b22 0x188c3644f4d900a 0x3d463118ae29e9f 0x2d9a7a9c53d0af5) (w 0xdfc4d74b67858a 0x6fc42e88ea935f 0x6344004f558376 0x240415687ca9eaf)))) (q (q (q (w 0x3d6e1e08b849eb3 0x11627aec9891731 0xa2e3118d7f0516 0x262419d8b5f183d) (w 0x12c457d4d7f8e56 0x358470d85909ebf 0x299457d4f618a1a 0x2f6a7b1c4b9162e)) (q (w 0xab47a44bdb8c46 0x12e434e852e9e93 0x20742a08f4a9ecb 0x20a440988270fe6) (w 0x1f4c73488e09e97 0x242c405882b118e 0x13fc5ca4f67921a 0x3dae2528afa9ed3))) (q (q (w 0x1fe43df807719b5 0x1ea432c4f6d910e 0xe0435f8d690b4a 0x6843db46bf8d26) (w 0x2b267a28ac90fe6 0x3d164128ac51009 0x7727b6cf6d1025 0x2ccc69a4f6f81a6)) (q (w 0x3dce0ee84329ee3 0x3dd67828d8b1029 0xa227bbc1af0f81 0x39ca757c2831d5e) (w 0x1d125dcc53d1772 0x24c0e94f79941e 0x1346a489229ef7 0x8cc69449238136))))))) (q (q (q (q (q (q (w 0x50c09c87f29a53 0x4fc098874c9efb 0x24b649683949eff 0x22c20c862108b1) (w 0x3dde7bb87de9f03 0x117276dcedb1029 0x7741a94f838c4a 0x3b7676e889c9f0b)) (q (w 0x3b6c0d5819f0fe5 0x22640cf88189db7 0x22940cf88249f0f 0x16ac2d689849f13) (w 0x26245d88a4c930b 0x36045e4876d01de 0xf941e94bb188ce 0x1e7e3cf8d569f17))) (q (q (w 0x15461045258a4a 0x60c7bd81889843 0x3e3630e845c9ef7 0x19ca578c3f715e1) (w 0x28ac22a467383be 0x14c02586cc9f1f 0x36406d865e8d9b 0x6cc0d887b29f23)) (q (w 0x209c6c888189f27 0x3e5e2448f809f2b 0x344a7ccc0ef1d49 0x325a7cdc98f06ba) (w 0xd0c1d04f9d847a 0x3e8616f8d929f3f 0x3e8e31280a519fd 0x2c0a7d2c04f08b5)))) (q (q (q (w 0xedc24e4fa78cce 0x168c2d2863e9f53 0x3eae30b86428b47 0xcf27d6c3e907a5) (w 0xaac4b34faf8dbe 0x26c61b4fb19282 0x3ece155862e986f 0x4123bfc2330efd)) (q (w 0x3e47234fb58042 0x391e2358c9281f3 0x21b443d87bd10ce 0x3d227dbc87d1102) (w 0x51c6704fb980f6 0x3ef60d387b29f77 0xd4a5c6c1031719 0x4843654fbf8976))) (q (q (w 0x6b43da411d823a 0x340467f41218346 0x30f60808c3c9a03 0x3dca7decfbd0fa9) (w 0xadc50d4f7383d6 0x3dce0f08f729f83 0x291a293c5270b15 0x6b40074fc386ce)) (q (w 0x28227e3c7d91f8b 0x1a4434483250cc2 0x2a6c53986589f93 0xccc4f54fcb8d1a) (w 0x21f20f9c1f903e6 0x3f3643687bd1ca2 0x223c4488fc31129 0x12c45904fcf8ff2))))) (q (q (q (q (w 0x134c26f865c9fa3 0x3f560df858c9fa7 0x3f5e09f81430e89 0x2c0a7eccc9b0b19) (w 0x3f6e2878e2f09be 0x333a7eec24f159d 0xf9427a4fdf8206 0x3f8e5b48a529fc3)) (q (w 0xefa7f2c3671f81 0x50c54648f991f2 0x3fa62698afa9fcf 0x6227f5c65300cd) (w 0x3fbe0818fed8142 0x53a7f8ca610745 0x13dc27d84bd1d92 0x16440dc817b1ae6))) (q (q (w 0x38e2764c69f0d26 0x1efc1fe823d06ba 0x1f0c3e687c50fa6 0xa7c14c8adb0552) (w 0x3ef60908fbc9fe7 0x1e2a7facfe91acd 0x1f4c46388e11e5a 0x1e7c6c8478b9216)) (q (w 0x1fdc516887c8f3f 0x2382516c88110f6 0x3fde48588c71b22 0xf94344864d09e9) (w 0x3f441df4ff987de 0x3b2421b8e2f1ff2 0x2b6c7f98f9c9d93 0x20dc3b589950246)))) (q (q (q (w 0x20cc0ee874d19fe 0x5fc08081031a06 0x7847e94cff8316 0x4040818f9d99de) (w 0x3fce34981831ace 0x1a3454d81ed0665 0x62425e864d004a 0x6fc67f84f709f6)) (q (w 0x1b1c29c8ff3037a 0x3b2434f869b0d26 0x40c7fc884299ff 0x15842c881830202) (w 0x3b2467f81b90aba 0x3d067a088e099ff 0x22427f9c4310839 0x1efc44a87f90732))) (q (q (w 0x1fda1ccc887111e 0x3d3433e8871183e 0x1cdc3958989067a 0x22321c7c9e5071e) (w 0xe3c7fdc8670cfa 0x15c192829f0466 0x2c2421f868d0c86 0x2bec2b884a50c9a)) (q (w 0x3fcc36385391fa2 0x62c3498d730d36 0x1a7c7648cff0b0e 0x87c13982dc9ffb) (w 0xcf216ec0570532 0x3ce446d4a239446 0x92c6a987029e73 0xb760018a7905ba)))))) (q (q (q (q (q (w 0x201c53cc05902ad 0x288c119823d00ae 0x291c4044d5393ca 0x3d0479c8123100e) (w 0x1ce437b87a71aa6 0xb7456d88630722 0x2a341cc8a8d13ca 0x1ecc72387dc85bb)) (q (w 0x1fb43f887e10fde 0x3ff47db82dd064e 0x3fcc34f86c70a72 0x62c3498a8d0d36) (w 0xb767648cff037e 0x8cc37d8a7900ad 0xff46c88e390ed2 0x2264455812306c2))) (q (q (w 0x220c44e87fb114e 0x1a7c349853905ba 0x33fc764869b1fe6 0x377a16ec1bf0316) (w 0x35cc00182dd02fe 0x35cc7fa8cff0d26 0x8f43ab42dd8d26 0x23d4445829f07fa)) (q (w 0xb8c6ee88d7117e 0x148479c439988be 0x1bde3d389d91fee 0x2b6c1cc8ff90939) (w 0x15842c8871100de 0xb740dc855d1a6a 0x1b1c7648cff151a 0x337a16ec69f0d36)))) (q (q (q (w 0x375c32143999b9e 0x129c4a8881494f3 0x1c7c49286dd0e6e 0x3b8c6884cff9c62) (w 0x33fc106838f047a 0x23847968e92841b 0x3fec106882b118e 0x8346c78ada841b)) (q (w 0x1a3414f8325073e 0x2c24252864d0c86 0x14e47e8857115f6 0xb7434f869b0d8e) (w 0x161c0c586931ae6 0x1d7410c870a841b 0x2fac64a825d0b3e 0xe4c35784cd095a))) (q (q (w 0x9401084fa871f 0x236c6cd88c2804b 0x325c39b823d1226 0xc9c511470b872a) (w 0x1c2c15587ef1dee 0x2b6c7a58405145a 0x1b1c7e48399143e 0x395a3aec9e50316)) (q (w 0xff43b48aab0e7e 0x231c4708f411fee 0x1d7441588811216 0x37623aec18b13ca) (w 0x22644558a238be6 0x22a43fd889d114e 0x1ffc6c888069613 0x276419e83610ffa))))) (q (q (q (q (w 0x101479b86ff131e 0x1fcc511882899ff 0x288e40e8819104e 0xa64077823319fd) (w 0x1a4425e839f09ee 0x287c6d3839903b6 0x62c34f869b0d8e 0x201c0ec87a083b7)) (q (w 0x8ec1d488f311b6 0x252c10181ff046a 0x101414389571dea 0x1c0438e86ff131e) (w 0xc6c19f41ff894e 0x7fc786828919fe 0x1bfc380898f0e3a 0x2b6c69c8a2d094e))) (q (q (w 0x1a4c511840503b6 0x76e34f818b0d36 0x3d9a0ffce690fa5 0x1d7458481c703b6) (w 0x76e34f869b0d26 0x75c11ac0cf071d 0x279419e86f70676 0x244c39b87a7131e)) (q (w 0x288c20284a70dfe 0x3fdc3b1827a8477 0x71c584823b1e82 0x76c0378025014e) (w 0x1a6c349864909ca 0x1f720edc69f0316 0x122c3b4870517f6 0x221444787f90236)))) (q (q (q (w 0x76c4098867110e 0xb7434d8539041a 0x41427d41db8d3e 0x1a4c6b9820d87a6) (w 0x76c004800305ba 0x76e3498d731fea 0x168c56085bd1935 0x1a4c363823b8b0e)) (q (w 0xb8a13dc1db0d36 0x157413d85911c5e 0x391c40a427b83b6 0x206441388290f6e) (w 0x22fc13b88f48637 0x1c74718439991ae 0x34e47938a450e02 0xccc110839f95b6))) (q (q (w 0xfa434886890cd2 0xea634f869b0d8e 0x369c0108a1f073d 0x13d425e81050006) (w 0x3bc1cc8c9b0752 0xc6c34f86c70a72 0x62c0ed81c50386 0xc6e34d82dd04f6)) (q (w 0x38bc34483e91935 0xc6c27b84fb0c9a 0x4a4290431b83b6 0x3fe47178c9a8733) (w 0xc6e0ed831b0b22 0x62c0e18b630fa5 0x112403c87d2873f 0xe7c2c8845f1af6)))))))))) (q (q (q (q (q (q (w 0x4a429187650eaa 0x231c470890d07fa 0xc6c47e882b1216 0x1a6c349853904f6) (w 0x3fec16e81db0aba 0x1d8c1cc41db8d3e 0x364216ec91d04f7 0x4a41fe80790ba6)) (q (w 0x22fc41188f50f92 0x117c171849711ae 0xc6c11d85908637 0x384a11dc55d0a72) (w 0x141415e879b05ee 0x7945f78adb0a0e 0xc943218a09053e 0x1a342138437087a))) (q (q (w 0x300c269864d0ad2 0x1f841ae8fc90b7e 0x22f445688b91132 0x1b1c32485391176) (w 0xe7e31481db0d26 0xea639f8beb1a79 0xfa61fe851d0ed2 0x1f34245c469190d)) (q (w 0xfa42c3c8e9114e 0x1ade35b88708ba7 0x10f4321829f0ba6 0x2bec25284d30ad2) (w 0x168c560875d8b7a 0x6d434d86c70a72 0x76c2b681b7073e 0x3be21cfc18b0d26)))) (q (q (q (w 0x6d41cf87c98942 0xe7e34981db0ada 0x17c439f886f0c85 0x1b1c28e86e10ed2) (w 0x2dec4a8486f86ba 0xd7436387370f4a 0x61c63a8a1e91e7 0x7d416c8b331ee2)) (q (w 0x1a3421e86430666 0x12f4269864d0ad2 0x15b434f85bf1806 0x168c560839f03b6) (w 0xb6634d86930d8e 0xcbc57c867d1b7d 0xb4c601864d0d1a 0xb644f186170c86))) (q (q (w 0x2b041cf81db0ada 0x1a6c34986c70b46 0x278c16b8faa85b3 0xc7611e831c91fb) (w 0x2546461889910da 0x1dac41e83fd10dd 0xa7c56d8951106e 0x96c1928643195a)) (q (w 0x15a40fb868d087a 0x129425e84d30c9a 0xb6450788fd1806 0x1b1c29c85a31582) (w 0x76c2b6869f0d36 0xb661cf8fdf0d26 0x283c27b81011f39 0x10dc2b484a109a6))))) (q (q (q (q (w 0x15b41cf8fdf05b2 0x355a16cc69303b6 0xff43a88989175a 0x21be0c5857c873f) (w 0x23b445581b30af9 0xa7c3c5886492a3 0x25444f186171d62 0x37541cf876d10de)) (q (w 0x15b436385390fa6 0x231c48588ed0c52 0x30f44ca486591c2 0x6d4437ca0f1fbe) (w 0x1a7c34d82d910ca 0xb6634981db0ada 0x1a32432c1db03a2 0x134c3268569101e))) (q (q (w 0x168c56081db1806 0x219434d86930d8e 0x203e34981db0f92 0x2b0429c875d1a81) (w 0x2ac36387c90b46 0x1a6c34981db05b2 0x22e46e987c28ebb 0x219645d88191186)) (q (w 0x383c784823d1575 0x2546169829f1b62 0x25441bdc37b1ce1 0xb1c56d8d3913c6) (w 0x1f9c484881e92a3 0x190c4a889099e36 0x203c3ae89e30c2e 0x76c3e482d90ada)))) (q (q (q (w 0x1d7634d86930d8e 0xff403c8ed90cd5 0x242c46388e10fa6 0x14e43ae88ed1056) (w 0xb640ed869b0d26 0x21ec33e88fe8ebb 0x203c1f486b6901f 0x15a421e8643053e)) (q (w 0x14e460184a509a6 0x168c56081db1a82 0xfa634d86930d8e 0x23fe45d8e5b1171) (w 0x10dc24a8fe90ad1 0x1a4c3ae83e9092b 0x3e1c45d43e983b6 0x23a40cf88a692a3))) (q (q (w 0x2dee0cf889c9667 0x276447983991139 0x214718871b124a 0xa7c1648adb1a22) (w 0x1a3421e83250c86 0x1294269864d0ad2 0x14e42d18ac11806 0x1a4c3ae869b0d8e)) (q (w 0x76c16c83e912a2 0x1e7e094879e87d3 0x76c349849507d1 0x3f4c42143e98eba) (w 0x2c5da87a9086e 0x23f400680071ad2 0x29fc30b8aeb045a 0x33045db81c11bba)))))) (q (q (q (q (w 0x1a6c34986c705ae 0x15a416487f4892b 0x15f42698adb08be 0x1c143b684f71b36) (w 0x2aac3b4898901de 0x22ac1fe819f163a 0x20ac48588c711c2 0x1d7424a83e911da)) (q (w 0x1a6c363853905b2 0xb6634981db0ada 0x1ebc39f8cfd0725 0x2264436835d1e3e) (w 0x1f1c6f58c9287d3 0x2c423aec89f11d6 0x1d746a48843873e 0x1f3415b85868ebb))) (q (q (w 0x161e3ae88a7120e 0x237444e8d491925 0x161c46988db0f8a 0x36041cf876c8b0f) (w 0x1d14420876b08ce 0x6d45078fdf107a 0x1f0a1f4c3e90b0e 0x161e45d88990366)) (q (w 0x1f1c1ae8deb1f81 0x1d7644f88eb11d2 0xd740d98a470f9d 0x4bc38887ba91e7) (w 0x23cc454883714a6 0x23ce0c5878f0f4a 0x2c463e281b31139 0x62c7ef839f11e5)))) (q (q (q (w 0x229c0d987cc91e7 0x1d746a48b1111e6 0xe7c78045878b0e 0x1dac233835d11e7) (w 0x20f43a288371082 0x3f7c2c38a0f1072 0x14e461e83e90316 0x1a4c16c856d0d36)) (q (w 0x31c39143e983b6 0x86415882f90632 0x2fac1c9891d0676 0x1ebc39f87050dbe) (w 0x2264094835d1e3e 0x206445e88c51172 0x2c744c98a468b0f 0x23a431c881f06ba))) (q (w 0x1c8e44f88eb11a6 0xc6439f8be91151 0x21f413b8b1d0ed2 0xff442184671052) (w 0x1623 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,30510117960608411251356660745974163549692723544070),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,411078048925814595148352666896638757109794),(13,62871522110316105037914252),(18,118761685377159),(22,532374065546827429634485895303),(26,16980517057),(28,75566829861465873641316502),(31,827043686533867342118183862342),(45,3166841946425577600608726120151796729356886022),(46,703177750965524787600633831443),(51,134156727967970),(52,5071184301043734251195342676664458),(54,544755278406032920444406988938),(67,1582191371073917348503010435743750),(71,8670811983992216232071),(72,8781618567368733237383),(85,1008911880251637793),(95,8781442908838706634886),(101,52174511276858908223245567086349860904),(104,66498742218955219549765772),(112,1099011914909573335),(116,1753174),(123,14361550871),(124,117658347823127),(131,14362591383),(133,1085485721589465289),(137,3122240455364105195389349438561857214248787978),(138,869296994677686418),(142,117570471193471488559898630),(143,1085498367919390921),(144,702640711069343769),(149,1683603422718953213516427619811334),(150,968361891486474387),(157,8966104026352293486731),(177,56826155070416369027793036),(179,94905289007702009469853725),(180,7600927850414807457873),(201,3579078221848289452046),(212,85771571437601),(231,229),(236,2028404386284037923462673126735878),(237,621519350266832735269935571150),(238,94018043199622),(239,98416089710726),(240,124804368777350),(242,1393951762278700316422382197580195337890816032),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(249,1876160),(251,1085498366308491409),(253,16040878255),(254,455615133428695032886058147879),(255,5111523784332404990503234255970333),(256,2089335797133173826439968242941962),(259,2535581007247682056356713288040480),(260,20771479611373918284407259527203119136),(262,65289927286993155546824838),(263,11275657350),(264,38884340828257813667862648739894386702),(267,197919140020263),(271,1071952929991499918),(272,8781704123665549222057),(273,15637733510),(282,284378989985798848779419333305396402693296112412147744),(285,2810221966765849816100599778950860358137651259),(289,163425616307353245215308726278),(290,2150183021712667094620374800023562),(291,10994736881380184383498),(298,837765199746654346),(299,1053944579064430763),(300,1053937981860438154),(301,1053944578930204810),(315,264946977058585753522872246294),(317,10588845479508283187231),(320,1059696320886729280101571313679),(325,71335294263840300300902575),(348,869297544769167533),(351,106115489980585),(352,788223404620783751),(359,4612122915974116999197),(362,8892357563211104788625),(364,5091486522221597045789828897685563),(365,564568667813847565138505597096),(366,27808651527885493341773846),(368,8892402616801510686893),(369,1085492869623087313),(370,1139516821147631786),(371,11289920813158069854226),(372,11289920815357093109778),(376,102266662445202),(377,6936818043812565958802),(378,14020354227077420752956),(384,63140865383266934065693321275441217602),(393,74055672541911588818632850),(397,40047740014006757120057365177645629499),(398,37782879758955350617096239),(420,8781492448434473623694),(421,6936818040514165268627),(445,106115020095645),(448,1139544861915488429),(451,76171218835662161023672476),(455,284378989985798848779419333305396402693291713761640466),(460,12765561280206010277919),(463,1022603762376565184480989020239),(468,15975745127684363386912),(471,1139544311555875029),(472,282280555275775397087943393298),(475,138554707157193),(482,8412584591307564245127),(484,2069018727022511956627962493747206),(488,1753191),(497,124523196739434889154707464),(500,341683876171946513690942435481907419390011),(502,8892402621749917253808),(504,9335147001363427688605),(505,68009751991583458383241356),(506,68915892971992665942253714),(513,788217906391629969),(514,981870484633411611),(515,62871706699349633019265160),(521,837768498281513018),(528,75566497793053148128592076),(537,623997346519066714172260974762),(572,1026944424662933711),(574,1026937277300465809),(576,132506990534857),(581,2535541388330057441329611268161553),(583,1085492868750647441),(586,75869061383926822739353745),(591,1080987069898670224),(592,1008923428546789520),(593,1080987070167130256),(595,86446239585456102966550542),(598,12470512451469814947858),(601,972895731307430035),(605,8080642281020750913695),(607,1094495119531794579),(616,119861331779735),(624,1085473625686122641),(630,986391134678106271),(636,65289927305010855409795206),(640,12987070831177098764368),(651,80273610948663),(655,240188176272891670371462545434),(658,264946674495093971136369180698),(659,8302021240249109840075),(662,6494042137350315819142),(664,8302021236950171861131),(680,1139536064883155144),(681,1026942225773822109),(685,76473524289237686672859340),(687,1139536065151606984),(694,1135030266232520860),(695,34156139337730741036646417),(700,139104530268344),(704,626473226745148367570164220060),(707,23021327195926065716020356245241204277404448022560),(708,8781442908839042236550),(714,1126033504149856307),(715,1917155),(716,1982691),(721,132507124932816),(733,1621353597059530792),(737,131957033337000),(739,7708172341677700124820318760296474),(745,2609492113133236943756667484653500226481815584),(746,71939498793112749145948328),(752,34156139369260888915304480),(753,75868876889454591134261390),(755,8781713157805590405290),(766,277331515939561726010775109666),(767,13429788191944845393964),(768,307042983687456028022492430370),(769,98967590600807),(774,76473524293737987429793992),(775,16175194158),(776,986394431937814670),(777,1135039063399415980),(778,1080994218401956012),(779,1135037413930541228),(780,1135039063399170220),(789,214),(794,1139544861982597307),(795,1982519),(796,8265123242997524987979),(797,76473561115164140616687776),(798,242),(805,940939013525403965817992208413),(808,16443531443),(810,133606435086515),(817,1675403390463148084),(821,12322861933837510909966),(825,626468388938715869480406302854),(843,100953939941839588544659470),(857,8458074324795364698291946002014234),(858,24),(859,1785946),(862,9335178535360469369037),(863,626471413319574983329378107560),(865,111527207249060129654824974),(869,14351864145614343323654),(870,8781614063215860342918),(871,14499438098204019736582),(872,106394327000142494650777632),(873,14315123789751604543522),(874,14942159955973048975366),(875,15089733908562725388294),(876,15089887040847405711394),(877,3023169),(878,3514655),(879,3547451),(880,37782916774058281973399612),(881,3219725),(882,3350797),(883,118211594018951),(885,111526358554691710335696904),(886,3547409),(888,3547417),(889,133605159796917),(891,69291121041790809157195973726378098714),(892,3514653),(893,3547421),(894,3121439),(897,1094493469056270503),(898,3547423),(899,14499591230488700059682),(900,14647165183078376472610),(901,2609483948682194319512200457959218501728329754),(902,106390084321065885076029457),(903,14942313105852063088706),(904,788217906391629963),(905,85222285762590),(906,454634856505781752285016908601761049657410),(908,11843057419692470886414),(910,3481903),(912,3547439),(913,326709956706777189055988631770224998973499),(915,3383607),(917,3383611),(918,1067478468093370536),(919,115),(921,1032514839326225955247297888316),(922,80273610948710),(927,3547457),(928,1053944571010342955),(929,1058466873409683663),(930,1080944184179867760),(931,15052993570294320398402),(932,1139544311555645621),(933,1445724207648178236),(934,702641815480746012),(935,3187019),(936,3383631),(937,15033327712),(938,3481935),(939,24181431311148993462222862),(941,29319698112943135964528654),(942,39881586512054135041752243399245398075),(944,2842945),(945,2842911),(947,3514715),(949,1053922586415644778),(953,3023201),(954,3579064710499651502097),(958,31738066224962816010682402),(959,1860080661596823626),(960,3416427),(961,2974043),(964,1139548160517415093),(965,41875428490876228158322461255531888687),(966,1013428677374484683),(969,1139544862318485724),(970,29319698112917294823981070),(973,35365286459720864111280180),(975,264946977058590268120166260767),(976,11585118278274758623261),(977,16980533486),(979,3416445),(980,1026919683100868776),(984,3383659),(988,11806208973589243494429),(989,864786795631353905),(996,76170591772482038329360528),(1000,1008905284121591904),(1004,80273610948632),(1018,8892402621749313249456),(1025,810742502202245148),(1031,1917034),(1037,14362591262),(1046,564555065922452715531917860897),(1048,80273610948662),(1049,837749804301860922),(1051,864771402066083904),(1052,927821796849270862),(1054,981864992377716826),(1056,1008886590141939808),(1057,4381532820947998282513641844105248),(1059,1053937981860438171),(1061,75566497644411818020651146),(1063,9003105611335123452051),(1064,63145348132532910933258546447611813970),(1066,1135006073687965820),(1068,12322934001327489499206),(1069,8818327372738400362545),(1070,8264925050529462878257),(1071,12765628834750780817487),(1072,12987070831177165439005),(1073,1080959577744744497),(1074,38884462676264129894566962479476637743),(1079,5111768924269240721453340930744444),(1097,711654509138894875),(1101,8781442908838840983698),(1115,9224218816400468467851),(1124,1058449279075877039),(1125,1982678),(1126,810742502202261534),(1127,1080962878159519856),(1128,16913186940),(1135,6862891406993494630427),(1145,35893516913776679601310734258272854076),(1148,1080980472493310064),(1150,41875570517269519063728295760819888273),(1151,37222805957340318574729013610982662166),(1153,7600761173241754034209),(1156,123155906691105),(1159,1094495120471548102),(1160,125359158403281),(1161,3383583),(1162,19647258394216945615552526),(1163,1445673074652561430),(1164,16309379279),(1165,1292568831210160160),(1166,10551947470165694996502),(1167,1058459725644046478),(1168,1292568830941724704),(1169,22838639427276813758835404588860927289868983599136),(1170,3383599),(1171,1589788262728417302),(1172,279803768724178316658479456278),(1173,1080943082252017745),(1174,19647258394225192691089440),(1175,109411771653769707727052827),(1176,8781623074816718921863),(1177,1026940026280878283),(1178,71939498950755776856178823),(1179,34156139382775536758947882),(1180,8412670174545636294795),(1181,1058448728514674830),(1182,1126003273486254123),(1183,309519165923712734181814820878),(1184,11806425149669892284448),(1185,14206428078128464511811598),(1186,12987016787981636935697),(1187,10551947470165694996494),(1188,86441775180659589822799886),(1189,11142315338119512449038),(1190,1013423729169260689),(1191,1094477525801844870),(1192,8265069192108837552161),(1193,1130536013192077488),(1194,118211527385238),(1195,14508844018487257410519054),(1196,10551974489564368805902),(1197,102266997989522),(1198,1139548161054187691),(1199,2629947),(1200,309514328670813196232205615135),(1201,1013416029701955726),(1202,1139543212648366288),(1203,1445681871819423758),(1204,14508844000472858901004302),(1205,8412683685342639022215),(1206,75566276454642258394980506),(1207,1139548160987381938),(1208,3121505),(1209,1085491219751624864),(1210,932341340871843994),(1211,76168193357941247314985006),(1212,5866722219609307922478),(1213,1292586425543950368),(1214,3514721),(1215,279803768724178326555694850080),(1216,1445708812874547232),(1217,1085491219751575712),(1218,31738103154494604124217358),(1219,3121473),(1220,3383643),(1221,1589821252104241226),(1222,2842939),(1223,3416379),(1224,2580767),(1225,3121499),(1226,1134987379708313724),(1227,76169447916704787734986908),(1228,2535581007851665260734022372622370),(1229,8412728729038447321295),(1230,9335079445721628926112),(1231,9298240007366338158752),(1232,9224362949183213772954),(1233,29319845722916825407553568),(1234,67705712620638843091812430),(1235,1026944424327389391),(1236,1414228693312036890),(1237,139105000005852),(1238,7140032168158544747770912027902031),(1239,869290946961080477),(1240,842261101920100502),(1241,932333094467510411),(1242,932347937941610635),(1243,932341891634380959),(1244,1139544312495145127),(1245,139105000005820),(1246,139104530137272),(1247,1126033512875180210),(1248,9335178507319298637978),(1249,1589797059895279630),(1250,842260551895662682),(1251,842269348257251467),(1252,1062978718233223343),(1253,932341340804694166),(1254,1085473625686343855),(1255,139104530219186),(1256,19647258394225192422604814),(1257,986406526632845459),(1258,34155733468823776722681870),(1259,1058466323049701515),(1260,3416411),(1261,8781618567368733696142),(1262,139104530268376),(1263,2744607),(1264,24181431293125797785845777),(1265,1085473624679514269),(1266,1134992872366907451),(1267,19647110820264355939139598),(1268,137455262802130),(1269,1876152),(1270,72846488431829688939323532),(1271,3481969),(1272,1135030266030686301),(1273,9224444022772263788717),(1274,1135039063399211180),(1275,94905289007684416478355482),(1276,11806208971939372072977),(1277,19647110820272602746191886),(1278,75566497788542398319812755),(1279,589330188904001239532652576906),(1280,623994626362167563072124059817),(1281,75566497788544600430035082),(1282,60147454136610015368790030),(1283,7084382987553988771984),(1284,37783211921949166198521888),(1285,1135037413930401964),(1286,19647258443769736931311642),(1287,87421711687819),(1288,1089990971021205705),(1289,2170465435547780508135207559380998),(1290,1085464278964977830),(1291,11142315338119445266446),(1292,19647258394225192691040270),(1293,37783101309053563100954672),(1294,8781587041617827709063),(1295,71939720181062681064751242),(1296,9298167940976341516444),(1297,4868357726708844398926162876129310),(1298,1445688469694529562),(1299,9224362949183414952095),(1300,869298094524850333),(1301,1085492868750647503),(1302,5111761502066994175337067939487770),(1303,1058466322848465038),(1304,5071191731404422082588666576322699),(1305,6862972516324592582815),(1306,123151745294393),(1307,139104530292962),(1308,3481963),(1309,75566645218362758362513550),(1310,109411771653779054783848495),(1311,1013416029702013078),(1312,1085491220020134095),(1313,9335178535359059861691),(1314,1080969473349263407),(1315,14020088508102268911676),(1316,68917073721256414755258518),(1317,968389382431228047),(1318,968389382431228038),(1319,1013428127551529110),(1320,1094495120404332698),(1321,13577366650333239574576),(1322,8412728729038447386839),(1323,7084252354570109820987),(1324,118211594215559),(1325,8412710711340798935190),(1326,8412710711340798976150),(1327,1094498968963571893),(1328,1026926830329102471),(1329,1103507267595632840),(1330,1026944424662982860),(1331,968389382498336903),(1332,125359426838732),(1333,1026942225236975816),(1334,1026944424931451080),(1335,106695673137442950270910544),(1336,14496374841),(1337,105565532872872),(1338,1099010265776324808),(1339,118759605280937),(1340,596759038655833440422230089894),(1341,1715930838837313578),(1342,932356186829086879),(1343,106115020226720),(1344,515043508832525590247683227782),(1345,62871522186872349894213771),(1346,123709555318944),(1347,9224241334398806737050),(1348,123709823721632),(1349,9335137998015148269772),(1350,1013397337668722827),(1351,117661905379462),(1352,986376289995956366),(1353,1094495120471548054),(1354,1126033512673812693),(1355,1094498968963555482),(1356,134154848641193),(1357,16376332457),(1358,118211594494102),(1359,648548036309671951),(1360,783705503623798799),(1361,8154384215269987958920),(1362,8781519470030828453931),(1363,309514329630174494103362068497),(1364,1126020317460406426),(1365,27808651491856696322809878),(1366,18136064199188913963876366),(1367,309504657042854804172140847118),(1368,1013430876196315281),(1369,1292566082363932698),(1370,123709488251030),(1371,11806479192865420607517),(1372,8855450584058294812829),(1373,225322920576877649162462814222),(1374,13356005721448725102666),(1375,7674741838959682371724),(1376,623994626362167588914137374928),(1377,34156139261156903793066016),(1378,10551803340134145040406),(1379,16309403835),(1380,86871888756769),(1381,1139544862452711644),(1382,12765709902292852490266),(1383,932341341542793350),(1384,1071971074416271499),(1385,1562802403186245664),(1386,29319845736440270149648410),(1387,1589814654229102662),(1388,29319698112943136233275424),(1389,1425454),(1390,13577312604388730871887),(1391,1139516820946149533),(1392,1873550777474809888),(1393,16309403883),(1394,932332544376094859),(1395,309517654212968340240143351840),(1396,1589839395724034140),(1397,76171219038350535755694252),(1398,76472970675220451356410024),(1399,118761685926023),(1400,1071970524055871563),(1401,1071971074416656519),(1402,8781618568468245332103),(1403,1562766664964194318),(1404,98967590600806),(1405,972895731106562248),(1406,8781627577866590478538),(1407,111225344855148633803726895),(1408,1585386372356341792),(1409,9003092097240256929992),(1410,123709823836368),(1411,1058463574136578253),(1412,5111761502069282085085689812615227),(1413,16779190507),(1414,37783212016548400826384464),(1415,139104530301148),(1416,21924933333119725309190709636899574553868384034848),(1417,16779141327),(1418,94904624852840169098043423),(1419,1058469622188753101),(1420,134156526223527),(1421,14020498374702230372412),(1422,12765561280205473407007),(1423,1013428677173059743),(1424,1013428127752896712),(1425,16309428459),(1426,29319845686895725909377038),(1427,3579082724901046706193),(1428,8302003224201265791176),(1429,619041959399958371103059591372),(1430,8892402625598744764592),(1431,10551893412126692425745),(1432,11806208971389683367961),(1433,8634085138372831223839),(1434,8781636585065845219533),(1435,75566829861467523177136274),(1436,24181431311140196295327758),(1437,8634085152673193787467),(1438,87971601694747),(1439,87971600752655),(1440,71939720325196013834436806),(1441,76171219020332837369405644),(1442,1292583126337929242),(1443,123617277192009961460531234),(1444,4612172457219889520669),(1445,869291496716894365),(1446,104576695564619044209549341),(1447,1292595222710714416),(1448,29319845736440270149992480),(1449,75566866831521262576779476),(1450,123708816728209),(1451,1053937981860438159),(1452,65288783224021183625658416),(1453,1441249191900184608),(1454,8458383848191200402402953375744026),(1455,1126034063569346611),(1456,981886983818403975),(1457,34155069322960886986653713),(1458,1094498419207758029),(1459,869290946088542269),(1460,106113609998385),(1461,1292601820317450300),(1462,13023964301730452537376),(1463,74054491540395679445123098),(1464,1445724207648047164),(1465,96718677547952975860965401),(1466,309519165923766794971811274812),(1467,1139536065151500448),(1468,27808651527870649867649046),(1469,8043645160598173655071),(1470,309520072064724675183499501597),(1471,7932870154652696592522),(1472,9335178535359059812509),(1473,623997346519066714172261376202),(1474,118761685827607),(1475,1126002723596443818),(1476,13318999627365622546498),(1477,517249969260297448407461202620828797698114),(1478,968361891486376071),(1479,1126006022265364637),(1480,1085473625619144864),(1481,111225787599529900205940815),(1482,118761685434451),(1483,34155991687204313848217632),(1484,12765709898993713274909),(1485,106115489857585),(1486,37783211921949165929889821),(1487,12766097217358431739983),(1488,869298093920854161),(1489,1932097572630626384),(1490,1139536064882999453),(1491,1558361475721683018),(1492,11806353092076122865689),(1493,14020088509751939129436),(1495,8929206035155875692742),(1496,292677065891021230820277504609500746997786),(1497,1085473625686147217),(1500,37783211944481459865616416),(1501,37783211944482009621430304),(1502,1445708812874612768),(1503,2064508),(1504,2398346971400487747601),(1505,1950141653927059482),(1506,1139516821147566234),(1507,9224462010780681977995),(1508,29319845686869884500394006),(1509,8892402627796627038377),(1510,75566829685800745403760774),(1511,9224218816400803995787),(1512,1058449279075721355),(1513,1085492869623152800),(1514,1058452027854921882),(1515,8892357587952868188320),(1516,118211594494136),(1517,15772377263),(1518,10588994098295986184221),(1519,289712427268365146958739079202),(1520,15570763893),(1521,309519165923789306921090285597),(1522,8966144560948835467414),(1523,125358889951436),(1524,11806479192865622130720),(1525,11806479192865622065184),(1526,16175161531),(1527,309514329630174497402702397472),(1528,16980467887),(1529,240188176272918691969226989599),(1530,73450582456301171074187318),(1531,1126031863943119022),(1532,34155991763780352531103776),(1533,10551785325185745502233),(1534,9335147001365508333783),(1535,626471110829816136789755789499),(1536,118211594469399),(1537,1049457474863251662),(1538,264946673646399610962649014289),(1539,133604757168309),(1540,8855509140198896779432),(1541,48663876447975390342250552),(1542,86871553228939),(1543,932347937874485393),(1544,1139544312495145137),(1545,932333094467485841),(1546,16980467919),(1547,139104328810709),(1548,1103507267192979656),(1549,134154915815625),(1550,15772377295),(1551,12765561280206010277917),(1552,1071971074416402571),(1553,8265136760399987286172),(1554,123616834470152191827386402),(1555,1139516821147615401),(1556,282280554205729115229634494482),(1557,1071970520297775179),(1558,1657421977235587176),(1559,111230178284951948858630252),(1560,1026942225639629000),(1561,104580053358461655569883162),(1562,16778911919),(1563,8781708639361280761995),(1564,1126033512673747154),(1565,1126033512673763541),(1566,1094493471136538771),(1567,102266997989527),(1568,914318695957930123),(1569,8781582533071002132619),(1570,869298093987979421),(1571,2312442302471184555697872650256401),(1572,1094477525197996179),(1573,1126033512672960563),(1574,160949132097932079029763121166),(1575,1089990971155439762),(1576,8966086009753687195827),(1577,34155991763780352463994912),(1578,34155991763778151293124625),(1579,8966090515553747280019),(1580,75566829690313690879967366),(1581,1026944424058912928),(1582,8412728729037641613469),(1583,1562782060006162458),(1584,16309403867),(1585,8966104026902922125513),(1586,16980492475),(1587,16779190479),(1588,139102717935797),(1589,596759038582136555363808968904),(1590,127557845917865),(1591,76473782561672416254722225),(1592,774704907479539853),(1593,62871116281949232206848142),(1595,968361341394993287),(1596,1753142),(1597,6973711486325084610614),(1598,35737752051729),(1599,702630265709109302),(1600,619036216264346319887313035407),(1601,942134),(1602,9224430485583491883162),(1603,309514329630138468605683433504),(1604,53329938096157),(1605,35737752051741),(1606,14020088505352482938909),(1607,87),(1608,9224430485583491711115),(1609,309519165923712737481087778833),(1610,114859759342597481028821024),(1611,37781330205425513064038426),(1612,122407096840658888262115334),(1613,1026944424931295389),(1614,8412728726288929980573),(1615,11806208973589042167833),(1616,122105197422654854925770786),(1617,9224223320000834125978),(1618,1126002723327918234),(1619,98967590600758),(1620,9224358431288592777373),(1621,1126033512673779925),(1622,1085463728873529489),(1623,5111523776171343925250159546908719),(1624,981904030141407378),(1625,9003105606938620502163),(1626,8892402596457726746766),(1627,1013397337870123150),(1628,1013412731167154318),(1629,9224466514930870689962),(1630,842260551895662646),(1631,1013430876330262673),(1632,106114483200145),(1633,1094478076094660755),(1634,869295895300268189),(1635,869298643206905910),(1636,8597119583838905966732),(1637,932325396946477110),(1638,133605830910133),(1639,7969961801734012715143),(1640,869295894964723857),(1641,1126003273486385299),(1642,14362534027),(1643,1855536378965327904),(1644,71938761044935444219871286),(1645,10551947455322220896270),(1646,7933036814230610911367),(1647,972895730300936330),(1648,9224218816399797379226),(1649,8265082710607321956496),(1650,19647258443765338347929626),(1651,9298023808193931870364),(1652,9298023808193931911324),(1653,9261233907786281304210),(1654,67707778714526292569571424),(1655,98416425255046),(1656,9224466535823135162514),(1657,71939720181062681064857742),(1658,1094498968963571890),(1659,1080994218401956011),(1660,16616688737389691836617105506075492358),(1661,8966135553749580988562),(1664,71938761044946439000670342),(1665,8043748777478558138458),(1666,981838051121045537),(1667,11806208973588706598929),(1668,73148092629886893682802834),(1669,968376734960574611),(1670,968361341193633816),(1671,5387070839943407804471),(1672,1294366),(1673,69292378575947752997978706248991203359),(1674,986376289995858059),(1675,42041784876348427154792627861454028955),(1676,96718234826095207838384153),(1677,8781587041621451587723),(1678,1085473625619234989),(1679,128107534688406),(1680,134154915651745),(1681,623989789920938291659305222299),(1682,986391685037899935),(1683,995415378779332754),(1684,57128054056024804384047118),(1685,96718677547955175890878481),(1686,123151745146919),(1687,68917073748281311054004381),(1688,68917073730262514229903520),(1689,119311374540934),(1690,720663362090942603),(1691,12885614656),(1692,927828394320977935),(1693,1966192),(1694,1572928),(1695,833262149740863630),(1696,1687630),(1697,279805884750195533073965260814),(1698,1835104),(1699,100949475365900790123339790),(1700,1080977169931051089),(1701,1134992874514653275),(1702,1099011915781652655),(1703,72846562326920966499369136),(1704,13023838208638473871374),(1706,8781483441785578799263),(1707,12322906976431257542726),(1708,12322906976431257542670),(1709,8966086007002491936902),(1710,968370137823658119),(1711,1364644019581943840),(1712,9298172442926029996188),(1713,648548035370131481),(1714,16175194339),(1715,76170628652458287555674268),(1716,124806650757288),(1717,139104530301116),(1718,6936818043812565958807),(1719,8818385942080457679023),(1720,76473561182725831608721580),(1721,1135028616763613340),(1722,106114684625056),(1723,76473782561672416254722220),(1724,972895731106168978),(1725,1026944424327389329),(1726,1071953480082710663),(1727,68626466488985379665682959290887020570),(1728,12987016787981905813536),(1729,10604142622),(1730,86865781137438),(1731,139104060137653),(1732,8892393620597372297385),(1733,86867928686625),(1734,8892357587952868196564),(1736,12765628834750780792858),(1737,11585037196439035723823),(1738,990912328639144093),(1739,599228873441254880666002768072),(1740,8412697201641495560338),(1741,86441553765684210439553055),(1742,9298140884736309698590),(1743,86871888371745),(1744,2842927),(1745,9298244511517398925481),(1746,1085495067505451184),(1747,118761685573767),(1748,1080981022584717456),(1749,1071953480082833547),(1750,15828256725347812728861),(1751,58337459954917691727519774),(1752,8892199937224012447774),(1753,869296444452093982),(1754,589324444919721878331877048454),(1755,16779190447),(1756,1053948428093325418),(1757,752189109372567687),(1758,75564800543955386132258950),(1760,1080977166776803382),(1761,869293696008462390),(1762,86865042743313),(1763,68917073743778261719703712),(1764,8412728725739174199456),(1765,927828388281180175),(1766,12987016787981637378080),(1767,15637995687),(1768,7121168379410651947062),(1771,71939831077705953421156518),(1773,981899631557959818),(1774,132507124932784),(1776,309519165923789313519502458912),(1777,1126033512673460307),(1778,7084252339176946802713),(1779,7121168378859754864656),(1780,127556033904821),(1781,8265069165717538734161),(1782,936862533691826311),(1783,86867928424465),(1784,1058463574068936843),(1785,134156727763122),(1786,86871821705350),(1787,1562817797959680060),(1788,37783211917454912755327005),(1789,589328374592853540312551121064),(1790,1026919682631073959),(1791,1094495120471548039),(1792,1012654900665982928595003260938),(1793,139103590383803),(1794,837748702038147105),(1795,14027399352),(1796,1094495120404078731),(1797,1098997069220577448),(1798,98967590600728),(1799,1053941280395296874),(1800,1026919682631098536),(1801,927840490828922958),(1802,113254932537383),(1803,1094502817254269129),(1804,14630674522),(1805,1094495120404390089),(1806,1094502817254269082),(1807,12322780866295170981919),(1808,869298093987979409),(1809,720663361889624199),(1810,11806425149670160719904),(1811,1008859097451470879),(1812,11806208974138932191257),(1813,23878056036510077672480790),(1814,2398328957001978265617),(1815,1876184),(1816,11142887295272188502030),(1817,113807104753718),(1818,972895731106341011),(1819,869297544030847121),(1820,27808651491857247890653210),(1821,10551749296938616569873),(1822,86441553675605619815735313),(1823,1013416029702013070),(1824,960679253586773158480243392546),(1825,15975317252734481530905),(1826,123315045737123898500644930),(1828,8781582520977380950155),(1829,9224457533571481575594),(1830,1013428677307007121),(1831,87421241901083),(1832,13577312602188029632529),(1833,133605159870645),(1834,106115020087453),(1836,7895994680903786971279),(1837,309514329630138465305336471574),(1838,58337496888945382551404692),(1839,86744375574962615928217629),(1840,15637733519),(1841,10588723865274101784601),(1842,8412728728488490205391),(1843,12765583798204147130397),(1844,34156102417216046910119953),(1845,139104530170044),(1846,86742825904327642453377050),(1847,195614173465484308626752667679),(1848,106115490029728),(1849,14020088509750865256508),(1850,1360184397399408654),(1851,8892357587951794331808),(1852,1026944424058552477),(1853,122406174417886809864421391),(1854,1085497268340654256),(1855,8892402627797768069296),(1856,9335079445721628868768),(1857,1292559484488859662),(1858,104576031414278396255363103),(1859,264946977058585754074440130586),(1860,9224444022772263690413),(1861,8458383848191200402402401539301402),(1862,1026944424864219296),(1863,11142306355109513519118),(1864,9335079445721964486801),(1866,8892357587952934846621),(1867,623997344747949569275357003930),(1868,5821670599716483247289810708561946),(1869,8781582520977380917383),(1870,16040960227),(1871,8412688191692991824041),(1872,1002758937318736161087940681743),(1873,132505044066449),(1874,10551893420373096783894),(1875,137454323122290),(1876,23878683284360327426474001),(1877,279807093454708262015361998880),(1878,34156139369260889183739936),(1879,747778050492341194612722188326),(1881,8855419025868774957083),(1882,264946977058585738679398146062),(1883,1585388571379499040),(1884,15975290212992829071374),(1885,8043708243427744768027),(1886,1360181098864492558),(1887,981871590655615111),(1888,1103507265045233832),(1889,981886983952621703),(1890,837719562094108699),(1891,23878388113937700028153887),(1893,9224466514930870689946),(1894,8855491110951476633678),(1895,564566249851307184059699069068),(1896,279788655306547048443858264078),(1897,76171219038350535755800752),(1898,9224471048769685110969),(1899,133606233538741),(1901,864778000343506977),(1902,8043645193034236928064),(1903,1562817797959811164),(1904,1026919682966642856),(1906,10551803340134145040398),(1907,309517351944682983435171766286),(1908,1053939631262097546),(1909,5801348568476083368658189708288032),(1910,1139535513248047272),(1911,264937001834009812461609500686),(1912,76473782561672416254763189),(1913,9224466535821725835442),(1917,7600896314764337471503),(1918,8855364976073895190575),(1919,4421951574413229725848783705735182),(1921,1080969471202172961),(1922,105559626096671),(1923,708167596529302772121315049503),(1924,981883686357368922),(1925,869298093786652817),(1927,6641602578040792817697),(1928,1139516820207952017),(1929,10551749296938616537105),(1930,869293696008462448),(1931,106114214764689),(1932,5801393130689613225708247631265823),(1934,747788327321254800621033611302),(1935,940910601039015841510602686524),(1936,264946977058585738679398121486),(1937,383793754338753357110657146894),(1938,76473524235190090077667496),(1939,708167595791243854139286085654),(1940,14020376745076094410843),(1941,279803768576604378913216659487),(1942,9298212957725321977899),(1943,16912449651),(1944,9335147000265929326743),(1945,94906506713487256108621874),(1946,1855545175863590960),(1947,86446239585456102966550550),(1948,940906974040123966614305194044),(1949,1094495120403849351),(1950,67705712670180088998838368),(1951,869297544030838929),(1952,9298140883638609731611),(1953,8892357587952935330001),(1954,86444025976190899132301334),(1955,708177872841365309530366246959),(1956,309519165923708230582120095758),(1958,981870487519322139),(1959,16779141295),(1960,16309379247),(1961,12987070831177367224352),(1962,72542670403805058888892465),(1963,8264843959342521901081),(1964,1080943082251624495),(1965,118761684787223),(1966,15237573604870793191453),(1967,8966090515554149974216),(1968,76171292766769587997114524),(1969,601709891897325901003655594184),(1970,1094495670428688586),(1972,118207567044691),(1973,972895730838077523),(1974,5801308944722386652897029327806496),(1975,770200758566076550),(1977,623997346519066714166891987078),(1978,105563720261665),(1979,864770299802419233),(1980,72541415948638605697663088),(1981,67706930236360894685855894),(1982,842258351797813276),(1983,6899798441129537486876),(1984,1058460275534078091),(1985,932356186829086862),(1986,75564763609923296657752198),(1988,864777996719628321),(1989,114912791158918),(1990,1085481323207377038),(1991,72846562308897770688823494),(1992,1126033512673271955),(1993,79171347292193),(1994,856725236946700783730016108570),(1995,1085496716705276043),(1996,10552217697139460145183),(1997,8458383848189244921429799096246303),(1999,7121285486749288890523),(2000,11585361481450796834863),(2001,7637740263871517638790),(2002,8781587041621317828747),(2003,73451099005688527476924616),(2004,76171255940832136789590160),(2006,128106930692230),(2007,1950091627960025114),(2008,34154552733070276633559054),(2009,13577312604388730609711),(2010,86871553228943),(2011,5111761502068839273129533849911328),(2012,37783101309046414865981457),(2013,9224358428539813626015),(2014,85771571175457),(2015,619036216264256261090582978714),(2017,114852565058373786924490781),(2018,44131105699797613446176793),(2019,5387097863744825860129),(2021,9224471048769685356736),(2022,111230030769521959713120310),(2023,7707939643711617683618049972248634),(2024,8966131047950796308680),(2025,1094498969097773234),(2026,1013430876934512799),(2027,8855279415932480438384),(2028,8412728726288392781981),(2029,8855450586807208157384),(2030,7637794315862870679686),(2031,972895727750733959),(2032,972895731106586825),(2033,911182205488357403853501104189),(2034,309519165923766788923356061713),(2035,1013412731167056011),(2036,8154433776310929703112),(2037,1094503917235626163),(2038,932332544376094855),(2039,968387730009702535),(2040,8412584595705275089031),(2041,1053963823470985419),(2043,856730678146176996341057290266),(2045,1523770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546959,get4 s2546959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36045d6c5f314dd 0x2c4658888dd08ce 0x1dbc0778b950ded 0xd742338d811792) (w 0x236c45389070252 0x19242c38b11104e 0x2c4634d87230d26 0x67c414846711e5)) (q (w 0x16ac3be48f386ba 0x97410d83d906be 0x294c5c985cd148e 0x1e7c4f78a390f4a) (w 0x119c2f987651312 0x20544548835163a 0x207210dc3fd11e6 0x2ccc413479f96f6))) (q (q (w 0x25443cf821b11e7 0x14e41f487231622 0x86e0ed82d90d36 0x67c3e9886f1055) (w 0x119c421818b0366 0x231c470890d1156 0x14e410d88ed1216 0x1a4c0ed856d0d36)) (q (w 0x3bf449f421b85b2 0x34d46a48adb00de 0x20e40978a0f0e22 0xfa645d88c3118a) (w 0x21be56d806f1e91 0x283c3888d350f8e 0x23ac4748841025e 0x119c7bc8d489623)))) (q (q (q (w 0x210c5d688dc96f7 0xab47184b958afa 0x34d43e68adb00de 0x1dac0978a0f0e22) (w 0x1ddc3908b95120e 0xfa45888b7b0afa 0x1a6c61e81b71fbe 0x26242528398975b)) (q (w 0x15f4077876d09ee 0x2b6a5dbce5b176b 0x366c2e6806f154a 0x1c1451c87c7128e) (w 0x4a43b4876516c6 0x18e440f85f3163a 0x2a9647588d311d2 0x2b6c21f82c50179))) (q (q (w 0x251c6cd856900de 0x1da427b870509a6 0x70413b8b1d01de 0x117c2338d491052) (w 0x15b429c884307fa 0x23742338b9498eb 0x2eda5cac53918ea 0x209c46d890708ce)) (q (w 0x2eb46a08aa5172a 0x15b434d86c70a72 0x3f7c1f44aa58d26 0x1f821f4c69b187a) (w 0xfa440c8b958332 0x1fba1f4c18b1176 0x1d1450787cf035e 0x2da65b48a468f9f))))) (q (q (q (q (w 0x17cc3c787a50c62 0x1c4443787c4975b 0x20f40978a0f1a6a 0x21be7ef8bad073e) (w 0x283c3e681af0fd9 0x2dec3e7886f0ed6 0x62c61e8fdf1622 0x2d9c56d47cf8d36)) (q (w 0x2eb451e8a471bd6 0x1d944c48a390f4a 0x18e440f85f3163a 0x18e647588d311d2) (w 0x21be41481990fdd 0x21bc233839f1759 0x6643f24a3d8316 0x1fb251eca3d103a))) (q (q (w 0x28f4588c8270332 0x62c1f487cf0c72 0x15b434d8539154a 0xab43c543e98d26) (w 0x283c69a87d312ee 0x1a4c61e8fdf132a 0x1fc231cc69f0d36 0x62c31c882b0332)) (q (w 0x238448684671086 0xfa4476890b118e 0x1a6c29c82d90436 0x86e34981db0ada) (w 0x6d45078fdf1065 0x11a40d9884285b3 0x1a7c61e82d887d3 0x2b042de820c85b3)))) (q (q (q (w 0x204c0cf884308be 0x1efc363888b05b2 0x221434d888f07d2 0x1a7c29c8889110e) (w 0x1a4c0ed856d0436 0x1c144ac8866841b 0x147456d87691df6 0x369c01284a5143e)) (q (w 0x204c1fe800315de 0x1b1c29c8885111e 0x18e634f87dd0d36 0x222c56084bd1805) (w 0x1a6c34986c70d3e 0x1e2c31c820c8f17 0x204c0cf884308be 0x15b41f487bf05b2))) (q (q (w 0x221434d888f1106 0x1a4c0ed8889110e 0x83610d85390d3e 0x1efc2348e051085) (w 0x15b429c820d092a 0x1a6c4478885110e 0x1a4c10d81db1112 0xe34441420d8d3e)) (q (w 0x1e945d68a53148e 0x210c1cf818b0f1e 0x2254106889108ce 0x22244438885111e) (w 0x1a4c29c81db0436 0x36420edc69f0d36 0x1d444c48449167e 0x143c0ed420d87fa)))))) (q (q (q (q (q (w 0x224c71c421b9a8a 0x63440a42d987fa 0x1f521c6c7fb0fbe 0xd8471c439f832e) (w 0x18e61fe83e98246 0x2b223c5c6871989 0x168c1f68c9b05ae 0x160e36385830a1a)) (q (w 0x160c2b684951211 0x6c43f045838d26 0x22e444c8bef0f9f 0xa7c34984ff118e) (w 0x15ec1d487768fbb 0x34f21d4c4ff0a72 0x2272421c6b50362 0x6c43f6488b9a0a))) (q (q (w 0xea251ec8a712ef 0xcac3f843a99086 0x3fdc19b85cd0c02 0x1cfc4c487b1072e) (w 0x1ddc3b6835906ae 0x242c27f857b1346 0x6c43f8433790a6 0x238445583fd066e)) (q (w 0xa7c3ee83a91216 0x1b1c29c862907da 0x15a421b84270d36 0x86c0ed84d90aea) (w 0x1f3c2bd43378d26 0xd7478f87ad12fa 0xea646383579132 0x2fbc4548467040d)))) (q (q (q (w 0x13342fb8bde8c03 0x1ac410c884d11ee 0x32545f48a471ce6 0x17cc49747dd86ba) (w 0x18043ee88a9148e 0x1cfc6c883fd0a3a 0x1db43d889890eee 0x18062bd876f0f4e)) (q (w 0x1f7644e835d1e71 0x2f2429c4ff0c01 0x2b6c3e68093036a 0x2fbc15582b7053e) (w 0x1f7442988a7120e 0x13fc2bd876f0f4e 0x15dc106876c90a7 0x2a960c58f0308ce))) (q (q (w 0x119c59fcba30f59 0x28f23eec8dd0fba 0x13fc42987dd154a 0x220415b8b3090a7) (w 0x62c0da87f10fa6 0x1ddc3b6873f041a 0x243445584670aee 0xea4429890b11c2)) (q (w 0x1a6c3248539066e 0x10fc21b856d09fe 0x76c26c85750ad2 0x20521d4c6930436) (w 0x2fac44e88a71d0a 0x1ddc3b6873f1312 0x25442c348538af6 0x3241c74587918e))))) (q (q (q (q (w 0x24741cc835d067a 0x209c42488a70252 0x1b7c4c487a70c02 0x1db43b7873f0e0a) (w 0x291a1c7c57b0eee 0x67c4148467167e 0x119c5f94a3d86ba 0x28f44548815154b)) (q (w 0x1f741c788f307fa 0xff4552438f8aea 0x242c470890d1056 0xcdc2c3838f11e7) (w 0x192429c84e50752 0x76c27f869b0d26 0x1d5a19bc21b0aea 0x3c23483a980f6))) (q (q (w 0x3400583fd047a 0x384c7848e0f000e 0xa7c1638adb0f16 0x2b041f689e30452) (w 0xeec34d86c7092a 0x6dc26c8569086e 0x161e34985750ada 0x81c0b4832f1c25)) (q (w 0xe8c1d28225053e 0x1dbc3d38f1f06aa 0x230c46288c70af6 0x395478b8e1282d3) (w 0x1f840d787c31982 0x6dc27f853902d2 0x2340808b7a8eaf 0x45c6a48183030a)))) (q (q (q (w 0x8364c48d91041a 0x81e1aa8b9b040d 0x83446e8f3908ce 0x1ec718478b836e) (w 0x2ee251ec9af15b6 0xe8c34583550cc2 0x1f341bf8f0a954b 0x16d45528db9147a)) (q (w 0x1ddc39081b718a6 0x36e251ec9070af6 0xa7c1d383a506fe 0x1e9c3c588db147a) (w 0x13fc2bd876d0ede 0x3c5c467478b836e 0x119c6a48cc11caa 0x2a967f18f38947b))) (q (q (w 0x2cc60db820d11ba 0x1f346608f171c1d 0x2cc472a87ed035e 0x1dc44f7876d0f16) (w 0x28f42bb876f0f4e 0x834470478b89fe 0x15dc3b6878b1216 0x6dc2c38757147a)) (q (w 0x15b427f869b0a72 0x76c349821b0aea 0x357c718420d866e 0xa7c1638adb1a72) (w 0x14e42c1849507da 0x15b427f869b0d8e 0x86c2ba8569086e 0xcdc0ed84d90d26))))))) (q (q (q (q (q (q (w 0x3d44364495841a 0x35243f088ff0b07 0x13fc29c81690382 0x2e5446385750ada) (w 0x3a1441445879032 0x24bc6c8475791ba 0x1e2e3d8898907fa 0x1f14438807912b1)) (q (w 0x23fe3bb87050382 0x1f9447f84671fc5 0x17cc523878b103a 0x27bc3b689890eae) (w 0x15ec3b787a70ee2 0x2f2497c53909fe 0x1bc3e682c50382 0x366c4a38b2f15b6))) (q (q (w 0x24bc41388db0252 0x14e42bd87770e0a 0x2da4529492f89fe 0x1dbc4f787a7147b) (w 0x119c2bb8b318ee2 0x24bc588818b10de 0x161c47984ff0a72 0x10fc19b820d092a)) (q (w 0x15d42b68569086e 0x1a6c34985390436 0x76e0ed84d909fe 0x3fea106c10319dd) (w 0x2d320edc69f03b6 0x223c3fc8fcf1326 0x19f4623421b912a 0x341c64f805d0f42)))) (q (q (q (w 0x1da439f86fb0dbe 0x1f843e184a5183e 0x62c0de8afb1182 0x35cc3fe8fd11ace) (w 0x22e445e86490a72 0x260a19bc8c706ba 0x15c224acc9b0372 0x161e6b98b1f1fd2)) (q (w 0x12542c383371131 0x3aa43da4337917e 0xd741fe823d07d2 0x164424b87c490df) (w 0x24be30786c891e7 0x1f3460f87611a55 0x18e23b0c86f100e 0x1d8445387fb047a))) (q (q (w 0x8f41ae8ea88ec3 0x21be46d889d0f8a 0x6f457d84a50ec2 0x14e47e88d670316) (w 0x76c6db8adb066e 0x279471c47619ae6 0x22ac7a08f2d07fa 0x14e43b0890b11c2)) (q (w 0x76c6db8adb066e 0x38bc24a4337866a 0x161a19bc3370ec3 0x76c58583370ec2) (w 0x1d9c7b58c1e866f 0x36dc56d89f70e62 0x22e43fe8ebb1186 0x8f416c4761918e))))) (q (q (q (q (w 0x366c16f8e9885b3 0x201c04281910422 0xd7444982d9104e 0x76c6b98761125e) (w 0x24ba108c3370a72 0x1fec1b08b1185b2 0x35cc3b08211114e 0x84629c81db066e)) (q (w 0x2144fb8991094d 0x64449784a7880a 0x207446d889d0ffe 0xcdc6b987610422) (w 0x1fca108c53903b6 0x1b7c7758d9b13ee 0x129429087690e0a 0x359c0c581c715f6))) (q (q (w 0x1d8419a88931fa2 0x36dc56d85391ae6 0x84619b81db0422 0x129c0c5818f11e5) (w 0x84440e88db0ffe 0x35cc3b08db715b6 0x84629c81db066e 0x14e448589e51621)) (q (w 0xa7c0e383a4894f 0x2144a58f4706aa 0x22ac6db8adb05b2 0x1da43908705094e) (w 0x23844158f411b22 0x14e43b082111216 0x2c2c6b9833703b6 0x216c64b421183b6)))) (q (q (q (w 0x230c44c8129047a 0x2b6c46388b91032 0x3aa409487b685b3 0x8f41fe835d1c72) (w 0x251c3b18b1c894f 0x129e1fe84a7102a 0x4a41ae82a90e15 0x129c41388a70f9a)) (q (w 0x2aea253c86f1a72 0x22ac79687d30552 0xb6425388e11056 0x62c0e281c31a72) (w 0xc6c30f859115b6 0x157419a85390476 0x38a407a89168477 0xc6e2d08b2a85b3))) (q (q (w 0x8ea385c9a916b9 0x8440ed83371616 0x1f0c15481e48423 0x8ee45688bd036a) (w 0x20e219bc1db0d91 0x216c50780bd004a 0x2a542b48437087e 0x30f42b681db1aca)) (q (w 0xed42b44761853e 0x1d8419b47638766 0x18a4324823b03ca 0x22f410888bb0ada) (w 0x36dc56d88b9115a 0x84445d87cf03b6 0x19f43e5423b9132 0xaa43e7c7bd0ec3)))))) (q (q (q (q (q (w 0x8f475445d38ba6 0x12942e988db0f8a 0x15b429c81b515f6 0x2b6c11d82110ec6) (w 0x216e1ae81db1b6e 0x364c2e785950a39 0x262439583fd047a 0x22d40f245958f62)) (q (w 0x1abc2cf859511d2 0x2fac39b87390f4e 0x2b6a2e7c35d0c92 0xa7c3238cc90ba6) (w 0x36dc56d86290b9e 0x340c667883c8ba7 0x8f475487c5141e 0x10f421f85d311b6))) (q (q (w 0x2bec2b484a5086e 0x216c19b8d65152a 0x30f43b1856d0a72 0x36dc56d823b0422) (w 0x23a22e9c35d03b6 0x19847e5485b92ee 0x216c2ca87a50d5e 0x84429c83371aca)) (q (w 0x76c6db8adb0476 0x234a11dc5d306ba 0x8442e9823b1116 0x174e6a8857c8477) (w 0x34f242dc46900f6 0x6b43e3423b8476 0xcda437cf930fce 0x8ee11d888b8c36)))) (q (q (q (w 0x216a45ac2d31ae9 0x1f4400783fd035e 0x2c7068f091c1e 0x395445a8e13000e) (w 0x2b6c0db89e3187a 0x27b2479cb231b6e 0x10dc21f88f305ae 0x165c54a85690776)) (q (w 0x6dc4f18b230c2e 0x15b40ed85390476 0x219211dcbbf0422 0x129c44c87c30552) (w 0x76c6db44a78156 0x8ec2538adb10cb 0x2c72253c5390422 0x34444c48f9b1676))) (q (q (w 0xa7c5f587370e72 0x15a421b843d0c86 0x76c29c8597152a 0x251a479c2110476) (w 0x1da43b387050502 0x32a140c1290732 0x1da448bcbe90dbe 0xa94150851d0e6e)) (q (w 0xff411e85950cfa 0x2064413882503ca 0xa0440f8821102e 0x187c57d8adb094a) (w 0x76c324853911e6 0x84411d87630c52 0x8f4737428186ba 0x208614f82c915b6))))) (q (q (q (q (w 0x1e6c17f82fb12c1 0x15ec3578463099e 0xd743bb87af0afa 0xbec39f891685f7) (w 0x286415282a10cfa 0x187c56d823d010a 0x10dc21e88210c86 0x236454a8569084e)) (q (w 0x207446d88b90b2e 0xa0446988af11aa 0x76c324853906ba 0xa0625382110476) (w 0xb2432185f10601 0x117c23084630c3e 0x366c2be857b15b6 0x2624382876d0f4a))) (q (q (w 0x229c0948d910ed2 0x226444b889f102a 0x14e414088a1113a 0x129c108823b0c92) (w 0xbee7ba881e8503 0x196c21b84d30ad1 0xb7c33085f10c86 0xcec35786b10592)) (q (w 0x8f436f87a515b6 0x364471c87691312 0x14e4599812907fa 0x254425381db05f6) (w 0xd74108823b0502 0x2ccc0948e8685ff 0xbfc30f8adb05f6 0xa044a8853906ba)))) (q (q (q (w 0x227a17fc2110476 0xbfc108823b1eea 0x1e7c46942ff8502 0x8ec108828105fe) (w 0xa7c399876e8503 0x1edc2348c870afa 0xbfe1ae881f1032 0x137c36f89a90cb5)) (q (w 0x1ac42b487af09a6 0x129e29c85f1087a 0x1cdc39c872b0e15 0x190c14f8beb0e17) (w 0x1f2417f8129094e 0x233217fc35d0a72 0x191432185bf0c0e 0x244c6cd47338c36))) (q (q (w 0xb245f58adb0e6e 0x22b40f247c9853e 0x1f2456d88bb117a 0x796314829f0592) (w 0xc9419d895f17d1 0x137c32d868d05be 0x190c21b856909a6 0x344409484a703ca)) (q (w 0x186c11d864905fe 0xd740ed82110502 0x84411d82fb03cb 0xa040cf8e268503) (w 0x2cba0f2c21103ca 0xe62140c46912f6 0x2bec37f84a513b2 0x36dc17dcadb1b36)))))))) (q (q (q (q (q (q (q (w 0x22643b1853905ff 0x79440a81db0422 0x79444f8f750476 0x2c6a0f2c2110476) (w 0x10dc3fa44a7864a 0x7960f286b68f93 0x1fd60948c5f0731 0xb346d88db30de5)) (q (w 0x208611d8d108de7 0x228666384e10f79 0x1f1c30f81c111f9 0x1c146cd8b2f15b6) (w 0x22ec4748d910ed2 0x3bba456c1290a72 0xb1c3e68adb010a 0x366a45ec29f05ae))) (q (q (w 0x187c17d427b84f6 0x350414088bd0f92 0x1d8c2b68539115a 0x2be217dc4370252) (w 0x45432c86690cfa 0x22d44f184bd1142 0x62c6a2819d15f6 0x165c54a856905f6)) (q (w 0x15b419a81db1042 0xbee0f282110ec6 0x1282410ca7f0fa1 0xcbc6d987331982) (w 0x1f242b484df0d1a 0x79411d856d0de6 0xbee10882fb0c36 0x1cce2188e890f91)))) (q (q (q (w 0x1ef2456c2111a89 0x7043e748bd8cfa 0x2be416b8a7e91e7 0x278c450867d0f96) (w 0xa0447988a1916a 0x228247ec1290a72 0x23f647e818b033a 0x15b417d88ad1a82)) (q (w 0x1f420f2c21103ca 0x35427c42fb86f6 0x7044f644f9800a 0x10fc21e843705ae) (w 0x7960f286b6915b 0x14e4455819f05fd 0x844476876303b6 0x238411d882b118e))) (q (q (w 0x13e44ad42ff83ca 0x23b447e856c89f3 0x20ac47088c70422 0x79617f823b03ca) (w 0x137c32d84f90d19 0xd7478f421189a6 0x65c3d9423b9132 0xcec62586ae85ff)) (q (w 0x23b6249859089f3 0x1dbc6c048fd8372 0x70414087ca922f 0x306c73c494b8316) (w 0x39e24afcb030372 0xfbc5f489618316 0x1c343e04977864a 0x58a4c8c8a9113e))))) (q (q (q (q (w 0x8d419d49a98cd2 0x1dbc36f86f7067a 0x36044b88d810eee 0x1bde23183b0846b) (w 0x26244be851d0afa 0x2f7a4b8c7370e7a 0x2fa45f58c950432 0xff430084cf12e2)) (q (w 0x1ac435785f50bee 0x132c23086f6899f 0x26244be851d0afa 0x180426787a50f5a) (w 0x31c19d44cf87fa 0x1bfc48e84cf0dbe 0x4a47cd819f0ed2 0x213447b88290eae))) (q (q (w 0x1c2c11a44cf8c92 0x229c4138129033e 0x8d63248849120e 0x1ad47db83271411) (w 0x29d40c581bd0cc2 0x14e46b98b091ace 0x203a2face2f066a 0x1e944c4851d07fa)) (q (w 0x257c33085f78d5e 0x2a5467884a50bea 0x7940ed85390b2e 0xcd47178c3d1a82) (w 0x307c5f587fa8beb 0x2b6c39f8989148a 0x6f431187af0f4a 0x359c5c186af0316)))) (q (q (q (w 0x1294535864f0cc2 0x35cc5908a751f4e 0x38bc0f281db0a72 0x11c2f646f78bea) (w 0x186409783f71352 0x7bc0f4851d070a 0x129432783331312 0x1abc27a81030f4a)) (q (w 0x19a470383e512aa 0x6e44af85910cc2 0x17d437b85611936 0x30f40f281db0a72) (w 0x34f21c2c3351c5e 0xe161c285f586ba 0x12943308df70731 0x35cc5118b2114ea))) (q (q (w 0x378a30cce2f0a72 0x262419d839905be 0x1ebc3d281290dbe 0x13e211dc23b1032) (w 0x1da44c486df0f4a 0x20a43ab812909f3 0x2f6461f865e8def 0x2dd437b475789ee)) (q (w 0x4a427c83988def 0x1d5c25286f7104e 0x165c30c8c9b0476 0x79419a81db0a72) (w 0x37e211dc3851c5e 0x2c8453a84a50cc2 0x13e67178d730ffa 0x38bc34689770d11)))))) (q (q (q (q (q (w 0xf944b0891c8c33 0x129427b84f501de 0x1e9438289890732 0x1bde33086af0f5e) (w 0x1c2c27c8c9b0c32 0x14e444c88190252 0xe1471781e503b6 0x2c845b78a7489f3)) (q (w 0x38bc29c8d731126 0x20a472887b69093 0x39e44f781290386 0x16d41f7873b0e16) (w 0x186671786890c32 0xf941928c0b1cf1 0x258671784f517b2 0x62c1928e070b21))) (q (q (w 0x2b6c1558beb0722 0x20a41fb8b830c46 0x129432783990a3a 0x1e9439f898912c2) (w 0x186433086af0f5e 0xe467178c9b0a72 0x129473c818b05b9 0x347c60183ef01de)) (q (w 0x1bdc34446199c5e 0x326c1c888150c32 0x14e411d84f91092 0xe1471781e503b6) (w 0x17cc76f8d908477 0x8ee2fa823a870b 0x62c0da886317d5 0x26a41358a328723)))) (q (q (q (w 0x13e63278b830c46 0x62c0da83911321 0x2e0c2f6862309f2 0x147408b83fd101e) (w 0x1cfc4c4897d0a42 0x1abc3d787a50f5a 0xcd429c86610c9e 0x7940ed8a75094a)) (q (w 0x10fc21e83bb187a 0x2bec26985690862 0x8ec2b687631a82 0x43c3f043918bea) (w 0x1dbc5f4891d0af6 0x4a47cd870b0dfe 0x226440c895106ba 0x3e222fac5391176))) (q (q (w 0x36046ab85c90b5e 0x1e9453787510f62 0x133c52385f308ce 0x1394391823507fa) (w 0xaac2d68632846b 0x8cc2338adb1d5e 0x2094414881f0c46 0x193c1cc8b830bda)) (q (w 0x3602267c539094a 0x133c57d45af9eea 0x10c4390898913de 0x1ebc3d287ab087a) (w 0x198426f86af0ad2 0xe442fa82350ec6 0x14e40ed81e50476 0x133e7178a74846b))))) (q (q (q (q (w 0x79411d8763046a 0x291c4c98d90846b 0x1eb44be85ae8c33 0x133c29c86610d5e) (w 0x1d8c11a88a9113e 0x79411d83910bea 0x3c146c0423583b6 0x12941cc89890eda)) (q (w 0x22a43b18afb0a72 0xd7440a889f03ca 0x8ec1c885f5046a 0x8446b3423583b6) (w 0x13e211dc1db1ae6 0x188c2f680a9008e 0xfdc1fe8e3f101e 0x148428e8d41022e))) (q (q (w 0x1b2419a85391312 0xe4632784a5037e 0x26bc6dc85f3119d 0x39722d7c3310c4e) (w 0x188c16d81eb025e 0x1aac1aa83a50b5e 0x3ac1c887a50d5e 0x198419884f50206)) (q (w 0x35ec70383e512aa 0x157472a8c9b12be 0x6fc2c8899f0476 0x38bc0f283350a72) (w 0x76c11a86c9187a 0x203c27c85ec8723 0x14746a0811707fa 0xcd429c89890a42)))) (q (q (q (w 0x17b227cc64f094a 0xe9419885af1dc2 0x1abc35583550746 0x10f421f84f90f4a) (w 0x19842b4864f14d6 0x3954267821115f6 0xe442b68763036e 0x76c29c8c3d0d92)) (q (w 0x8d471781e5066a 0x13e67d787ae8723 0x1bfc2d7c98f1a25 0x66407a89288beb) (w 0x3142385c7ed0def 0x1a3432b8659065e 0x20241c2880690c7 0x224c42483610ffa))) (q (q (w 0x39745a548cf8a72 0x4140758ec314c2 0x381c3ab8955097a 0x233c0e28c9b0b22) (w 0x2a5443186610cd2 0x38bc19a81db0b2e 0x1d5e0f28391046a 0xfbc467c1c51cf1)) (q (w 0x38bc58186891ae6 0x1f5407a87f692c3 0x12943f982dd12e3 0x8ec57d83610316) (w 0xcd429c8d731092 0x58a11dc1e50722 0x3b0c530806906fe 0x12f432781050006))))))) (q (q (q (q (q (q (w 0x381c1f2895509ea 0x8ec0e28c9b0b22 0x76c3ab89610cd2 0x8d471781e5066a) (w 0x29bc38640698722 0x231476687c31a92 0x3b7c1cc423b9176 0x34ea3abc8191d9a)) (q (w 0x3444094880f070a 0x9ec68847578eae 0xe9213dcd410316 0x1da41aa87211cea) (w 0x34441cc87f5010a 0x188c56d8d4104f6 0x1d5c2f685e50466 0x198457d84a50c9e))) (q (q (w 0x29dc6ba427b899e 0xa0445e47578662 0x62c0948d451296 0x10c413d47f58382) (w 0x1d8c10883bf087a 0x76c29c839100d2 0x8d471781e5066a 0x188c56d40698d6e)) (q (w 0x1a60348bbe83cb 0x1a2108c191073d 0x1e9473942358a1e 0xe3e1c7872284f7) (w 0x234a1abc3571175 0x24c59e43918fba 0x1d744748619036a 0x3e6c570439f91d6)))) (q (q (q (w 0x17aa391c81912a2 0x1b7c7d0475d84aa 0x19843bb8adb0cb2 0x1f765dd857b1b6e) (w 0xd5c424c35d0362 0x22ec44c87e11186 0x14744c68d9286af 0x195c32c84a505be)) (q (w 0x16543d286af0cc2 0x227c474835d07fa 0x1db4421857a917b 0x6d466445958b2a) (w 0xa7c15486470f9a 0x16543f681b10b9e 0x165c45e862906ba 0xd5c6db8adb1a7a))) (q (q (w 0xe7c56d45958b2e 0xe7e44f88bd06ba 0x14e44218601101d 0x16541cf84ff0c92) (w 0x10fc21e84370ada 0x165c1ab84d90ad2 0x76c03484ff046a 0x21241c8439f8a72)) (q (w 0x1f9444e88d311b6 0x76c29c8357073e 0x165c034823509fe 0x22e4391889886af) (w 0x22f449743919176 0x129442f8826873f 0x1a0456d86571b36 0x26241f686470c3e))))) (q (q (q (q (w 0x1ddc3b6829f0e0a 0xe7c7ba857b10a6 0xe7e29c84ff0722 0x236c3cf835d0fb9) (w 0xe3c1cf889d11a6 0x13942cb83570722 0x13fc0ed86490a72 0x13642b4843d086e)) (q (w 0x21b21abc069046a 0xc54065438f864e 0xaac0f243918672 0x75c11985fd0bd6) (w 0x1ac410c82650722 0x1b7c3d38be9192a 0x1ddc3b7859f0e7e 0x17142bd89a31776))) (q (q (w 0x13fc29c884306ba 0x109c3248d451a7a 0x15a421e843106ae 0x76c03484d9046a) (w 0x22d44f18e1286af 0x384a1c8ce55036e 0x6bc3e18f171982 0x6dc3f0839102d2)) (q (w 0x180c57c41699caa 0x6a1c8c8b513c6 0x1b8c3bc401b9e2e 0xc42fd821700c2) (w 0x18c414380af07fe 0x216c62a807b0162 0x1ddc3768721055a 0x119c2bb877113de)))) (q (q (q (w 0x1e2c5234031835e 0x1dbc3d3880f0be6 0x34ec23385770eda 0x39540b4839100c3) (w 0x5ca0b4c539036e 0x15ec3bb87050b06 0x1f8440c81990252 0x1eda1cfc4ff0a72)) (q (w 0x1d441fe89470cd6 0x1ddc3b6880f0e0a 0x242456d857b1a72 0x18429c88ad1b6e) (w 0x13fc29c8169073e 0x351426c85690ada 0x1e9c552406183b6 0x15dc3b8876f13de))) (q (q (w 0x39541c888dd08ce 0x5a646d8539036e 0x236456d867d1e0d 0x23fc10343919b6e) (w 0xe4446e8f3908ce 0x1ddc3b787050f4e 0x5a440e81990af6 0x18445c87e511b6)) (q (w 0xcd40ed85391a8a 0x1a411a856d09fe 0x8d46a2406186ae 0x3c5c6608af882d3) (w 0xe463e582079caa 0x19f43de8dc30035 0x34ec35a80310722 0x6dc0a984ff1a82)))))) (q (q (q (q (q (w 0x2c8c56d86b71caa 0x2afc3de401b9e9e 0x1b9c07780f509fa 0x2b545d88e5b094a) (w 0x1fd423381990eea 0x344469d86b50252 0x350421f84371616 0x6c35b853909fe)) (q (w 0x10dc0b48427087e 0x8d42b687630ad2 0x14e40ed806909b2 0x207a00dc35700c2) (w 0x2c72018c8d31b36 0x2efa030c19f15a6 0xd6c71c401b8036 0x64440f40698246))) (q (q (w 0x5a676d889f1002 0x13dc67880d50cbd 0x227c713881e846b 0x308a1cfcf7506af) (w 0x165c7e544e58766 0x6c2cac6650b07 0x12f44ad459f83b6 0x1e8c2e887888b9f)) (q (w 0x174654d8a370666 0x2e5a2fdc9bd0cca 0x17f644f88eb1bd6 0x18064378f77113d) (w 0x167a301cbf115b5 0x167e00d81db0bf6 0x23b22fdc0f51285 0xe042cb466b838e)))) (q (q (q (w 0x218c1978d690dc7 0x167c33289bd1536 0x167e00d833503b6 0x2262373c50d0abd) (w 0xc6c54547239206 0xc1462847758c36 0x165c3bcc9cf0cae 0x6c3328581066a)) (q (w 0x167c28784d903b6 0x1c8c2338f028f13 0x195a391c57b0aee 0x165c4078d41173e) (w 0x3ccc5af85208f17 0x26243bb86df1126 0x48c6bf479f8eda 0x2ea419388708f9b))) (q (q (w 0x6942bd87770e7e 0x234c29c84ff0ffe 0x199426c858106aa 0x1f940ed850f0036) (w 0x1da23eec89d0b3e 0xe0c28e88a31c86 0x129419283fd06aa 0x27ac47a87e91376)) (q (w 0x239446b88bf13d2 0x76c29c8789174a 0x167c288850f0036 0x196c6d687308f13) (w 0x1f441198305067a 0x186c2df85eb13e6 0x48c1aa866512ca 0xf0c2db83e28fdb))))) (q (q (q (q (w 0x3094088874708ca 0x1fb447583950726 0x1bd40aa80e301ca 0x48c0d18d7f0e6e) (w 0x1f9c40088e7113e 0x238c458883f1176 0xd54332850f09fe 0xaac0d889a28223)) (q (w 0x1f543fd88090787 0x1db47a78adb0f9a 0x13fc0888b0b0e46 0x16a088c3550cca) (w 0x37ac03d80b1005e 0x62c0dd8f550f8e 0x20fc45888e3074e 0xe62017c8eb1176))) (q (q (w 0x263c4ec8f3316be 0x207c0c680310dfe 0x48c45d8adb005e 0x20043e686f50dd2) (w 0x84c1988c1117e2 0xe0401a87e70fa2 0x19f43fb402f8cca 0x2c63e68031900a)) (q (w 0x3c3c1f1c2d11ae9 0x1db42bd818b0352 0xe041be802f0162 0x199428784ff0222) (w 0x10c43ee802f86aa 0x15ac2138437087a 0x1e2433284d90b02 0x143c29c81db0036)))) (q (q (q (w 0x4740aa40b18b3e 0x1c2401f80e3078e 0x17fc3c287870e9e 0x16d456e8c5304ca) (w 0x15e437d875113de 0xcc43bb876d0ee2 0x3c242338d810426 0xd41c0837d11ba)) (q (w 0x1ffc46c81a50162 0x20ec45c88d30fca 0xd5401788af11aa 0x109c21b843d0862) (w 0x76c29c856b0b02 0x199428784d90d52 0x1e242e2859f0036 0x2b6c1e188a2805f))) (q (q (w 0x23e431183550706 0x239418d87e91376 0xbc2b38ba50eea 0x136428785110f12) (w 0x14e400d859f09fe 0x2d7439c401b83b6 0x20ac72f8f18805f 0xfe463880b1216)) (q (w 0x69c3ec8fe70f65 0x2a3409040b18346 0x2c43ea874d1efa 0x68c3f940b182de) (w 0x2347de40e38fae 0x342c0588103030e 0xe3410880e28163 0x4462698b2881c7))))))))) (q (q (q (q (q (q (q (q (w 0x3cd208ec11b17f5 0x1f14492846b055a 0x48646e88b91e3a 0x19843468325156d) (w 0x262439f87a50d5e 0xff41b3851d0ed2 0x223c44a87f91106 0x1ef20d3c887110a)) (q (w 0x1f043e987b516e6 0x203c1fe844d00f6 0x1cfc3aa8d410d6a 0x13ec3b487650782) (w 0x3a5c08b817b0a42 0x6f456d8fcb0ca6 0x12940c5850f1b6e 0x11320bdc597199a))) (q (q (w 0x1c143aa8ea51eb6 0xff428e87690eca 0x34446a0880f010a 0x3f446b3818b02f6) (w 0x2b6c59084a50a1e 0x12940d386b71b6e 0x3f446b3818b1642 0x76c29c801b0a1e)) (q (w 0x3db20bdcd730ada 0x22543fc881317ba 0x2e6440c41a7910e 0x2e6441342118ffa) (w 0x147410883fd100e 0x8cc1b6827c8423 0x8142df8289119a 0x1bcc41288110c8e)))) (q (q (q (w 0x336c4b8817684cb 0x1da4390870504ca 0x165c666803f0422 0x2b6c69c81a70d6e) (w 0x5ec6db8587038e 0x10fc0c58b21094a 0xb8c2b88d67087a 0x6c0ed85391fa2)) (q (w 0x15b42878e2f1ae6 0x220c10d8812807f 0x11ac7f2417b910a 0x220c44887bf0437) (w 0x221444788950ff2 0x9f64c38e2484cb 0x1aac69d85f3101d 0x26243d28bbf0637))) (q (q (w 0x99474b81170a42 0x7bc2964265837a 0xd341c482710703 0x3afc0a6804b00a2) (w 0x1984132817b1d2e 0x2c84252850f099e 0x133c329866917ee 0x5ee59084bd0a1e)) (q (w 0x20740b9810d1739 0x86c3e281bd0fca 0x1bec74b811702aa 0x3f0c1b387af0e0a) (w 0x1ffc44e88db11ba 0x5ec45c88e1110e 0x2c8433086690ca6 0x76c29c818b099e))))) (q (q (q (q (w 0x15b42878d730036 0x38bc7d3410d807e 0x1e9418d417b8a1e 0x846108821b9312) (w 0x242c48681ff1055 0x1adc10888c71016 0x133c5908661094a 0x359c0868b1f038e)) (q (w 0x14e401f817b0ae2 0xfe2b6850f1ae6 0x1ef2086c1db1616 0x24b40bdc7cb040a) (w 0x20120ffc3671d52 0x7fc01842118cfa 0x7fe5228d411a7a 0x81468c807b12cd))) (q (q (w 0x243444087f10fa6 0x7fc46388ab120a 0x2b6c0c581bd148a 0x2dc471241ff8ada) (w 0x9966fc83671052 0x9c6129814d1d2d 0x1fe444182651129 0x14e40ff8271110e)) (q (w 0x8cc0c5801b03b6 0x336c68841ff95b6 0x99635787af0e0a 0x20a443e81fd0bf5) (w 0x99401841fd8fde 0x21c4102812084cb 0x48669c826511b2 0x20ac3e9811b1da1)))) (q (q (q (w 0x7f409088e11016 0xe7434885b5045e 0x38441a78a6106aa 0x94c126814d03ba) (w 0x2c7c0e38d39034e 0x188c1198adb03fe 0x194c32785e50bda 0x43426786610cd2)) (q (w 0x15c46b3843d0316 0x44425284bd14d6 0x143c717803f1642 0x76c29c8d730ada) (w 0x26402b403f8036 0x4461fe885a821b 0x48617582490f51 0x31620a6ce351af1))) (q (q (w 0x1d409541a7979e 0x112428e8d91007a 0x15f43b687511312 0x20343db83fd08d2) (w 0xd3a095c827102e 0x1f02090c3510242 0x7f644c88a70222 0x28120ffc94f1095)) (q (w 0x99627b84fb094a 0x3fea138c4a516a1 0xc4c1a7431b8036 0x348c34481611986) (w 0xb8c24a85bd1306 0x15842878e2f1936 0x1984794834e8627 0x2efc57d8fcb0ca6)))))) (q (q (q (q (q (w 0x2d444c484ff0f4a 0x351440783fd0a3a 0xc9c3de43898b2e 0x1cfc1fe839710b6) (w 0x15ec3bb880f0d6a 0x191c14f82d51a8a 0x197c32b84ff0d02 0x33341c484a515f6)) (q (w 0x23441b43898b2e 0x6d450781851a16 0x35041c4889f03fa 0x1d8c432853915b6) (w 0x15a421e84370776 0x4c42cb8a950626 0x7f60ed831b007e 0xd4c6778a0f0c01))) (q (q (w 0x60c1ba810316ae 0x7f40c5818519c2 0xc6c18988650262 0x76c01f8597152a) (w 0x9943828f9883fb 0x2d44042876909fe 0x1ef21c4cd110a3a 0x1c1469c812b12b2)) (q (w 0x1ad4323877705aa 0x195c27f86810af6 0xe242528afb0cbe 0x165c40783fd10b6) (w 0x2b6c1c4cd411a8a 0x33340a9801b0a72 0x10f421b83bb0ec6 0xfc18d83130ad2)))) (q (q (q (w 0x7f40ed8597152a 0xc6c189839f10ca 0x76c2cb8a95007e 0x16420fec6b703fa) (w 0xe3628781c505c6 0x2e3c56d89090711 0x1d8c66681530a72 0x22b421e84370776)) (q (w 0x2a547fd83130ad2 0x76c00d88650b2e 0x7f635b81fd007e 0x17f2086c1310219) (w 0xd32189c89f146a 0x4d64a7813503ba 0x34620d3cbcf034e 0x21b43f081b1177a))) (q (q (w 0xe2645d8899118a 0x3e5443d870b120d 0x9f452343c39b22 0xff46f583a884fb) (w 0xea647488eb0f8e 0x7fc09ac1390269 0xaac0428c4c8273 0x23ac51a881f0fce)) (q (w 0x3a921e3c89f10e6 0xc5c00a446581ea 0x38942cd82fd04ce 0xaac629897f1d56) (w 0x65c1e3401583aa 0x99e44f881f0fce 0x36021e3c3210d2d 0x13fc2b7449592fa))))) (q (q (q (q (w 0x23143e1823b1dfa 0x8ee45d88c71d9a 0xea6475885d0751 0x1d4414483c71d49) (w 0x1ddc3b687210e0a 0xf1e69c812b0afa 0x70411d83a91a92 0x11c17581630316)) (q (w 0xd44661834f0466 0xdbc0a981350272 0x38dc7f8413595b6 0x1f840cc823b0382) (w 0xdbc45d88bf1032 0xd4411983a88273 0x58e1b7815b0382 0x33041a889091e45))) (q (q (w 0xe941d18a6104d2 0x23a440f808502c6 0x58e1b7853911ca 0xd446a48233078d) (w 0x14e40c5815b0382 0x4aa11dc36f02a6 0x4ae69c890902ea 0x119c6dc8a5310a9)) (q (w 0x27bc0958f151c6e 0xf0c3b487650e0a 0x4ae1978225053e 0x4ac08b8ee906a1) (w 0x58c11d83a50746 0x14e409a80030272 0x2e3c56d836f02a6 0x4d60988c768257)))) (q (q (q (w 0x148209cc1311ab9 0x194c1a781170436 0x2bbc2528fcb0cc2 0x17da0a9c597034e) (w 0x1a2427a8661094a 0x58473c83ef07ca 0x326c29c815306aa 0x2fdc5df850f1c5e)) (q (w 0x7f400d8ffb1a82 0x7720a9c1db007e 0xf140d34163849e 0x71436483a50c4e) (w 0x143c717815306de 0xfc0fe8ffb199a 0x54e2cb81db0036 0x86e57d8653099d))) (q (q (w 0x3e12086c24f0219 0x4340b0894f1a16 0x4360988139034e 0x45c3d2877f06a1) (w 0x17cc1fe83850d56 0x35143b689ac8477 0x195c3c584d11312 0x29321d4c4ff0b2e)) (q (w 0xe5444f43c3820a 0x90c055825d1b02 0x1ea41e180110582 0x8cc020865f1892) (w 0x173425283ad019a 0x1cfc3d8897d16ea 0x1e943d6835506ea 0x1aac11d81170f5e))))))) (q (q (q (q (q (q (w 0x17cc1d48661070a 0x9fc2cb83fd1a76 0x165c666880f177e 0x15f42d58f888157) (w 0x1d543b68d570c5a 0x26242f9846713de 0xff428e8d3b0eca 0x2efc2528d45101e)) (q (w 0x3fcc08680ab15f6 0x350421f83bb0ec6 0x54c2cb8a950ad2 0x7f40ed801b1ff6) (w 0x76c5fb8539007e 0x56c1d240ab83fa 0xafc1e28121019b 0x2ac095836f034e))) (q (q (w 0x33340a985690776 0x7f401f801b1ff6 0x1adc0ed8597152a 0x6c31183368037) (w 0x10f421889c88157 0x4ae0cf8d80821b 0x54e26984d915f5 0x21f4439812b1021)) (q (w 0xef42b4412b90da 0x181c503419f8776 0x47c59686910386 0x186c17185bd1306) (w 0x194c1a941a79c5e 0xf9405484f504a6 0x39e447e81830042 0x6e40988cb912be)))) (q (q (q (w 0x2a62878e2f1936 0xd3c2ef8feb1af1 0x5840ad83511986 0x1f3a0fec6c90a1e) (w 0x3bc6888d3d1c5a 0x35ec7038955064a 0x326c2ae81fd1cf2 0x2a456d850f1c5e)) (q (w 0x143c7178c9b034e 0x6c18d80ab0aba 0xd32054c1db007e 0x9d413485ed0ca2) (w 0x39e44b082db083e 0xe343ab8bd1074a 0x2ac054836f038a 0x15842ae801b0636))) (q (q (w 0x143c71781db007e 0x27643d388508153 0x239c7c480148157 0x4ac69d867d1d5e) (w 0x2ac39c871b0ede 0x4d469e8d41177e 0x38440ee8213004a 0x17b41198253049a)) (q (w 0x12f433086690c9e 0x2bec267821b094a 0x7740b0834a802b 0x4c409a81850312) (w 0x21bc4918d448157 0x61408181e1141e 0x31242f681610306 0x4ae09884ff06a2))))) (q (q (q (q (w 0x4d60c58d811a89 0x4d40c18d0b16fd 0x1bc142871f12fa 0x8cc129824d0156) (w 0x2b6c29c82ab0256 0x2ae69d8d3d0262 0x3aac64a832b1c81 0x1cfc3d386cb12fe)) (q (w 0xffc417887510d2 0x1dbc07980f10756 0x24a479586f70eee 0x34ec68886b50af6) (w 0x2ac1338bbf1eea 0x14e400a84ff0712 0xc9c4bf401595b6 0x222c00a40ab8362))) (q (q (w 0x10c421e819f007e 0x54c2b4831b021a 0x6c054876303b6 0x56c3ab8006802b) (w 0xd341a781dd049a 0x133c10d84bd0cd2 0xdbc5e88b0b15f6 0x16cc75e8350821b)) (q (w 0x1d440ba844b022e 0x1db443c87210e0a 0x21437b81990eee 0x119c68886b50aee) (w 0xdbc6a08d3b1a8a 0x2c2c56d810d09fe 0x547a7831b171e 0x6c3b1803f0a72)))) (q (q (q (w 0x56054819f03b6 0x137c6038a9b1c15 0x137c267401b89a6 0x2a630d8732807f) (w 0x229a00ac0150d6d 0x1642086c7fb1d6a 0x279a095c493037a 0x2c209ac079056e)) (q (w 0x143c2ca40b18316 0x69e1128c10833f 0x23ac3e38e69103d 0x7f6469880111d2) (w 0x3944086c10d1139 0x1bc77f82811d66 0x15e44dc85b50526 0xe4c037810c8437))) (q (q (w 0x27bc10d83251a7e 0x34443bb87710e7e 0x5a40fe8d490e46 0x15e2086cd41034e) (w 0x4340608cc90456 0x1ea47bd81cd034e 0x10dc21f84ff09a2 0xd541bb83410776)) (q (w 0x160468b856b099e 0x35341d78ccd0cae 0x14e46db87a30b2e 0x67c27286650636) (w 0x6a086c1db002a 0x36242bc401b89b2 0x165c4e787a90b7e 0x7f431387a283fb)))))) (q (q (q (q (q (w 0x1aec1b98377086e 0x7cc00d85810ad6 0x540cf86650636 0x3c9200dc10d03b6) (w 0x17444de410d9ad2 0x6c33281db0a1e 0x21bc189419f802a 0x314c45441fd913e)) (q (w 0x29140fe81a91346 0x2f320fec4ff0712 0x2a8c044817d011a 0x8bc0fe817d8182) (w 0x10fc21b85390b6a 0x81443789d08437 0x2914439889f11ce 0x1f0437d805a845f))) (q (q (w 0x20d444b87fb0fbe 0x6a439189a30eee 0x7a40378011045e 0x134408b8143030e) (w 0x13fc109865b06a6 0x166c0e98d0b148a 0x268c69e401183fa 0x614037822f0352)) (q (w 0x29140e980110686 0x5f427f835515b6 0x177c10d85790456 0x14e458587a3034e) (w 0x10dc1aa8bf115b6 0x35a454d856b087e 0x54c2c0837306ee 0xc6c0ed819f09ca)))) (q (q (q (w 0x54332801b146e 0x186c2df863e8023 0x16d466481fc80b7 0x1fec75c881482fb) (w 0x1c8c4d18777113a 0x3045228d39045e 0x69c0be85790456 0x440b481cd00b6)) (q (w 0x10fc6b48a9b09fe 0x1aec1b98377086e 0x54c2c0856b06aa 0x2fc456d819f09ca) (w 0x199418d81db0a72 0x4600a801b146e 0x157c75f81051a3d 0x1394267401b837e))) (q (q (w 0x2f1466983a50036 0xcbc35f872d18de 0x2f9c4de86891536 0xdc431a89bb087a) (w 0xc6c0ed8011006a 0x160a008c0150cca 0x19941bc89bb17ce 0x17645c38d688037)) (q (w 0x2a6400d8a370c16 0x2e94332856707e2 0x2f1200dc3791376 0x1afc3968c6f019a) (w 0x1a242de801b065e 0x2e945f383f11532 0x158c1bc8bff1376 0x199400885670aca))))) (q (q (q (q (w 0x4600a81db0636 0x4457d81531b2d 0x2b6a00dca6d002b 0x16fc63640c18532) (w 0x1a4c4d5860c819b 0x3dc07c881082a7 0x5a60dc87fa81f3 0x190a0bec54107d1)) (q (w 0x22320cfc6071d12 0x83a0edc80506c2 0xcbc2ea40238046 0x398414c41fd8662) (w 0x247446f421b942a 0x18743e4422b82e6 0x566c68571002a 0x279a117c07902ed))) (q (q (w 0x3b1c15589410e32 0x283211dc0850556 0x112a126c31f0632 0xadc48a42679eb6) (w 0x1534508426980f2 0x141428387468503 0xc4e39f8e2885b7 0x61a18cc30d0665)) (q (w 0x18dc43f431b8202 0x11fc7ed89a6863f 0x132c27383b0866f 0x15f421686308697) (w 0xdce236876d0f1e 0x1a4434685bd1831 0x118429d857c86f3 0xe3668f85c28713)))) (q (q (q (w 0x1dc1d4ce8302ed 0x6410a8cf88757 0xa1c14280c50082 0x1c14390817702ea) (w 0x10436b421585fa 0xa1c14280c50032 0x244c4928ea502ea 0x6d40c14019810a)) (q (w 0x8743be40c58262 0xe5c10a8394843b 0x1a8c64842158e7e 0x4bc0b243ad8286) (w 0x80c0ec406380c6 0x263c38e8b150512 0x1bfc38082a3054e 0x8f403b8e3d180a))) (q (q (w 0x766193839282cb 0x3892101c4670eb5 0x6e44d843b186ce 0xf1e4ff8f828787) (w 0x1a940a480d71405 0x227c2a081688293 0xf963518c8482d3 0x2a0b4c53d02d1)) (q (w 0xfa61278a3b043e 0x6221f8c4690ba5 0x40441b43498692 0x33a41c0441f8206) (w 0x2ff44de438199ce 0x1a947df442d9e62 0x28ac58383be89cf 0x8946d244818902)))))))) (q (q (q (q (q (w 0x157e348852d8b7e 0x165a2b2c6930cad 0x15422145678c42 0x35ec2c74047808e) (w 0x70c2c64569837a 0x4ac740456b8ac6 0x6e42c6412b837a 0x300c34445798ac6)) (q (w 0x19bc6cb84c08b07 0x4a45a289468983 0x162c22f84488b0f 0x3c8438085390eaa) (w 0x3fea2cac3fd02ea 0x8ac443459f9c62 0x1a4c31e422b9e6e 0x17466a085ab98ce))) (q (q (w 0x230216cc19705b1 0x187432145d38cf6 0x105429b45df8912 0x17de3528fba8bcb) (w 0xbca2fdc36b1ce1 0x36a406842f386de 0x17fe1fe8b268bfb 0x37a2059c0b31d9d)) (q (w 0xcbc76b46078612 0x14f45748f528c17 0x1a2418c86908c1b 0x9e413a88c88633) (w 0xa6401182948c5b 0xa5629e8d808047 0x148a31fc4750af9 0xafc70846478a7e)))) (q (q (q (w 0xc1e1248d77060e 0x19460fa86711aed 0x19be1a788470699 0x134c29480db0985) (w 0x3594779866e8ce3 0xbac0fa869f0c36 0x1a5e7e688688cdf 0x3a222ac43108a9)) (q (w 0x5dc40846bf8cee 0x1bce33f80e88dd3 0xe941d182251dc1 0x191e09186468deb) (w 0x87e14e821f041d 0x116422d83e71861 0x2c14287801a8e13 0x6460c887b88e17))) (q (q (w 0x227a2f3c6230bcd 0x12e431e47199e0a 0x9e435d86168e3f 0xa0e15582828c2f) (w 0x120208ecbdd0239 0x1b6c57f44818c0a 0x11d45a781748d77 0x105451846db80ee)) (q (w 0x101e21784068e47 0x126235dc6bb1c49 0x6e454444999572 0x1cce1938c4c8e5b) (w 0x25a2129c253116d 0x66c789474f80ee 0x14d451085368eb7 0xadc48d8b2e8ec7))))) (q (q (q (w 0xfb648883ec8eeb 0x350a134c19b04d1 0x6643f5477d88d6 0x39ca3bfc82511ce) (w 0x294a3c2c395130e 0x70c74647878556 0x9623c4cc9b16aa 0x2dda12cc0bb04da)) (q (w 0x305a3c5c99d08f2 0x131a3d9c9a708f2 0x313c34687b589aa 0x3a944ef8e1e8f73) (w 0x35246f588ea8f87 0x20944958bc88fa3 0x179e12885e68fa7 0x1d3a3eec53d0bfd))) (q (w 0x5bc3e3885d1212 0x112e235844a8e9f 0x1f1e43689a71cf1 0x37ec12481fd0741) (w 0x34c0c347e98532 0x3f5c0a512ea 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,30510117960608411251356660745974163549692723544070),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1094496220117393614),(10,343044673474625520306439240090205289840796),(12,8377647825138995449960361045000223),(13,68917073748281311591252168),(17,1071953480082866344),(18,118761685377159),(22,532374065546827429634485895303),(23,6511272526240640041704017252286490),(24,1277980),(26,16980517057),(28,75566829861465873641316502),(31,1080985421101048008),(35,8707854109071897878667),(45,1085497268340654249),(46,703177750965524787600633831443),(48,240188176272918688670088126495),(49,66496823753066854013345931),(51,134156727967970),(52,27808651491859996669722653),(54,544755278406032920444406988938),(67,1582191371073917348503010435743750),(71,8670811983992216232071),(72,8781618567368733237383),(84,9224457533572421099693),(85,279803768724178326555627741209),(88,68010010295535138146623521),(89,4624926718781908451817054773846159),(95,8781442908838706634886),(96,1071953479747092526),(98,842260552030011537),(101,52174511276858908223245567086349860904),(102,132505648242857),(104,66498742218955219549765772),(112,1099011914909573335),(113,105563720744993),(116,1753174),(123,14361550871),(124,14362591255),(131,14362591383),(133,1085485721589465289),(134,9335147001362890719400),(136,264948488252807814148411097105),(137,3122240455364105195389349438561857214248787978),(138,869296994677686418),(142,37782289539703984942719001),(143,1085498367919390921),(144,619043470298793803329509327002),(149,9335079445721628532881),(150,968361891486474387),(154,279798327561762279809043578897),(156,7932942221043364503687),(157,8966104026352293486731),(164,70730241049204429214081162),(166,972895731106341022),(169,9335147008512400982216),(177,842269349062525062),(178,145657470237971673661908501195201980801034),(179,94905289007702009469853725),(180,58034379909235001332031552),(189,79167991635984),(190,4612095886679368613917),(200,11806208973589243486237),(201,3579078221848289452046),(207,75566756128543769313755309),(211,1139544312495087785),(212,85771571437601),(231,229),(236,11806208974138932199449),(237,837755300987322429),(238,94018043199622),(239,98416089710726),(240,124804368777350),(242,16040943662),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(249,1876160),(251,1085498366308491409),(253,16040878255),(254,71939498851664492171223212),(255,619043470520150221466161463430),(256,2089335797133173826439968242941962),(257,34155733468823776454246414),(259,869282149794193510),(260,20771479611373918284407259527203119136),(262,968372336846889098),(263,11275657350),(264,10469433372),(266,71946493676246668789299004826024402958),(267,197919140020263),(269,8892402628344235286698),(270,31738066224965565326655522),(271,1071952929991278726),(272,8781704123665549222057),(273,15637733510),(277,86446239720617418101612566),(279,10551893412126692392977),(282,75566829861466423732879546),(285,34155069282441135797829663),(289,163425616307353245215308726278),(290,2150183021712667094620374800023562),(291,10994736881380184383498),(294,19647258443769185967489047),(297,9224430486133851545739),(298,837765199746654346),(299,1053944579064430763),(300,4746598883509989897574609851596936),(301,1053944578930204810),(306,534855082268526168386226962446),(307,100953275899579284265820174),(308,34155069282443883503075345),(312,63774416067403188022100000),(315,264946977058585753522872246294),(317,15200680130468276559932),(318,309519165923766780676683456544),(320,76473487328188397346496713),(321,11142342363015744405542),(325,71335294263840300300902575),(330,106390084321065885076414496),(348,869297544769167533),(351,106115489980585),(352,788223404620783751),(359,4612122915974116999197),(362,8892357563211104788625),(364,2398346975798534291481),(365,123314123386405014953541657),(366,27808651527885493341773846),(368,8892402616801510686893),(369,1085492869623087313),(370,1139516821147631786),(371,11289920813158069854226),(372,11289920815357093109778),(376,102266662445202),(377,58337570689430827004280978),(378,14020354227077420752956),(381,67706967116343191293632608),(383,648554082684100624),(384,63140865383266934065693321275441217602),(387,344407298567215733376642814433437431488683),(393,15975173134797290856473),(396,127557845909672),(397,968361891486392462),(398,37782879758955350617096239),(399,1982578),(411,72543961905606788661256399),(420,71937986137575208193802382),(421,34458075608697675058839570),(427,1008911880251244577),(441,15200626076826045120544),(444,8892357583004461793464),(445,106115020095645),(448,5111642646223656232253288860467334),(450,309520072839559989372977274906),(451,76171218835662161023672476),(452,12986944727088460570656),(454,1080992018103337110),(455,927784408554348569),(456,869282149793841168),(460,12765561280206010277919),(463,123158188507169),(468,14508844018487257410486286),(469,14508844018487257410486289),(470,1058448728715944075),(471,1139544311555875029),(472,96718677764131256539545629),(475,138554707157193),(481,1013412731167154326),(482,8412584591307564245127),(483,589330188904001236782330003594),(484,2069018727022511956627962493747206),(488,1753191),(497,106114214789265),(498,1058448728716075162),(500,5071191729287289058059245665239179),(502,8892402625598476460208),(504,29319845682389374684241934),(505,68009751991583458383241356),(506,68915892971992665942253714),(513,788217906391629969),(514,981870484633411611),(515,7564079388915934544008),(521,837768498281513018),(527,7932964730244871307328),(528,75566497793053148128592076),(534,76473524235190092426576023),(537,623997346519066714172260974762),(549,12322933991431280402446),(554,8781645588966497951942),(562,86441110935733452277014553),(572,1026944424662933711),(574,1026937277300465809),(576,72846451628434428278726861),(581,2535541388330057441329611268161553),(583,1085492868750647441),(586,15827815375333176762400),(588,594276508710496062912792690845),(591,1080987069898670224),(592,1008923428546789520),(593,1080987070167130256),(595,14020498342264422498361),(598,12470512451469814947858),(601,972895731307430035),(605,8080642281020750913695),(607,1094495119531794579),(608,626471715514059850291514818760),(615,134156526485704),(616,119861331779735),(624,1085473625686122641),(626,1008927827197239452),(627,66196621566123641020866714),(630,986391134678106271),(636,1715904447336759322),(640,12987070831177098764368),(651,80273610948663),(655,240188176272891670371462545434),(658,264946674495093971136369180698),(659,8302021240249109840075),(662,1085481873298628777),(664,8302021236950171861131),(680,1139536064883155144),(681,1026942225773822109),(685,76473524289237686672859340),(687,8892375597402769973417),(690,1139544862452629714),(691,16040878287),(692,8412728728488221335697),(693,1139534415279661201),(694,1135030266232520860),(695,34156139337730741036646417),(700,1139534415279677597),(704,626473226745148367570164220060),(705,1098997070764327118),(707,27506087995559712257204238),(708,8781442908839042236550),(714,4564076983260720467581598351704078),(715,1917155),(716,1982691),(719,11142887365091176865806),(721,132507124932816),(725,16980517071),(727,8458383848189244921429798760701983),(733,1621353597059530792),(737,131957033337000),(739,7708172341677700124820318760296474),(743,8966086009753687236787),(744,16980516942),(745,13825138766),(746,71939498793112749145948328),(751,1085497266461343889),(752,34156139369260888915304480),(753,75868876889454591134261390),(754,9224430503177825673370),(755,1062978719843836079),(762,5821670599714527766316656093519903),(763,986391685037818015),(765,106115422920864),(766,39881302521181481559280850763831705740),(767,32342344757422828875407377),(768,123158188392481),(769,16980467758),(771,15570804917),(773,133606233612469),(774,37783211994024354503131168),(775,16175194158),(776,986394431937814670),(777,1135039063399415980),(778,1080994218401956012),(779,130307833176253),(780,309519165923766794971609792538),(789,214),(790,1067482316853862573),(794,1139544861982597307),(795,1982519),(796,309517351981630540618521722909),(797,76473561115164140616687776),(798,242),(799,12987016787981905428497),(803,12765583798203610259485),(805,940939013525403965817992208413),(808,9335178533160976089269),(810,133606435086515),(817,1675403390463148084),(821,1013428676904624273),(823,8966203118737228734638),(824,121510397894811),(825,626468388938715869480406302854),(843,111230030769548350676860982),(857,8458074324795364698291946002014234),(858,24),(859,1785946),(861,279807093454649707523289243680),(862,9335178535360469369037),(863,1753203),(865,111527207249060129654824974),(869,14351864145614343323654),(870,8781614063215860342918),(871,14499438098204019736582),(872,106394327000142494650777632),(873,14315123789751604543522),(874,14942159955973048975366),(875,15089733908562725388294),(876,15089887040847405711394),(877,2292179709579346624818027962777617),(878,3514655),(879,3547451),(880,37782916774058281973399612),(881,1139544861378617517),(882,3350797),(883,9335079445721964552407),(884,10552249208591949676558),(885,111526358554691710335696904),(886,3547409),(888,3547417),(889,1753143),(890,8412584595705812050080),(891,279803768724178321057532600345),(892,3514653),(893,3547421),(894,3121439),(897,1094493469056270503),(898,3547423),(899,14499591230488700059682),(900,71939498977782876071387278),(901,8412728725739174215880),(902,106390084321065885076029457),(903,14942313105852063088706),(904,788217906391629963),(905,85222285762590),(906,454634856505781752285016908601761049657410),(908,1008911873942495263),(910,3481903),(911,14698602707),(912,3547439),(913,619041959399953867503499337867),(915,3383607),(917,3383611),(918,1013430875927601309),(919,115),(921,19647073926776208520060942),(922,80273610948710),(927,3547457),(928,1053944571010342955),(929,1058466873409683663),(930,1080944184179867760),(931,15052993570294320398402),(932,1139544311555645621),(933,1445724207648178236),(934,702641815480746012),(935,4543690597877144389958563132596246),(936,3383631),(937,15033327712),(938,3481935),(939,118760209195168),(941,10551830369978246414353),(942,5071191731706911683804820590133386),(944,9664126992),(945,623997345928685318376594309274),(947,3514715),(949,1053922586415644778),(953,3023201),(954,279798327561780294207553093649),(956,626473226745233940361332105402),(958,34155991790794801254899726),(959,123155906347041),(960,3416427),(961,2974043),(962,309520072249192106574746091552),(963,111225787599529898595065903),(964,1026944423521656977),(965,1139536065151492256),(966,1013428677374484683),(969,1139544862318485724),(970,29319698112917294823981070),(973,35365286459720864111280180),(975,58657256520598513054167375638558113851),(976,11585118278274758623261),(977,16980533486),(979,3416445),(980,1026919683100868776),(984,3383659),(985,9335133490567028809935),(986,1103514964244193426),(988,1089990970752565394),(989,864786795631353905),(993,23879015370789649801011222),(995,68917073707718124725977142),(996,1085498366912733360),(998,8377254210081223103721064366563357),(999,1179664),(1000,1080987069696835665),(1001,4868169537453908160731639007363094),(1004,80273610948632),(1006,37782879903088132489469969),(1012,589328374592844527065915261070),(1013,932341340871843987),(1025,810742502202245148),(1031,1917034),(1037,14362591262),(1040,67706967134359789363265632),(1046,564555065922452715531917860897),(1048,80273610948662),(1049,837749804301860922),(1051,864771402066083904),(1052,927821796849270862),(1054,981864992377716826),(1056,1008886590141939808),(1057,12885696545),(1061,75566497644411818020651146),(1063,9003105611335123452051),(1068,12322934001327489499206),(1069,29319845682389375690997777),(1072,12987070831177165439005),(1079,123154966519841),(1097,711654509138894875),(1101,8781442908838840983698),(1104,1085473623807074320),(1114,132504104542368),(1125,1982678),(1127,1026944424058822813),(1128,16913186940),(1145,106113677893648),(1156,123155906691105),(1159,1094495120471548102),(1160,125359158403281),(1161,3383583),(1162,19647258394216945615552526),(1163,15348200029416728420384),(1164,16309379279),(1165,1292568831210160160),(1166,10551947470165694996502),(1167,1058459725644046478),(1168,1292568830941724704),(1170,3383599),(1171,1589788262728417302),(1173,1080943082252017745),(1175,16779190318),(1176,8781623074816718921863),(1177,1026940026280878283),(1178,71939498950755776856178823),(1179,34156139382775536758947882),(1180,8412670174545636294795),(1181,1058448728514674830),(1182,1126003273486254123),(1183,309519165923712734181814820878),(1184,11806425149669892284448),(1185,14206428078128464511811598),(1186,12987016787981636935697),(1187,10551947470165694996494),(1188,86441775180659589822799886),(1190,1013423729169260689),(1191,1094477525801844870),(1193,1130536013192077488),(1194,118211527385238),(1195,14508844018487257410519054),(1197,102266997989522),(1198,1139548161054187691),(1201,1013416029701955726),(1202,1139543212648366288),(1205,8412683685342639022215),(1206,75566276454642258394980506),(1207,1139548160987381938),(1209,1085491219751624864),(1210,932341340871843994),(1212,5866722219609307922478),(1213,1292586425543950368),(1214,3514721),(1216,1445708812874547232),(1218,31738103154494604124217358),(1220,3383643),(1221,1589821252104241226),(1223,3416379),(1226,1134987379708313724),(1227,76169447916704787734986908),(1228,2535581007851665260734022372622370),(1229,8412728729038447321295),(1232,9224362949183213772954),(1233,29319845722916825407553568),(1234,67705712620638843091812430),(1235,1026944424327389391),(1239,869290946961080477),(1241,932333094467510411),(1242,932347937941610635),(1243,932341891634380959),(1245,139105000005820),(1246,139104530137272),(1247,1126033512875180210),(1248,9335178507319298637978),(1249,1589797059895279630),(1250,842260551895662682),(1251,842269348257251467),(1253,932341340804694166),(1254,1085473625686343855),(1255,139104530219186),(1257,986406526632845459),(1258,34155733468823776722681870),(1259,1058466323049701515),(1260,3416411),(1261,8781618567368733696142),(1262,139104530268376),(1264,24181431293125797785845777),(1266,1134992872366907451),(1267,19647110820264355939139598),(1269,1876152),(1271,3481969),(1272,1135030266030686301),(1273,9224444022772263788717),(1274,1135039063399211180),(1276,11806208971939372072977),(1277,19647110820272602746191886),(1278,75566497788542398319812755),(1280,623994626362167563072124059817),(1281,75566497788544600430035082),(1284,37783211921949166198521888),(1285,1135037413930401964),(1287,87421711687819),(1288,1089990971021205705),(1289,2170465435547780508135207559380998),(1291,11142315338119445266446),(1293,37783101309053563100954672),(1294,8781587041617827709063),(1295,71939720181062681064751242),(1298,1445688469694529562),(1299,9224362949183414952095),(1300,869298094524850333),(1301,1085492868750647503),(1302,5111761502066994175337067939487770),(1303,1058466322848465038),(1307,139104530292962),(1308,3481963),(1310,7708226831593123118503808989888592),(1311,1013416029702013078),(1312,1085491220020134095),(1313,9335178535359059861691),(1315,14020088508102268911676),(1316,68917073721256414755258518),(1317,968389382431228047),(1319,1013428127551529110),(1320,1094495120404332698),(1321,13577366650333239574576),(1322,8412728729038447386839),(1323,7084252354570109820987),(1324,118211594215559),(1325,8412710711340798935190),(1326,8412710711340798976150),(1327,1094498968963571893),(1328,1026926830329102471),(1329,1103507267595632840),(1330,1026944424662982860),(1331,968389382498336903),(1332,125359426838732),(1333,1026942225236975816),(1334,1026944424931451080),(1335,106695673137442950270910544),(1336,14496374841),(1337,105565532872872),(1340,596759038655833440422230089894),(1341,1715930838837313578),(1342,932356186829086879),(1343,106115020226720),(1344,515043508832525590247683227782),(1345,62871522186872349894213771),(1346,123709555318944),(1347,9224241334398806737050),(1348,123709823721632),(1350,1013397337668722827),(1351,117661905379462),(1352,986376289995956366),(1353,1094495120471548054),(1354,1126033512673812693),(1355,1094498968963555482),(1357,16376332457),(1358,118211594494102),(1359,648548036309671951),(1360,783705503623798799),(1363,309514329630174494103362068497),(1364,1126020317460406426),(1365,27808651491856696322809878),(1366,18136064199188913963876366),(1367,309504657042854804172140847118),(1368,1013430876196315281),(1369,1292566082363932698),(1370,123709488251030),(1371,11806479192865420607517),(1373,225322920576877649162462814222),(1374,13356005721448725102666),(1376,623994626362167588914137374928),(1377,34156139261156903793066016),(1378,10551803340134145040406),(1379,16309403835),(1380,86871888756769),(1381,1139544862452711644),(1382,12765709902292852490266),(1383,932341341542793350),(1384,1071971074416271499),(1386,29319845736440270149648410),(1387,1589814654229102662),(1388,29319698112943136233275424),(1389,1425454),(1391,1139516820946149533),(1393,16309403883),(1394,932332544376094859),(1395,309517654212968340240143351840),(1397,76171219038350535755694252),(1398,76472970675220451356410024),(1399,118761685926023),(1400,1071970524055871563),(1401,1071971074416656519),(1402,8781618568468245332103),(1403,1562766664964194318),(1404,98967590600806),(1405,972895731106562248),(1406,8781627577866590478538),(1408,1585386372356341792),(1409,9003092097240256929992),(1410,123709823836368),(1411,1058463574136578253),(1413,16779190507),(1414,37783212016548400826384464),(1415,139104530301148),(1417,16779141327),(1419,1058469622188753101),(1420,134156526223527),(1422,12765561280205473407007),(1423,1013428677173059743),(1424,1013428127752896712),(1425,16309428459),(1426,29319845686895725909377038),(1431,10551893412126692425745),(1432,874044004309795995606527475792),(1434,8781636585065845219533),(1435,75566829861467523177136274),(1436,24181431311140196295327758),(1440,71939720325196013834436806),(1441,76171219020332837369405644),(1442,1292583126337929242),(1443,123617277192009961460531234),(1444,4612172457219889520669),(1448,29319845736440270149992480),(1449,75566866831521262576779476),(1450,123708816728209),(1452,65288783224021183625658416),(1453,1441249191900184608),(1454,8458383848191200402402953375744026),(1456,981886983818403975),(1457,34155069322960886986653713),(1458,1094498419207758029),(1461,1292601820317450300),(1462,13023964301730452537376),(1467,1139536065151500448),(1468,27808651527870649867649046),(1470,309520072064724675183499501597),(1472,9335178535359059812509),(1473,623997346519066714172261376202),(1474,118761685827607),(1476,13318999627365622546498),(1477,517249969260297448407461202620828797698114),(1478,968361891486376071),(1479,1126006022265364637),(1480,1085473625619144864),(1481,111225787599529900205940815),(1484,12765709898993713274909),(1486,37783211921949165929889821),(1487,12766097217358431739983),(1488,869298093920854161),(1490,1139536064882999453),(1491,1558361475721683018),(1492,11806353092076122865689),(1493,14020088509751939129436),(1495,8929206035155875692742),(1497,1085473625686147217),(1498,35893516844445689950426590911112929303),(1500,37783211944481459865616416),(1501,37783211944482009621430304),(1503,2064508),(1504,2398346971400487747601),(1505,1950141653927059482),(1506,1139516821147566234),(1507,9224462010780681977995),(1508,29319845686869884500394006),(1509,8892402627796627038377),(1513,1085492869623152800),(1514,1058452027854921882),(1515,8892357587952868188320),(1516,118211594494136),(1517,15772377263),(1520,15570763893),(1521,309519165923789306921090285597),(1522,8966144560948835467414),(1523,125358889951436),(1524,11806479192865622130720),(1525,11806479192865622065184),(1526,16175161531),(1527,309514329630174497402702397472),(1530,73450582456301171074187318),(1532,34155991763780352531103776),(1533,10551785325185745502233),(1534,9335147001365508333783),(1536,118211594469399),(1537,1049457474863251662),(1538,264946673646399610962649014289),(1540,8855509140198896779432),(1542,86871553228939),(1543,932347937874485393),(1545,932333094467485841),(1546,16980467919),(1547,139104328810709),(1549,134154915815625),(1550,15772377295),(1552,1071971074416402571),(1555,1139516821147615401),(1556,282280554205729115229634494482),(1557,1071970520297775179),(1558,1657421977235587176),(1559,111230178284951948858630252),(1560,1026942225639629000),(1561,104580053358461655569883162),(1562,16778911919),(1563,8781708639361280761995),(1564,1126033512673747154),(1565,1126033512673763541),(1566,1094493471136538771),(1567,102266997989527),(1568,914318695957930123),(1569,8781582533071002132619),(1570,869298093987979421),(1572,1094477525197996179),(1575,1089990971155439762),(1576,8966086009753687195827),(1579,8966090515553747280019),(1581,1026944424058912928),(1582,8412728729037641613469),(1584,16309403867),(1585,8966104026902922125513),(1586,16980492475),(1587,16779190479),(1588,139102717935797),(1589,596759038582136555363808968904),(1592,774704907479539853),(1593,62871116281949232206848142),(1596,1753142),(1597,6973711486325084610614),(1598,35737752051729),(1599,702630265709109302),(1600,619036216264346319887313035407),(1601,942134),(1603,309514329630138468605683433504),(1604,53329938096157),(1605,35737752051741),(1606,14020088505352482938909),(1607,87),(1609,309519165923712737481087778833),(1610,114859759342597481028821024),(1611,37781330205425513064038426),(1612,122407096840658888262115334),(1613,1026944424931295389),(1614,8412728726288929980573),(1615,11806208973589042167833),(1616,122105197422654854925770786),(1617,9224223320000834125978),(1618,1126002723327918234),(1619,98967590600758),(1620,9224358431288592777373),(1621,1126033512673779925),(1622,1085463728873529489),(1623,5111523776171343925250159546908719),(1624,981904030141407378),(1625,9003105606938620502163),(1626,8892402596457726746766),(1627,1013397337870123150),(1629,9224466514930870689962),(1630,842260551895662646),(1631,1013430876330262673),(1632,106114483200145),(1633,1094478076094660755),(1635,869298643206905910),(1637,932325396946477110),(1638,133605830910133),(1640,869295894964723857),(1642,14362534027),(1643,1855536378965327904),(1644,71938761044935444219871286),(1646,7933036814230610911367),(1647,972895730300936330),(1649,8265082710607321956496),(1650,19647258443765338347929626),(1653,9261233907786281304210),(1654,67707778714526292569571424),(1655,98416425255046),(1656,9224466535823135162514),(1657,71939720181062681064857742),(1658,1094498968963571890),(1659,1080994218401956011),(1661,8966135553749580988562),(1664,71938761044946439000670342),(1668,73148092629886893682802834),(1669,968376734960574611),(1670,968361341193633816),(1671,5387070839943407804471),(1672,1294366),(1674,986376289995858059),(1675,42041784876348427154792627861454028955),(1676,96718234826095207838384153),(1677,8781587041621451587723),(1678,1085473625619234989),(1680,134154915651745),(1682,986391685037899935),(1683,995415378779332754),(1684,57128054056024804384047118),(1686,123151745146919),(1687,68917073748281311054004381),(1688,68917073730262514229903520),(1689,119311374540934),(1690,720663362090942603),(1691,12885614656),(1692,927828394320977935),(1693,1966192),(1694,1572928),(1695,833262149740863630),(1696,1687630),(1698,1835104),(1699,100949475365900790123339790),(1701,1134992874514653275),(1702,1099011915781652655),(1703,72846562326920966499369136),(1706,8781483441785578799263),(1707,12322906976431257542726),(1708,12322906976431257542670),(1709,8966086007002491936902),(1710,968370137823658119),(1712,9298172442926029996188),(1713,648548035370131481),(1714,16175194339),(1715,76170628652458287555674268),(1716,124806650757288),(1717,139104530301116),(1718,6936818043812565958807),(1719,8818385942080457679023),(1720,76473561182725831608721580),(1721,1135028616763613340),(1722,106114684625056),(1723,76473782561672416254722220),(1724,972895731106168978),(1725,1026944424327389329),(1726,1071953480082710663),(1728,12987016787981905813536),(1729,10604142622),(1730,86865781137438),(1731,139104060137653),(1732,8892393620597372297385),(1733,86867928686625),(1734,8892357587952868196564),(1736,12765628834750780792858),(1737,11585037196439035723823),(1738,990912328639144093),(1740,8412697201641495560338),(1741,86441553765684210439553055),(1742,9298140884736309698590),(1743,86871888371745),(1744,2842927),(1745,9298244511517398925481),(1749,1071953480082833547),(1751,58337459954917691727519774),(1753,869296444452093982),(1754,589324444919721878331877048454),(1755,16779190447),(1757,752189109372567687),(1758,75564800543955386132258950),(1760,1080977166776803382),(1761,869293696008462390),(1762,86865042743313),(1763,68917073743778261719703712),(1764,8412728725739174199456),(1765,927828388281180175),(1766,12987016787981637378080),(1767,15637995687),(1768,7121168379410651947062),(1771,71939831077705953421156518),(1773,981899631557959818),(1774,132507124932784),(1776,309519165923789313519502458912),(1778,7084252339176946802713),(1779,7121168378859754864656),(1782,936862533691826311),(1783,86867928424465),(1784,1058463574068936843),(1785,134156727763122),(1786,86871821705350),(1788,37783211917454912755327005),(1789,589328374592853540312551121064),(1790,1026919682631073959),(1791,1094495120471548039),(1792,1012654900665982928595003260938),(1793,139103590383803),(1795,14027399352),(1796,1094495120404078731),(1798,98967590600728),(1799,1053941280395296874),(1800,1026919682631098536),(1802,113254932537383),(1803,1094502817254269129),(1804,14630674522),(1805,1094495120404390089),(1806,1094502817254269082),(1807,12322780866295170981919),(1808,869298093987979409),(1809,720663361889624199),(1810,11806425149670160719904),(1813,23878056036510077672480790),(1814,2398328957001978265617),(1815,1876184),(1817,113807104753718),(1819,869297544030847121),(1821,10551749296938616569873),(1823,1013416029702013070),(1826,123315045737123898500644930),(1828,8781582520977380950155),(1829,9224457533571481575594),(1830,1013428677307007121),(1831,87421241901083),(1833,133605159870645),(1834,106115020087453),(1836,7895994680903786971279),(1837,309514329630138465305336471574),(1841,10588723865274101784601),(1842,8412728728488490205391),(1843,12765583798204147130397),(1844,34156102417216046910119953),(1845,139104530170044),(1846,86742825904327642453377050),(1849,14020088509750865256508),(1851,8892357587951794331808),(1852,1026944424058552477),(1853,122406174417886809864421391),(1854,1085497268340654256),(1855,8892402627797768069296),(1861,8458383848191200402402401539301402),(1863,11142306355109513519118),(1864,9335079445721964486801),(1866,8892357587952934846621),(1867,623997344747949569275357003930),(1869,8781582520977380917383),(1870,16040960227),(1871,8412688191692991824041),(1872,1002758937318736161087940681743),(1873,132505044066449),(1874,10551893420373096783894),(1875,137454323122290),(1877,279807093454708262015361998880),(1878,34156139369260889183739936),(1883,1585388571379499040),(1887,981871590655615111),(1888,1103507265045233832),(1889,981886983952621703),(1890,837719562094108699),(1891,23878388113937700028153887),(1893,9224466514930870689946),(1897,76171219038350535755800752),(1898,9224471048769685110969),(1902,8043645193034236928064),(1904,1026919682966642856),(1906,10551803340134145040398),(1907,309517351944682983435171766286),(1908,1053939631262097546),(1910,1139535513248047272),(1912,76473782561672416254763189),(1927,6641602578040792817697),(1928,1139516820207952017),(1931,106114214764689),(1939,708167595791243854139286085654),(1943,16912449651),(1949,1094495120403849351),(1950,67705712670180088998838368),(1951,869297544030838929),(1953,8892357587952935330001),(1954,86444025976190899132301334),(1958,981870487519322139),(1959,16779141295),(1960,16309379247),(1961,12987070831177367224352),(1963,8264843959342521901081),(1964,1080943082251624495),(1966,15237573604870793191453),(1967,8966090515554149974216),(1968,76171292766769587997114524),(1969,601709891897325901003655594184),(1970,1094495670428688586),(1972,118207567044691),(1975,770200758566076550),(1977,623997346519066714166891987078),(1978,105563720261665),(1983,6899798441129537486876),(1984,1058460275534078091),(1989,114912791158918),(1990,1085481323207377038),(1991,72846562308897770688823494),(1992,1126033512673271955),(1995,1085496716705276043),(1999,7121285486749288890523),(2001,7637740263871517638790),(2002,8781587041621317828747),(2003,73451099005688527476924616),(2004,76171255940832136789590160),(2006,128106930692230),(2008,34154552733070276633559054),(2009,13577312604388730609711),(2010,86871553228943),(2012,37783101309046414865981457),(2014,85771571175457),(2017,114852565058373786924490781),(2018,44131105699797613446176793),(2019,5387097863744825860129),(2025,1094498969097773234),(2026,1013430876934512799),(2027,8855279415932480438384),(2028,8412728726288392781981),(2030,7637794315862870679686),(2032,972895731106586825),(2038,932332544376094855),(2039,968387730009702535),(2045,1523770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34ca366c0030d99 0x10bc22d44f189e2 0x3bc5e4442f88ba 0x1fbe6b489be8fdb) (w 0x1912273c14709cd 0x3e3a3f8c5bf0c3e 0x1fbc70847f38c3a 0x1fd60a18f7e8fdf)) (q (w 0x289a3fec6991485 0x19942b247ff8d4a 0x179635085e48acb 0x94a337c61f0cdd) (w 0xee42ad42538d46 0x178e31185e28ab7 0x39fa403c621186d 0x6d403148098c3a))) (q (q (w 0x48634f812080c7 0x67a31cc5410c71 0x240a4419f8c36 0x1cce0cb87328293) (w 0xfb22f3c62d0bcd 0x168c56043ed9bba 0x18b61da8fa68b47 0xf1a10dc61f0435)) (q (w 0x75c12243c78c4a 0x1c8e3108722848b 0x7fa405c61f14f1 0x50c1f441ff8d3e) (w 0x12661da849887d3 0x13023e3c8770f8d 0xab436d44c18d02 0xc1e12883068db7)))) (q (q (q (w 0x39323bec07b0ef9 0x6f40c3802909e2 0x13c6243809508ae 0x4d21dec3bd0c59) (w 0x2641f441358336 0x12661dc849887d3 0xc1a260c6650981 0x246c0ba43078d32)) (q (w 0xeaa316c0770552 0x26dc56d43ab8552 0x19c432d480d853e 0x204e1b8834f0ffa) (w 0x163240bc47d0121 0x445654827838a 0x20a62d385a511f6 0x20ae1b88e0315d9))) (q (q (w 0x20ee6f3877d1049 0x196a41fc46717c5 0x18947244847987e 0x367c7ab87e69093) (w 0x17c372874690a3 0x55c11c824101ca 0x148202fc33d02aa 0xbc1ca40e595ee)) (q (w 0xd742fa8948805f 0x1f9407a887082ab 0x62c6ba8f748beb 0x1b946ba83568dcb) (w 0xbbc32f43578316 0x17fc35b46e5897a 0x3504688880f0f9e 0x1f9602784248bff))))) (q (q (q (q (w 0x214e39a867d1061 0x2c3a42ac3db0695 0x1f9a42ece6b04f2 0x3d472d485f8e66) (w 0x217e42f887290c7 0x2e62432c4a50239 0xd9c44a487f894a 0x30d2442c9e50ff2)) (q (w 0xd74573488b8d3e 0x13c46988e4c911f 0x3082448cd61090e 0x20da44bc61d090a) (w 0x31aa44cc1450282 0x4ea44ec4d91222 0x29a4348413b8836 0x3640f882f09147))) (q (q (w 0x137c347865b0b86 0x154c1df8763096a 0x188420a8b830b42 0x29447b784f683e3) (w 0x17ac5798c210972 0x7c421e8437160e 0x1fc20f8c621082a 0x181402d42c38586)) (q (w 0x34c0f0865e80b7 0x106c27b853319de 0x1a3e7b284b915de 0x1d8e06d80d912dd) (w 0x15ec2bf84631c89 0x1fc62078be688c7 0xb7c67a85970d1e 0x3d9429981170676)))) (q (q (q (w 0x229e25c869d11e2 0x3540ef8be71bfd 0x29445f28aa90836 0x165c16f833b022e) (w 0x1abc33086570cb6 0x23c425c88a70a72 0x229e3d3898f0d3a 0xce4020825d0489)) (q (w 0x3e9408540418676 0x91630e83cb1456 0x1e2673c84930f11 0x126227cc4f90d61) (w 0x298a24ccd7b092e 0x15ae2b1856b1512 0x372453284870931 0x296c40d449996aa))) (q (q (w 0x3f4c26f868d187e 0x208c1df84d909a6 0x21ea26cc69f0b2e 0x21f43fb87bd1cd2) (w 0x206e00183c689bf 0x1fe2006c2250019 0x1014443811b1126 0x208e3328a9a880b)) (q (w 0x21c23bac19b0ee9 0x208c08648939d8a 0x22b627f8f529153 0x356a457ca510021) (w 0xbac37a48b1800a 0xbae34f834f06a2 0x10a6214842b0b91 0x18ca215c3b90901)))))) (q (q (q (q (q (w 0xf861ef83e10dd6 0x208c71783090219 0x642086ce6b137a 0xb620c8c35b144a) (w 0x3b5434642d98252 0x1f9c0d587de8613 0x68c40041ab8faa 0x14a40ad85808903)) (q (w 0x134c06e895b06a2 0x21743328565139e 0x1b1c19983a50c7a 0x7bc0fa85751d3a) (w 0x9e613c827504de 0xa74567802b1035 0x2bc43ca429d814a 0xf92294c1290b0e))) (q (q (w 0x217408643e5929e 0x1e561b58eca8dd7 0x309a1b5c36b1975 0x204c1b587a9034e) (w 0x89457c436b8cca 0x12a425583c8844b 0x364428e8017007a 0x1d444c48d59088e)) (q (w 0x10dc297401787fa 0x386c25c849b19c6 0x4cc7118a90807b 0xaa403b82148793) (w 0x96677482588953 0x12ae48283671009 0x1f5621b843115e5 0x17aa400c0211439)))) (q (q (q (w 0x204e31084191842 0x206e06b80d30bc9 0x22de001809d1fb9 0xde426a840d0fe5) (w 0x15a45cc9eb09ea 0x2b4420680651842 0x428e48bb8116 0x27c456a4001959a)) (q (w 0x10ce2f38432917b 0x1b5439480f30659 0x31c17c81e70e0e 0x327c64780fe865b) (w 0x1b2c36786d30dde 0xacc435882f10ea 0x368c10745e7855e 0x179c07d80e9126a))) (q (q (w 0x1cac14b886d0e6e 0xcec037807900e6 0x8cc120832d155e 0x2b6c30f86a90b8a) (w 0x21dc43a835d0c5a 0xa7c077886b105e 0x1f6a07dc2af0566 0x1c403985e701e2)) (q (w 0x1cac36e873702ea 0xd7407d833d0e62 0xb9c33b80fe80e3 0x1b3c19587250dde) (w 0x31c17c832d0daa 0x1cac0ba833b00e6 0x1cdc12082391226 0xd740388395192e))))) (q (q (q (q (w 0x1c6435882f10ea 0x323c0748935159d 0x1bc119862510ee 0x2cbc0ba833d10da) (w 0x2b6c39b89130e56 0x1ce077835d0c5a 0xe4c15b807110f9 0x1c61ae807317d6)) (q (w 0x187c1198da30045 0xadc43e85c50d52 0x1cdc19e8beb053e 0x5cc37f8913131e) (w 0xd743168adb00e2 0x39b4126817280e3 0xc7a038c35d00e2 0x93c651407398c2))) (q (q (w 0x1f4207dcdbd07d2 0xa1a07fc45f160a 0x8e61568633042e 0x40c68681af001d) (w 0xf7c319400f8202 0x2126c2ad0472 0x69435a400180ea 0x1cd413a800c80eb)) (q (w 0x359409d811f0c8a 0xc346ff82350b2e 0x16f45ec85110d12 0x12e434e88f10aa6) (w 0x9d62878590801b 0x19f40c5807511ce 0x165a143c67f01d2 0x1a7414bc2351616)))) (q (q (q (w 0x229c3b742b38972 0x15ec17cc1db05cf 0x143c5fe88e7120a 0x201414382b309fe) (w 0x19f44788335001a 0xc7c33f80e90a72 0x244414b400d8cf2 0x3a434e84b9001a)) (q (w 0xcd433c831f0cfe 0x37ca006c67d11e2 0x28ac333868d187e 0x1a3214bc91114ba) (w 0x16c77042b3908e 0x19a41df87c91c96 0x187434d82b30cce 0x2b6c18e88a480b7))) (q (q (w 0x19f415e82cd063b 0x30fc32e42bd853e 0xaf43e4432d8d1a 0x199c33483bf15f2) (w 0x165c2d185bf065a 0xf2c482805b101e 0x111427a84f70ba2 0x3400882970c3a)) (q (w 0xc7c19a867d11e2 0x16e33f80e90cf2 0x2b6c4128aa70f9d 0x77c04e809b0116) (w 0x241415e8af905da 0x203c2cb85650cba 0xa5c38484ff0d6e 0x143c47383ed066a))))))) (q (q (q (q (q (q (w 0x1a042df8be70faa 0x34008861d113a 0x19f44788679063e 0x16c33f80e90a22) (w 0xa2c40982548b47 0x168c34d8e4b0152 0x2f9c61883ed087a 0xcd414b805b0a22)) (q (w 0x4430e867d11e2 0xc7c33f80e9001a 0x2f9c498405b8cf2 0x1a6c72540a98faa) (w 0xe646d0859e852f 0x26c04e882515b6 0x1f2422c829f00de 0x30841df829714d6))) (q (q (w 0x28ac0548735048a 0x16c25284bd0962 0x3435b80110c3a 0xc7c33f80e90a72) (w 0x19f447883350cf2 0x2b6c0ce8164801b 0x26c04e880f104a 0x1f3c47382970d6e)) (q (w 0x2c146108f6508b2 0x3a423d840d1176 0x22cc33c831f0cfe 0x1874006867d11de) (w 0xacc27b405b8076 0xefc04ec4b10cce 0x1a6c20c810b02cb 0xcb427b410b97ce)))) (q (q (q (w 0x165c5a184b10cce 0x2f9c2e8810b065b 0xc7c33f80e900b6 0x19f447883350cf2) (w 0x1744196405b888a 0x1cd2085c44517ce 0x28ac1df893118ae 0x2f9c085869b013a)) (q (w 0x952196c61d11e2 0x18140cf86430516 0x187434d82970816 0x14a4412428b88f6) (w 0x1bc05084a51bde 0xf3c49a8a670f9e 0x19f447888010122 0xa5e33f80e909fe))) (q (q (w 0x24c21f6c4bd1965 0xa5e33f80e9052e 0x2be42df852d0d15 0xa7c18e43ed87da) (w 0x2be44a982c305a6 0x24141f686690d02 0x203c1d983b902a6 0xa5c39a828b0b2e)) (q (w 0x239c633869d0d6e 0xcb423d800d160a 0x3a433c831f066a 0x19f402d861d0cfe) (w 0x187415e82e0863b 0xee40a9890508f6 0xa2c40783b3001a 0xcd402d867d065a))))) (q (q (q (q (w 0x19e418f867f01d2 0x2be42df855e857b 0xaf41f6831d0cd2 0x1a7435b82970e6a) (w 0x239c145859718ce 0x16c196847b160a 0x19fc074867d0c3a 0x3419a8679063e)) (q (w 0x1914334822480b7 0x89660185830d22 0xa5e2df8bcb0d21 0x15ec28285070f35) (w 0x109c504873d12fa 0xefc35a88431752 0x22942de832506ba 0x19a472986890d1a))) (q (q (w 0x14f414b8af905ee 0x89425c84b10d6e 0x239c02d88b311e2 0x241433f80e9160a) (w 0x3433c831f0dd6 0xd7413d42258cfa 0x33428e88a51312 0x1adc57c853d07fa)) (q (w 0x129425c86610cd2 0x359440782350612 0x241411286c70c36 0xcd433c831f0dd6) (w 0x2c14473805b1182 0x19f4006867f01d2 0x6bc4508842819b 0x18e45a888050316)))) (q (q (q (w 0x12e435b853d07fa 0x13fc02d88c1094a 0x142c0a989050d6a 0x14440068679063e) (w 0x8f433e867f01d2 0x186c407861f15b6 0x197c06a88b0844b 0x3594112827b99e2)) (q (w 0xc7c33f80e90d8e 0x89602d83350cf2 0x404412877f04ed 0xaf646088b101de) (w 0x1f3c1f884690001 0x191c01d8805141e 0x40c3a889890e6a 0x9dc2bd88250eda))) (q (q (w 0x14f427f88451166 0xc7c2858153120a 0x3a4288800d0cf2 0x16c46083fd0cfe) (w 0x2012000c0ef0cfa 0x1dfc421803b8722 0x239c14382f7835e 0x2092143c6b50cfa)) (q (w 0x262458e8d911c9e 0x15ec000876d1496 0x1adc29e83fd057a 0x230434d869d101e) (w 0x241427f88e700b6 0x19e418f850b02a6 0x19fc0748511001a 0xa1c36480018cfa)))))) (q (q (q (q (q (w 0x3a458288e7044a 0xaf633e800d0cfe 0x17ac6db804704a9 0xff4407869b0c0a) (w 0x230419a8b5107ee 0x23c45f384ff00b6 0x1adc29e84a5044a 0x54c48282bd0972)) (q (w 0x144433c831f0a16 0x3a458288e7019a 0x11e33e800d0cfe 0x210c0d288a11009) (w 0x11c0c580cd835e 0x3a458288e70d6a 0x11e33e800d0cfe 0x62c33e80cd0d69))) (q (q (w 0x3a458288e7019b 0xc7633e800d0cfe 0x19844be8b010d19 0xccc1c98a090e7a) (w 0x239c1c5835d064e 0x7d433f80e9160a 0x11c42e890503de 0x19f433c831f001a)) (q (w 0x17a0fac6b5063a 0x11a41c8880503b6 0x15ec2be83890a0e 0x262437d86df0eda) (w 0x2c8c4078d910ed2 0xcd429e81f5114a 0x16c46088ef1166 0x19fc0748b0511ce)))) (q (q (q (w 0x34023885d120a 0xc7433e8679063e 0x1a3c2cb405f8d6a 0x1a7425c82bd04f6) (w 0x19e418f867f01d2 0xaf602d800d066a 0x17c7a6837f1889 0x14f40fa88a5059a)) (q (w 0x217448282bd0d6e 0x2c144738679063e 0x19f4006867f01d2 0x1a6c0cf405f808e) (w 0x9dc555880f07ee 0x14f402f882501ea 0xc7435a82bd0d6e 0x239c023885d120a))) (q (q (w 0xc7c33f80e9160a 0x16c460800d0cf2 0x12447af40478cfa 0x3d7a02fc50f05c6) (w 0x2bea0cfc3b50a16 0x2c8c40741f59fc2 0x1db44c4851d07fa 0x7d425280cd0afa)) (q (w 0x3437589050a7a 0x17c473845f1182 0x3a433c831f00b6 0x19f447880470cfe) (w 0x7661ae81d884ef 0x1b244078b9f0001 0x14f43b689891646 0x54c06689050afe))))) (q (q (q (q (w 0x9dc27f8511044a 0x239c22f88c1001a 0x19f4478804700be 0x19e418f805b033e) (w 0xf2000c67f01d2 0x123c00086b70d3a 0x16c023805f033e 0x19fc074867d11e2)) (q (w 0x14ba000c679063e 0x360fa89111266 0x14e42ab82f90aed 0x2ff420789051eca) (w 0x119c47884ff17ce 0x469d867d1182 0x1a7425c827b0b2e 0x3a433c831f066a))) (q (q (w 0xfdc56b403d8cfe 0x4dc3bf88af1b02 0x15cc09d8735187a 0xf0429c83b313ba) (w 0x37fc3478afb1806 0x119c2cb803d121e 0x34ec19a88c104f6 0x3a425c869d0002)) (q (w 0x239c33c831f0cfe 0x2b4439a403d8cfa 0x1d0c2f2881b086e 0x318c2cb83bf0c42) (w 0x23c45498dff046a 0x2182023c4b90d3a 0x20140ed807505ce 0x10244828f650aa6)))) (q (q (q (w 0x13fc2888be717fa 0x23c419a803d008e 0x19e418f867f01d2 0x1d0a01ec67d11ce) (w 0x196c2cb8c3f03e2 0x305c0cf8c3b1526 0xf41da850b0cce 0x12e434e8001066a)) (q (w 0x19e418f867f01d2 0x1bfc0df8f44807b 0x76c5ce88a7114a 0x14e42a7818b100a) (w 0x24143478591064a 0x19942cb800d17b2 0x11c1df80ef0cc2 0xef455a82b3046a))) (q (q (w 0x12e401e850f16ca 0xc7c33f80e90d3a 0x23c400083350cf2 0x15045be400d8cfa) (w 0xf619a880503b6 0x1cb445281351049 0x1a24330803d104e 0x25541f7832501de)) (q (w 0x1adc0008d3b1c0e 0x129437589051182 0x2c146bd87cf03ea 0xc7c0cf800d0022) (w 0x23c433f80e90cf2 0xd7416c40478cfa 0x6e445288250d6a 0x2c0c330803d104e)))))))) (q (q (q (q (q (q (q (w 0x16340fa84a5008e 0x1adc4788001160a 0x3400886eb120a 0x19e418f867f01d2) (w 0x210c6c0403d8cfa 0xd7435787ad12fa 0x469d867d114a 0x11e00686b70a7a)) (q (w 0x26243b6877f1b01 0x239c29e88250732 0x9cc075816c80b7 0x6dc622875715f2) (w 0x11e3308046819b 0x3343ab837f15f1 0x16c61e8047036e 0x230435b80011a76))) (q (q (w 0x443758905033e 0x239c33f80e9001a 0xc7c334867d007a 0xd5406640478cf2) (w 0x1e9c0ec8e73114a 0x36043bb876f0e7e 0x3ac03187cf035e 0x34ec61e87350d6a)) (q (w 0x14f40cf88c10002 0x241435b803d11ce 0x19f400680110dd6 0x129457786690cc2) (w 0xc7c33f80e9008e 0x1dfc72d405b8cf2 0x13dc077805b104a 0x241435b8047094a)))) (q (q (q (w 0x3a400680110dd6 0x119c33c831f0cfe 0x469d803d11ce 0x1252023c67d1182) (w 0x76c35787ad00ea 0xcd43308047100a 0x14f446080011a76 0x241435b803d11ce)) (q (w 0x3a400680110dd6 0x19f433c831f0cfe 0x1db403a8d80808f 0x1864407869b0f9a) (w 0x19f440281db1e9a 0x34ec19a8679063e 0x3435b853d0002 0x1dfc25e80cc80b7))) (q (q (w 0x1a2457c8c0306fe 0x210c0cf8e531536 0xf4473804700b6 0x3400886eb120a) (w 0x19e418f867f01d2 0x102031c67d1182 0x389452382b5062a 0xd746438393192a)) (q (w 0x19f447780011a76 0x10600686b70a7a 0x12f41cc80cd1049 0x2be4601837f094a) (w 0x22947298a9b0d12 0x1b7c4c487a70082 0x1ddc3b6876f0e7e 0x11c02d80631b02))))) (q (q (q (q (w 0xf447384670a7a 0x469d86eb120a 0x4433e88c10d6e 0x19e418f819f001a) (w 0x2ba01ec67f01d2 0x3d6403d844300b2 0x1b2456d8e9d0bba 0x203c34d8f4f00ce)) (q (w 0xe440db849f147a 0xc7c008805b040e 0x1bb44788be70cf2 0x1dbc3d3877113de) (w 0x7644528863104a 0x14f42bb87770e7e 0x119c27f800d0d6e 0x239c46080011a76))) (q (q (w 0x3a401e86b50a1e 0x76a020c67d0cfe 0x1a1435783551452 0x218c41280410cc2) (w 0x1ad419a81d9114a 0x1dbc3d387770e7e 0x3435b853d0aee 0x469d846709fe)) (q (w 0xf428788e71182 0x10633e867f01d2 0x143c47381a505ed 0x19fc07486b50cfa) (w 0x19643038c50808f 0x17842cb85b50aca 0x39ac33285f10c12 0x1045df8693161e)))) (q (q (q (w 0x143c5f388e7008e 0x2304008803d09fe 0x19e418f867f01d2 0x23c40008d3b066a) (w 0x1de201ec00d0cfa 0x952020c6650d26 0x204c384879f014a 0x14e421b8ba50af6)) (q (w 0x18244f985eb161e 0x1042cb86210816 0x3435b833506aa 0xc7c3328693007a) (w 0x2f9c28884ff0cf2 0x19f4478867f01d2 0x39ac5d2858080b3 0x3a4288850b00b2))) (q (q (w 0x3433e88f10cfe 0x19e418f86650d26 0x24642cb40598aea 0xcd402c805b8612) (w 0xc7c3328693007a 0x11c02d40598cf2 0x1a4c01e833500b2 0x16633c831f0cca)) (q (w 0x164473850f00b5 0x19fc07486930cca 0x19f419a8679063e 0x2a40824059807a) (w 0x315c2cb81b90c42 0x39942c88d73149e 0xef44d38b030612 0x10647b9405b8a1e)))))) (q (q (q (q (q (w 0x165c3108c091262 0x2a6c3448c5707de 0x19fc07484cf0612 0x419a8679063e) (w 0x2472031c059007a 0x173c32b406781ea 0x291c32c8355185e 0x246440785970be6)) (q (w 0x27bc3d381d9114a 0x1ddc3b8876f0e7e 0x13fc023857b0d6a 0x16c473853d00c6) (w 0x19e418f867f01d2 0x23c40008d3b066a 0x241401e800d0d6e 0x15ba02dc67d00b2))) (q (q (w 0x76c6228391053e 0x291c452882506aa 0x1c143d381d900ce 0x15ec3bb876f0e7e) (w 0x11c47386b50a7a 0x19fc07484ff0a1e 0x17cc00686b7066a 0x19e418f869b101e)) (q (w 0x34ec33e8059120a 0xfbc5a040638002 0x133c34483b30796 0x16c363869b00c6) (w 0x19e418f867f01d2 0x16e01e800d0002 0x30f439a809b1a35 0x15f40d786b480c7)))) (q (q (q (w 0x239c3e7853d14de 0x23c422f89a708fa 0xa1c48e40758cfa 0x14f45d587af0e0a) (w 0x1adc0008d3b11ce 0x198402c8905001a 0x2a633e882500b6 0x62c5d586fd1589)) (q (w 0x32745428539100a 0x18c41280a91cca 0x3bc1e583bf00ea 0x13dc27a8aef0be6) (w 0x1b1c34d864d101e 0x469d867f01d2 0xf400686b711e2 0x198433e8059120a))) (q (q (w 0x19e418f805b0cce 0x1ad45fd882480c7 0x7140df88051e9a 0x1cfc3828be9114a) (w 0x62c19286ab0f5e 0x39942c886910a72 0x241401e800d11e2 0x199c330867d00b2)) (q (w 0x1d633c831f00b6 0x388404a81bb18e5 0x2be403382cb104a 0x229449583310d6a) (w 0xf40008be90afa 0x19e418f805b0cd2 0x241400686b70a7a 0x2a6192867d00b2))))) (q (q (q (q (w 0x210c0d781a50075 0x1dfc01dc67d0d6a 0x1c1439f86910152 0x1aac3d6897d0f5e) (w 0x1adc03a88e70a7a 0x241402d8661001a 0x203a03ac67d00b2 0x1d42f980a99626)) (q (w 0x241401e80011a76 0x1d6031867d00b2 0x170c20581ef0eb9 0x24c439a8c57077e) (w 0x203c31088131e9e 0x19fc07485f10be6 0x23c40008d3b066a 0x19f402c8905007a))) (q (q (w 0x18c33c831f0cce 0x247a057c05b00ea 0x165c1df817900de 0x13dc11a8bd901de) (w 0x1c144c48399094a 0x2c343d787a51256 0x209409480af0d56 0x34ec19a867f01d2)) (q (w 0x198401e88f10002 0x18c33c831f0cce 0x16c03a86830b6a 0x241400686b70a7a) (w 0x3342066c67d00b2 0x1eac49589ef185a 0x34ec05786ab161a 0x1a0c2da86610002)))) (q (q (q (w 0x1adc29e805b00ea 0x19f402c8905001a 0x25ac6804135819a 0xaac04a8adb0c4a) (w 0x34ec5868b591256 0xc7c61e867d11e2 0x4de33f80e90cf2 0x188440389310e69)) (q (w 0xd7409b85f3101e 0x33461e8135114a 0xc7c33f80e90a7a 0x1adc0008d3b0cf2) (w 0x164482803d001a 0x1a0c2da86610cfa 0xba03ac05b00ea 0x1f3c0ed8f4d056e))) (q (q (w 0x6f40dc82f1114a 0x34ec19a8c3d037e 0x241400686b70002 0x14e4031866900b2) (w 0x23c401e86671cca 0x1d447385910316 0x19fc074805b0cfa 0x19a017c679063e)) (q (w 0x1aac35a87af0e0a 0x62c0178825015e 0x239c73285910a72 0x3435b88f100ea) (w 0x19f402c8905007a 0xc7c02d86670cc2 0x2ed43e9402f8cf2 0x3a44128129033a))))))) (q (q (q (q (q (q (w 0x1f3c22f80010cfe 0x269c473853d08fa 0xc7c02d8667005e 0x1adc01e88f10cf2) (w 0x19f402c8905001a 0x1e9c5d580a880cf 0x469d857d0ede 0x14f422f80630cc2)) (q (w 0x199c01789a711ce 0x23c433c831f00b6 0x241400686b7007a 0x19c01d867d00b2) (w 0x23c401789a711ce 0x16c333803d0cfa 0x203a017c679063e 0x1dbc3d38bab1232))) (q (q (w 0x11c473853d0af6 0x198401784ff0a1e 0xf402c890500b6 0x19f469d800d0d6e) (w 0x19e418f867f01d2 0x31c4221400d8002 0x104735402f8fca 0xf60de84028077)) (q (w 0x2d82020c39d1bf5 0x40c0c38189036e 0x1660db812c808f 0x8a02dc26b0435) (w 0x2bac30f81ef0492 0x9240fe40638c3e 0x368c0208023139a 0x106354861f1bba)))) (q (q (q (w 0x29fc5c8822d0ba9 0x19e30f8ddd074e 0x10635480630082 0x2fa031c2490435) (w 0x16c011825b0006 0x1aa44e68ed31b46 0x18aa03ac0410c3e 0x18aa054c519008e)) (q (w 0x17fc247863d033e 0x2be28c8d450a7a 0x2a405789350c55 0x884107828f1afa) (w 0x86c13786430082 0x187c03a8ddd03fa 0x3ac3e4816a8153 0x3b0c0e584a10936))) (q (q (w 0x187c002809f1d36 0x396c43940af816e 0x138c26c867f10ce 0x39c25b80e901f2) (w 0x1a9c2c48a2b0216 0x29c0e5847b1b6e 0x7f402085190d52 0x62c03a861f1bba)) (q (w 0x18aa053c0b708be 0x2940bf8fad09f6 0x2a450f80af014e 0x9bc13686f50c86) (w 0xcbc10d805b0496 0x16f40fe86870d06 0x10430f8ddd0a32 0x70c24c404180ea))))) (q (q (q (q (w 0x2f5c7a18dc880b7 0x944311843280eb 0x1a644e040a78d46 0xab44e1863e8153) (w 0x16345588a68815f 0x2fe1b784e0816f 0x29b2023c0a1008d 0x3365e9854b1cee)) (q (w 0x2c92073c73f0761 0x14dc29983f70a72 0x1db475b852e81d7 0x5d459c891307ee) (w 0x24ea075c0eb022e 0x1642013c0270042 0x1a646db410b8e12 0xa6c6e7845a826b))) (q (q (w 0x2d6a09bc61f0c8a 0x17c43b486430e7e 0x15045a481230a46 0x12c40fa416b86ba) (w 0x5e6520858b1b1a 0x29b20e5c3b50489 0x158c2c641d99c36 0xd742538be883e3)) (q (w 0x7ec0708010840f 0x76400842219116 0x1e4133822e844b 0x3ea4140849c845b) (w 0x1b8c1844235886e 0x394c34986651152 0x9562588636848b 0x1f62133c67f0fc5)))) (q (q (q (w 0x99c5078b8d025a 0x6ac6c5818b0fb6 0x6ae43787e70716 0xc7a0b2cbe702c9) (w 0x16bc18f426799ea 0x1ef403c886c84db 0x19c432987fc84e7 0x21c4088885684ef)) (q (w 0x21ec3de886d10e6 0x1a64332895c84f7 0x159433286e28503 0xa041a68a8704ee) (w 0x9de1b886991196 0x35dc51b85d906d5 0x380c34c86651ad6 0x232c01a827706e2))) (q (q (w 0x6e717801a84ef 0x1ad2140c69f063d 0x292c0c4428781ea 0xace2d38ec08537) (w 0x3b9215acd7b07e5 0x1dc08c818f1566 0x18742428458831f 0xb3632f831e857b)) (q (w 0x194216cc7a3063d 0x3a4405b42e786fa 0x3bc217bc1c716ee 0x38fa17cc6930cda) (w 0x29b2184c963029e 0xc7a18ac0111c2e 0x2f9c634431d92de 0xe940338ed2865b)))))) (q (q (q (q (q (w 0xdae571831e80cf 0x1a9450180dd09d9 0xdfe624831e86fb 0x62c38c89af10a1) (w 0x6ac3ef438982de 0xbfe17f87b68723 0xbfc0d6819b0fad 0x4a41ae833a8337)) (q (w 0x5ec03d8e1485ff 0x9dc304832c82f7 0x7e434c82e71b0e 0x12e418f41f9865e) (w 0xcb634e831e85cf 0xc7a176c2ed063d 0x196418f43b18cd2 0xfce32b831e87db))) (q (q (w 0xc7a201c65b063d 0x1a6c18f440f8cba 0x12464a7831e8867 0x131a24ac64f063d) (w 0x1a4c18f44998c92 0x1286332831e893b 0xc7a253c4b1063d 0x12dc18f44b1896a)) (q (w 0x12de32484c4896b 0xc7a25cc4bd063d 0x193418f44bd8ca6 0x131e333831e898b) (w 0xc7a177c2ef063d 0x294418f44d98e06 0x138e324859889c3 0xc7a28cca97063d)))) (q (q (q (w 0x2c3c18f4523958e 0x14b62ad831e8a53 0xc7a297c649175d 0x2a5418f43af875e) (w 0x155e61d831e8a97 0xc7a2adcb23063d 0x2ff418f455f921e 0xede32483b68adf)) (q (w 0xc7a2bbc6491421 0x12fc18f457f96a6 0x1626655831e897f 0xc7a2cccc57063d) (w 0x246418f459f98c6 0x169e67d831e8b47 0xc7a2d7ca5f063d 0x192468445bf999a))) (q (q (w 0x17563248bc68b9f 0xc7a2eccd17063d 0xe418f45e197ea 0x179e661831e8073) (w 0xc7a2ffc9cf063d 0x37fc18f46379a9a 0x386070831e8c7b 0xc7a323cd6b063d)) (q (w 0x382418f464d99e2 0x194e70e831e8c9f 0xc7a32bce1b063d 0x1d2418f465997ca) (w 0x1976427831e8cb7 0xc7a32fce6b063d 0x2cdc18f4665937a 0x19a65ae831e8ccf))))) (q (q (q (q (w 0xc7a336cf51063d 0x3d8418f467f9ec6 0xef61de831e8d07 0xc7a343c6491f51) (w 0x4418f46899f22 0x1a4e7b2831e8023 0xc7a090c121063d 0x195418f469b987a)) (q (w 0x7fe0ff831e8cab 0xc7a0d3c1a7063d 0x277418f45658aca 0x10b6216831e8d3b) (w 0xc7a0a9c153063d 0x19bc18f460b8c16 0x1a7e32487b88cdf 0xc7a353ce8b063d))) (q (q (w 0x192462746a98fde 0x1b3e32487b48d57 0xc7a36acc39063d 0x43418f46dd90ba) (w 0x1b8e3b1831e821b 0xc7a376c8a9063d 0x22bc18f468f8d1e 0xbae175831e8ddf)) (q (w 0xc7a37ac823063d 0x1b9418f413b8276 0x5560aa831e8dcb 0xc7a01dc03b063d) (w 0x17c18f46fd8f2a 0x1bae375831e80bf 0xc7a04ec09d063d 0x2a4c18f43e587ca)))) (q (q (q (w 0xa2e145831e8e07 0xc7a0cfc19f063d 0x5e418f47079e76 0x7660ec831e82f3) (w 0xc7a110c221063d 0x192411a4225844a 0x916122831e846b 0xc7a0b2c165063d)) (q (w 0xc5418f42f985f2 0xd240158cea862b 0xc7e08180050d92 0xd321a4c8bd0d6d) (w 0x20a425e8dfd06ee 0x7ec363865b0bb2 0xd2425382910c4a 0x62c08b81391a8a))) (q (q (w 0x82c04f8103030e 0x296435584a509fe 0x337c6ae8147000a 0x337c28780030056) (w 0x1732015c0030056 0xff4292420b8f06 0xf0435b880f1a82 0x3fc25284fb0523)) (q (w 0x1cbc0088ab50a1e 0x40c0c38117037a 0x188c312861f013e 0x3a7a1a4cd5d028e) (w 0x16fc221800717ce 0x27ac03586130aae 0x1b1c00282b90d3e 0x1894212861f03f6))))))))) (q (q (q (q (q (q (q (q (w 0xb2035c6230006 0x15b40e9806b0522 0x40c0c381170272 0x35740a38623013e) (w 0x187c3e8849f0056 0xb625283490c4a 0xf1441582490525 0xdc40fc89bb057e)) (q (w 0x40c0c3813903a6 0xac30f86c7013e 0x3e7a016c02d0692 0x3a9c1668039078a) (w 0xb40e9872f0b7e 0x40c0c381391aba 0xd240fd86c7013e 0x1a0426084f6805b))) (q (q (w 0x8c43428aee8073 0x35c42ff80390d9e 0x19841c24039800a 0x203c6a08bbf0c6e) (w 0x27c439786b71a76 0x1ae31286230c3e 0x13f401983cd0071 0x17fc32886cf000e)) (q (w 0x9241a2806b1ae2 0x1b1c08b8005051a 0x1894311861f03f6 0xe343038006800b) (w 0xa4c1a682c10576 0x35740a38139000a 0xd24015861f0d8e 0x27c0c381bb03e6)))) (q (q (q (w 0x1a2a002c103005a 0xe3415980071ade 0xd1c14982c10576 0x187c6ae81f3000a) (w 0x61c01681bb0056 0xc7a002c09f0206 0x29a002c005013e 0x77c0f082c705ca)) (q (w 0x188c09f81431136 0x138c1f2400784a2 0x329431185a107d2 0xae12886a3000e) (w 0x2f140158bed014d 0x1e0028251000e 0xae30f82c700cd 0xb1c6ee8da31bf5))) (q (q (w 0x2802016c0070c3e 0x29424d403383de 0x190421c87e9076e 0x6ec0df8ddd0c8a) (w 0xb44e680330056 0xae00382c70c3e 0xb1c6ee806303f9 0xcc090802b0c3e)) (q (w 0x3774003802d139a 0xae09a861f058e 0xdc44dd83070151 0xb60158699178a) (w 0xa042f3816306a1 0x189445b8db48073 0x18e00280a51396 0x1a942e785d506f9))))) (q (q (q (q (w 0x892033c0070976 0x38bc2c685910d0e 0x6fc01e850f163e 0x1ae6858852807b) (w 0x355a04fc0050e22 0x3ab43a8801707b2 0x22042be85f30eda 0x21b4438887d10f6)) (q (w 0x19e4435882f10e6 0x1c03389f10cea 0x6ec3e881b70316 0xac016803d013e) (w 0x10442b987fe802f 0x139c27082e703be 0x1aa41a94067800a 0x348434884bd0b82))) (q (q (w 0xa041df8be717b2 0x2eec6a240a793d6 0x2c6426c866109fe 0x29c01781630526) (w 0xdb41cd839d0c26 0x127c002803906aa 0x27c45df80110dfa 0x67c2cb86e500ce)) (q (w 0x6ec00b8281036e 0xac01e809f0316 0x5e031802d000e 0x5c00286791979) (w 0x19842a083848057 0x77c17283ed132a 0xa046db8fd702c6 0x1dac7d188390056)))) (q (q (q (w 0x50c3fa89c503c2 0x1c00b8117027e 0x19f465e4007800a 0x1409f81430e6a) (w 0xae1738a02802f 0x13740ae830f01d9 0x179c25c84f701be 0xb60808d0b05de)) (q (w 0x1433e86790e6a 0x1cbc016402f802e 0x140178831002e 0xe0435c8220805f) (w 0x1ffc753816101f6 0x264003800505ce 0xd4c2ea8711138e 0x5c017824f06a2))) (q (q (w 0x17cc56181688073 0x2efc35b8d3b1436 0xf60c5829f101e 0x198427f8bb91a89) (w 0x2efc35b8b190d22 0x34fc01e82930446 0x10743e883bb0016 0xdd402b8c351b6e)) (q (w 0xe0450781b902be 0x1c440c58099000e 0xd541a98039194a 0xbc7a7824f06a2) (w 0x10b2003c005002e 0x20a40fd800b1a7e 0x32942ea8c350d92 0xddc4e380990072)))))) (q (q (q (q (q (w 0xbc1278351000e 0x1410f4007802e 0x26412780070d8e 0x88c5754005805e) (w 0xc36382c71b56 0x1ef40d9848a800f 0x375c65a8873053e 0x83c315870b10d2)) (q (w 0x4440886d000e 0x13400185a50d8e 0x95c16183b304b6 0x184c50584390502) (w 0x176c397826f093a 0x1e39782811ff6 0x1c443800110e1 0xa04196849d0c26))) (q (q (w 0x613785db0e5e 0x308412d872f0501 0x176c0008a0b08f6 0x42d5826f0d8e) (w 0x1a64610825a800f 0x1c67b86130872 0x1b1c2ed826f0002 0x1e0d881aa8003)) (q (w 0x1f6a00bcb8d1e79 0x322c434402f9ac6 0x21a40df85f68073 0xd541b0836710ce) (w 0x15e28786be807b 0x18e1df843b01a1 0x137466a80b300d9 0x60c03183b90a12)))) (q (q (q (w 0x153c396858f196e 0x3882031c1b90266 0x20444348f17198e 0x20c2033c1990362) (w 0x2665c68059141e 0xe0c1d28e551b85 0x204443487bd0fee 0x6640d881af034a)) (q (w 0xbdc3de409f8316 0x1fdc0d181a110d2 0x1f6c04f88730ac6 0xbdc439409f90ee) (w 0x1fdc0d181a510d2 0x1852053c7db10ee 0x1b140b686950882 0x370c186830b0d82))) (q (q (w 0x3c4456f8e211766 0x1e2443940a98706 0x21dc05488690362 0x29c3ed809f0316) (w 0x15ac31d83a48153 0x21cc4348b550706 0x2a44088199032e 0x62c43b87db014e)) (q (w 0x37143de40a7813e 0x1a1431d40a9814e 0x6bc4398383104e 0x1ef404f818b0fb6) (w 0xe0c6228adf014e 0x31f4434409f8152 0x27e05387bd013e 0x27c3fb81a10fb5))))) (q (q (q (q (w 0x1f6a04fc0a70f7a 0x21ca053c811031a 0x2dc43940a99912 0x62c43b87db034a) (w 0x2ce3fb802f0fee 0x182a054c0a90fed 0xb5c1688dc30b86 0x2a458f80570766)) (q (w 0x3446ba82b481a3 0x62c43b83b9087e 0xfa068c0a90166 0x29a42498d7b092e) (w 0x2a4059887718b6 0x1fdc017818b01a2 0x1fdc01c87f7014e 0x2240468830805f))) (q (q (w 0xfe16f84028073 0x3f62053c50f18f1 0x2ce2c880a9876e 0x153c62e801107a1) (w 0x21dc05988790b1a 0x62c04f802f014e 0x1ef46e18066813f 0x21cc0d88869035e)) (q (w 0x19e01787db013e 0x204204fc4a507e5 0x6c40cc88691caa 0x19c3ed802f10e6) (w 0x19c72a802e8167 0x6b43c487bc81a3 0x62c43b80d110d2 0x2ce05987db005e)))) (q (q (q (w 0x346099832d12d9 0x20440cb837b10d1 0xbc3ed80670166 0x70c3c4402f8316) (w 0x371c413406790ee 0x11fc6e440b3838a 0x7140598c9b0ac2 0x3460dc80d08167)) (q (w 0x31e206fc50f0c55 0x37c2c68c5d0022 0x34643b81b901a2 0x34402b85790151) (w 0x15e43b81b91cf2 0x8b2054cd2f0b19 0x1d2a068c9130ea2 0x22042f98beb06ba))) (q (q (w 0x3b601786610942 0x4a4438832d1341 0x2e1448e40fb822e 0x326c2a783cb10e2) (w 0x143c1de89131cca 0xadc5f5862b0e6e 0x15c408802f10ee 0x21f403387bd0e5e)) (q (w 0x233c23c80a88243 0x2c143154135838a 0x48444085630f66 0x219c43b813510d2) (w 0xd5407c82688243 0x4e62b1865f160a 0x11242a783f70a69 0x4a4219875110e2))))))) (q (q (q (q (q (q (w 0x1dd443d8737022e 0xbc1ae8c9317d6 0x11ac39780571022 0x10e4534415d856e) (w 0x158c37585290272 0x204443b815d1102 0x19c3de872f00ae 0x714053858c8273)) (q (w 0x19c139813910d2 0x29e43680571022 0x3a407284eb13c1 0x153c43880110252) (w 0x9cc23580a70a72 0xbc43e812110da 0x219c39780571022 0x2f5a053c0670f7a))) (q (q (w 0x153c00841219d2a 0x18ac28781790273 0x29c0aec72f10ee 0xa5c2de831882bf) (w 0x10aa0b4cc9d02c7 0x2204038887b0a1e 0x144c2c2815301f6 0x39e40b4851514d2)) (q (w 0x4d4242861d10d2 0x19c3de80a702be 0x15c408802f10ee 0x31e2053c8670e5e) (w 0x1cbc43b8c5d0272 0x1d546a3887881f7 0x1f1c11780790e02 0x143c28980e901f2)))) (q (q (q (w 0xbc43e80fb0b1a 0x19c3de80571022 0x21dc090862a80f3 0x37c0b4407980f2) (w 0x21dc0ae84850c3a 0x399207dc079038a 0x18ac43b850f077a 0xeaa090c72f01f6)) (q (w 0x18ac1e58b85127a 0x326c2c2816102b6 0x204401788770242 0x21a403387bd00ae) (w 0x30d442b8079038a 0x29e053872f0502 0x1e3c1cb8a710d2d 0xbc28780d10e6e))) (q (q (w 0x21a415b80571022 0x21b42358079038a 0x1ef407d887d014e 0xbaa02bc62b00ce) (w 0xe42033c1c106de 0x92c42440798362 0x21446cf881e814f 0x283c5c6883681a3)) (q (w 0x40467640fb825a 0x54e0d884808243 0xe440a98de5113d 0x1a2406a865882a7) (w 0x56e19685a704ce 0xcb4554887717cd 0xb5405d415d85ce 0x119c234887d0f7a))))) (q (q (q (q (w 0x2b5c2be415f90ee 0x21a20b4c02f02be 0x35e40df803d1412 0x22044518c5b064a) (w 0x21cc02b854d0fee 0x21b4027804902d2 0x167c41883c107d6 0x195c0ae863d0abe)) (q (w 0x2aa41df853907ee 0x194c28c853309c2 0x16bc173832d005e 0x99c17780e10cc2) (w 0xb9c2b2403d82b6 0x220449388608093 0x1fdc08b88110092 0xbc6ca85330ffe))) (q (q (w 0xb9c27e80ef065a 0x157c287887309fe 0xf2024c87702b6 0x370c0e6403d90ee) (w 0x7c13980b90176 0x3bc03784fd14ce 0x2044017817302ea 0x15ec3b681471226)) (q (w 0x10dc21f863d09fe 0x4f40a585730bc2 0xb9c017803d022e 0x15d443b815b0b5e) (w 0x2ee196854b0a72 0x15543bb8bc314b5 0x143c43980bb0af6 0x1784408863d09fe)))) (q (q (q (w 0xb9c017814b028e 0x45c29c887702b6 0x57c56c403d807a 0xefc4368873086a) (w 0x13fc2c4850f1266 0x18f41e683cf003e 0x52c1e085e10e0e 0x1a4c299804907ee)) (q (w 0x99c2d7815b007a 0xb9c1968877005e 0x21dc3f88596803f 0xf631e8693003e) (w 0x136c1df840907a5 0x13f4381840307ce 0xf441880d301b2 0x21dc349853300a6))) (q (q (w 0xfa01ec2e7065a 0xd845dd833b0cc2 0xfe440802f10ce 0x9cc42b808f0b2d) (w 0xbc1e082031b96 0x2f24600881110da 0x51c0f0881114b2 0x45c01f84bf0296)) (q (w 0x154461887f70dde 0x7c173832d0aa6 0x1ddc36f84670a72 0xf452a88731b9a) (w 0xbc27f886d10ee 0x1ca01fc87d0a22 0xfe00f803f1aca 0x78407781010dd1)))))) (q (q (q (q (q (w 0x7c29584170cb2 0x21cc2bd87770e0a 0x13fc017887714aa 0x1bc01f803d0a72) (w 0x50440840498e0e 0x45c568817503c2 0x1bc383804909c2 0x1c14488801f0e12)) (q (w 0x2954439857b0eee 0x14e427f802f10ee 0xfc2b3803f007a 0x2f24408403f803e) (w 0x20c466c814508be 0x179440d8621022e 0x167c536859710e6 0x7c1738877005e))) (q (q (w 0x3bc31e803d0a72 0x21ca024c03f0e06 0x22042a689650da2 0x244c3d3876d191a) (w 0x17ac56285f10dfe 0x193c43388110fee 0x20c44eb81450276 0xcb4017852b01a6)) (q (w 0x3bc31e803d0a72 0x7d4601886d0e06 0x23e173803f0092 0x20c03f86d705b5) (w 0x111c226857b08c2 0x1c0448987550eda 0x36042828b8a8177 0x1db43d2857d0af6)))) (q (q (q (w 0x216408f887c81b3 0x156444080d90ea2 0xf944338ac50fee 0x21d405d8ea510ae) (w 0x14e4017886b105e 0x171407783c1007a 0xf4c1eb886d03ea 0x175c1fb80490abe)) (q (w 0x40440887db0186 0x100c330801f03c2 0x23c270841b19de 0xb9c01f863d0e06) (w 0xd845b540bb865a 0x215c1f28867158a 0x15343fb88810f86 0x198405d887300ae))) (q (q (w 0x33bc08084031022 0x13841fb841b03c2 0xb9c196802f011e 0x18f401e8539003e) (w 0x1c0c077855f0782 0x165c024886d007e 0x5146bc408f803e 0x177437780d31062)) (q (w 0x1c0c024808f0b2e 0x7c01e803f0c7a 0xf607b801f85ce 0x27bc5c985f305e9) (w 0xfe3b787a70ee2 0x1261d18311132d 0x23e4428a571155 0x2ee39f87a5040d))))) (q (q (q (q (w 0x3602069c261048d 0x262c2be40d98a72 0x72c49c87f281ef 0x11f422b411f839e) (w 0x1354267408b8116 0x2d1209dc47d0906 0x1efc79381418252 0x50448e415d8f8a)) (q (w 0x57e46988890283 0x220a045c1cf0115 0x1b2047c08f110a 0x3da0b4c3b909a6) (w 0x200422e845f07ee 0x41207bc0210052 0x129c31080d7102e 0x1d3a0b6c1cf020e))) (q (q (w 0x3da0c6c8eb1a5a 0x188416c41ab8a7a 0x1adc0d58bbe835b 0x24242528d45035a) (w 0x35c082862102da 0x36dc16385e282db 0x57c2028bc8835b 0x74403689f11b06)) (q (w 0x3bc0138151035a 0x840018909094a 0x1b3c3c983f7020a 0x367407b400381ae) (w 0x2252013c81f103a 0x1dc70c85870356 0xfdc077815f02ba 0x9c279802108ba)))) (q (q (q (w 0x41c06b81051212 0xc56d8bed094a 0x117422f84a30f26 0x188408280211262) (w 0x135c1dc80d70d9e 0x13cc0b6852f09a6 0x3cba001c10709de 0x38643a986210356)) (q (w 0x35c082816d094a 0x4140488489182e 0x5b429780d70c42 0xc08384ef09e6) (w 0x9e33c802e8007 0x1c8a001c16d0006 0x1b60e786a109c6 0x1b40ee81e10bdd))) (q (q (w 0x28bc20a86a10042 0x35c310800305ce 0x41a001c10709e6 0x504433406d8e3e) (w 0x35c60640f790e2 0x5760068ffa82a3 0x57e29c86eb177d 0x20020b6c15d1061)) (q (w 0x6ae0e7861d1456 0xf8411c85051711 0x3d644958373128a 0x1db447388ef1166) (w 0x21ac29d8b88835b 0x141c282824d10ea 0x251423a867d0c7e 0x6ac69d81ad031a)))))))) (q (q (q (q (q (w 0x244c4f7871d0eda 0x1f3c03b81770e02 0xf1c56d86b50d6e 0x3bc48488530042) (w 0xc03684f301ae 0x1cbc25381511a22 0x56475f418d820e 0x3dc25e8353069a)) (q (w 0x3de252867d099e 0x5661a984bd099d 0x56408b8b4502e5 0x3dc46c8141111a) (w 0xfdc21183b3080e 0x33746f682590d8e 0x7401088170356 0x1b427784a501de))) (q (q (w 0x11f40a88d110006 0x41c39784a7031a 0x54406b8853039e 0x101c00e810481ef) (w 0x13cc06b84570846 0x11f4001815100da 0x41c39784a7031a 0xe0e780f70316)) (q (w 0x35c00180210a2d 0xe07b802f02a2 0x12bc4d3852708ad 0x1e34211401d839e) (w 0x1cbc253406d88ae 0x1b40a0c9a701ef 0x35c7da81cf003a 0xc08384f309de)))) (q (q (q (w 0x54606b8fb480db 0x18840a8814108b5 0xc08384f300da 0xe06b8c0d039e) (w 0x73c4d384a70c55 0x13cc621406d8e5e 0x1bd4539842c820f 0x126421885710bfe)) (q (w 0x134c22b801d0b2e 0x162c0df81b902fe 0x35c27784f30b22 0x18ac0e7806d0006) (w 0x16440bf845a803b 0x200454784ef09e6 0xc036801d0c42 0x1b633b84b0803b))) (q (q (w 0x351208fc255023d 0x13c28b4141803a 0x954515415188b6 0x35c08184f302a2) (w 0x1bcc0e7861d0006 0x14f42e8888082a3 0x20320acc7670a3a 0x56439e839713f2)) (q (w 0x116c43884890f7a 0x20c404d841700aa 0x1294222810309e6 0x18741fb800301ae) (w 0x10bc036842282b3 0x335405080290356 0x5440ac80e90212 0x18740a0800301ae))))) (q (q (q (q (w 0x22e4687883080db 0x40c27784f30d1a 0x35c03683250c56 0x47c20f406d8006) (w 0x1b4434800309e6 0x1b603688690de6 0x1064315810310a5 0x1b600180d700da)) (q (w 0x40c084c0d710a5 0x1dcc386411f8006 0x1a745df815194a6 0x11f41f787cf0f76) (w 0x5660e7872f08be 0x14e42f88529177d 0x27bc28e863114a6 0x1cbc3b687711312))) (q (q (w 0x15f4386815e831b 0x1f3c3dd8475031a 0xd44047415f8e5e 0x2efc2f986e106aa) (w 0x283c27286eb1a96 0x1b1c0af872f0d6e 0xefc567815908b6 0x1adc69d872f094e)) (q (w 0x14c2068055101e 0x47c04d84170832 0x129408184ef09e6 0x5041fb801d0006) (w 0x1b631581cf00da 0x23e1dc84090985 0x10bc22d8c1b077d 0x14bc26286c702fe)))) (q (q (q (w 0x73c00184ef09e6 0x47c621816c823f 0x40c06b86c70502 0xc27784f30a5e) (w 0x16a40ed411f8e3e 0x28e41a8862f0b92 0x1b843b2835513de 0x2efc4f885f30a3a)) (q (w 0x1f3c56d86eb055a 0x203c56786b71a76 0x13940c281b70376 0x1540c283bf036e) (w 0x214c04d8053081a 0x1294297811f18ce 0x40c1fb801d01ae 0x1b438f84f309de))) (w 0x3dc0e7862b0006 0x6d8c56 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16846266539),(1,116012369559703),(2,118210050777247),(3,123151812403233),(5,1026919682631073931),(6,483383),(7,64985629549024475609833505),(8,995415378846400626),(10,343044673474625520306439240090205289840796),(11,554662123266328911722218397792),(12,8377647825138995449960361045000223),(13,8302030247448633000136),(14,123709219790999),(15,120410952581174),(17,1071953480082866344),(18,118761685377159),(19,942113),(21,619040749883779884720984244338),(22,7932942212246935855218),(23,442401),(24,1277980),(25,76171219038350532601577641),(26,16980517057),(28,716152614832693302),(29,9335070435773527834738),(30,986350994181054487),(31,874041282935375731036481249340),(32,4888640140846632133328608506650715),(35,65894390201300223350005895),(36,76171366409614750700011676),(43,15100780598),(44,968380033428332691),(45,1026944424528289937),(46,703177750965524787600633831443),(47,72846193360507147017371762),(48,240188176272918688670088126495),(49,8412728727938801066141),(51,68915893003505767162191986),(52,27808651491859996669722653),(53,7932942212797027139718),(54,8634026599830523142176),(56,309517350985362219609727647761),(57,15973703794),(58,72846193360509346443264160),(60,1008911876157349921),(67,1582191371073917348503010435743750),(69,7822351843439678726283),(71,7896156836882275721362),(72,8781618567368733237383),(76,64986883968162132118347830),(78,9224344932586083532914),(79,1126034062428749907),(83,932341891634405515),(84,8412728726288862544029),(85,279803768724178326555627741209),(87,279803768724034196522601160718),(88,68010010295535138146623521),(89,8412728725739107000477),(91,8412728728486946275473),(93,1072180601350116065245481361440),(95,1085473625619013777),(96,1071953479747092526),(98,842260552030011537),(101,52174511276858908223245567086349860904),(102,1085492869623144608),(104,123155906789409),(105,10994750418568285085706),(108,12987503185538090393632),(111,1843417),(112,1099002568590942322),(113,105563720744993),(114,27808651527870649867649038),(115,130870832168244530724995101),(116,1753174),(117,5071144682122309160996953009676302),(118,606625077805141433188625072176),(124,14362591255),(125,64986847074673984699244608),(127,8855428065509931876433),(131,589324446248103629370021830795),(132,116008611299462),(133,589328375773589287764990623886),(134,1139531666500714610),(136,264948488252807814148411097105),(137,3122240455364105195389349438561857214248787978),(138,869296994677686418),(142,37782289539703984942719001),(144,8265109706363072757856),(149,9335079445721628532881),(150,968361891486474387),(154,1026944423991713949),(155,8892267506061763010702),(156,8302030246898272804978),(157,72543961865068894054113425),(164,8634062628076712550547),(166,972895731106341022),(168,2535581007247682051848713466544145),(169,123158188490785),(170,5070911920380703888286072912994318),(173,8412733231538294440050),(174,1523767),(177,8892402619000534147264),(178,75566276409598018468659314),(179,94905289007702009469853725),(180,527426233476221922196874985610),(181,40047821101527098401009962182148096029),(182,102264380407942),(188,72846193360509896266276978),(189,927820691229958159),(190,4612095886679368613917),(199,18136064221712409658892305),(200,19647221536763092773609498),(201,3579078221848289452046),(205,86871082803233),(207,118211795861618),(211,1139542658999722098),(212,85771571437601),(231,229),(236,68917073748282960858718322),(238,94018043199622),(239,98416089710726),(240,124804368777350),(242,16040943662),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(248,1139534415279685789),(250,972895731106586830),(251,1085498366308491409),(252,1139542660073611445),(253,16040878255),(255,70729060313450380912541810),(256,2089335797133173826439968242941962),(259,940931151892014619635155951648),(260,20771479611373918284407259527203119136),(261,1562808451506716714),(262,968372336846889098),(263,11275657350),(264,10469433372),(266,71946493676246668789299004826024402958),(267,197919140020263),(269,1085495615113519274),(270,31738066224965565326655522),(274,68917073748280761432785010),(277,86446239720617418101612566),(282,594279229088765124254954029171),(285,34155069282441135797829663),(289,163425616307353245215308726278),(290,9335079440772282925170),(291,10994736881380184383498),(297,1058449279075737739),(301,1053944578930204810),(306,534855082268526168386226962446),(307,1017933926738837618),(308,34155069282443883503075345),(310,8458383812525527414428616496734239),(312,63774416067403188022100000),(313,927820691699654671),(314,123709488234656),(315,139102583791803),(316,9335128991912519114849),(317,4746638510286148740827976139456544),(318,309519165923766780676683456544),(320,16845856882),(321,11142342363015744405542),(323,3691241495),(325,72846451533853886556225650),(330,106390084321065885076414496),(333,7933045820877224231062),(334,71939720325195461930860703),(350,1085491219147604110),(351,106115489980585),(358,1126024165750882418),(359,4612122915974116999197),(364,16980492402),(365,123314123386405014953541657),(366,27808651527885493341773846),(368,8892402616801510686893),(369,1085492869623087313),(370,1139516821147631786),(371,120410953375858),(372,11289920815357093109778),(373,68915893008025859866706034),(374,99517816004722),(375,102816350888050),(376,102266662445202),(377,58337570689430827004280978),(380,9335133493863415980146),(381,67706967116343191293632608),(383,94905288935630121780789279),(384,63140865383266934065693321275441217602),(388,557138911256871090398849777802),(393,15975173134797290856473),(394,70428341721281187605495922),(397,968361891486392462),(398,1139548158772527218),(406,16846119026),(411,72543961905606788661256399),(421,34458075608697675058839570),(427,1008903084896927777),(437,15973834866),(441,15200626076826045120544),(444,8892357583004461793464),(447,842266599142613106),(451,76171218835662161023672476),(452,8264929570068720001055),(454,1080992018103337110),(455,927784408554348569),(456,123158187483160),(460,12765561280206010277919),(463,123158188507169),(468,14508844018487257410486286),(470,1058448728715944075),(471,1139534964968824946),(472,16443154546),(478,1080987620057194610),(481,1013412731167154326),(484,986376289995956359),(488,1753191),(497,106114214789265),(502,1126034062429274226),(504,29319845682389374684241934),(505,1126034062429536370),(506,68915892971992665942253714),(513,1126034061355532402),(514,8043618172539943247899),(519,1099002567986659442),(521,837768498281513018),(528,75566497793053148128592076),(532,1630361895557537869),(537,16846250098),(549,12322933991431280402446),(554,8781645588966497951942),(561,8276094665860160089353458796740640),(562,86441110935733452277014553),(572,1026944424662933711),(574,1026937277300465809),(583,1085492868750647441),(584,842271545871089778),(586,134705409843314),(588,981901281160478835),(590,16980598898),(592,16980549746),(595,118211795902578),(596,8782530966338704681682979587874833),(597,1134992874849968189),(598,12470512451469814947858),(600,120410819158130),(601,972895731307430035),(602,117112149532786),(603,963886882650996851),(604,118211661160562),(606,134704335839346),(607,986399381619105906),(611,16443416690),(616,119861331779735),(623,594281946773462707135102500895),(624,986406529451376754),(625,1859699),(630,986391134678106271),(632,1013423729169129617),(636,37782916774041237999403034),(640,12987070831177098764368),(652,1017933926604423282),(655,240188176272891670371462545434),(657,15973441650),(660,139104060407922),(662,9335133493865563725938),(664,8302021236950171861131),(683,1126024166086713458),(685,16175161458),(690,139103389237362),(692,8412728728488221335697),(695,9335079442423161217138),(699,981902930294153331),(703,75566866754955670596518002),(704,626473226745148367570164220060),(705,1098997070764327118),(714,4564076983260720467581598351704078),(715,1917155),(716,7969961827575354515570),(721,15772278898),(725,16980517071),(727,1017933926738862194),(733,1621353597059530792),(735,124257364779122),(739,7708172341677700124820318760296474),(744,16980516942),(745,13825138766),(751,1085497266461343889),(762,119852807479319),(765,106115422920864),(766,39881302521181481559280850763831705740),(767,139103388975218),(768,123158188392481),(769,16980467758),(773,127556302315634),(774,37783211994024354503131168),(775,16175194158),(776,986394431937814670),(779,130307833176253),(780,309519165923766794971609792538),(789,214),(790,19647258389713345988214801),(794,1139544861982597307),(796,37782879876059936313393181),(798,986407080079450226),(799,12987016787981905428497),(803,139104060145778),(805,940939013525403965817992208413),(806,9224389965831765901426),(807,986406527370879090),(808,9335178533160976089269),(809,1049459124130234482),(810,129206777700466),(812,8412701704137785655410),(814,9003065053099081228402),(815,139102986403954),(817,1675403390463148084),(818,139102717935730),(819,75566202636138018593980530),(820,8458383828544200429253820173221914),(821,1013428676904624273),(822,15772016754),(823,1085498914386649202),(824,121510397894811),(825,626468388938715869480406302854),(831,581900735537868002764565053554),(833,76170628638939238846660722),(836,1126024162059640946),(839,75566534686541295950422130),(841,990912328974811250),(845,972895727683526770),(846,139103791939698),(851,8458383828544200429253268336779290),(857,8458074324795364698291946002014234),(858,24),(859,1785946),(861,279807093454649707523289243680),(862,9335178535360469369037),(865,111527207249060129654824974),(869,14351864145614343323654),(870,1071974372951154827),(873,14315123789751604543522),(874,1126024165952471154),(876,15089887040847405711394),(877,279807093454505574191325200401),(878,139102986281074),(879,3547451),(881,1139548155081285746),(882,9224389968580612087922),(883,9335079445721964552407),(885,139102986633330),(886,9335079440771410395250),(887,8154429267762761384050),(888,3547417),(889,1753143),(890,139102717812850),(891,279803768724178321057532600345),(892,3514653),(893,3547421),(894,9224241334399343476850),(897,986407080079573106),(898,3547423),(899,986406525491798130),(903,14942313105852063088706),(904,788217906391629963),(905,85222285762590),(906,454634856505781752285016908601761049657410),(910,3481903),(911,14698602707),(912,3547439),(913,75566534722573941461344395),(915,3383607),(917,3383611),(919,115),(921,2398324453952106733582),(922,80273610948710),(927,3547457),(928,1053944571010342955),(930,1080944184179867760),(931,15052993570294320398402),(934,702641815480746012),(936,3383631),(941,10551830369978246414353),(944,9664126992),(947,3514715),(958,4169432591649756012561),(960,3416427),(962,309520072249192106574746091552),(963,111225787599529898595065903),(964,1026944420837302417),(965,1139536065151492256),(976,11585118278274758623261),(979,3416445),(980,1026919683100868776),(984,3383659),(993,23879015370789649801011222),(999,1179664),(1006,37782879903088132489469969),(1013,932341340871843987),(1014,45640528773177699329105946),(1024,1071971074416238727),(1025,810742502202245148),(1028,1085495068646301872),(1029,72846414644858892733243558),(1031,1917034),(1033,9224435015573411848331),(1040,67706967134359789363265632),(1043,1013430876934512797),(1045,9334921798841533825192),(1046,564555065922452715531917860897),(1048,80273610948662),(1049,837749804301860922),(1051,864771402066083904),(1053,3914903717954161591635990882410526),(1054,981864992377716826),(1055,309519165923789306371334471709),(1056,1008886590141939808),(1061,75566497644411818020651146),(1065,9799024774),(1066,34458075608697675394416658),(1069,29319845682389375690997777),(1071,8264573726323456073742),(1072,12987070831177165439005),(1074,63775449080547921094746137),(1087,12766097227253968789533),(1095,37782916774043986778521632),(1096,5111731788788256146312184233951377),(1097,981886976972283931),(1099,1085491219147350155),(1100,8080538682834816122944),(1110,12987485177736650776608),(1114,132504104542368),(1117,8781587041621451612299),(1128,16913186940),(1145,106113677893648),(1156,123155906691105),(1160,125359158403281),(1161,3383583),(1162,19647258394216945615552526),(1163,15348200029416728420384),(1166,10551947470165694996502),(1167,1058459725644046478),(1168,1292568830941724704),(1170,3383599),(1175,16779190318),(1176,8781623074816718921863),(1178,71939498950755776856178823),(1179,34156139382775536758947882),(1183,309519165923712734181814820878),(1184,11806425149669892284448),(1185,14206428078128464511811598),(1187,10551947470165694996494),(1190,1013423729169260689),(1194,118211527385238),(1195,14508844018487257410519054),(1197,102266997989522),(1205,8412683685342639022215),(1209,1085491219751624864),(1210,932341340871843994),(1212,5866722219609307922478),(1213,1292586425543950368),(1214,3514721),(1216,1445708812874547232),(1218,31738103154494604124217358),(1220,3383643),(1223,3416379),(1226,1134987379708313724),(1228,2535581007851665260734022372622370),(1229,8412728729038447321295),(1233,29319845722916825407553568),(1234,67705712620638843091812430),(1235,1026944424327389391),(1241,932333094467510411),(1242,932347937941610635),(1257,986406526632845459),(1258,34155733468823776722681870),(1259,1058466323049701515),(1260,3416411),(1261,8781618567368733696142),(1267,19647110820264355939139598),(1271,3481969),(1272,1135030266030686301),(1274,1135039063399211180),(1277,19647110820272602746191886),(1278,75566497788542398319812755),(1284,37783211921949166198521888),(1287,87421711687819),(1289,2170465435547780508135207559380998),(1291,11142315338119445266446),(1295,71939720181062681064751242),(1301,1085492868750647503),(1302,5111761502066994175337067939487770),(1311,1013416029702013078),(1315,14020088508102268911676),(1316,68917073721256414755258518),(1319,1013428127551529110),(1321,13577366650333239574576),(1322,8412728729038447386839),(1326,8412710711340798976150),(1328,1026926830329102471),(1330,1026944424662982860),(1332,125359426838732),(1334,1026944424931451080),(1335,106695673137442950270910544),(1341,1715930838837313578),(1342,932356186829086879),(1343,106115020226720),(1344,515043508832525590247683227782),(1345,62871522186872349894213771),(1346,123709555318944),(1347,9224241334398806737050),(1350,1013397337668722827),(1351,117661905379462),(1357,16376332457),(1358,118211594494102),(1359,648548036309671951),(1360,783705503623798799),(1363,309514329630174494103362068497),(1364,1126020317460406426),(1365,27808651491856696322809878),(1366,18136064199188913963876366),(1368,1013430876196315281),(1369,1292566082363932698),(1370,123709488251030),(1371,11806479192865420607517),(1373,225322920576877649162462814222),(1374,13356005721448725102666),(1380,86871888756769),(1382,12765709902292852490266),(1383,932341341542793350),(1384,1071971074416271499),(1386,29319845736440270149648410),(1389,1425454),(1394,932332544376094859),(1402,8781618568468245332103),(1404,98967590600806),(1405,972895731106562248),(1406,8781627577866590478538),(1408,1585386372356341792),(1409,9003092097240256929992),(1410,123709823836368),(1413,16779190507),(1419,1058469622188753101),(1424,1013428127752896712),(1432,874044004309795995606527475792),(1434,8781636585065845219533),(1440,71939720325196013834436806),(1441,76171219020332837369405644),(1443,123617277192009961460531234),(1444,4612172457219889520669),(1448,29319845736440270149992480),(1450,123708816728209),(1456,981886983818403975),(1457,34155069322960886986653713),(1462,13023964301730452537376),(1468,27808651527870649867649046),(1472,9335178535359059812509),(1477,517249969260297448407461202620828797698114),(1478,968361891486376071),(1479,1126006022265364637),(1486,37783211921949165929889821),(1488,869298093920854161),(1490,1139536064882999453),(1491,1558361475721683018),(1493,14020088509751939129436),(1500,37783211944481459865616416),(1503,2064508),(1504,2398346971400487747601),(1506,1139516821147566234),(1508,29319845686869884500394006),(1513,1085492869623152800),(1514,1058452027854921882),(1515,8892357587952868188320),(1516,118211594494136),(1517,15772377263),(1520,15570763893),(1521,309519165923789306921090285597),(1523,125358889951436),(1524,11806479192865622130720),(1525,11806479192865622065184),(1527,309514329630174497402702397472),(1532,34155991763780352531103776),(1537,1049457474863251662),(1538,264946673646399610962649014289),(1542,86871553228939),(1543,932347937874485393),(1545,932333094467485841),(1546,16980467919),(1549,134154915815625),(1550,15772377295),(1552,1071971074416402571),(1556,282280554205729115229634494482),(1557,1071970520297775179),(1561,104580053358461655569883162),(1562,16778911919),(1568,914318695957930123),(1582,8412728729037641613469),(1586,16980492475),(1587,16779190479),(1597,6973711486325084610614),(1599,702630265709109302),(1600,619036216264346319887313035407),(1601,942134),(1603,309514329630138468605683433504),(1607,87),(1609,309519165923712737481087778833),(1612,122407096840658888262115334),(1613,1026944424931295389),(1616,122105197422654854925770786),(1619,98967590600758),(1620,9224358431288592777373),(1622,1085463728873529489),(1623,5111523776171343925250159546908719),(1624,981904030141407378),(1631,1013430876330262673),(1632,106114483200145),(1635,869298643206905910),(1637,932325396946477110),(1642,14362534027),(1643,1855536378965327904),(1650,19647258443765338347929626),(1655,98416425255046),(1657,71939720181062681064857742),(1669,968376734960574611),(1670,968361341193633816),(1672,1294366),(1674,986376289995858059),(1676,96718234826095207838384153),(1677,8781587041621451587723),(1678,1085473625619234989),(1682,986391685037899935),(1683,995415378779332754),(1684,57128054056024804384047118),(1690,720663362090942603),(1691,12885614656),(1692,927828394320977935),(1693,1966192),(1694,1572928),(1696,1687630),(1698,1835104),(1703,72846562326920966499369136),(1706,8781483441785578799263),(1708,12322906976431257542670),(1712,9298172442926029996188),(1714,16175194339),(1715,76170628652458287555674268),(1716,124806650757288),(1718,6936818043812565958807),(1722,106114684625056),(1723,76473782561672416254722220),(1724,972895731106168978),(1725,1026944424327389329),(1728,12987016787981905813536),(1730,86865781137438),(1732,8892393620597372297385),(1736,12765628834750780792858),(1737,11585037196439035723823),(1740,8412697201641495560338),(1741,86441553765684210439553055),(1743,86871888371745),(1745,9298244511517398925481),(1751,58337459954917691727519774),(1753,869296444452093982),(1757,752189109372567687),(1760,1080977166776803382),(1761,869293696008462390),(1764,8412728725739174199456),(1765,927828388281180175),(1766,12987016787981637378080),(1768,7121168379410651947062),(1773,981899631557959818),(1776,309519165923789313519502458912),(1784,1058463574068936843),(1786,86871821705350),(1788,37783211917454912755327005),(1792,1012654900665982928595003260938),(1798,98967590600728),(1799,1053941280395296874),(1800,1026919682631098536),(1807,12322780866295170981919),(1808,869298093987979409),(1810,11806425149670160719904),(1813,23878056036510077672480790),(1814,2398328957001978265617),(1817,113807104753718),(1819,869297544030847121),(1821,10551749296938616569873),(1829,9224457533571481575594),(1830,1013428677307007121),(1834,106115020087453),(1836,7895994680903786971279),(1837,309514329630138465305336471574),(1841,10588723865274101784601),(1843,12765583798204147130397),(1852,1026944424058552477),(1853,122406174417886809864421391),(1854,1085497268340654256),(1863,11142306355109513519118),(1866,8892357587952934846621),(1867,623997344747949569275357003930),(1870,16040960227),(1872,1002758937318736161087940681743),(1873,132505044066449),(1874,10551893420373096783894),(1877,279807093454708262015361998880),(1887,981871590655615111),(1891,23878388113937700028153887),(1902,8043645193034236928064),(1907,309517351944682983435171766286),(1910,1139535513248047272),(1927,6641602578040792817697),(1931,106114214764689),(1951,869297544030838929),(1959,16779141295),(1961,12987070831177367224352),(1964,1080943082251624495),(1966,15237573604870793191453),(1972,118207567044691),(1977,623997346519066714166891987078),(1984,1058460275534078091),(1989,114912791158918),(1990,1085481323207377038),(1995,1085496716705276043),(2001,7637740263871517638790),(2008,34154552733070276633559054),(2009,13577312604388730609711),(2012,37783101309046414865981457),(2014,85771571175457),(2017,114852565058373786924490781),(2018,44131105699797613446176793),(2019,5387097863744825860129),(2026,1013430876934512799),(2038,932332544376094855),(2039,968387730009702535),(2045,1523770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546959 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40c036841910a5 0x1b600180d70c56 0xcb207bc71f0c55 0x13cc547411f8e5e) (w 0x9e431a41418052 0x1bd42df86ed0666 0x256c0e784a10cca 0x5445df86650bfe)) (q (w 0x22c3e782ad1a8a 0x1adc3158d3b094e 0x188422f8597101e 0x26c22e8f8d08ae) (w 0x3dc268801d01ae 0x1b40a08a7d15b6 0x40c315406d8006 0xc03681090117))) (q (q (w 0x135c0b4406d8e5e 0x604007882d096e 0x1b40c58003012a 0x7a40f5801d1082) (w 0x5060e780d703da 0x22e084808b0005 0x1b40c5810719a9 0x2a02045c0030116)) (q (w 0x40c090800f03d2 0x108c1d98435011e 0x35c229818500a6 0x1b40c5801d0006) (w 0x130a029c08b0c42 0x13cc01483d5076a 0x3c333402981ae 0x1b1c036814119de)))) (q (q (q (w 0x25404586210b2e 0xc06b8021134a 0x115c04d801d088a 0x3dc00180530052) (w 0x6a40e7813a801f 0x3c30e801d1a8a 0x3dc268808b00da 0x740978852803b)) (q (w 0x113c0c2862b0206 0x1b40c5808b001e 0x542001c0d70006 0x1f3c5df800f88ea) (w 0x351469d880f0d6e 0x219c72d8880803b 0x2044017887310e2 0x10cc2cb840e8043))) (q (q (w 0x14e24c80108053 0xefa02dc1cf00b5 0x73c524406d839e 0x23e0e78a5c8117) (w 0x299206bc1cf134d 0x73c1714107839e 0x4ee0e78b028213 0x2a0a0c1cf14d1)) (q (w 0x73c5a1400b839e 0x5660e78be682a3 0x15ba0afc1cf17ad 0x73c4884169839e) (w 0x6060e7847882ff 0x2e920c6c1cf12d5 0x73c49a41a9839e 0x6b60e787a88357))))) (q (q (q (q (w 0x35ea0d9c1cf07e9 0x73c4cd41c3839e 0x72e0e78a2a838b 0x29820e6c1cf1b31) (w 0x73c6a741d1839e 0x76e0e7865883a7 0x39e20f9c1cf18b9 0x73c70841fd839e)) (q (w 0x87e0e7867e8407 0x29b2110c1cf0dcd 0x73c64d4223839e 0x8be0e7848e845b) (w 0x15a2095c1cf0255 0x73c00a4231839e 0x8e60e78378802b 0x11f2125c1cf1b91))) (q (q (w 0x73c391424d839e 0x9560e7878a84a3 0x224212bc1cf05d5 0x73c3c44259839e) (w 0x42e0e7810a84c3 0x33202fc1cf00bd 0x73c03a40cd839e 0x2de0e780b680eb)) (q (w 0x912137c1cf17a5 0x73c0bc4245839e 0x9e60e7831482f3 0xcda0b2c1cf02c9) (w 0x73c112428d839e 0x7660e781d8844b 0x18a148c1cf1d29 0x73c0594063839e)))) (q (q (q (w 0x2a60e780a88167 0x19a09ac1cf0269 0x73c0ad4067839e 0x73e0e78a5482b7) (w 0x100a149cb470725 0x1fb404740298052 0xa5e33e88b2811f 0x23a159c4b10da9)) (q (w 0x562047c53908be 0x128424e86eb0d7a 0x81e4568206856b 0x21aa15cc0111609) (w 0x102c0364297852e 0xb062b984208577 0x1fe03f812702e9 0xb0e14b80f11c01))) (q (q (w 0xad216ac1c31609 0x8bc32142b58022 0xbae490817485c7 0x65e0cb8e6308c9) (w 0xbd608181011329 0xbde30e84890121 0x5ca135c26b0405 0x65440a43079566)) (q (w 0x6560cd87df0f82 0x41a0cdcab1020d 0xc2e173868f162e 0xa5c0bb8ea102e5) (w 0xe4c10c80ca861b 0xc3e39f86df072a 0x2fa2188c49d0dc5 0xc7218ac53d1302)))))) (q (q (q (q (q (w 0xa5c5094319893a 0x44e14b8112863b 0x1d1a18fc2970e1d 0xa5c3654337852e) (w 0xc0614b83008677 0x26621a2c2970e29 0xa5c64c4349852e 0x90e14b8242869b)) (q (w 0x822100c2970401 0xa5c73d4209852e 0xdd614b8b8a86a3 0xb6a10ac2970429) (w 0xa5c00c42db852e 0x21e14b80868033 0x12a21bbc29708c5 0x143c3814297852e))) (q (q (w 0x946350825086f3 0x1b921bdc16f0809 0xa0437e437d8502 0xe0e34c8b808703) (w 0xa32029c0531a4d 0xa44137428d890a 0x6760ce86da84df 0x17a148c4330d1d)) (q (w 0x7bc107405f890a 0x220464987bc83df 0x21f443d886910ce 0xe1607b8536841f) (w 0x21f4439863f0f79 0x47c20b83848737 0xce0198386870b 0x37c4271815d003d)))) (q (q (q (w 0xe140a5804b04a2 0x1cbc0ad862a8097 0x12c1c3c59704a3 0x14ca025c3850296) (w 0x56a1c2c32d05ce 0x1b1c2f6439d86fa 0x18940d543ab8bd2 0x204c14540a38146)) (q (w 0x18ca145c47b0c0a 0x16421dac6c3130a 0x30a21dbc58d038a 0x27a12ec21904ba) (w 0xb6c7a9409f8cc2 0x1a7437a838c8773 0xcee19d86d28777 0x3aa1dfcdbb1f45))) (q (q (w 0x25ec4a340eb88ce 0x7bc50f43c58a7a 0xf7c10e41ef84b6 0xe541cb8dcd05fa) (w 0x1b210ec7370eda 0x33046d9425b8c0a 0x276285809c878f 0x36ba1e3c3c71211)) (q (w 0xec420143cd9e2e 0xf1c1e642ed85da 0x3c3a1d8c9091b3e 0xf8c3fc8f3f0bf6) (w 0x4c417943c78316 0x4b466082030826 0xf8c0d283c71caa 0x3401741a58316))))) (q (q (q (q (w 0xec40d787cf034a 0x1ad42ba818b0332 0x5e0968016834b 0x66a0d7c1a51a89) (w 0x2ad2110c12b0442 0xc240a7871301b6 0x19e40ad40db82de 0x62c4e981e1029f)) (q (w 0x16c06d42f3805e 0x62c5c681af05e6 0x442878fd481b7 0x25633c809505e7) (w 0x61408081e1029e 0x6bc01780db147e 0x28fa06dc18b171a 0x53e0a384ed041a))) (q (q (w 0x7740a780950309 0x2da04acb8d1a16 0xb9412c86790022 0x4c468581dd029e) (w 0x6b205bcb8d012a 0x38841d182d10606 0x3cfc04a80b70686 0x6bc017818b01b6)) (q (w 0x2de33c8010812b 0x2a0c24681071faa 0x88427880451ac2 0x31045078d15151a) (w 0x6bc017818b012a 0x2561028f58808b 0x84206dc50f12e5 0x1ad401787610342)))) (q (q (q (w 0x42411a414f808a 0x209c2c8855d0272 0x62c0a780b30a1e 0x4e2022c045035e) (w 0x3304410414f8cf2 0xd5a0d7c1a50316 0x6be02d81af008a 0xb44165805b05f5)) (q (w 0x6960d2818b035e 0x6e2c6866b0035 0x8920cdc19b0b19 0x143c2c88e4d0cf2) (w 0x3440c5802f0336 0xba068c045034a 0x242456480b3029e 0x1632059c04501a2))) (q (q (w 0x34448480b30a1e 0x1fea022c18b008a 0x2ce7de87c10342 0x92068c18b1719) (w 0x40c0c581870a1e 0x9602280d10c02 0x346071805b0329 0x1141cf8025008a)) (q (w 0x3441cf4025804a 0x18c2c640d1808a 0x70c11a40638a9e 0x152403a81c503b2) (w 0x62c2c68a850b22 0x14c47de883680eb 0x142408381cf0462 0x18c4e9802500ea))))))) (q (q (q (q (q (q (w 0x1ad2031c0450316 0x4cc44c874d0346 0x940228063028a 0xb9a031c18b13a6) (w 0x20da013c063004e 0x94022884100f2 0x344013818b13a6 0x62c68a860080c7)) (q (w 0x344013804500c6 0x18e0228152804f 0x1d6031818b002d 0x1140c5800701f5) (w 0xda003c07500c6 0xde05c80bd044e 0x1e02280070c01 0x163400885770459))) (q (q (w 0x1ad203ac1070152 0x11403a80798166 0x11403c40758316 0x2ce0c5824a80f3) (w 0x62c2b0850f0b25 0x20da059c0790166 0x9402280b99f8e 0x17f205ec18b025a)) (q (w 0x158403a413382be 0x26cc69a80430266 0x2cc0c580bd025e 0x1d6003802700f2) (w 0x2b6a059c18b0b21 0x143c05940bd995a 0x68c13088028167 0x20dc0f681eb03d2)))) (q (q (q (w 0xc6c01280450316 0x404259412f8316 0x24fc1d58e0e828b 0x26543a282ab13ea) (w 0x20cc0f681eb03d2 0x51441b81e103ba 0x4bc037809315b6 0x9402281c30256)) (q (w 0x41c35a849708be 0x2cc243848d1bb6 0x24e03a8007004e 0x9c0c580b70b19) (w 0x1d42468107005e 0x19401b4027800e 0x942c8850d020e 0x9a01bc18b0112))) (q (q (w 0x1d40498037090e 0x16c0714007800e 0x1140ca8007008a 0x1c022839f000e) (w 0x9e2638028800f 0xc27a4029894e 0x2b6a01bca4f0796 0x1b6419b4065812e)) (q (w 0x2261648ada80eb 0x19e413a81390265 0x2a3403c81850086 0x62c0038143005e) (w 0x342c05c404381a2 0x1140c5800701a2 0x16c0584079804a 0x1c0688d0b106e))))) (q (q (q (q (w 0x1e401280450316 0x3f1468640438086 0x26d441b83c3181e 0x1c0688d0b0086) (w 0x2c401280450316 0x11402189b5106e 0x1c0688d0b004a 0x9603180078316)) (q (w 0x180400b81b101f5 0x34400380250722 0x13b2003c18b008a 0x6d40354017841a) (w 0x9650780c50206 0x6d45c6812d02d9 0x14a2012c025141e 0xc5c08940438c12))) (q (q (w 0x92456d4045815e 0x1ae1ac839480c7 0x373203ccb6d1ea5 0x754144403f807e) (w 0xb7c353409383ae 0x2ce3d38fc28163 0x1fdc43d883f10f9 0xf205bc86d10ce)) (q (w 0x11545a040b981fa 0x119c10e8632818b 0x11842a2857c81a3 0x3f616d837681f7) (w 0x44e07d83290db2 0x1cdc035878f01a1 0x3463368ada80d7 0x4ae0ea82831099)))) (q (q (q (w 0x4be0c58cbf0329 0xdd2034c53f00d1 0x4ce2be857b07b6 0x1b209cc05710e5) (w 0x2b420a2c24d13b6 0x31c12e414f8396 0xbfc19e8be917d6 0x1bfc489898f0e6e)) (q (w 0x3d4a063c12906ba 0x27643b685211ed2 0x54e29e86ff1226 0x2aaa0afc3cb0575) (w 0x5b629e8e5b1856 0x61e1738a9d043d 0x66e39080930429 0x191430285bd02c9))) (q (q (w 0x68630d84331cfa 0x10e02181590dd5 0x245a0d1c72f0ab5 0x2efc1ae853d04da) (w 0x440218d411a76 0x1adc7fd862b0866 0x2ea0d2c72f0346 0x1843b4898909fe)) (q (w 0x2efc1fe853d159a 0x3fec094880f1a82 0x18ac2cb80110076 0x35140d2872f0d6e) (w 0x12840b4858280c3 0x8e460140bb85ce 0x138c12841298d22 0x7c315416980c2)))))) (q (q (q (q (q (w 0x13d425c8104834b 0x331c5d0410589f6 0x4e609c87f6835f 0xedc11181810b1d) (w 0xe9c16289088363 0x1c37941b58316 0x370c1d241c3805e 0xd540e083a3065e)) (q (w 0x28b40ce84f90f7a 0x8f4440853d0be6 0x21c44398adb101e 0x67643e83871126) (w 0x15942ff84b905e1 0xbe40e2c62b0383 0x1cbc2cb819d039f 0x29c0f7419d82ba))) (q (q (w 0xa7c31280a30532 0x182c00e8273194e 0xafc3fb838d035e 0x21e433a835506c2) (w 0x18ac0a9894700de 0x6746a288811126 0x2b3a053c38710e2 0x37841198d410146)) (q (w 0x251c03780a709f2 0x14f4315889302a6 0xe1c438819d1a8a 0x21f440788810be6) (w 0x1db41808f528147 0x244c238846d0f4e 0x5cc01080a78dfe 0x14f42f980a301de)))) (q (q (q (w 0x3514407816f1102 0x224c438887d10ea 0x28e43c8675070e 0x18ac05182f90381) (w 0x5742cb88790cea 0xcbc1c48e0c8147 0x5bc0da838b0662 0x28e0e180a2833b)) (q (w 0x28c311872f06d5 0x6d648f8144835f 0x2efa0e0c1a51125 0x372c00883c50086) (w 0x756438816f1b82 0x10c1dd85391601 0x244c0a9876d177e 0x1ef403781b483b3))) (q (q (w 0x18840ec8e3b02ea 0x3bc219809d03aa 0x2b6c0e0803d10e2 0x28c0d788730e5e) (w 0x332a01ec62b02ba 0xe6c16e834b0186 0x5b47a9846d08e2 0x5bc44080210a7a)) (q (w 0x21c443e887310ea 0x3e0404881de8043 0x14e404780d50736 0xc01080430632) (w 0x21c40ea81d90c42 0x18ac489801f0eda 0x1cbc0e0803d02e6 0x2b6c051815d10e6))))) (q (q (q (q (w 0x1ca010c1c3035e 0x4320403d8c3e 0x368c44080230082 0xf443886c9006a) (w 0xb1c30f872f02ba 0x25c09b40018042 0x944449403d8912 0x1d2020c15d0b2e)) (q (w 0x132c1af846f08e6 0x2ab41e282a3054e 0x2a846028aa701ca 0x21d456d823d0f7a) (w 0x2b3203ac53d105e 0x11642f883f70416 0x372c30e84890bbe 0x1004100408f80de))) (q (q (w 0xcfc5668a17019e 0xd7c4c789d90e3a 0x2ab437f870104c6 0x23c4a38abb01ca) (w 0x220429e807505ae 0x104128803510e2 0x8f40ae887910ea 0x165c407800115b6)) (q (w 0x840d1802102de 0x96a000c1c31a8a 0x47fd40218b7a 0x1060ae81a48003) (w 0x21fc5df40758e5e 0x1bfc1228ab513b2 0x1cbc2d1408f81be 0x2e40c380e88123)))) (q (q (q (w 0x23c6cd409781de 0x10cc0008f4f15b6 0x21c43fb886d01f2 0x1cbc04b828700ae) (w 0x3fec000816f01de 0x1954334408f8122 0x7d437f83610a82 0x162c48e8bbf0fee)) (q (w 0x91402b88930022 0x3431580df0d6e 0x23c03a872f0866 0x367fd80010122) (w 0xdc04584a700d9 0x22e07780f9020e 0x3202fc05f0571 0xa3c10d400d8386))) (q (q (w 0xb1c4058809026e 0x23e0008485001a 0x25e000815d00ad 0x262411580ef1865) (w 0x2eac35987a50dfe 0x2efc330854106c2 0xdc122813b0fee 0x3fec40780df0d6e)) (q (w 0x1cbc0ae8d3b0c56 0x25c1bd800d0002 0x6a051c1c300ea 0x28c000862b01be) (w 0x21c426f886c8037 0x3400d80b982ba 0x6e04b80a300ea 0x400d81c70171)))))))) (q (q (q (q (q (q (q (w 0x1d404b80a3001a 0x125c06f85908037 0x2bf2051c01b0002 0x163c062810b08a2) (w 0x121430e80db12e6 0x9cc06f85948173 0x57443d887110da 0x25c1bd80a30187)) (q (w 0x403a801b0172 0x2efa051c1c3001a 0x1d040c7803506c2 0x57443387f70f7a) (w 0x6c006808f15b6 0x405181c7012e 0x28c0c581c70186 0x403a809706f6))) (q (q (w 0xefc6794001801a 0x18944ba80a50fd6 0x159406e8114801b 0x144006401b8bfe) (w 0x1463128975053a 0x28b2047cc1d070d 0x20c204bc7f70246 0x14f404b89b3025a)) (q (w 0x14400d8adb1102 0x1cbc02385a30b2e 0x440888670c56 0xab400740a390e2) (w 0x28e05188728187 0x2044023869b1061 0x1b7c0b340c58002 0x1647a987f70eee)))) (q (q (q (w 0x219c062883109fe 0x4408804710e2 0x614014814e808f 0x11c004809b022a) (w 0x1cbc31582d91102 0x244407805115b6 0x1874000881110e6 0x260ae808f0146)) (q (w 0xb1c30f8d55074d 0x29fc13583a4808f 0x35d2023c2c7008e 0x3a743238eed034e) (w 0x127400dc6c90036 0xab403d8e8e80b3 0x2c43d0408f8efa 0x2643fb812306c2))) (q (q (w 0x1c8436f808f0f7a 0x3d3c3bb876f15b6 0x21c429e862b1b02 0x21e400d8881034a) (w 0x219c43e872f0866 0x2044004886d10e6 0x6e0d1815d0002 0x25e401c8fb90f79)) (q (w 0xcb44fe86110792 0x2cc46c0403990da 0x2dc01c88710a7a 0x21f46e080591102) (w 0x2044436887310ce 0xd401cc80f0002 0x26431c87f680b3 0x18ac56d827b0e82))))) (q (q (q (q (w 0x21c429e88b5008e 0xe402c8881070e 0x21b400d880f0e5e 0x574408886710e6) (w 0x8a004c0010012 0x2b6c30f82c70066 0x91200dc233047a 0x143c110858d046a)) (q (w 0x1a0a011c1bf04ea 0x1a84185821f0a9e 0xedc28a81b08067 0x60c72c81848073) (w 0x1243428fd50ce2 0x27f408a864d07da 0x1cc196815b0c4e 0x2e2023c1bf0b2e))) (q (q (w 0x93c56d4049819a 0x2660528ada80b3 0x2b6a051c27f0c4d 0x7ec56d40a58c4a) (w 0x2e65678ada8163 0x2b6a062c18d15b5 0x253456d40d58366 0x37615f8ada81b7)) (q (w 0x1972072cc3515b5 0x1c4456d410784fe 0x45613f86728217 0x212a096cf4f15b5) (w 0x9fc0ff413784fe 0x56e5ed8ada829f 0x2b6a0b3c29d15b5 0x7bc56d4005800a)))) (q (q (q (w 0xf601e8ada82df 0x2b6a006c00d15b5 0x14456d4187833a 0x144025800c80a3) (w 0x21f415683b480a3 0x11a403d803510f2 0x21cc3018c1510da 0xbc00481bb0f7a)) (q (w 0x57443d80011022 0x21f40478878831b 0x1c84350815b1616 0xbc234857d0eee) (w 0x22042a38c1d10da 0x6dc3fb8873031a 0xbc00481bb0f7a 0x57443d80011022))) (q (q (w 0x63e03d83b4831b 0x21f46e0886d055a 0x180c5858c1510f2 0x24443d419d8d2a) (w 0x10cc35341a782ba 0x1e9c3d0864b05be 0x1db43b786df1312 0x21b4234857d0eee)) (q (w 0x6744408361034e 0x63443881230a7e 0x1fdc439886710f6 0x240dd87bd036e) (w 0x5740008811005e 0x6342e28386831b 0x1cbc01a81ce833b 0x69e0c685c50b2e)))))) (q (q (q (q (q (w 0x1fdc0178dd117c5 0x21542be41af836e 0x25f402e8e6710c2 0xfec39886f90ece) (w 0x1cbc00d817d067a 0xd842e287db10ea 0x6dc3fb81230a8e 0x63444081af10fa)) (q (w 0x2044439802f0012 0x21c40ae88670002 0x260ae81a7033a 0x6fc12a802307a1) (w 0x21e400480011022 0x574641402382ba 0x21e401983d080bb 0xcc179862a8067))) (q (q (w 0x8c02e836b0c42 0x40ae8811037e 0x19d41b540338012 0x57443c80330c36) (w 0x48c2a086188067 0x19d4436804710e2 0x15c3fb886706c2 0x21ec43e80231102)) (q (w 0x440888790066 0x25a023c00902ba 0xe402888710a82 0x219c0118881008e) (w 0x20440df80570fee 0xcc004800102ba 0x6c31c88708047 0xd4066886d1102)))) (q (q (q (w 0xcc43d80230092 0x6fc02b87f710ce 0x24000815d1022 0x2601287ca8003) (w 0x6e0c581f101c5 0x8e02180bb0021 0x5040ca8b5501c5 0x9840ca401b8036)) (q (w 0x4ba019c18b01c6 0x7f201cc18b03e6 0x10e0dc80a90302 0x58a01cc03901c5) (w 0x2740ac81650396 0x1e9410340478002 0x1cc4395897d0e6e 0x554037816c8093))) (q (q (w 0xf6044803c80bb 0x2264008b611fd9 0x8bc17180210c89 0x71418286508043) (w 0x36429440978bfe 0x1aec39e85f112fa 0x17c4755409d9c4a 0xd5432f86470a72)) (q (w 0x2ec15a409d813a 0x33619682b28153 0x18740e58b3502a1 0x2940b780b881b3) (w 0x1cbc05282d88173 0x3d4c08787da825f 0x9b439c876f17d2 0x18ac00f887100ba))))) (q (q (q (q (w 0x21cc39780a50866 0x4bc440835d1022 0x574000886910ce 0xbfc067839880bb) (w 0x4c36f8989010e 0x251c3d787a50482 0x1c40638a4709f2 0x21c4449816d0a7a)) (q (w 0x165c43d82510be6 0x1cbc052844500ba 0x21cc43e8875105e 0x4bc440835d1022) (w 0x574000886910ce 0x321c00f88708027 0x1ef415b84750c56 0x4bc440801300ca))) (q (q (w 0x21a4433887d10e6 0x4e397815d0002 0x1eba02ec2330195 0x223c35882b1061e) (w 0x22041ae85f30a7a 0x59c24e8e330466 0x1cc36485a310e2 0x219c43a887d10e6)) (q (w 0x2940ae800110d2 0x83a009c0130e5e 0x21f400087bd08ea 0xbc009406582ba) (w 0x1b34085401382ba 0x1c0c580a5001a 0x1ef41fb80da801b 0x1c41c386b71692)))) (q (q (q (w 0x46416c88810be6 0x1cbc02b87f7014a 0x21a4433887d10f6 0x57400980910002) (w 0xadc2f9888e810f 0x21c43de88810a82 0x1b2403981bd093a 0x1cbc043881100a2)) (q (w 0x21f402b887b0fee 0x574000886910ce 0x1460488013014a 0x244028800d0071) (w 0x362006c0130002 0x45c4498519003e 0x1cbc16c888100e2 0x34052803d0f7a))) (q (q (w 0x21ec433800110d2 0x4e048815d0b2e 0xb7c61080290395 0x12406283390172) (w 0xd74438853d0c56 0x443488671102 0x1cc0b380990466 0x2044364872f093a)) (q (w 0x34048815d0026 0x22405c4039814a 0x21cc2428057112e 0x1cbc03981670072) (w 0x57400988110132 0x36048800d014a 0xaf43fb83f702d5 0x9a009c48500ae))))))) (q (q (q (q (q (q (w 0xbc0064027896a 0x127404b400d82ba 0x22042cb872f0073 0x24443d820902ba) (w 0xbc43a886710d2 0x340ae887d0002 0x33940488740807b 0x15c3fb835b0232)) (q (w 0x21f4155803d10e6 0x2044017886710d2 0xf6000800d02ba 0x224c29e80490679) (w 0x2204196835d10e2 0x21a464182d90d92 0x187401788670002 0x574048800d0e82))) (q (q (w 0x57464185a280a3 0x3c4194833a80e3 0xa84152808100fa 0x339455683070322) (w 0x4643ed80710e82 0x21cc02b87f706b6 0xbc408803d00a2 0x21a4433882f10ea)) (q (w 0xf6006815d0002 0xa0c2d685b1126d 0xc042bd40518556 0x11b44be87a700e3) (w 0x2fe43cb879108e2 0x32429040738c5e 0xd444898989061a 0x1c2040c081069a)))) (q (q (q (w 0x1c63b687a506e6 0x21e6588d270dd5 0x15fc0018a4f0275 0x127429685970aca) (w 0x12e417640898942 0x28408181aa812f 0x82401c88808133 0x21d4439887d10f6)) (q (w 0x574000886910ce 0x2442cb872f001a 0x10cc14580468073 0x11e30e862b0e5e) (w 0xa40a881cb1a35 0x1243978d9305be 0x26c02588710a7a 0x22041ae887b0c3a))) (q (q (w 0xa8402480ca8143 0x1e45f7853d0432 0x1a6c00f84ff10e2 0x26405088310e5e) (w 0x22041ae88750c3a 0x11c3a085ab0c56 0x4434886710e6 0xe401e800d02ba)) (q (w 0x37c01b813a8073 0x21ec15580ed0c56 0x4434886710fa 0x1cbc01c800d02ba) (w 0x26c009400d8122 0x174443888311102 0x37c00f80990d36 0x443488670c56))))) (q (q (q (q (w 0xf4222861d02ba 0xbc397800d0072 0x5a4408400d82ba 0x340ae800110d2) (w 0x20440d280608027 0x340ae800110d2 0x9405b40138026 0x340ae888100ca)) (q (w 0x165c01d40138026 0x57400f80110046 0x3440098039801a 0x2202009c62b0e5e) (w 0xaac4388c87013a 0x219c4368dc1003e 0x340ae800110d2 0x34da01dc0130e5e))) (q (q (w 0xf601d80e90002 0xd12023c00d0ba5 0x3734280850309d2 0x1aec39e85f912fa) (w 0x1ac1ae8beb0ea2 0x21144778209190e 0x27433d88d1111a 0xf4155804708ce)) (q (w 0x4c397803b01d2 0xee0008d3c8027 0x21cc0ae801310f9 0x4416a401382ba) (w 0x1ef4315803d877a 0x1960ad8386808f 0xe401e80ff041d 0x4068862b0022)))) (q (q (q (w 0x1cbc006801302ba 0x25541e9403980ca 0x1d4047804680cb 0x389439b89250cea) (w 0x21b443c87f706b6 0x21a4433887d00ae 0x34009815d0002 0x7d458240138072)) (q (w 0xba01cc50f05ce 0x692009c01302ba 0x340ae806102d2 0x1040088178808f) (w 0x57443c86750c56 0xea020c013001a 0x143c020803b808e 0x574408862b0076))) (q (q (w 0x10607d80fc8077 0x62c071826f073d 0xee00980010076 0x302023c31f1941) (w 0xa7c10c82af00ba 0xfc418a8c8700de 0x12401287bd08d2 0x220429e835d0c56)) (q (w 0x24bc43d849d07fa 0x4c01d860f01a2 0x219c00088690e5e 0x34436802f10ea) (w 0x57403a887110e6 0x2a40128cae80bb 0x21a4397803b0026 0x3443688670002)))))) (q (q (q (q (q (w 0x57403a887110e6 0x68202ec62b00ba 0x2fac2be829f08be 0xb7c35387390ede) (w 0x2a444080490f42 0x4c00684330c56 0x4434835b0e5e 0x48c439853f005e)) (q (w 0x1fdc433807510e2 0x1ef2024c15d00ba 0xe540ab857d015a 0x1cfc37d876d017a) (w 0x1da44c482330e82 0x21ec1fe8d9100d2 0x21c429f81230092 0x1743fb835b00ea))) (q (q (w 0x21a401d801310e6 0x21b401788670002 0x18aa000c15d001a 0x4397800d00be) (w 0x1592000c0750026 0xcd4000400d810e 0xbe63280008027 0xee00086a51951)) (q (w 0x20aa024c199030d 0x40fc837101ba 0x186248800080bb 0x2034c14b0001) (w 0x51c000406b827a 0x1e60a1800080eb 0x204cc3470001 0x4c4000409b8686)))) (q (q (q (w 0x2b609f80008143 0x205bc36f0001 0xd4c00040b9869e 0x3060098246817b) (w 0x2062c01305d1 0x18c00040c78502 0x16602c800080c7 0x2064c3710001)) (q (w 0xbbc00040cb86da 0x3661a08000819f 0x206dc5230001 0x2f5400040e3897e) (w 0x3b663d800081d3 0x207dc37f0001 0x2f1400040fd8b7e 0x46600982428217))) (q (q (w 0x2091cd250001 0x275c0004131950e 0x41e0838000827b 0x209fcd1d0001) (w 0x45400041419c6e 0x50e74b8000822b 0x20a3cb8f0001 0x53c0004137826e)) (q (w 0x53e1d680008297 0x20a4c1490001 0x94c00041558cde 0x57612b800082af) (w 0x20b1c37d0001 0x2fc00041658706 0x59e1c08000817f 0x20b4c2770001))))) (q (q (q (q (w 0x19c000416b8bf6 0x5b66b6800080cf 0x2009c01301a5 0xb400040d3981e) (w 0x160028000805b 0x392000c0170001 0x2640154017823e 0x35da04cc11f04ce)) (q (w 0x5be25085ff01b2 0x16400b80990c55 0x166397815b0b2e 0x5c39780bb0c55) (w 0x26c34283a08133 0xb041d98aa915f6 0xee08f803b01aa 0x47c0158c0d03b5))) (q (q (w 0x2294255803e8177 0x19f46a08bbf101e 0x18f427f86851a8a 0x2ec035806900c2) (w 0x3842d780cd0076 0x7c173839d04ce 0x1cbc0ad85971a76 0x18ac04c801700b2)) (q (w 0x5e08f892f0386 0xee085806300b9 0x1ddc07683131db9 0x1ad46e683fd16a2) (w 0x13fc6a0880f0d6e 0x1b74086816506aa 0x21c69d80110cbe 0x12842b280cf094a)))) (q (q (q (w 0x180c2cb872f0bfe 0x5c01d8d11025e 0x21c008865e807f 0x17fc2b283110136) (w 0x180c2cb803f0e5e 0x46201fc017025e 0x29406d405984be 0x1cbc068405d8e5e)) (q (w 0x20c092805880d3 0x1fc6ac8acd0b9a 0x1c143a889890f62 0x15f46f087770eda) (w 0x119c2f983fd0a7a 0x35044078bbf0d6e 0x17468880691a76 0xe7a00bc017007e))) (q (q (w 0x351400b8d110092 0xfe063892e802f 0x5ba00bc0170e5e 0x18aa024c03f00c6) (w 0x5e00b8005800a 0x47c2a484b10a65 0x22041b3839480b3 0x17643480570fee)) (q (w 0x17cc1fe8a7b0d59 0x35044078bbf0d6e 0xfb433080f71a76 0x3741aa80d9059a) (w 0x59c11980630406 0x31c096803f01ca 0x2c82031c0db0162 0x35e2034c2e717b2))))))))) (q (q (q (q (q (q (q (q (w 0x18ac06f8a9b097a 0x3ec05e8131035a 0xfc0b3803b00c6 0xee00b872f018e) (w 0x18e077837901f1 0x18ac06f80f71af1 0x5c06d80b10d12 0x1ae397803b018e)) (q (w 0x3afc6fa80650209 0x37c0088b05104e 0x31c072806b0c56 0xee00b803b0e5e) (w 0x143c173814d04cd 0x1cbc06d80b10c56 0x3ec0294065802e 0x1242b2852d0dd6))) (q (q (w 0x79406380e5007e 0x4ea024c0db0162 0x9a445240539836 0xa1c6a0867d0f9e) (w 0x2e40a1835500ae 0x2c140fa8053097a 0x31c0088d3b007a 0x39401f803b0c56)) (q (w 0x36c05880fd018e 0x5c39780650092 0x2d8c3e7403b9a22 0x203c35b803d07fa) (w 0x45c69d862b1a82 0x19406f803b1a22 0xfc06d80e503ca 0x70c00b872f018e)))) (q (q (q (w 0x14f466b4005800a 0x75c0958834802f 0xa9408982928077 0x1db401fc0410542) (w 0x13fc00b40498e6e 0xff470f82650ea2 0x3ecc47b4017810a 0x4da032c59b0b3a)) (q (w 0x1408f804b19de 0x5b4065800a80d7 0x22d4026818302d6 0x2340c2400b830a) (w 0x6ec5c6404d8376 0x77c640818880ff 0x47c025806b026e 0x304a035cfef000a))) (q (q (w 0x8c31540838376 0x3e2c08240878e5e 0xe3c3f0408d8b16 0x244c7528d408133) (w 0x102052c9410e6e 0x2efc6a286b50032 0x25f439b82ab1a82 0x19468889410e7a)) (q (w 0x1cec49289ef0076 0x21c69e89410e6e 0x6669d839f000a 0x351443c8dc10769) (w 0x34ec15580851d8e 0x34f46c28099000a 0x220200cc39f0032 0x21d443987db007e))))) (q (q (q (q (w 0x1ad447780488077 0xec33e8bbf1a8a 0x1c7439b876d0126 0x279c75287011226) (w 0x843de403b810a 0x186c002829f0552 0x660d180188043 0x220402b8ab70fed)) (q (w 0x5e413c81d2807f 0x279c69d829f0c36 0x1063978005014a 0x12943fb8f5d0e6d) (w 0x2ad402b803f0d6e 0x104077828700c6 0x2efc31580df033e 0x35043978005010a))) (q (q (w 0x344400c8d3d010e 0x1fdc2528df88083 0x1adc02b86611806 0x1a4193868d0d22) (w 0x2efc31586b501be 0x1043978325010e 0x1046c280191a7a 0x217a00cc1c31a7a)) (q (w 0x2a469d82ab013a 0x10600280850e5e 0x76c01581491819 0x1046a04063818e) (w 0xea020cd3d073e 0x38aa01dc32701ea 0x1f0c48985b30092 0x9c427e40499d4a)))) (q (q (q (w 0x5c13283c109fe 0x14f41fe804901de 0x21d400f88790d6e 0x351435a803b105e) (w 0x14042880f177e 0x640208d410e5e 0x34443158d3d073e 0x8ec0548d3a802f)) (q (w 0x165201dc72f000a 0x21c43fb811b0a1e 0xec43d801f00ae 0x3504002872f010a) (w 0xee00b80191a7a 0x38b43e7805b0955 0xa1c193867d032e 0x3b9c3fb4041800a))) (q (q (w 0x220400f805710e2 0x14042804110f6 0xec69e8d410e5e 0x18ac00b80190d6a) (w 0x1200bcd110386 0x6606386c90146 0x4f408181dd0001 0x1d4173802d03b6)) (q (w 0x20c429e80aa8003 0x48441e8d0d05ea 0x1ada016c1010206 0x25f46a28bbf052a) (w 0x55c1aa8e250e7a 0x34a2016c007005a 0x62405c80bd00de 0x195439780c7000a)))))) (q (q (q (q (q (w 0x34ec15580070536 0x1cbc00b80051a7a 0x1ddc07387f68077 0x1ad45df8d810156) (w 0xec05089f11a8a 0x1c69e8005005a 0x5c00080231a76 0xb63158d410e5e)) (q (w 0xb0409181610309 0xac5548055009e 0x1d417384e1070a 0xb400c403b818e) (w 0x2425540198e5e 0x26245d383f28013 0xe4c50487370cc2 0xff429e885b0012))) (q (q (w 0x2efc35b867d064e 0x31c002880f0d6a 0x160a016c0070e5e 0x13fc3308989174e) (w 0x2adc1678b9d0e6e 0x1e12020c53d000e 0x4a43308427008e 0x13fc28285070d1a)) (q (w 0x27c5dc4047800e 0xc94194804716a2 0x943fb83670082 0xff429e885b0f7a) (w 0x21ec3ed888110e2 0x14016882f10ea 0x1c06386c91aca 0x156c054819f0076)))) (q (q (q (w 0x18ac6a28d410e5e 0x1e00c8d3d002e 0x1d4091864f0055 0x43154019818e) (w 0xa12012c0170e5e 0x17b4119828302f6 0x18c40a785f11bb6 0x24944f78655092a)) (q (w 0x1cdc39d805303ea 0x34641558b0501fe 0x143c69d803d0022 0x156c69e80c70d6a) (w 0x1cbc00b8005000e 0xae0e1862b004a 0x443de80ff031d 0x21b43978005007a))) (q (q (w 0xaac315887910fa 0x156c012802b10fa 0x1c69e872f000a 0x1b2400280a3004b) (w 0xcca015c72f018e 0x6432986171b12 0x55403a803900d2 0x42431580c70d92)) (q (w 0x1d401280590056 0x5e003872f002e 0x18ac00cc72f00bd 0x1e00b80070056) (w 0x57c22d4017982a 0xc2012c62108b2 0xae29c853f02ca 0xd5432f81a90b01))))) (q (q (q (q (w 0x351435b802b1346 0x13fc2888d3d0556 0x38400180890776 0x1c06384a10aca) (w 0x165c1d78d3b000a 0x1c2d5872f002e 0x6c1cf40178c56 0xb9c57a4017802e)) (q (w 0x10540718f730c56 0x1cbc00b80c70c42 0x1a4a00dc0070096 0x1c1c204845702fe) (w 0x35e40308159079e 0x1cbc173816304ce 0x165c315802d8096 0x319a00dc0070036))) (q (q (w 0x1c00d872f018e 0x129c0a680288037 0xc648f8159028a 0x1ccc716806f0f96) (w 0x1884002867d064e 0xc201cc72f0d6a 0x38b44f387bd00de 0x106310872f000a)) (q (w 0x2d1c3bb83730771 0x5dc48a82151226 0xc454f40478556 0x1884397800500de) (w 0x11c1b381388063 0x1041958031122a 0x1adc01c882f10ea 0x141558bbf0d6a)))) (q (q (q (w 0x1c5c00982848093 0x49c1a689251f66 0x3ec417587370b5a 0x3dca027c2ab072e) (w 0x24c40e488bb0972 0x15c6b3808b156a 0x21cc28783bd01ae 0x1e64027810f1ea6)) (q (w 0x21e401882150eee 0x3cc07a882f10ea 0x3bc2fa8bbf0d6a 0x6c00b80c70092) (w 0xaac00386210b8a 0x1469e872f1a76 0x78c06240499a22 0xf7410b85bb0646))) (q (q (w 0x3ecc09287250ef6 0x27bc0b9830d14a6 0x1cdc39d89130e4e 0x19f41938d19108a) (w 0x14155872f01ea 0x146c13e404f8be6 0x16e40f38abd06c6 0x1447d982370b52)) (q (w 0x1ec44f78173061a 0x1cdc39d8913124a 0x16dc03840538be6 0x14f402380730102) (w 0xca41b2887303ce 0xe5c1ca805d0656 0x14155872f00a6 0x11e43a882f0be6))))))) (q (q (q (q (q (q (w 0xd8c23b85430b8d 0x1d6419b807702e2 0xb0c21489fb063a 0x16dc2d485ad0b72) (w 0x1445298fb3047e 0x26243d887a713de 0x1cdc39c873b124a 0x3cc2f982ab072e)) (q (w 0x16a47d9405381e2 0x24943c0878f0b96 0xca418e80510e36 0x3cc07880530656) (w 0x20bc43a8879008e 0x1ad435b85f3009e 0x1c222880f177e 0x34ec0248d11000a))) (q (q (w 0x6c00b8d3d0c56 0x1260fb8af8808f 0x3f42ab81f7194d 0x35a2027c72f018e) (w 0x58c04b802705c2 0xe439a8061053e 0x19f430e80c71f2e 0x1f3c2448ea305ee)) (q (w 0x1ad407a83271c5a 0x122013c72f000a 0x9c2cb80fd0aae 0xc9c71687cf1d46) (w 0x31c002867d01ea 0x9e39786b50c3a 0x1e7429e86630265 0xd8c5a388730992)))) (q (q (q (w 0xe4c01f82a50042 0x20bc31480050082 0x1e9c2e2872f10ea 0x244c3b687370dfe) (w 0x53201cc03102ee 0xa625380290a16 0x1b411c85991af1 0xc941198e4b02b2)) (q (w 0x31c00280390752 0x1cbc01480210062 0x14f41b286b08073 0xa1443980130182) (w 0x1fdc38b892500ae 0x49c08d834d0e6e 0x1ebc41782eb072e 0x52009c8750336))) (q (q (w 0x25cc01b81c9016a 0x3d4c439850f00ae 0xe40798013021e 0x94010819b0eee) (w 0x72c00285c50062 0x1adc35a8bbf0052 0x5c00d802710ea 0x1cbc00380471a7a)) (q (w 0x1874751804e8027 0x861dc8872802b 0xcac5a3873700ba 0x1d6c7168bc11226) (w 0x961548875105e 0xb0c3fb80570041 0x21d441781270236 0xbf4195831c8043))))) (q (q (q (q (w 0x8431682eb12ae 0x1ddc01280f301e2 0x1f3c54f82970552 0x21ec0a88427002a) (w 0x20bc43a80130b2e 0x2efc35a86b7004e 0x11c00d8017000a 0x1cbc00380291a7a)) (q (w 0xe7a009c62b1a22 0x1a009c0130066 0x45200ac72f0b46 0x1d402580179fda) (w 0x2b9400b401b800a 0x35140158ad5022e 0x2241dd86b709fe 0x1294001801b001a))) (q (q (w 0x142508565020e 0x1cbc0638c670b2e 0x52c7f7862a801b 0x1cbc00280750096) (w 0x5e0038013002a 0x3c29e800904f9 0x345df862b1a8a 0x5c35b8015101e)) (q (w 0x4c6338d3b0556 0x34f439780c7000e 0x14e413e4009800a 0x240218b050956) (w 0x1cec4f7878708be 0x18ac002867d1a32 0x1ad469e800d177e 0x31c0098c671a76)))) (q (q (q (w 0x1cbc0038015101e 0x34c63f827c8013 0x2efc6a2801d0a7a 0x1adc00a880f001a) (w 0x319c69d82ab002e 0x1cbc06380070026 0x3e00480051a7a 0x1fdc39c85390165)) (q (w 0x15c06b805d160a 0x155c1558009001e 0x18ac5df8d3b101e 0x165c6338d3d001a) (w 0x1c0638005002a 0x1e0e180130e5e 0x2304473808501d5 0x1cbc0638005104a))) (q (q (w 0x1401a80a28013 0x360438007005e 0x37d437785dd02c5 0x1c0c31e82911af2) (w 0x22007c72f05ce 0xb9c2ad8d3b0cfa 0x19540a640098e5e 0x351429e86f68027)) (q (w 0x146a08bbf0d6e 0x1cbc2ad8d3b001a 0x2635a8d110012 0xab405b88f30749) (w 0x64c1da87f7053e 0x7c43988711b82 0x20446e5886d10f2 0x156c69d80050012)))))) (q (q (q (q (q (w 0x26315872f000e 0xa1c1d480951285 0x5e41d8818802b 0x21b443c877d0f79) (w 0x1a442da8017002a 0x3a405e81d10466 0x2342c68d391d7e 0x4c008803d104e)) (q (w 0x15d4002850f001e 0x34ec06380090d92 0x18ac39780070ab6 0xe8416981ac8013) (w 0x35e404d8685027e 0x18c173826701c2 0x58c06386c902aa 0x1f3c05f8804801f))) (q (q (w 0x351433e87dd1dce 0x340078bbf0d6e 0x1cbc06386c90146 0x203c00280850b2e) (w 0x4631580070012 0x1b24051800f0031 0x1439780c7000e 0x44007c62b0b2e)) (q (w 0x1fda008cd410012 0x1f7477387cf017e 0x4c0d288708027 0x4c00788728027) (w 0x372c436888110f6 0x1b24051800d0022 0x1439780c7000e 0xeea004cd110012)))) (q (q (q (w 0x159421e8003039a 0x32432f8647005a 0x18842cb81630c3a 0x1cbc0038169005e) (w 0x19c40240038012 0x3d45bc811d022e 0x13fc330860c801b 0x342528d7907e6)) (q (w 0x2364061853d0f9e 0x58c01685f3104a 0x1ad469d8d450cfa 0x14407862b177e) (w 0x165c0638c670006 0x1c004872f0b46 0x201443288d8801b 0x58c0168d79104a))) (q (q (w 0x2efc35a80df0cfa 0xc00681350c56 0x2439785a30b2e 0x21fc438400d800e) (w 0x58c016850f1af2 0x15c3fb88110e5e 0x46c03387f6801f 0x29c5e44011822e)) (q (w 0x147a009c53d02e6 0xb6c256846d07f6 0x12b200ac75f0a0a 0x543068ad5099a) (w 0x5d403e82c30ebe 0x4c07780f102a6 0x30c29e87cf0022 0x21d4417872f000a))))) (q (q (q (q (w 0x46647862b0be6 0x71c3828e3b0f79 0x1fdc6b387690236 0x21cc02b800f01be) (w 0xa401688710022 0x220443d887d0c56 0x165c00688110fb6 0x31c0028c670b46)) (q (w 0xc00480070e5e 0x2603d80ae8007 0x1ec0c281bb0f95 0x230448089d500de) (w 0x13442d87ca801b 0x201448287350a8e 0x4179400f9182 0xda435740118122))) (q (q (w 0x29bc54d83490cc2 0x1e9c27f85050a0e 0x1aba009c2130ede 0x35d41aa822917c2) (w 0x11200ac33102ba 0x540dd87cf00f6 0x4c00683f907fe 0x14074816715f2)) (q (w 0x211447784670ab6 0x31c0a3867d100a 0x1dbc3d387770de2 0x1cbc0488d411b02) (w 0xf0403d844a801b 0x1fc08184fd0f9e 0x2b42908735094a 0x1f3a009c11700f2)))) (q (q (q (w 0xc8400a80090376 0x3a40b3800d15f2 0x1d444c487a70026 0x1adc6c0876d0ede) (w 0x2efc35a867d1a8a 0x469d89f11a82 0xc0a380050046 0x31c003855b0122)) (q (w 0x1602000c62b0e5e 0x155c06484a101c2 0x1ac01d4009818e 0x2a006c72f00ea) (w 0x216c00787cf0376 0x350433e86b707fa 0x344f88163101e 0x51c2cb80090aae))) (q (q (w 0x1c36480a30006 0x4002872f018e 0x1fc42d87ce8017 0x19f435b873507fa) (w 0x203c00580791a82 0x344f88163000a 0x42cb80090aae 0x1c0638003028e)) (q (w 0x72005cd450e5e 0x14041867d1eb2 0x30c03f87ce801f 0x2efc33e86b70e6a) (w 0x14407800f00f2 0x1cbc69d859702c6 0x340058c671a8a 0xc0a385570012)))))))) (q (q (q (w 0x165c003872f018e 0x18aa000c62b0002 0x2e39780070022 0x155c7ea80d70449) (w 0x1cbc063850f04ea 0x2c2cb862b037e 0x60018001000e 0x5041f1816b194d)) (q (w 0x1404787cf0376 0x36043bb872110f2 0x156c43e809110da 0x1fdc00f88710a7e) (w 0x439780c7028e 0x329a005c0070006 0x360dd814107c6 0x34ec633811110d9))) (q (q (w 0x220400687bd0186 0x14fc00280fd0012 0x1fdc439801f10e2 0x165c39780c7028e) (w 0x21cc001800b101e 0x163158001000e 0x9d4179828d1fa9 0x7c0df872f0a1e)) (q (w 0xc002872f0002 0xe1862b000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h59 h76 h91 h95 h97 h111 h115 h124 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546959 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3952,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z924,Z1872,Z2779⟩,⟨⟨Z317,(R Z4049 u91 91),Z317,Z317⟩,Z1132,Z2043,(R u124 Z3111 124)⟩,⟨⟨Z551,(R Z4154 u115 115),Z551,Z551⟩,(R u18 Z1306 18),Z2224,Z3464⟩,⟨Z761,Z1541,(R Z2461 u64 64),Z3803⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3973,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),(R Z1901 u97 97),(R u127 Z2846 127)⟩,⟨⟨Z344,Z4071,Z344,Z344⟩,Z1184,Z2062,(R u127 Z3164 127)⟩,⟨Z626,(R u59 Z1361 59),(R (R Z2299 u47 47) u61 61),Z3543⟩,⟨Z788,(R (R Z1654 u95 95) u128 128),(R u98 (R u82 Z2577 82) 98),Z3866⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4000,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1043,(R u98 Z1950 98),(R Z2907 u128 128)⟩,⟨⟨Z405,(R Z4108 u115 115),Z405,Z405⟩,Z1214,(R Z2111 u97 97),(R Z3226 u128 128)⟩,⟨Z657,Z1478,Z2339,Z3620⟩,⟨Z817,Z1746,(R u124 Z2693 124),Z3903⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4028 u115 115),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1083 18),Z2013,Z2965⟩,⟨⟨Z460,Z4132,Z460,Z460⟩,Z1236,(R u98 Z2161 98),Z3341⟩,⟨Z713,Z1510,Z2370,Z3733⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1814 34),Z2742,(R Z3928 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3957,(R u65 Z28 65),(R u65 Z28 65)⟩,Z941,Z1880,Z2787⟩,⟨⟨Z328,Z4056,Z328,Z328⟩,(R (R Z1155 u31 31) u55 55),Z2047,(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4159,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,(R u82 Z1325 82),Z2250,Z3489⟩,⟨(R (R Z776 u95 95) u111 111),Z1552,Z2479,Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3977,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1009 82),(R u34 Z1906 34),Z2859⟩,⟨⟨Z349,Z4075,Z349,Z349⟩,Z1190,Z2076,Z3177⟩,⟨Z634,Z1406,Z2309,Z3582⟩,⟨Z792,(R u34 (R u1 Z1663 1) 34),(R u59 Z2596 59),Z3875⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4007,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1051,(R (R Z1982 u47 47) u55 55),Z2912⟩,⟨⟨(R u1 Z421 1),Z4115,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1218,Z2117,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨Z663,Z1493,Z2356,Z3644⟩,⟨(R Z824 u76 76),Z1770,(R (R Z2721 u55 55) u61 61),Z3911⟩⟩,⟨⟨⟨Z293,(R Z4035 u91 91),Z293,Z293⟩,(R u82 Z1103 82),Z2020,(R u124 Z2995 124)⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4136,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,Z1260,(R u59 Z2178 59),Z3392⟩,⟨Z721,Z1519,Z2376,Z3741⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z2749,(R Z3933 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3964 u91 91),Z88,Z88⟩,(R (R Z969 u91 91) u115 115),Z1887,Z2795⟩,⟨⟨Z333,Z4061,Z333,Z333⟩,Z1168,Z2054,(R (R u124 (R Z3122 u123 123) 124) u128 128)⟩,⟨Z579,(R u82 Z1332 82),(R u124 Z2257 124),Z3496⟩,⟨Z780,(R (R Z1628 u31 31) u64 64),(R (R Z2486 u111 111) u128 128),Z3827⟩⟩,⟨⟨⟨Z159,(R Z3984 u91 91),Z159,Z159⟩,Z1021,(R u98 Z1936 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z378,Z4085,Z378,Z378⟩,Z1197,Z2093,(R (R Z3201 u61 61) u64 64)⟩,⟨Z647,(R u124 Z1438 124),(R Z2324 u111 111),Z3595⟩,⟨Z796,(R u34 (R Z1729 u2 2) 34),(R u59 Z2609 59),Z3881⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4012,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1064,Z1997,Z2947⟩,⟨⟨(R u65 Z434 65),Z4123,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1225,(R u98 Z2145 98),Z3321⟩,⟨Z670,(R Z1497 u95 95),Z2361,Z3680⟩,⟨(R Z828 u76 76),(R (R Z1793 u97 97) u115 115),Z2727,Z3915⟩⟩,⟨⟨⟨Z302,(R Z4040 u91 91),Z302,Z302⟩,(R u82 Z1113 82),Z2028,(R u124 Z3004 124)⟩,⟨⟨Z513,(R Z4142 u115 115),Z513,Z513⟩,(R Z1282 u91 91),Z2205,Z3439⟩,⟨Z735,Z1530,Z2380,Z3761⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),Z2753,(R Z3939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3969,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z981 18),Z1894,Z2805⟩,⟨⟨Z340,Z4067,Z340,Z340⟩,(R Z1179 u95 95),Z2058,(R u127 Z3154 127)⟩,⟨Z621,(R u59 Z1351 59),Z2276,Z3536⟩,⟨Z784,(R Z1632 u64 64),(R (R Z2538 u97 97) u115 115),Z3832⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z3994,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1032,(R u98 Z1943 98),Z2898⟩,⟨⟨Z401,Z4104,Z401,Z401⟩,Z1210,Z2102,Z3222⟩,⟨Z652,(R (R Z1469 u31 31) u61 61),Z2329,Z3615⟩,⟨Z807,(R u98 Z1739 98),Z2654,Z3899⟩⟩,⟨⟨⟨Z247,Z4019,Z247,Z247⟩,Z1072,(R Z2008 u111 111),(R Z2960 u123 123)⟩,⟨⟨(R u65 Z449 65),(R Z4127 u115 115),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1229,(R u98 Z2154 98),Z3328⟩,⟨Z700,Z1502,Z2365,Z3696⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z2733,(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z309,(R (R Z4044 u91 91) u115 115),Z309,Z309⟩,(R u82 Z1120 82),Z2039,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z522,Z4146,Z522,Z522⟩,(R u18 Z1290 18),(R Z2220 u123 123),Z3456⟩,⟨(R (R Z750 u31 31) u47 47),Z1536,(R Z2457 u47 47),Z3794⟩,⟨(R u82 Z914 82),Z1854,Z2767,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3954,(R u65 Z24 65),(R u65 Z24 65)⟩,Z934,Z1874,Z2781⟩,⟨⟨Z318,Z4050,Z318,Z318⟩,(R (R Z1151 u31 31) u55 55),Z2044,(R u124 Z3112 124)⟩,⟨⟨Z556,(R Z4155 u115 115),Z556,Z556⟩,(R u82 Z1316 82),Z2228,Z3465⟩,⟨(R (R Z773 u95 95) u111 111),Z1542,Z2472,Z3806⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3974,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1000 82),(R Z1903 u97 97),(R u127 Z2847 127)⟩,⟨⟨Z345,Z4072,Z345,Z345⟩,Z1185,Z2063,(R u127 Z3165 127)⟩,⟨Z628,(R Z1362 u31 31),(R (R Z2300 u47 47) u61 61),Z3553⟩,⟨Z789,(R (R Z1655 u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3868⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4004,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1044,Z1955,(R Z2909 u128 128)⟩,⟨⟨Z406,Z4109,Z406,Z406⟩,Z1215,(R Z2112 u97 97),(R Z3227 u128 128)⟩,⟨Z658,Z1479,Z2341,Z3632⟩,⟨Z818,Z1752,(R Z2696 u115 115),Z3906⟩⟩,⟨⟨⟨Z275,Z4030,Z275,Z275⟩,(R u18 Z1087 18),Z2016,(R Z2989 u60 60)⟩,⟨⟨Z471,Z4133,Z471,Z471⟩,Z1247,Z2166,Z3373⟩,⟨Z718,Z1513,Z2371,Z3735⟩,⟨(R u18 Z891 18),Z1824,Z2746,(R Z3929 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3960,(R u65 Z29 65),(R u65 Z29 65)⟩,Z949,Z1881,Z2788⟩,⟨⟨Z330,Z4058,Z330,Z330⟩,Z1158,Z2051,(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z4161,(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,(R u82 Z1328 82),(R u124 Z2252 124),Z3491⟩,⟨Z777,Z1606,(R (R Z2482 u111 111) u128 128),Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3980,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1010 82),(R u34 Z1917 34),Z2875⟩,⟨⟨Z350,Z4078,Z350,Z350⟩,Z1191,Z2083,(R (R Z3198 u61 61) u64 64)⟩,⟨Z639,Z1411,Z2311,Z3589⟩,⟨Z793,(R u34 (R u1 Z1666 1) 34),(R u59 Z2602 59),Z3877⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4008,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1052,(R (R Z1983 u47 47) u55 55),Z2922⟩,⟨⟨(R u1 Z423 1),(R Z4118 u115 115),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1222,(R u34 Z2119 34),Z3317⟩,⟨Z664,(R Z1494 u95 95),Z2357,Z3651⟩,⟨(R Z825 u76 76),Z1777,(R (R Z2722 u55 55) u61 61),(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4036 u91 91),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1107 82),Z2021,Z2997⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4137,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1268,(R u59 Z2184 59),Z3397⟩,⟨Z722,Z1527,Z2377,Z3756⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),Z2750,(R (R Z3934 u76 76) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3965,(R u1 Z99 1),(R u1 Z99 1)⟩,Z970,Z1888,Z2801⟩,⟨⟨Z334,Z4062,Z334,Z334⟩,(R Z1176 u95 95),Z2055,(R u127 Z3151 127)⟩,⟨Z588,Z1337,(R u124 Z2261 124),Z3498⟩,⟨Z781,(R (R Z1629 u31 31) u64 64),(R Z2487 u128 128),Z3829⟩⟩,⟨⟨⟨Z173,Z3986,Z173,Z173⟩,Z1023,(R u98 Z1937 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z383,(R Z4091 u115 115),Z383,Z383⟩,Z1199,Z2094,(R Z3202 u61 61)⟩,⟨Z648,(R (R Z1441 u76 76) u91 91),(R Z2325 u111 111),Z3596⟩,⟨Z797,(R u98 Z1735 98),(R u59 Z2614 59),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4015,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1069,Z2000,Z2948⟩,⟨⟨(R u65 Z443 65),Z4124,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1226,(R u98 Z2148 98),Z3323⟩,⟨Z671,(R Z1499 u95 95),Z2362,Z3682⟩,⟨(R Z829 u76 76),(R (R Z1795 u97 97) u115 115),Z2729,Z3917⟩⟩,⟨⟨⟨Z305,(R Z4041 u91 91),Z305,Z305⟩,(R u82 Z1114 82),Z2029,Z3016⟩,⟨⟨Z517,Z4143,Z517,Z517⟩,(R Z1285 u91 91),Z2211,Z3445⟩,⟨(R (R Z747 u31 31) u47 47),Z1533,Z2381,Z3762⟩,⟨(R u82 Z909 82),(R u98 Z1840 98),Z2755,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3970,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z983 18),Z1898,(R u127 Z2834 127)⟩,⟨⟨Z341,Z4068,Z341,Z341⟩,(R Z1180 u95 95),Z2059,(R u127 Z3161 127)⟩,⟨Z622,Z1355,Z2285,Z3538⟩,⟨Z785,Z1644,(R u34 (R u18 Z2557 18) 34),Z3848⟩⟩,⟨⟨⟨Z194,Z3997,Z194,Z194⟩,Z1037,(R u98 Z1944 98),Z2901⟩,⟨⟨Z402,Z4105,Z402,Z402⟩,Z1211,Z2103,Z3223⟩,⟨Z653,(R (R Z1470 u31 31) u61 61),Z2331,Z3617⟩,⟨Z811,(R u98 Z1740 98),(R Z2671 u60 60),Z3900⟩⟩,⟨⟨⟨Z249,Z4022,Z249,Z249⟩,Z1074,(R Z2009 u111 111),(R Z2961 u123 123)⟩,⟨⟨(R u65 Z450 65),Z4128,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1231,(R u98 Z2157 98),Z3335⟩,⟨Z701,Z1503,Z2367,Z3697⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),Z2735,(R (R Z3923 u76 76) u91 91)⟩⟩,⟨⟨⟨Z310,(R Z4045 u91 91),Z310,Z310⟩,(R u82 Z1121 82),Z2040,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z525,Z4148,Z525,Z525⟩,(R u18 Z1297 18),(R (R Z2221 u111 111) u123 123),Z3458⟩,⟨Z751,Z1538,(R (R Z2458 u47 47) u64 64),Z3799⟩,⟨(R u82 (R Z916 u66 66) 82),Z1860,Z2768,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3955 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,Z1875,Z2782⟩,⟨⟨Z320,Z4053,Z320,Z320⟩,(R (R Z1153 u31 31) u55 55),Z2045,(R u124 Z3113 124)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4157 u115 115),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,(R u82 Z1319 82),Z2236,Z3467⟩,⟨(R (R Z774 u95 95) u111 111),Z1548,Z2474,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3975 u115 115),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1007 82),(R Z1904 u97 97),(R u127 Z2852 127)⟩,⟨⟨Z346,(R Z4073 u115 115),Z346,Z346⟩,Z1187,Z2064,(R u127 Z3166 127)⟩,⟨Z631,Z1394,(R (R Z2302 u47 47) u61 61),Z3560⟩,⟨Z790,(R (R Z1656 u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3873⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4005 u115 115),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1046,Z1958,(R Z2910 u128 128)⟩,⟨⟨(R u1 Z417 1),Z4110,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1216,(R Z2114 u97 97),(R Z3229 u128 128)⟩,⟨Z659,Z1481,Z2343,Z3639⟩,⟨Z819,Z1763,Z2700,Z3908⟩⟩,⟨⟨⟨Z277,Z4033,Z277,Z277⟩,(R u18 Z1089 18),Z2017,(R u124 Z2992 124)⟩,⟨⟨Z472,Z4134,Z472,Z472⟩,Z1248,Z2170,Z3380⟩,⟨Z719,Z1515,Z2374,Z3738⟩,⟨(R u18 Z894 18),(R u98 Z1826 98),Z2747,(R Z3930 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3961,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z965 u91 91) u115 115),Z1882,Z2793⟩,⟨⟨Z331,(R Z4059 u115 115),Z331,Z331⟩,Z1159,Z2052,(R (R u124 (R Z3120 u123 123) 124) u128 128)⟩,⟨⟨Z568,Z4164,Z568,Z568⟩,(R u82 Z1329 82),Z2254,Z3493⟩,⟨Z778,Z1620,(R (R Z2484 u111 111) u128 128),Z3823⟩⟩,⟨⟨⟨Z139,Z3982,Z139,Z139⟩,(R u82 Z1011 82),(R u34 Z1922 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z369,Z4079,Z369,Z369⟩,Z1192,Z2088,(R (R Z3199 u61 61) u64 64)⟩,⟨Z645,(R Z1418 u60 60),Z2320,Z3591⟩,⟨Z794,(R u34 (R u1 Z1668 1) 34),(R u59 Z2603 59),Z3878⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4009,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1058,(R (R Z1984 u47 47) u55 55),Z2944⟩,⟨⟨(R u1 Z424 1),Z4120,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1223,(R u34 Z2125 34),Z3318⟩,⟨Z666,(R Z1495 u95 95),Z2358,Z3652⟩,⟨(R Z826 u76 76),Z1781,(R (R Z2724 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4038 u91 91),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1108 82),Z2025,Z2998⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4140,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,Z1271,Z2198,Z3399⟩,⟨Z723,Z1528,Z2378,Z3758⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),Z2751,(R Z3935 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3966,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z972 18),Z1892,Z2802⟩,⟨⟨Z335,Z4064,Z335,Z335⟩,(R Z1177 u95 95),Z2056,(R u127 Z3152 127)⟩,⟨Z590,(R u59 Z1345 59),(R u124 Z2266 124),Z3521⟩,⟨Z782,(R (R Z1630 u31 31) u64 64),Z2488,Z3830⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3987,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1025,(R u98 Z1938 98),Z2889⟩,⟨⟨Z387,Z4093,Z387,Z387⟩,Z1200,Z2096,Z3210⟩,⟨Z650,Z1447,(R Z2326 u111 111),Z3613⟩,⟨Z805,(R u98 Z1736 98),Z2647,Z3896⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4016,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1070,(R Z2005 u111 111),Z2958⟩,⟨⟨(R u65 Z446 65),Z4125,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1227,(R u98 Z2151 98),Z3325⟩,⟨Z694,Z1500,Z2363,Z3684⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1796 u97 97) u115 115),Z2730,(R Z3918 u76 76)⟩⟩,⟨⟨⟨Z307,(R Z4042 u91 91),Z307,Z307⟩,(R u82 Z1115 82),Z2031,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z518,Z4144,Z518,Z518⟩,(R Z1287 u91 91),(R (R Z2217 u111 111) u123 123),Z3451⟩,⟨(R (R Z748 u31 31) u47 47),Z1534,Z2435,Z3763⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),Z2761,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3971,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z985 18),(R Z1899 u97 97),(R u127 Z2840 127)⟩,⟨⟨Z342,Z4069,Z342,Z342⟩,(R Z1181 u95 95),Z2060,(R u127 Z3162 127)⟩,⟨Z624,(R u59 Z1356 59),(R (R Z2297 u47 47) u61 61),Z3540⟩,⟨Z786,Z1646,(R u34 (R u18 Z2560 18) 34),Z3849⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3998,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1038,(R u98 Z1948 98),Z2904⟩,⟨⟨Z403,Z4106,Z403,Z403⟩,Z1212,Z2106,(R Z3224 u128 128)⟩,⟨Z654,(R (R Z1471 u31 31) u61 61),Z2332,Z3618⟩,⟨Z812,(R u98 Z1742 98),(R u124 Z2690 124),(R Z3901 u91 91)⟩⟩,⟨⟨⟨Z261,Z4025,Z261,Z261⟩,(R u18 Z1077 18),(R Z2010 u111 111),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z452 65),Z4129,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1234,(R u98 Z2158 98),Z3337⟩,⟨Z709,Z1504,Z2368,Z3703⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),Z2738,(R Z3924 u76 76)⟩⟩,⟨⟨⟨Z314,(R Z4046 u91 91),Z314,Z314⟩,Z1126,Z2041,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z531,Z4152,Z531,Z531⟩,(R u18 Z1299 18),(R (R Z2222 u111 111) u123 123),Z3460⟩,⟨Z752,Z1539,(R (R Z2459 u47 47) u64 64),Z3800⟩,⟨Z917,Z1866,Z2776,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3956,(R u65 Z26 65),(R u65 Z26 65)⟩,Z936,Z1877,Z2783⟩,⟨⟨Z323,Z4055,Z323,Z323⟩,(R (R Z1154 u31 31) u55 55),Z2046,(R u124 Z3117 124)⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z4158,(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,(R u82 Z1323 82),Z2241,Z3488⟩,⟨(R (R Z775 u95 95) u111 111),Z1551,Z2476,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3976,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1008 82),Z1905,(R Z2855 u115 115)⟩,⟨⟨Z348,Z4074,Z348,Z348⟩,Z1188,Z2070,Z3175⟩,⟨Z633,Z1400,Z2307,Z3572⟩,⟨Z791,(R (R Z1657 u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3874⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4006 u115 115),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1048,(R (R Z1979 u47 47) u55 55),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z420 1),Z4113,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1217,(R Z2115 u97 97),(R u127 Z3254 127)⟩,⟨Z660,Z1490,Z2345,Z3641⟩,⟨Z823,Z1765,Z2710,Z3909⟩⟩,⟨⟨⟨Z288,(R Z4034 u91 91),Z288,Z288⟩,(R u18 Z1094 18),Z2019,(R u124 Z2994 124)⟩,⟨⟨Z492,(R Z4135 u115 115),Z492,Z492⟩,Z1259,(R u59 Z2173 59),Z3385⟩,⟨Z720,Z1516,Z2375,Z3739⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2748,(R Z3931 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3962,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z967 u91 91) u115 115),Z1886,Z2794⟩,⟨⟨Z332,Z4060,Z332,Z332⟩,Z1167,Z2053,(R u124 (R Z3121 u123 123) 124)⟩,⟨Z575,(R u82 Z1331 82),(R u124 Z2255 124),Z3495⟩,⟨Z779,(R Z1627 u31 31),(R (R Z2485 u111 111) u128 128),Z3826⟩⟩,⟨⟨⟨Z146,(R Z3983 u91 91),Z146,Z146⟩,(R u82 Z1012 82),(R u98 Z1932 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z377,Z4083,Z377,Z377⟩,Z1196,Z2091,(R (R Z3200 u61 61) u64 64)⟩,⟨Z646,(R u124 Z1433 124),(R Z2323 u111 111),Z3594⟩,⟨Z795,(R u34 Z1720 34),(R u59 Z2608 59),Z3879⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4010,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1063,Z1994,Z2946⟩,⟨⟨(R u1 Z426 1),Z4121,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1224,(R u34 Z2131 34),Z3319⟩,⟨Z669,(R Z1496 u95 95),Z2359,Z3661⟩,⟨Z827,Z1790,(R (R Z2726 u55 55) u61 61),Z3914⟩⟩,⟨⟨⟨Z300,(R Z4039 u91 91),Z300,Z300⟩,(R u82 Z1109 82),Z2026,(R u124 Z3003 124)⟩,⟨⟨Z512,(R Z4141 u115 115),Z512,Z512⟩,Z1280,Z2200,Z3424⟩,⟨Z724,Z1529,Z2379,Z3759⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2752,(R Z3936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3967,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z974 18),Z1893,Z2804⟩,⟨⟨Z336,Z4065,Z336,Z336⟩,Z1178,Z2057,(R u127 Z3153 127)⟩,⟨Z618,(R u59 Z1350 59),(R Z2271 u76 76),Z3524⟩,⟨Z783,(R (R Z1631 u31 31) u64 64),(R (R Z2537 u97 97) u115 115),Z3831⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3988,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1027,(R u98 Z1942 98),Z2892⟩,⟨⟨Z388,Z4103,Z388,Z388⟩,Z1202,Z2100,Z3221⟩,⟨Z651,Z1455,(R Z2328 u111 111),Z3614⟩,⟨Z806,(R u98 Z1737 98),Z2653,Z3897⟩⟩,⟨⟨⟨Z244,(R Z4017 u91 91),Z244,Z244⟩,Z1071,(R Z2006 u111 111),(R Z2959 u123 123)⟩,⟨⟨(R u65 Z447 65),Z4126,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1228,(R u98 Z2152 98),Z3327⟩,⟨Z695,Z1501,Z2364,Z3686⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,Z2732,(R Z3919 u76 76)⟩⟩,⟨⟨⟨Z308,(R Z4043 u91 91),Z308,Z308⟩,(R u82 Z1119 82),Z2033,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z519,Z4145,Z519,Z519⟩,Z1288,(R (R Z2219 u111 111) u123 123),Z3452⟩,⟨(R (R Z749 u31 31) u47 47),Z1535,(R (R Z2456 u47 47) u64 64),Z3764⟩,⟨(R u82 Z912 82),Z1852,Z2762,(R Z3944 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3972,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z997 82),(R Z1900 u97 97),(R u127 Z2841 127)⟩,⟨⟨Z343,Z4070,Z343,Z343⟩,Z1182,Z2061,(R u127 Z3163 127)⟩,⟨Z625,(R u59 Z1357 59),(R Z2298 u47 47),Z3542⟩,⟨Z787,Z1649,(R u34 (R u18 Z2561 18) 34),Z3854⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3999,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1039,(R u98 Z1949 98),(R Z2906 u128 128)⟩,⟨⟨Z404,Z4107,Z404,Z404⟩,Z1213,Z2109,(R Z3225 u128 128)⟩,⟨Z656,(R (R Z1473 u31 31) u61 61),Z2333,Z3619⟩,⟨Z813,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u124 Z2691 124),Z3902⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4027,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1081 18),Z2011,(R Z2964 u123 123)⟩,⟨⟨Z455,Z4130,Z455,Z455⟩,Z1235,(R u98 Z2160 98),Z3339⟩,⟨Z711,Z1507,Z2369,Z3706⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),Z2739,(R Z3925 u76 76)⟩⟩,⟨⟨⟨Z315,(R Z4047 u91 91),Z315,Z315⟩,Z1129,Z2042,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z536,(R Z4153 u115 115),Z536,Z536⟩,(R u18 Z1303 18),Z2223,Z3462⟩,⟨Z755,Z1540,(R (R Z2460 u47 47) u64 64),Z3801⟩,⟨Z922,Z1867,Z2778,Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
