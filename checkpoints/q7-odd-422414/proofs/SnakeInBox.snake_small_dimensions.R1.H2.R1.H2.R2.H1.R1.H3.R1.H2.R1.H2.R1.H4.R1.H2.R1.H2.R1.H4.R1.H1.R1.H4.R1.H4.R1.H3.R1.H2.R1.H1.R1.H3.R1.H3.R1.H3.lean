import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 62125695688721) (lf 119311441748167) (lf 3342661)) (node (lf 30238650343447) (lf 66524816023605) (lf 6376087639) (lf 100066027552796)) (node (lf 18144022421519) (lf 125358554317000) (lf 129758144512202) (lf 133053121708086)) (node (lf 3288670217) (lf 4058707078566841499662) (lf 7986667575) (lf 16242221170))) (node (node (lf 1400973) (lf 133603213615283) (lf 8120901717) (lf 3244397)) (node (lf 117659959230615) (lf 103916399648923) (lf 106994141370980030466244642) (lf 10603724830)) (node (lf 35736342749201) (lf 7047028807) (lf 7449960551) (lf 14362001472)) (node (lf 58827831894059) (lf 7583965257) (lf 8255266875) (lf 58827831894059))) (node (node (lf 43432789811215) (lf 16443154611) (lf 4501428942933745877066) (lf 102264245534736)) (node (lf 1269787) (lf 103916399665309) (lf 57731273252903) (lf 13825064995)) (node (lf 88521290514576) (lf 1663051) (lf 1990771) (lf 983107)) (node (lf 4094042157) (lf 133605361377491) (lf 974959) (lf 4094042157))) (node (node (lf 114910844559497) (lf 101717107859607) (lf 51133398229021) (lf 100065759117336)) (node (lf 1286173) (lf 4228243487) (lf 66528037642313) (lf 126455514972206)) (node (lf 56628003266567) (lf 6241755211) (lf 66528306159701) (lf 133055269191766)) (node (lf 4058562945784431853606) (lf 14295916693) (lf 3260709) (lf 4058562945784431853606)))) (node (node (node (lf 1543626759) (lf 62126769446929) (lf 118761685926086) (lf 3162443)) (node (lf 47830836371475) (lf 101717107875993) (lf 6376054815) (lf 113260167282716)) (node (lf 720663361889681550) (lf 56630687948871) (lf 129207784521898) (lf 113262180548666)) (node (lf 12416524455) (lf 114363102478534) (lf 66528440164409) (lf 15435956326))) (node (node (lf 1663119) (lf 133053390684339) (lf 8120901657) (lf 3342709)) (node (lf 3246879176145877778440) (lf 103366643826858) (lf 133056612303075) (lf 119857371365406)) (node (lf 2214830105) (lf 7047159881) (lf 7449927727) (lf 15435874368)) (node (lf 129204361732267) (lf 114912791199944) (lf 2007261) (lf 129204361732267))) (node (node (lf 11745239183) (lf 12685058197) (lf 4501428942383386017818) (lf 117657408552976)) (node (lf 50031738740763) (lf 12685107357) (lf 4353927053985891008550) (lf 15704342563)) (node (lf 417827) (lf 12175328519691929477186) (lf 4501537042520553046098) (lf 15369617486)) (node (lf 7315365933) (lf 133055538446547) (lf 909375) (lf 7315365933))) (node (node (lf 7674638247921714299016) (lf 828762948696850582) (lf 14832853205) (lf 113259898847256)) (node (lf 121506840682651) (lf 292768064666468384) (lf 128108608430249) (lf 11677925422)) (node (lf 127005338443943) (lf 7315628109) (lf 16443662549) (lf 126458467762266)) (node (lf 97318524477583) (lf 16443482325) (lf 3211559) (lf 97318524477583)))) (node (node (node (lf 4764917767) (lf 97318323159184) (lf 1777753) (lf 3318163)) (node (lf 47832447049751) (lf 1531963) (lf 51683221241936) (lf 126454307012636)) (node (lf 87971601760398) (lf 127007486189767) (lf 13429720636300764741676) (lf 15369453626)) (node (lf 11879653513) (lf 113813011087502) (lf 545000433883349048) (lf 133056611369066))) (node (node (lf 909820593553129612) (lf 3825639445) (lf 119311374647496) (lf 3187075)) (node (lf 101715631349897) (lf 102816283967642) (lf 958565) (lf 128653464518686)) (node (lf 2214797329) (lf 13490512009) (lf 62129856913457) (lf 983104)) (node (lf 12550791339) (lf 1728595) (lf 1810621) (lf 12550791339))) (node (node (lf 113811198713999) (lf 65424767508519) (lf 990912328639266970) (lf 128652524994576)) (node (lf 12550643867) (lf 4362592311) (lf 127558852821190) (lf 102266258800686)) (node (lf 1482921) (lf 129207314784459) (lf 134706483716275) (lf 133054732320846)) (node (lf 12685025453) (lf 6241853525) (lf 3187075) (lf 12685025453))) (node (node (lf 3422724115) (lf 35737953558581) (lf 14832853149) (lf 15369175064)) (node (lf 121508719730837) (lf 680003) (lf 67627280851019) (lf 113261912113206)) (node (lf 126455515512999) (lf 14832771277) (lf 8121147495) (lf 14630715482)) (node (lf 96768768655502) (lf 65426915254355) (lf 3277107) (lf 96768768655502)))) (node (node (node (lf 109962438246537) (lf 92487031301390908245950482) (lf 8120901719) (lf 3211625)) (node (lf 118209782161559) (lf 4501284810151336230938) (lf 1859683) (lf 10469965852)) (node (lf 35736342749213) (lf 126457663258823) (lf 7584211051) (lf 133053390143546)) (node (lf 15637749897) (lf 7583965263) (lf 8255332459) (lf 16241328242))) (node (node (lf 95118293082253) (lf 7852171285) (lf 51133398278219) (lf 85771570872336)) (node (lf 7969822190145161576596) (lf 35738222026781) (lf 2007269) (lf 11677319203)) (node (lf 88521357631633) (lf 15638143177) (lf 508967238281003088) (lf 15435874371)) (node (lf 1053944579064430763) (lf 63227757748243) (lf 1007735) (lf 1053944579064430763))) (node (node (lf 113811198828687) (lf 4353710855362368028694) (lf 1810525) (lf 85772107743256)) (node (lf 14698143899) (lf 4228341807) (lf 1908841) (lf 117659421818926)) (node (lf 1876149) (lf 14698537163) (lf 134156727894194) (lf 15369683030)) (node (lf 1433647) (lf 7852433429) (lf 3178773) (lf 1433647))) (node (node (lf 117108525703317) (lf 66524816023607) (lf 778331) (lf 133051108442136)) (node (lf 8117414157133615939724) (lf 1745097) (lf 4501501009324950503466) (lf 15369420854)) (node (lf 3288670247) (lf 1695823) (lf 7986896983) (lf 15705350250)) (node (lf 62125695688749) (lf 3468384250458863616022) (lf 3195205) (lf 62125695688749))))) (node (node (node (node (lf 286727) (lf 62126769446957) (lf 119311441748119) (lf 3162439)) (node (lf 47830836387863) (lf 66524816023593) (lf 6376087631) (lf 102265050841116)) (node (lf 88521357615255) (lf 1630279) (lf 129758144512170) (lf 12214796342)) (node (lf 7046832169) (lf 4058707078566841466894) (lf 113038991888536552793096246) (lf 983141))) (node (node (lf 1663117) (lf 133603213631667) (lf 5973385241) (lf 3244399)) (node (lf 117659959279767) (lf 103916399583387) (lf 133606435250403) (lf 10603749406)) (node (lf 2214846481) (lf 5973352521) (lf 7449960527) (lf 14630469696)) (node (lf 10994736881380184383522) (lf 7583965201) (lf 8255135803) (lf 10994736881380184383522))) (node (node (lf 43433863553039) (lf 12685090997) (lf 3468402267056396386330) (lf 9664200720)) (node (lf 32437673631771) (lf 12685107381) (lf 4353927054535982596166) (lf 14362001443)) (node (lf 88521156264080) (lf 50033081294923) (lf 67627817787443) (lf 117661569302606)) (node (lf 3288702989) (lf 119861130461395) (lf 974943) (lf 3288702989))) (node (node (lf 114910844690577) (lf 100617327796375) (lf 6241820701) (lf 102264782405656)) (node (lf 51131384569877) (lf 35738222010417) (lf 108807456308923179341512744) (lf 128654538260526)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 66528306159669) (lf 14362280022)) (node (lf 4058562945784431853582) (lf 14832836821) (lf 3309861) (lf 4058562945784431853582)))) (node (node (node (lf 2617368583) (lf 97318524526737) (lf 118761685926038) (lf 3342667)) (node (lf 47832446984211) (lf 833265998702641304) (lf 6375989279) (lf 117658213859356)) (node (lf 720663361889681550) (lf 98531217785703672605851654) (lf 1941613) (lf 117660227125306)) (node (lf 11342766217) (lf 936862535504150670) (lf 66528306077753) (lf 133056342933606))) (node (node (lf 1400987) (lf 4094074931) (lf 103972048106303450790821912) (lf 3252619)) (node (lf 84122774184073) (lf 103366643826842) (lf 827491) (lf 10604027934)) (node (lf 35736342732817) (lf 14027399367) (lf 7449731119) (lf 15704342592)) (node (lf 12550774955) (lf 114912791199888) (lf 2007229) (lf 12550774955))) (node (node (lf 13892722831) (lf 16443220149) (lf 121510733439179) (lf 119856431841296)) (node (lf 10671595675) (lf 12685058205) (lf 128108608643271) (lf 917539)) (node (lf 811043) (lf 120410416455883) (lf 4501537042520553046066) (lf 126457662455886)) (node (lf 11879686315) (lf 1744981) (lf 778303) (lf 11879686315))) (node (node (lf 7674638256168252850316) (lf 101167352037526) (lf 121510733455517) (lf 117657945423896)) (node (lf 103914386186389) (lf 292768064398032928) (lf 128108407095464) (lf 102266795671606)) (node (lf 127005875314855) (lf 14027432139) (lf 16443662517) (lf 128657491050586)) (node (lf 792729753094504590) (lf 14832803989) (lf 3162411) (lf 792729753094504590)))) (node (node (node (lf 92919001391241) (lf 1466419) (lf 5973401685) (lf 3162467)) (node (lf 47832446984199) (lf 67624059232307) (lf 51683221241888) (lf 128653330300956)) (node (lf 87421510402190) (lf 127008023060679) (lf 15906726093) (lf 126456320278586)) (node (lf 15637815465) (lf 1712209) (lf 545000433883217976) (lf 15704457322))) (node (node (lf 10537279629) (lf 7852204085) (lf 119311374549144) (lf 3219847)) (node (lf 119309428072601) (lf 1548349) (lf 1876195) (lf 10604118046)) (node (lf 4362346521) (lf 14564335817) (lf 62129856716849) (lf 13825065027)) (node (lf 129205167055019) (lf 63227757764691) (lf 16443482301) (lf 129205167055019))) (node (node (lf 11745353871) (lf 65424633258023) (lf 120960977617050) (lf 9664593936)) (node (lf 14698127515) (lf 4362592303) (lf 127558852821158) (lf 11677466670)) (node (lf 1876137) (lf 14698520779) (lf 134706483585203) (lf 13825409102)) (node (lf 11879686285) (lf 7852466261) (lf 3285391) (lf 11879686285))) (node (node (lf 5570453523) (lf 66524279136309) (lf 14832803997) (lf 126454038577176)) (node (lf 6936696433977169445004) (lf 811075) (lf 67627280850987) (lf 117659958689846)) (node (lf 126456052383911) (lf 15906513101) (lf 8121147479) (lf 15435874405)) (node (lf 96218677297294) (lf 65426915254343) (lf 3277117) (lf 96218677297294)))) (node (node (node (lf 109962438312073) (lf 92487031319405306755432466) (lf 5973401625) (lf 3228009)) (node (lf 118209782210711) (lf 4501284810151336165402) (lf 63229100089443) (lf 95668115193886)) (node (lf 2214846493) (lf 126458200129735) (lf 7584211047) (lf 12483231802)) (node (lf 1400875) (lf 5436465169) (lf 8255332443) (lf 1400875))) (node (node (lf 112710479126669) (lf 12416622771) (lf 67626206978131) (lf 86871082516496)) (node (lf 7969822186296669536392) (lf 35738221977629) (lf 1892455) (lf 12214255651)) (node (lf 88521357598865) (lf 14564270217) (lf 508967238281003056) (lf 15704342595)) (node (lf 3288703019) (lf 120410953392339) (lf 1007727) (lf 3288703019))) (node (node (lf 2951695242168969052172) (lf 4353710854812276670486) (lf 6241869909) (lf 86871619387416)) (node (lf 120409073901723) (lf 4228341791) (lf 66528037642343) (lf 119858445107246)) (node (lf 125356406571176) (lf 15772278987) (lf 134156727763122) (lf 126458199326806)) (node (lf 61026184060971) (lf 14564368595) (lf 3178789) (lf 61026184060971))) (node (node (lf 116560313385109) (lf 66524279136297) (lf 778327) (lf 10201530392)) (node (lf 8117414155484147122316) (lf 1876169) (lf 4501501008774590709802) (lf 126456051843126)) (node (lf 3825541159) (lf 61028331806795) (lf 7986896951) (lf 917605)) (node (lf 35737416622121) (lf 4353854988144777773078) (lf 3227973) (lf 35737416622121))))) (node (node (node (node (lf 1161964990027153414) (lf 35737416572945) (lf 119311441649815) (lf 3211591)) (node (lf 47832447000599) (lf 66524816023577) (lf 6376087583) (lf 10469507100)) (node (lf 88521357615247) (lf 47834058006599) (lf 1062978719843958954) (lf 12482773050)) (node (lf 7046897705) (lf 4058707078016750108686) (lf 66528440295513) (lf 1876088))) (node (node (lf 1269903) (lf 102266796671155) (lf 8120901705) (lf 3285391)) (node (lf 1253401) (lf 102816351084699) (lf 128658297356515) (lf 113260301500446)) (node (lf 4362346527) (lf 7047094345) (lf 7449960495) (lf 827456)) (node (lf 102816082665643) (lf 114912858316945) (lf 13946292525157864652858) (lf 102816082665643))) (node (node (lf 43433863667727) (lf 12416622741) (lf 4501428942933745877018) (lf 9664225296)) (node (lf 50029859676187) (lf 103916399599773) (lf 4353927054535982596134) (lf 14630469667)) (node (lf 319523) (lf 58829174317131) (lf 64329148424243) (lf 119860592590926)) (node (lf 7315267629) (lf 133055269994707) (lf 974911) (lf 7315267629))) (node (node (lf 6493974569610265067656) (lf 101167352135846) (lf 6241755165) (lf 10201071640)) (node (lf 3394471143134332141588) (lf 292768064666533936) (lf 108807751456828358694338600) (lf 11677859886)) (node (lf 88859811120682653817520134) (lf 7315529805) (lf 13724904574675183108148) (lf 14630559834)) (node (lf 4058562945784431820814) (lf 16443449557) (lf 3326245) (lf 4058562945784431820814)))) (node (node (node (lf 4764852231) (lf 97318524493969) (lf 118761685827734) (lf 3211609)) (node (lf 30238650327047) (lf 101717040857256) (lf 6241853521) (lf 119857237147676)) (node (lf 87971601793174) (lf 98531217821732469624815622) (lf 62129722712141) (lf 119859250413626)) (node (lf 15637749927) (lf 114363102478478) (lf 66527500640313) (lf 15436021862))) (node (node (lf 1663131) (lf 7852171315) (lf 119311441764505) (lf 3277175)) (node (lf 101715631349911) (lf 103366643761306) (lf 860261) (lf 15369224222)) (node (lf 2214830097) (lf 14564270279) (lf 110620845065368920025317422) (lf 917568)) (node (lf 129205167038635) (lf 114912791167120) (lf 1941725) (lf 129205167038635))) (node (node (lf 96217938927759) (lf 16443154581) (lf 121510733439131) (lf 15369109520)) (node (lf 102815008792731) (lf 12684992669) (lf 128108608643239) (lf 983075)) (node (lf 10773348927599370633250) (lf 129206509478091) (lf 4501537041969656250418) (lf 128656685744206)) (node (lf 12684992683) (lf 5973385299) (lf 549504033107984446) (lf 12684992683))) (node (node (lf 7674638256168252850312) (lf 100617260679318) (lf 14832853197) (lf 119856968712216)) (node (lf 121506572230805) (lf 581699) (lf 1925227) (lf 12214337590)) (node (lf 127005875364007) (lf 14832738507) (lf 1103514964915290292) (lf 14630649946)) (node (lf 96768768688294) (lf 9003002018649834406036) (lf 3244331) (lf 96768768688294)))) (node (node (node (lf 110511187435657) (lf 63225610018867) (lf 66526426882133) (lf 3228003)) (node (lf 100615985504407) (lf 67624059232299) (lf 51683221176352) (lf 10469900316)) (node (lf 1318945) (lf 127008023109831) (lf 15906726061) (lf 128655343566906)) (node (lf 12416524425) (lf 5436465229) (lf 545000433077911608) (lf 16241279088))) (node (node (lf 13758505101) (lf 4094074901) (lf 119311240331416) (lf 3244411)) (node (lf 6789122479188201341064) (lf 35738222026805) (lf 1908965) (lf 133051511095326)) (node (lf 4362346513) (lf 15638077641) (lf 62129722695761) (lf 14362001475)) (node (lf 15772016811) (lf 63228026216531) (lf 15906611389) (lf 15772016811))) (node (node (lf 13892837519) (lf 4353710855362368127014) (lf 120960977551514) (lf 133050571571216)) (node (lf 120409073885339) (lf 4362592287) (lf 127558852591782) (lf 11677491246)) (node (lf 1482925) (lf 15772262603) (lf 133605898215603) (lf 119861129461846)) (node (lf 15906250925) (lf 5973385237) (lf 3326211) (lf 15906250925))) (node (node (lf 10182981059645553156114) (lf 35737953558569) (lf 14832738461) (lf 128653061865496)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 4501501009324950700106) (lf 119858981978166)) (node (lf 126456052433063) (lf 15906611405) (lf 8121147447) (lf 15436914790)) (node (lf 1450033) (lf 48934106488855) (lf 3350935) (lf 1450033)))) (node (node (node (lf 1171597) (lf 102816619602099) (lf 66526426882121) (lf 3309929)) (node (lf 100066162573463) (lf 4501284809600976371738) (lf 106993846205060452603936802) (lf 100066161770526)) (node (lf 35736342749209) (lf 1646665) (lf 7584211023) (lf 548928)) (node (lf 32438747504683) (lf 62127843434513) (lf 8255332411) (lf 32438747504683))) (node (node (lf 1171471) (lf 12685058227) (lf 67626206978123) (lf 95667175669776)) (node (lf 7969822190145161576584) (lf 35738221912093) (lf 65427989127239) (lf 12482723875)) (node (lf 88521223381137) (lf 15638012041) (lf 508967238280806448) (lf 917571)) (node (lf 4094009387) (lf 133605092925651) (lf 1007711) (lf 4094009387))) (node (node (lf 97316510998665) (lf 101717107957927) (lf 6241869901) (lf 10200834072)) (node (lf 14698373275) (lf 4228309039) (lf 62129454243913) (lf 11677769774)) (node (lf 1368103) (lf 15772377291) (lf 133605831098546) (lf 128657222615126)) (node (lf 26941189316623) (lf 14832804051) (lf 3195173) (lf 26941189316623))) (node (node (lf 116560313417877) (lf 66524279136281) (lf 778319) (lf 86871887822876)) (node (lf 8117414157133615890572) (lf 1745101) (lf 130307900334283) (lf 128655075131446)) (node (lf 7046766631) (lf 4058707078566841499718) (lf 7986798679) (lf 1876080)) (node (lf 35737416622097) (lf 4353854988144777674774) (lf 3260741) (lf 35737416622097))))) (node (node (node (node (lf 2617319431) (lf 62126769446953) (lf 118211661586583) (lf 3293511)) (node (lf 30238650327059) (lf 101717107974297) (lf 6376054863) (lf 10469531676)) (node (lf 88521357582479) (lf 56630151028807) (lf 129758144315562) (lf 12482797626)) (node (lf 11879653543) (lf 114912858300615) (lf 66528440295481) (lf 128658296356966))) (node (node (lf 1400975) (lf 133053122248883) (lf 5973286937) (lf 3309941)) (node (lf 3246879176145877778452) (lf 846779546229620890) (lf 133056343867619) (lf 117658348077086)) (node (lf 35736342732825) (lf 5436416009) (lf 7449927759) (lf 1876032)) (node (lf 11745468587) (lf 114912858284177) (lf 2007277) (lf 11745468587))) (node (node (lf 10671497359) (lf 16443187381) (lf 4501428942933745811482) (lf 113259361976336)) (node (lf 50031738724379) (lf 12685107373) (lf 4353927054535982366758) (lf 15435874339)) (node (lf 352291) (lf 58829979639883) (lf 63228563054643) (lf 13825253454)) (node (lf 4094009357) (lf 133055538430163) (lf 909407) (lf 4094009357))) (node (node (lf 7674566190327676371080) (lf 101167352135830) (lf 12839352759550854397980) (lf 10201096216)) (node (lf 3394471143134332141580) (lf 292768064666533920) (lf 108807751488355205353373736) (lf 133052584837166)) (node (lf 100617059377319) (lf 5436448781) (lf 13724918087123332661300) (lf 15369715802)) (node (lf 4058562945234340462606) (lf 14564368533) (lf 3162407) (lf 4058562945234340462606)))) (node (node (node (lf 2617434119) (lf 97318457409704) (lf 118211594469526) (lf 3244381)) (node (lf 47830836371463) (lf 101716906541208) (lf 5973352481) (lf 15369207836)) (node (lf 87971601793166) (lf 118211393167559) (lf 62129722712109) (lf 12483076154)) (node (lf 12416589993) (lf 114363102445710) (lf 545000433883349080) (lf 15704391786))) (node (node (lf 1663147) (lf 4094107701) (lf 119311441666201) (lf 3342711)) (node (lf 119307280490633) (lf 846779546229620890) (lf 893029) (lf 126454441230366)) (node (lf 4362346525) (lf 15638012103) (lf 62129856913489) (lf 16241279040)) (node (lf 15772000427) (lf 114912656949392) (lf 1941693) (lf 15772000427))) (node (node (lf 113810124972175) (lf 1499191) (lf 120960977617098) (lf 126453501706256)) (node (lf 120407194837147) (lf 4362592315) (lf 127008828350631) (lf 100067235512366)) (node (lf 1417385) (lf 13893214411) (lf 134706483716307) (lf 13825343566)) (node (lf 15906218155) (lf 7852433491) (lf 3162371) (lf 15906218155))) (node (node (lf 7674638256168252833928) (lf 1515577) (lf 121510733389981) (lf 10201374744)) (node (lf 121508719763613) (lf 614467) (lf 67627280851043) (lf 12214362166)) (node (lf 100067236446375) (lf 15906480331) (lf 8121147507) (lf 133055537627226)) (node (lf 96768768688270) (lf 1761367) (lf 3162419) (lf 96768768688270)))) (node (node (node (lf 110512261243017) (lf 63225878470707) (lf 5973401673) (lf 3342691)) (node (lf 118208171548823) (lf 4501284810151336230954) (lf 51682952740896) (lf 133051376877596)) (node (lf 18144022470681) (lf 117661570236615) (lf 1067481769849749676) (lf 12483166266)) (node (lf 15637881001) (lf 5436465225) (lf 544999333566283832) (lf 983152))) (node (node (lf 13758603405) (lf 7852236853) (lf 1794139) (lf 83572547584016)) (node (lf 7969714099905612644488) (lf 35738222026797) (lf 1941733) (lf 10604183582)) (node (lf 88521357631641) (lf 14027399305) (lf 62129454063665) (lf 14630469699)) (node (lf 15772115115) (lf 50033618214931) (lf 134156258083004) (lf 15772115115))) (node (node (lf 13892968591) (lf 4353710855362368126998) (lf 120410617757850) (lf 9664659472)) (node (lf 12550660251) (lf 4228341815) (lf 127008761233574) (lf 113261375242286)) (node (lf 1876141) (lf 129207314800843) (lf 134156727894226) (lf 14362124374)) (node (lf 15906349229) (lf 7852499029) (lf 3350935) (lf 15906349229))) (node (node (lf 99516339658901) (lf 35737953558553) (lf 995415378645057692) (lf 10201464856)) (node (lf 8117414157133615939732) (lf 1679561) (lf 4501501009324950700074) (lf 12214640694)) (node (lf 1384489) (lf 8707854109071898132620) (lf 7986896999) (lf 15704342629)) (node (lf 35737416622125) (lf 4353854988144777773126) (lf 3178821) (lf 35737416622125)))) (node (node (node (lf 1269901) (lf 133602945179827) (lf 66526426882073) (lf 3342697)) (node (lf 117658348617879) (lf 103916399648939) (lf 106994141352965631956762658) (lf 102265185058846)) (node (lf 2214846489) (lf 5436416071) (lf 7584210991) (lf 13825065024)) (node (lf 58827026571307) (lf 7583965261) (lf 8255266907) (lf 58827026571307))) (node (node (lf 25840603766799) (lf 12148170901) (lf 67626072694859) (lf 100065222246416)) (node (lf 7969822190145161560200) (lf 11658617006051033448476) (lf 65427989127207) (lf 524323)) (node (lf 88521290514584) (lf 8560262142083443769480) (lf 508967238012370992) (lf 16241279043)) (node (lf 7315234859) (lf 133605361361107) (lf 1007679) (lf 7315234859))) (node (node (lf 114910844559501) (lf 101717107957911) (lf 6241869853) (lf 95667712540696)) (node (lf 981886983952629915) (lf 4228309023) (lf 62129454243881) (lf 15369355310)) (node (lf 56628540203047) (lf 1053962173398221003) (lf 2007157) (lf 14362214486)) (node (lf 61026184060967) (lf 16443416787) (lf 3227941) (lf 61026184060967))) (node (node (lf 1237015) (lf 35737953542169) (lf 778271) (lf 95667980976156)) (node (lf 1302559) (lf 1876181) (lf 130307900334251) (lf 12214730806)) (node (lf 3825606697) (lf 3468348217263261270030) (lf 7986798647) (lf 16241279077)) (node (lf 62126769446959) (lf 4353854987594686316566) (lf 3293509) (lf 62126769446959))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b4a3cdc3c10811 0x190a3cec2010412 0x1e763ce863d03fe 0x14743cfc47d06f9) (w 0x14743a547a18732 0xccc18047a38a36 0xe441c7834d0f4b 0x1ea61c9838c8f4f)) (q (w 0x1eae1c8832b0719 0x153c26183030811 0x1c841ad85010932 0x130a3d6c5a70e56) (w 0x1e7429f47af8ae2 0x1ece3d787890f63 0x1ed63c4851f0dc1 0x1ed428d85290dc9))) (q (q (w 0x1ecc3d887968f6b 0xfc0f147b38f6a 0x1ee60fe82ea8f6f 0x194c2c682d1024a) (w 0x1e5c37f86b30dca 0xb4409282ea8f77 0x163426d86fb0d5e 0x1efe0af84c88f7b)) (q (w 0x1e3438186e90afe 0x1eec3ce87bd0f83 0xe4c1d287b50f66 0x25c01381b5071a) (w 0x141c18a83030132 0x14042a7840b0932 0x15a41878301069a 0x1ece20885a70972)))) (q (q (q (w 0x43c07d83a50285 0x8404e807b071a 0x19ca3ddc0270056 0x1f0e26d87bd8852) (w 0xb543e2c2b905d1 0x1adc38d8699024a 0x19da3e1c79d0f86 0x1f0a3e3c7970852)) (q (w 0x841c680fb074a 0x1ec013802b036e 0xd3428387bb0136 0xe4c3d847c38f8e) (w 0x1ed43e38027071a 0x1eee04d87ba8f93 0xe943e5c0270719 0xd3428387c30f92))) (q (q (w 0x1f261d2838c8f87 0x1ef43c647cd80a2 0x1f3e10482ea8f7b 0x102c3d981b50f85) (w 0xd3428385010a9e 0x12e418a830f0602 0x15a42d585a90b4e 0x16423d9c4110ad6)) (q (w 0x14023e1c57104f2 0x1f4e2a787d186b6 0x169c20887b30812 0x102419984348f67) (w 0x169c28083890a9e 0x128c26847d58ad2 0x165e14285968faf 0xc041a680270a0d))))) (q (q (q (q (w 0x1e9e204842f0f4e 0x1e9a3ecc42f0601 0x15a42d384b90fa6 0x136c2b8858e8f4f) (w 0xb4c16886ce8fa7 0x1f7614282ea8fb7 0x1bfc2b882790b25 0x1f863cb87890fbf)) (q (w 0x4943f1c47f092d 0x196c26d85968fcb 0xd6c3ea45978d5e 0x1f9435747a78f4e) (w 0x1f9e2d185cc8fab 0x1dc4381871b0afe 0x1e5a3f4c51b0fa6 0x11fc16a87e90fbe))) (q (q (w 0x1acc2cb86b68fd3 0x15d42c945978fd2 0x19cc37d82850fd3 0x102c3dd85970f1a) (w 0x1fa22cbc44f086a 0x1fa63c686fb04f2 0x1f4c3f5c7e50d6d 0x125a3f0c7e10fd2)) (q (w 0x1fbe3b887ed88f2 0x1fba3f8c7ed0ed9 0x1fb43b447ef8fa6 0x44408a87f10fde) (w 0xe341c987e1012e 0x1e241d1864e8fc3 0x1acc1d1863a8fdb 0xc5401387e08fdf)))) (q (q (q (w 0xc542d5855f0b2e 0x16a422785a70a0e 0x12e41878301069a 0x1f063da87c08b2f) (w 0x1fa43e087d30fbd 0xc0c2af85970366 0x140424c8507062a 0x12e41878301069a)) (q (w 0x6a40b845978b4e 0x9b4133818902b6 0x1f7e3f286b28f83 0x1fac3ef87d30fa9) (w 0x1eec013838d0726 0x157c2cb87c10132 0x169c28383150b56 0xc3c180834d0b52))) (q (q (w 0x14042a785510972 0x1e9c1878301069a 0x15a42d384b90f66 0x146c2e645978ad6) (w 0x9523d9c5710f4f 0x1f423ddc2d104f2 0x57426247c18b4e 0x164413782650fa3)) (q (w 0x126428d84db0ae2 0x1f7e1ab844e8fab 0x136c3e187d50de5 0x1f0425185510eb6) (w 0x157c2cb87630ebe 0xe4c21487e48aa3 0x26c1c486750d62 0x99a2cbc4070132)))))) (q (q (q (q (q (w 0x136c2cb859104de 0xcd427545978ae2 0x135c268838902d6 0x12e42cb8787062a) (w 0x165e3c9878f0abe 0xcd43e1c18d09d5 0xc5426b84d10712 0x9e42ba85908fab)) (q (w 0x157c2ae85970dfa 0x1f543c3879309b6 0x15443c784b90eba 0x19d404c86fc8b2f) (w 0x104421482790816 0x15c426d87d30b22 0x157c2cb85530fc3 0x1d743ea87870f26))) (q (q (w 0x165e2a8878f0972 0xe3c3eac36b0f49 0x1fae20480290fd3 0x1fac18a87e10f0d) (w 0x1e3c2b4855f0972 0x165c2a8875d0f26 0x1fc61a783008fc3 0x1ecc3c347f3861e)) (q (w 0x1c5426882cf0b46 0xb41c782ab066a 0x1fcc1a783010052 0xf042a9876b08f2) (w 0x16ac25c85970fc2 0x1d743c9878f0ad2 0x1f9435845978aa2 0xccc21a80970f67)))) (q (q (q (w 0x10443f583890726 0x153c18a8409081e 0x15443ae8597094a 0x125a2a8c5690972) (w 0xe9c1804597826a 0x165c32887e1874a 0x1fae25c83890726 0xe943f9c5970ca1)) (q (w 0x12e41c9832b0602 0x1eca3fac47b0832 0x10642cb8651009e 0x12c32847b388f6) (w 0x1fd41c687b30746 0x10643c785690fd6 0x1ece2a8847b0f26 0x1f4c3c383110fe1))) (q (q (w 0x1e3c2b4855f0972 0x1ecc2a887930832 0x165e1d185968fd7 0xc041c983a70fe5) (w 0x12e4014834f071e 0x10642b487b30fd6 0x1ece2a8847b0f26 0xc6a3f5c30307ed)) (q (w 0x128c3f8c3910f56 0xd6c2838501004e 0x18ac31047f387de 0x1fd628885df0c43) (w 0xbd428886210bf5 0x18860d981f28a23 0x125a3fbc15f03c1 0x1fcc2a847f98726))))) (q (q (q (q (w 0xbaa2a8c7b30b4e 0x117c34a47b383fe 0x157c3e947f38eda 0x1ff615c86948ff7) (w 0x99a3ffc4190b25 0x4c424b480180fe 0x1f0439548038746 0xb6436947c18aa2)) (q (w 0x104420c87ac900b 0x146c26d85710ff6 0x1cc43e084a30e52 0x15462a8872b0e5a) (w 0x1eb637682df0d41 0x19942058099012e 0x104420c84290e42 0x167c2d0870c8f83))) (q (q (w 0xb3c16886ea8ff7 0x15c42b9875a900f 0x146429087889013 0x11e423d87549017) (w 0x1e342be8762901b 0x15cc36c480f9012 0x160438148118dd2 0x15d437948138ae6)) (q (w 0xe4240ac8130ec6 0x15d437d47e98fd2 0x15fc3c648178ae2 0x1bfa40bc8170e06) (w 0x115240cc78902d6 0x20761c8881b804a 0x65c132481f86b2 0x1ec2410c16b09aa)))) (q (q (q (w 0x11fc35447b189b6 0x6840f1482388f2 0xb4c16786d0904b 0x1c6c20c8496904f) (w 0x4dc34548298e16 0x10a43aa866b08be 0x45424b84950832 0x20b62c6853e9057)) (q (w 0x1da2417c2eb092e 0x17ba418c755062a 0x8642ed85ef8c62 0x26c0894219829a) (w 0x20d60ff81e09067 0x20de19583330819 0x165241cc4db098d 0x20f62b8883b89b6))) (q (q (w 0x7bc41fc0290a0d 0x210e0b684d29083 0x1c12422c2d505d1 0xb2415548478592) (w 0x212e04b81109093 0x1a6c36c80970219 0x25404b86f2909b 0x164087484f821a)) (q (w 0x1b3c02c86f090a3 0x215602986ce90a7 0x215e04b842f016d 0x125242cc2cf05d1) (w 0x1204354485b88fe 0x217e16b869e90bb 0x218606880d30e19 0x179417a85d70c01))))))) (q (q (q (q (q (q (w 0x219618a838890c7 0x1152433c3590e3d 0x1f62434c46d0696 0x1643a247d9885a) (w 0x1543a2486b8db6 0x11ec02a874290db 0x11ec390486f88fa 0x21ce23d86d890e3)) (q (w 0x21d635284890e85 0x21d424584870d4d 0x21de10b825a90eb 0x21e63a985750de1) (w 0x21ee16782db0d41 0x21f634e85810d4d 0x1d8a43fc1a703dd 0x220639086f304f2))) (q (q (w 0xc02441c16d04d9 0x1064381488588da 0x15408748878de6 0x7ba445c0d71113) (w 0x174c2f8488d80b2 0x56a2e9c5e10436 0x17dc17a488f8eb2 0x1c2c2b9871a9123)) (q (w 0x1a9c2b986b69127 0x1acc28e86a4912b 0x1cb428e871e912f 0x5342eb85e49133) (w 0xbd411886010baf 0x179602b81f28463 0x940f9489b8362 0xab4154825d113b)))) (q (q (q (w 0xd6422a489f834a 0x228e168869c9143 0x1562452c053021d 0x22a625988a78972) (w 0x115c455c4070721 0xaac01582a8915b 0x22c601382b0915f 0x1c2a459c0db0225)) (q (w 0x15438f48b588f6 0x15402986d6916f 0x22ee0d981ec9173 0x35c45ec0530225) (w 0x230616e86d2917f 0x230e38f86ed00b2 0x230c16982d110a5 0x23160d985069187))) (q (q (w 0x1cba463c0590225 0x1cc2464c7310ade 0x532465c6ed0aea 0x128c28147f58fea) (w 0x233e18a838e919b 0x1f2468c30f071d 0x3c612483eb01e2 0x9261c780290711)) (q (w 0x1fec38a85a30ed5 0x1a6c16d86d091a7 0xb8416c869e91ab 0x217435348d591aa) (w 0x1224242875490bb 0xd64227485d90ba 0x1acc28c86b091af 0x236e0b684d491b3))))) (q (q (q (q (w 0xbc46ec16d03e5 0xe3c1c6831b11bf 0xae434848e180ae 0xae438c48e38e26) (w 0x6c40f948e58d2e 0x226e44d869e91cf 0x1b4c474c52b0e3d 0x1a84169869a91d7)) (q (w 0xb5417086d291db 0xb5417548ed91da 0xfac076807c91df 0x11ec23f86a681db) (w 0x1ad424d86b087d7 0x23ce11f807c91e3 0x155a47ac47f0d59 0x7ba47bc4b30972))) (q (q (w 0x79247cc0570362 0x146c3c748fb85c2 0xdac1d748fd8a42 0x23fe1c783910666) (w 0x24063c785250dc9 0x240428f85190dc5 0xb428384a89203 0x1b6420c86e89207)) (q (w 0xbe417e83ae920b 0x24260428258920f 0x164a485c5cb0f71 0x85c14c490d883e) (w 0x840138064921f 0x244e26d85389223 0x245604b81370219 0x21ac027890b0c95)))) (q (q (q (w 0x11f423c87450e46 0x1bd40af876890d7 0x245e21485929217 0xaaa48cc393071d) (w 0x173a48dc23b0486 0xf9c03e491d8c62 0x1e4c13c872a87cf 0x17442e78004923f)) (q (w 0x17461d1853c8b9f 0x14f248bc27d122d 0x7d417449218726 0x249615982e69247) (w 0x19ea493c15d04b1 0x1ba2494c27704f2 0x1d42495c71b0342 0x11f4378492d88fa))) (q (q (w 0x24c623e8752925f 0x1d12499c0db08a5 0x140249ac47908fa 0x12cc253493786ae) (w 0x24e60168508894f 0xd5c1c8493b8056 0x9c0148508927b 0x250623d8742927f)) (q (w 0x1a924a1c27905d5 0x7ba4a2c47d08fe 0x85c12a49478366 0x136c1d1853e9293) (w 0x253613c86a09297 0x15324a7c47f0d39 0x142c29e4951842e 0x255610081e292a7)))))) (q (q (q (q (q (w 0x113c442c4691109 0x256606c845692af 0x15b24a0c47d1281 0x57c0f2495b87ca) (w 0x257e040825692bb 0x11fc34d496184fa 0x2596187888492c7 0x259e0e681d103dd)) (q (w 0x15324b4c18703dd 0xacc174496b8762 0x25be027814292db 0x1c224b8c055125d) (w 0x11e4436497388fa 0x1d2a436c93506f2 0x11f438f497588fa 0x24c6498827912ef))) (q (q (w 0x18224bcc55f0b25 0xd5c22b46098c62 0x1b940fe865292f7 0x25fe0ec81ff12fb) (w 0x16424bec79d12f9 0x9f439849818abe 0x2616187840c9307 0x99a4c3c3c108ad)) (q (w 0xe424c4c1710312 0x941c6498b862a 0x263e26d8590931b 0x102c4c8c3e30601) (w 0xe324c9c371106e 0xcb4205499580b2 0x11f44338722932f 0x554108499988f2)))) (q (q (q (w 0x9f413586ec9337 0x11e4391499d84de 0x36423f86a0933f 0x44c35049a1933e) (w 0x1a824d0c9a108fe 0x26841bc847f116e 0x268e0a7828e9343 0x25da4d2c36d08a5)) (q (w 0xaac38249779342 0x266402a88aa9343 0x11f438f847f0d42 0x266406c845712ee) (w 0x14ea455c47f0d42 0x22ac4cf497789b6 0x26660da81f29157 0xe42438c8ab10e1))) (q (q (w 0x6240b848ab80b2 0x269e4c4826c933f 0x17da4d4c9790ab5 0x17de17a8005123a) (w 0x9b248ec047021d 0x136c29f49ab8446 0x26be10081e4935b 0x5324d8c2230561)) (q (w 0x172c12d486390c6 0x1b6a4d9c15f0b86 0x12924dac6d90902 0x11f43a644a58966) (w 0x26e623e86d6936f 0x125a4ddc32d062d 0xb41c849bd8746 0x1b442d186da937f))))) (q (q (q (q (w 0x102a4e0c0d701b2 0xfa42ab49c38782 0x271615c885887d3 0xe224e3c5bf05cd) (w 0x265c20749c986ae 0x174e2e9814c932f 0x1db24e5c22d0a86 0x16742d187950782)) (q (w 0x16f42dc83fa939b 0x274622c8492939f 0x269422b49d3889e 0x245e2ba8916934b) (w 0x129a4eac2230ab9 0x15bc2e649d7899e 0xcd419584d493b3 0x114c016844e93b7))) (q (q (w 0x9042a9856c93bb 0x277e06d82aa8aa7 0xe024f0c55f0b1d 0x111a4f1c51d0732) (w 0x31422349e58192 0x13ea4f3c59f068e 0x69c0ad49e9868e 0xe6c24b49eb82d2)) (q (w 0x136c214859493db 0x27c618a840e93df 0x7ca4f9c5510ab5 0xb44c6496992d2) (w 0x27d629585cc931b 0x197c4fbc2850b29 0x27ee2b885cc93f3 0xd344fec5130a01)))) (q (q (q (w 0x15c44fb86d293ff 0x4ec0884a0189b6 0x18f2502c04f1407 0x281e36985978b2e) (w 0x4ec087802d0fe1 0xd2c3e44a09809e 0x283611185589417 0x422507c3990a71)) (q (w 0xe02084c0470276 0xab2508c0410736 0x2441fe4a138566 0x285e26d8a0e942b) (w 0x26c250cc45f0925 0xe5c24b4a1b836e 0x287e3da85cc943b 0xff2510c18702e1))) (q (q (w 0x168c50f4a238612 0x19fa512c6d111aa 0x28a622f8a278592 0x1b3a300c60105e9) (w 0x12145124a2b85be 0x1f4c3724a258d36 0x1b842b88a24945b 0x27bc14286d2944b)) (q (w 0x102c21686e50cbe 0x1b842b88a250136 0x28be26d87ae944b 0x2892518c6e50f6a) (w 0x1ba42b4855b0446 0x28c651886e0944b 0x44a4afc2df12bd 0x4cc1734a3380aa)))))))) (q (q (q (q (q (q (q (w 0x28de1818a30946b 0x1541c84a39881e 0x28e4202809d1477 0x15a42ab8499085a) (w 0x28de51b84089473 0x15a42ab84991472 0x289636d8a250dd2 0x1b8437287b51225)) (q (w 0x1ba4489c50b0726 0x2896512831b0712 0x1b9450bc527142d 0x130a51cc6e90a16) (w 0x28e436b44c389b6 0x28c2512c6e1144a 0x11a42274a398932 0x15a42ab4a25944a))) (q (q (w 0x289651284fd147b 0x14e2516ca2d0dc1 0x4cc2494a3f8726 0x290e09784929483) (w 0x289651284a31479 0x1a6a522c3190811 0xe22523c63d009e 0xe6429e4a498636)) (q (w 0x293620884909497 0xc02527c08307f9 0x1b7c5128a518a26 0x294e0648444944b) (w 0x292252ac1250d35 0xef450786d7147e 0x1ba426d85130602 0x142c36f86e50f6a)))) (q (q (q (w 0xfda51fc6e1144a 0xd6c36b4a578612 0x1ed437484db141e 0x28fc370850b0dca) (w 0x296623d83f6947f 0x189a52dc11b0929 0xbd42b285ff0c22 0x297e0c7826a94bb)) (q (w 0x134a530c3990921 0x17ec17a4a6382d6 0x134c10f816e8bf7 0x892532c4eb02b6) (w 0x128c269816b036e 0x1b7c5284a6782a2 0x13441ad831694d3 0x53c0e784eb0a12))) (q (q (w 0x6343f584d694d7 0x11e436f8a6514ce 0x13423f5c4a30a12 0x14e426c8a65862e) (w 0x299e36b851d0732 0x142c533835b0fd5 0x204436c86e50762 0x29ac1ef8559120a)) (q (w 0x128c5128a69077a 0x135a3f5c6df147e 0x29623e1c4d10f86 0xf0436c8811120a) (w 0x28941d887eb0db6 0x28fc25187c30606 0x30422247eb8dbe 0x28fe064829c944b))))) (q (q (q (q (w 0xe422ffc5ff05e9 0x12643d78303004e 0x1fac1a685070a02 0x1ebe37486df0602) (w 0x15c424c89e10aad 0x278637286e109b6 0x25c34d87e50da5 0x27845188303081e)) (q (w 0x29141cc8411086a 0x136c3da87af0dae 0x1ebe37086e50dd2 0x255a533c12705cd) (w 0xe945034a6986a2 0x28c2524c34d1492 0x292436b830913c2 0x1ba437286e1120a))) (q (q (w 0x1b7c53489b50db2 0x1ebe36f83010f5e 0x291a0e2c1c50a21 0x19fa4dac125026a) (w 0x4bc426869b0196 0x21361f78115024a 0x1b424f0c0410701 0x289e06480c5144e)) (q (w 0x115a523c0410705 0xc243d04a4981ba 0x27962d189e494d7 0x29b62d180c7088d) (w 0x287a537c3091461 0x1e41f64a718ae2 0x29d62d1829894e7 0x29de41382230fb5)))) (q (q (q (w 0x1b8253cc1250925 0x29e43694a7b94de 0x197c14289ee94f3 0x15c453c869b1412) (w 0x1b843728a070da6 0x1e4500865e94f3 0x116422f83ed0cfe 0x241453d86d714f2)) (q (w 0x1b842ab84990dca 0x280636c86e90f5e 0x29f6281802f0a01 0x15a45004a399472) (w 0x289c53a4a018f5e 0x2824514869b0da2 0x29ec53b86d714f2 0x10cc36982b3140e))) (q (q (w 0x126410985b70dca 0xf941f185570ab6 0x1fac36c8a010822 0x1f6a219c6e90f5e) (w 0x1a6a500c8ed0136 0x28dc2194a079456 0x15a42ab84990dd2 0x1f644fc4a098f5e)) (q (w 0x1b4c26d8a090822 0xbf436f84330dca 0x1b8437485710f5e 0x19fc09784968867) (w 0x1b4c36b80eb0732 0xfb422987df0b6e 0x24143f586e508d2 0x15a43d784330db6)))))) (q (q (q (q (q (w 0x29bc36b40eb8f5e 0xf8c2ab87df0932 0x1b8436c80eb07ca 0x10cc36d86e90f5e) (w 0xf8c1ae844e81d7 0x10cc36d80eb148a 0x11a43ef40eb8f5e 0x10cc36d87af01d6)) (q (w 0x1b6c1ab895881d7 0x3ac4dc896308f2 0x10ce18a840881d7 0x128c280802f1199) (w 0x3ae07587eb0f5f 0xe0a4acc28505cd 0x9dc17549f98606 0x141c01682b09413))) (q (q (w 0x15b625c856c944f 0x13aa28bc4b70a2d 0x21b441144eb896a 0x256e25c895a90db) (w 0x138a2a9c4b90aa5 0x12c42b244e3895a 0xc36176830c8acb 0x68a1a4c2ef0691)) (q (w 0x12b427241a3828e 0x139e25684e689cb 0x86a2b3c4b10acd 0x5140b2421b8292) (w 0x58e0a2816282cb 0x127a185c2ed0615 0x52c24e449f8296 0x52e0a584a0893b)))) (q (q (q (w 0x253a250c86f07d5 0x14c4cc486f92e2 0x8660a48218929f 0x272a4b8c2851339) (w 0x203441549998962 0x1ec628d87b09057 0x208a4cec2d704b5 0xb7c4b0486b90d6)) (q (w 0x272e16f825692c3 0x125a514c47b07f9 0x122c4f64a2b88fa 0x29be28d8538946f) (w 0x285253ac4790889 0x122c5234a158b02 0x29de2c085cc948f 0x532002c5d50009))) (q (q (w 0x17740a645d58bb6 0x17762ef814c8bb7 0x5322efc5e10299 0x17e417a414d8bc6) (w 0xbd62fe82f48bc3 0x160a296c6230a59 0x18bc2c145e38c5a 0x169631a85a48b07)) (q (w 0x180a2fcc6310c25 0x18c42f345fd8c62 0x17ae31885ea8bcf 0x17822edc6330bb5) (w 0x18ac30a45e18c66 0x184e315861a8c07 0x17ea2eec62b0bb9 0x18942ef45fb8c56))))) (q (q (q (q (w 0xbd631282f48bbf 0x17fa303c6110c0d 0x17d400245ff8c22 0x127e179849e800b) (w 0x52a24ec2f30939 0x12ac24f414b85e6 0x1276255849c893f 0x12a20a5c4ab0295)) (q (w 0xf7c2a944a98966 0x17d62ba87ba8aa7 0x2662308c47d13c5 0x12144f246158292) (w 0x186e0158902890b 0x2852311c123146d 0x15c44f746258912 0x18b645a88288c57))) (q (q (w 0x105620e84150bfd 0x1732317c5210b99 0xd1c22046318b3e 0x18ce1a984548883) (w 0x15721f4c3dd07d1 0x272a31ac55907be 0x148c31847bb8122 0x240e48085cc9053)) (q (w 0xaaa4ccc5230b99 0xe744f049e3819a 0x1b8c480863093c3 0x27be2ba85cc93cb) (w 0x111250ac5a10b99 0x147429c4a37818e 0x29ee285853894f3 0x276253fc7c30dc1)))) (q (q (q (w 0x14742e649d98b36 0x2a0e2ff861c9503 0x2a162ed861909c5 0xfda52bc3b514ad) (w 0x16642e64a878762 0x2a2e54086e49513 0x1b7c181830914fd 0x2a36016845294ff)) (q (w 0x1732547c3bb13b9 0xd1c1be4a918b3a 0x166c2e64a938a46 0xec41a0844e952b) (w 0x2a661d8840a952f 0x2a6e2b7859b1501 0x56a54ec7e50d35 0x29843724a9f8dbe))) (q (q (w 0x36006830c9543 0x138a54dca9b0dd1 0x25c20544e3830a 0x11cc23a83009547) (w 0x15a41de8a72954b 0xdf4302800c94e7 0x109424685e10702 0x1816426865e801b)) (q (w 0x2a9e18183b10811 0x1112554c3c70811 0x4cc3024aab8762 0x2a6e54d86e48c0b) (w 0xe6424a884d0da5 0x10a432f89050dca 0x25c206484d8dd2 0x2abe1438266955b))))))) (q (q (q (q (q (q (w 0x1b4a426c84d14c1 0x213437246058c0a 0x2ac62518500909b 0x341a083470dc6) (w 0x117436a86dd0dc2 0x2162006c41908b6 0x123453d4ab383ea 0x161437386e5001a)) (q (w 0x1ba454585c10ae2 0x1592006c84d1536 0x155a119c5950466 0x163a426c569077a) (w 0x26420642338466 0x2ad62b585589537 0x181424b4ab7843e 0x2a2c40886e50732))) (q (q (w 0x12006c00d1573 0x164a004c3830012 0x125a271c58f09c6 0xa422a4abb920a) (w 0x1b4a55fc10f157b 0x183c2334ac1825e 0xd241be44678bf6 0x14fc1b481c486fb)) (q (w 0x1b940e2c4db0a72 0x1ba436a86dd09da 0xda41b084f48bf7 0x2b0e1e089dc8c1f) (w 0x2a1a30fc5d70c3d 0xc4c2044ac58606 0x1f5c19c8408958f 0x261a564c0eb0626)))) (q (q (q (w 0x2644e14acb81a6 0x15bc36786e7159b 0x10a432f8a8b0aea 0x1b6c55c8411120a) (w 0x1152006c6e9001a 0x2ae606e8a8b86ba 0x2ae4567c5ad0a0d 0x2b4e0db8ad186ba)) (q (w 0x167436885990dc6 0x2ea56ac00d0dce 0x270422a4ad791e6 0x1b4c4828a9d06ba) (w 0x270600686e50732 0x2a7626b832f09a5 0x2b6625185a90aad 0x142c26c8a0f0dc9))) (q (q (w 0x112c5628ab10fae 0x16e42dd89c115b2 0x2b5448286d9001a 0x27061cc84968897) (w 0x36c08780470c79 0x125c34d8115026a 0x1b9436983990fca 0x1b8c2d086d1120a)) (q (w 0x2a82225c00d0896 0x1e843724aa188b2 0x1b84184844f0682 0xaaa562c6d90896) (w 0x2a845624ad981aa 0x1b841848a87120a 0x1b6400685b90896 0x169c53e444b920a))))) (q (q (q (q (w 0x12422d3c4a30aae 0x1b8418483f70876 0x16e437283990b4e 0x167c371859b0dce) (w 0x16e41fb45a78db6 0x29fc17c83c2950f 0x1b8c2cd86e70946 0x169c1d88a870b3e)) (q (w 0x1b64482844b0db6 0xc243704a7f801a 0x169c1d88a8714fe 0x112c48286d9001a) (w 0xab411e82268897 0x29ea53fc2b10b4f 0x2ae43714a7b8b76 0x1b9c2ce85990da2))) (q (q (w 0x2a1e2258ac3001a 0x197c04b8a5b0d35 0x124420884290816 0x11c433f86e50732) (w 0x11642ce86e70782 0x2a862a1825694b7 0x1022562c27d0c55 0x2b6e1cc8459149a)) (q (w 0x28c453c84ef0dc5 0x136c06e898706ba 0x2b6c18183130dc2 0xf043728399110a) (w 0x2a1c52d86d115aa 0x112c00686e90dbe 0x124422d81c494b7 0x285c2858a3894f3)))) (q (q (q (w 0x29e420884090606 0xc7437086e50732 0x1b5436e80eb1592 0x285e37386e30db6) (w 0xd5451cc1b70a0d 0xef436f87eb0602 0x1ba42dd844b142e 0x166c373859f0dc6)) (q (w 0x296c36d85a30da2 0x8842ac4355801a 0x145454f8a798ad6 0xc4c3eb8a7d09d2) (w 0x155453e4a878946 0x1b440db8a7b144e 0x1b9c2cf86e30b46 0x1b8426d86db0b36))) (q (q (w 0x1b941cc8355150e 0x112c2dd86e9142e 0x166c37385a30da2 0x296c36d859f0dc6) (w 0x344156400d801a 0x2aa2225c1b706ab 0x99250bc2f90626 0xd1c1c04a278446)) (q (w 0x29ee4be82ea94b7 0x2a1e237846b0601 0x2242564c3990929 0x13921bec37d0c12) (w 0x4e455f46099506 0xf40874a83819e 0x2b560b784d2957f 0x9b4135823b0451)))))) (q (q (q (q (q (w 0x103401e89f895b7 0xf6c3ea49f98226 0xee404483fe8fab 0xf8c1b887a48773) (w 0x2b761e2844e8f4b 0xaa24fec35113f9 0x4c05e4adf844e 0x295e2bb8a5695c3)) (q (w 0xaaa571c3710601 0xf0c2ab4ae58446 0x2ba608a82ea95cf 0x2bae0a585f90ba9) (w 0x2bb60278139021d 0xfda577c31509a1 0xf6c3ef4af1876a 0x2b761a58adc8fbf))) (q (q (w 0xe42579c34d0601 0xbf456e4af58096 0x2194014838e95bb 0x43a57cc31515ef) (w 0x19fc34d8afb8196 0x4544da812f024a 0x2bf63da8a94936b 0x115257fc24b0555)) (q (w 0x18bc3704b01950e 0xfdc008830a8c5f 0x1ed44ec401187f6 0xd6c3e585089607) (w 0x1f7e1f187de8f97 0x2c160068af90dad 0xc54554804b120d 0x3436b8a4d160f)))) (q (q (q (w 0x262a526cb050726 0x1b5c5268b0586b6 0x1b6c3748b03001a 0x181424a4a4d8dce) (w 0x1b5c1ab88650726 0x1f2a302ca4d001a 0x181425385011226 0x1b5c3748a4d06ae)) (q (w 0x26d43694605801a 0x244e00686d70926 0xd5c4dac98d08a9 0x2c0e4828912949b) (w 0xce43e146058c0a 0x2be419a87c29613 0x2c0c36f831515de 0x1814254800d0dae))) (q (q (w 0x14ec0dd84f69607 0x17fc0bd814d0a1e 0x15842b18595098a 0x28b426d83a1073e) (w 0x1ae436a86dd0dca 0x15bc37085210936 0x15bc31741bb8b32 0x1b9c37185990dd2)) (q (w 0x11da2b1c6051606 0x81c2eb460585f2 0x2c0e1758a2d8406 0x3aa585c3410719) (w 0x295436940eb861e 0x2c3604a8a0494ab 0x1f2a587c36d1321 0x128c3eb87c3066a))))) (q (q (q (q (w 0x1112588c3150dbe 0x37450d4a999532 0x2c561ad838c9627 0xe8c31e8b178096) (w 0x3ac2044b198726 0x2c6e1d38b1681d7 0x1b3c58ec3151535 0x2c7e2b885750dc2)) (q (w 0x1e6c36d8b1113c9 0x10a432f8b1f062a 0x3436b8411120a 0x1f261a687c89643) (w 0x1b7c58d804b0602 0x3ac1de8b190f62 0x1732075c00d0dae 0x1ec6214865f163e))) (q (q (w 0x3436b8411120a 0x2b0a58ccb210f6a 0x259636f879b12ca 0x259436d859f1631) (w 0x2c8437080eb0dc6 0x244c20886e9120a 0x158c00686d70dca 0x158e1a6838881d7)) (q (w 0x244e17b82fd0861 0xe444b2c02d021d 0x129442683009633 0x2c7e109854c9637) (w 0x2932590c3031231 0x3ac22c87f98ff2 0x1ba2526c00d0dae 0xf1a591c6e70ade)))) (q (q (q (w 0xe4c57c4b2587b6 0x1b5c36c8b27892e 0x2c8c3738afd001a 0xd6c1c84afd8db6) (w 0xc5457c8b071653 0x10940e24b078822 0x1b943da86e9091a 0x1b742768b070dc2)) (q (w 0x3ac36d845b0daa 0x1f0a0e2c00d0dae 0x104436f8315142e 0x71437184a90c5e) (w 0x1b5c36c8b2315fa 0x1b6c373859b001a 0x18be58484d0838b 0x1b7444885fd0021))) (q (q (w 0xed42bc800d0daa 0x441d084968023 0x1b9425d845b08ba 0x3ac37386db038a) (w 0x7142bc859b143e 0xfbc48286db0dce 0x941c84011838a 0x11641ab881c838b)) (q (w 0x3436b831501d6 0xd2c0e28868903b 0x2be419a8a8f0602 0xc5440e84a915de) (w 0x4407584590dbe 0x293240ec00d0dae 0x287e40e8011120a 0x207436c85791205))))))))) (q (q (q (q (q (q (q (q (w 0x1b9c50f86e30b32 0x1b8c0dd8496903b 0x3436b86e90ff2 0x207400880eb08b2) (w 0xdcc18041bb8dce 0x28c4181881e8ff3 0x10942fd86e30936 0x1b9c22c86e90f6a)) (q (w 0x1b84008800d0dae 0x6ec1e8848d103a 0x189c119401181d6 0x2c9c36b41bb8bfe) (w 0x10443d84233801a 0x1b8c480859f0466 0x4400686d71622 0x2ac2119c6e90db6))) (q (q (w 0xbe43f585fb86b6 0x13b4251855115ce 0x1b5c119881113ca 0x8ce36d8011001a) (w 0x1ec624b83a10375 0xa0417382370b21 0x20bc10182070bae 0x117424684250c02)) (q (w 0x1ec426d857108b6 0x1b843da857109b6 0x1ba436986e50466 0x1b7436d845d08b6) (w 0x150407586b90daa 0xe4c3f142338022 0x3ac22c8ac28d73 0x18f236ec2330022)))) (q (q (q (w 0xd643d547b1937a 0x12c50583010fd7 0x1ec446b86df077e 0x4407584590dca) (w 0x241400686d70466 0xed41fd40118dba 0x1b763ec8aac8467 0x1ec631e81350da5)) (q (w 0x49434d80cb15d9 0x3ac22f867f0da6 0x1ec400686d70022 0x2952006c6db0022) (w 0x34560867f1506 0x1ec407584590022 0x203c2e6400d8022 0x3ae2bc8af08023))) (q (q (w 0x111a3d8c30f0f35 0x85c4ce481188be 0x240e04a8110903b 0x4424cec4990989) (w 0x106c36c49e5809e 0x287e26c853e9417 0x68a518c4a30f85 0x50a526c5d50bd6)) (q (w 0xe6437f4a5580c6 0x1bd2547c4971507 0x32c06c86811432 0xd6454786f0955b) (w 0x2a3e556845908aa 0x124a560c5b10559 0x167c37e4a8f951e 0x2b9e4de863e9587))))) (q (q (q (q (w 0x18fa57ec6ff008e 0x117c4de86810272 0x1bfc57e810f0926 0x2a3e5568a8f0dea) (w 0x2ab61ac88ad0225 0x11ec37a86f301b2 0x2bf6437892f08f2 0x2a3a583c9d108a9)) (q (w 0x2a0c3784a8f95fa 0x12541c9898d1507 0x36434086f508be 0x8c2584cafd0196) (w 0x5fc0e1836707aa 0x2bea072c0e701ca 0x1a0434e80e7808e 0x4d409781250c7e))) (q (q (w 0x66c0f1417f822a 0x8c610086fe8387 0x17341c183f3092d 0x147c37f4367890e) (w 0xfce28e86fe87ab 0x1bfc28e851f10a5 0x2c46142870290a7 0x20ba591c399105d)) (q (w 0x25c3304b2783fe 0x1c0c41786fe9657 0x21bc42982d302fe 0x154378839b0462) (w 0x8c637680470c7e 0xac2429c45f0929 0x8c442a486f8366 0x2cb652186ec8463)))) (q (q (q (w 0x1c0c44384291655 0x2bf422f8b2d1657 0x36437a80cb0d02 0x2cb6251850895fb) (w 0x2bf408881151611 0x11ec24b4afd8462 0x6dc1584b098836 0x44c5958a8e965f)) (q (w 0x2bf4118810f022a 0x2a3e0ff82e88463 0x2cae0fb81fb0ba9 0xb9a598c45f1485) (w 0x53213fc2b504fe 0x1f32599c1f703f6 0x46417447cd869a 0x2cde11e82b0966b))) (q (q (w 0x1be40ad4b39855a 0x2cf614185d69677 0x2b9a59fc0d50559 0x1fa4376805102fe) (w 0x1be437f851f0d9e 0xcb417c85c70822 0x23ba0bfc3f30de2 0x146437f4ae7850a)) (q (w 0x117c53a4b418dfa 0xf941ed85569687 0x2d1e16482ac968b 0x1bfc2e384111379) (w 0x2d26118869d0246 0x18fc02883d50d9d 0x1bc21eac38f1692 0xf561ea83f387e6)))))) (q (q (q (q (q (w 0xab25a4c7e50dd9 0x129c2844b4b8366 0x2d3e2518b44969b 0xf541c984111691) (w 0xe421eac2310d3a 0x2bc43804b4980ae 0x25a40b981f295e3 0x2d4e26781f296a3)) (q (w 0x10c25aac54113ad 0x10440bf8af1169e 0x146c37d83150de6 0x17041ea83030dfe) (w 0x1f7c2184af18b8e 0x10c60bf8af10dea 0xf54218840114d1 0x2bc437a87df0602))) (q (q (w 0x5fe5a086f902fe 0x1a721eac16909a5 0x5fc1f944318462 0x29a616a85cc82ff) (w 0x7b2578c05103e1 0x70c1584b5782d2 0x8ce2bc823296b3 0x21a45adc3110601)) (q (w 0xfac18a81c496bb 0x4b433e4b5f928a 0x2d8e1dd895696c3 0x23d41f588230602) (w 0xe9c411894506b2 0x13da5b2c945074a 0x12c1c644f78342 0x114a5b2cb65128a)))) (q (q (q (w 0x126427d4b67910a 0x208c1ac8b6496d3 0x942284b65928a 0xd641c483910f4a) (w 0x2dae104853e88a3 0x1adc43883a309b6 0x2d9431d85c70d66 0x23d4228843296db)) (q (w 0x25145b686af062a 0x141a228c82307d6 0x26bc3594b6f92a6 0x15c4ed896302ba) (w 0x2d7c01e88690602 0x171c2e588650722 0xc545b2863b11ea 0xeec4a28b6d0d5e))) (q (q (w 0xd6441183eb08a2 0x135a1f5c9451046 0x68427d4451924e 0xfae23f83ea89f7) (w 0x4540fa89c510e1 0xfac06c89349047 0x172c13b82e691eb 0x25161dd8b66924f)) (q (w 0x95a4b1c2b9124d 0x170c2e5887104ee 0x2d7e2d48452935f 0xab4159892710e1) (w 0x2d9613182b0924f 0x6c41564b6d83e6 0x2dce06b810e96e3 0x115c22a83dd15c5))))) (q (q (q (q (w 0x8925bac32b15c7 0x2dde2ae85570482 0x7ca5bcc49b0991 0x1f542064b7b8056) (w 0xc545a847d5871e 0x43c016802b1156 0x2dfe06c810e96fb 0xcb418c4b8187d6)) (q (w 0x15725c1c40f0816 0x9042ae4b858782 0x15725c3c3c10aae 0x2e1e1e08b87044a) (w 0x19a25c4c1b114fd 0x44c03f8097135e 0x1d0c1f581f30056 0x85c029847b08fa))) (q (q (w 0x2e225c5c92d07d6 0xfac5c5870901b6 0x2e2e127893508fa 0x261c014802f03e5) (w 0x11f43a189351716 0x24c412c4b8b88f6 0x2e2c0ae85c30b96 0xfac029811300fe)) (q (w 0x14c4194b8b91ea 0x2e2c49788f5171b 0x11ec23e874307d6 0x2e3e0b6826a9717) (w 0x115a5c8c75915c5 0x22ac02c8113080e 0x26541958b9106b2 0x2e2c23d83591156)))) (q (q (q (w 0x2e461f580d907d6 0x1a3406b88230e19 0x7bc23c8b910196 0x16408881130056) (w 0x2d42411c3eb1716 0xe3c1c68315005e 0x19b42e58a089727 0xfac04d86f5012e)) (q (w 0x11e45c887551046 0x7d408a887108f6 0x157443b876e972b 0x5cc2528151044a) (w 0xbc4558315080e 0x7bc386815d036a 0x172c5ca88f903e2 0x1bd403f80590b86))) (q (q (w 0x11ec3aa88230136 0xfac5c584791722 0x1d54411809b16fa 0x11e45c580591722) (w 0x2c62411c3eb08f6 0x21b4088487780aa 0x135c0c6816e90db 0x4cc5044b1989a2)) (q (w 0x2e2e13c877096fb 0x32c38689630d19 0x43c04b80d70cda 0x19b2435c86b0222) (w 0x25c43589638266 0x20341f58b8b10da 0xfac04d886c90d7 0x21ac438486d901a))))))) (q (q (q (q (q (q (w 0x21ae23c886d0dea 0x254a436c12b1389 0xac43844b8b873a 0x13525c8c213042e) (w 0x4341f54b958672 0x2e444d74b9791ea 0xa40138987125a 0x26c04b82310cd2)) (q (w 0x1d0c47a8b9700fe 0x11f423d886b07d6 0x2e4618a84d6935f 0x26be1f58055135d) (w 0x1d725cbc88105d5 0xe325ccc357104a 0x21aa5bac39116ea 0xc02435c9af1702))) (q (q (w 0xc5458c49af8626 0x2e6e15c88709703 0x5440c4822904cd 0xa6a5cecadb02e2) (w 0x172c3b581a11736 0x11e436d80c10b7a 0x136c3b84b9b9046 0x141c285876d14de)) (q (w 0xe444188b9b0726 0xb401583ef131a 0x35c38680cb0d1a 0x20c623c83eb01b2) (w 0x2162537c4990991 0x8043204b9b83fe 0x2e862f585d4973f 0xeba5d1c1ff1411)))) (q (q (q (w 0x20cc1184ba586e2 0x22b25d3c3eb1062 0x21c2456c83106b2 0x21ac08a85cb1746) (w 0x11e43364ba7974e 0x2e9c23c86da9753 0x25c41188ad1752 0x172c5d148ad87d6)) (q (w 0xfac4568112974f 0x2bbc3ba48ad9062 0x249a5d4c4b3096a 0x1f544f84927822a) (w 0x1db23eac3151316 0x126c2624bab88f2 0x2ebe18a84d4975b 0x20c455688ad1755))) (q (q (w 0x11f43a4483187d6 0x4542e587c4915b 0x23d40894aad90d6 0x2e1a47ac83107d6) (w 0x26c2de85c716d2 0x26e40d082910682 0x115c1ae89b71046 0xfac47a886b0206)) (q (w 0x19a22dec831126a 0x24c412b49b788fa 0x16f4496821716d3 0x24bc03f85c30b96) (w 0x20c41f588f50136 0x16f449389728b7b 0x40c49a8457005e 0x26dc04d892f10d6))))) (q (q (q (q (w 0x20c41f588f5012e 0x26cc58c89748b7b 0x8f415681b70952 0x208c4dc8213044e) (w 0x24bc435810300fe 0x23d420383eb0136 0x20c449a85bd0782 0xbc2d88454924f)) (q (w 0x40c49382b10556 0x24d447a83eb10d6 0x172c5b449279062 0x25cc10b807f0b86) (w 0x24bc1e0892d124e 0x16f41f588f50136 0x9522dec831126a 0x57c2e185cb1262))) (q (q (w 0x24bc10b89b912ea 0xf044968823173a 0x21ac1f581071706 0x20c64b989350b7a) (w 0xa40138ac108a9 0x21ac1f5810511eb 0x20c641889350b7a 0x50a493c3130819)) (q (w 0x11b423883130dba 0x11c41888ad110a 0xfac435810508aa 0x20c62de8029126a) (w 0x20c2456c1c30a0d 0x16f61f585bd00aa 0x208e2de882310e5 0x20c62e385cb1731)))) (q (q (q (w 0x33c439c47108a9 0x24b4436868a925b 0xfac45a88711062 0x11ec2de880d1282) (w 0x2502418c8230402 0xfac06d875916ea 0x25041ac85bd101a 0x11ec41885bd101a)) (q (w 0x2ab2250c5bd0942 0x2d62418c82303fe 0x11541ee83c50446 0x2e9c37983591492) (w 0x7fc418870b01b6 0x4e4438866b0d16 0x172c25086490276 0x21ac08a83eb0b8e))) (q (q (w 0x208c2de880d1282 0xd645ba44a188f6 0x20c606d87590b8f 0x29241e283dd08a9) (w 0x2502498c359125f 0x128401e847b1062 0x12862de880d07d6 0x2162418c1ff10e1)) (q (w 0x21ae438886b022a 0xae434583591259 0x128445a887110d6 0x25041f5847b1062) (w 0xfae41185bd101a 0xf12250c3931615 0x11ec3af480d87ba 0x2d9a1f5c3eb0b7a)))))) (q (q (q (q (q (w 0xa5a23dc301077e 0x7f417442978426 0x1f763ee87708b7b 0x1422411c32d0635) (w 0x2daa418c50306de 0x18ea435c51d073a 0x191a438c043008a 0x22d643886a5007e)) (q (w 0x1bb249ac39d0a7d 0x1a723edc7db1182 0x2112460c2e105ba 0x16041fd494183fe) (w 0x48c32149738122 0x147450749758d42 0x1acc06186949367 0x11435049b78e2e))) (q (q (w 0x1e040ad49b98e3e 0x2ab6388815a941f 0x1a72560c0db0561 0x940f7485f90be) (w 0x2d661da8a749617 0x2d9e16f82db0dd5 0xab2460c8c1140d 0x2d9c42f4a0781ae)) (q (w 0x2d9e58582ac90bf 0x2da6356815b034a 0x1eb63d682d51145 0x23b45b482c702b5) (w 0x21ec34f8289050e 0xf1a451c6ad0f5a 0x1a7a5b4c44d07ba 0x23b43d6887b113e)))) (q (q (q (w 0x2e66356815a96d7 0x228c5cc81d116d5 0x228e3d68289050e 0x1c9c0ad82c7113d) (w 0x1c1447682870512 0x228c16a87ad10f6 0x228e393815a913f 0x12525b5c17303d9)) (q (w 0x90c4d04ba78736 0x1bb414682d70476 0x8ec12e828c9343 0xb643824bab8312) (w 0x2ec60b686d301ae 0x1bb416b80d70e09 0xe6c52d4bb19762 0x201640287049767))) (q (q (w 0x4325daca9d062d 0x128c26b4bb781ae 0x1ca418487209773 0x2ef625184d29777) (w 0x228c16b82870dd9 0x6a40c78bbf8e0a 0x2f060f981f10366 0x1cb428184db1339)) (q (w 0x6a45df4bc383aa 0x90c1544bbf8366 0x1c145d5828d178b 0x6245df86ed05ae) (w 0x2f0c3944bc79782 0xa1c0b688a30e62 0x6245df81ef178e 0x17242e28bc102ba))))) (q (q (q (q (w 0x63c0c481ec977f 0x227c0298bbe9783 0x141c1a08810977f 0x36c06687230d0a) (w 0x145416382ad0182 0xa2438288a3035a 0x1b4c3ed82d9050e 0x227c2e585bf177e)) (q (w 0x2efe1638a069023 0xa24451889f0356 0x17145d64bc3850e 0x15625d6c4db0b92) (w 0x136c5d6872f1302 0x5740b68729094a 0x1cac13785c504da 0x1cc444f80951022))) (q (q (w 0x2eb639682d90da6 0x9740298b7b1179 0x1b4c44f8095175a 0x2eb65e1870505b2) (w 0x2b7a5acc5bf16b1 0x2ecc3214bc3858e 0x172401e804d1186 0xa325d9c7db0b96)) (q (w 0x2f264738bc78312 0x26825e5c3dd0785 0x2ecc5e4815101ae 0x2044395889f0e46) (w 0x1bb416b87050fb6 0x14c5e44811975a 0x26825d9c23b1343 0x1f6c5d982ab0486)))) (q (q (q (w 0x1c1444f881101b6 0x20465d686ed05ae 0x6a44d0c5150a05 0x6944b382ac975b) (w 0x2f2645e889e9767 0x17244fc85cb1575 0x1b5c1cd81150b96 0x43409d863d00aa)) (q (w 0x117c22a86da9577 0x2cc55d4bcd88b2 0x2044169889f021a 0x2aee44f81131792) (w 0x2540568855021d 0xb44169889f1576 0x8ec5e240ad9022 0x2b457e889e90ab))) (q (q (w 0x7aa55dc81105a2 0x1d3a57ec18f0312 0x19025e2c39b0746 0x1c6c38b87131296) (w 0xaa44a5c2cf0b92 0x7d4105825d02da 0x20440f781f312ce 0x2f2644f80531576)) (q (w 0x2b444f80d7104d 0x2d625e4cbc91022 0x35c5564b5988be 0x2b440882cf1792) (w 0x227c55d8289050e 0x269a056c0ad0056 0x18ac39648119762 0x19943948731113f)))))))) (q (q (q (q (q (q (q (w 0x26c41388109577 0x2d0e2df8b429023 0x32c06086850e46 0x5b45c183b101b2) (w 0x2ec604d825d1022 0x32c0608b430d05 0x20440b68b830762 0xb3c386809b04ba)) (q (w 0x2c2a5a1c0d91762 0x20445a1898d14aa 0x444065802b015a 0x204612e809b004a) (w 0x2d0e3b884290cd9 0x7cc402c8271009 0x2046012802b1022 0x27b25d8c39d0705))) (q (q (w 0x10444fc49ed8b96 0x1c24320839b13da 0x43408a85cb0b92 0x20444198059009a) (w 0xe6c4fc4bc98136 0x1c7c04d85cb0b92 0x20cc02c804d0c86 0x1343214bcf859e)) (q (w 0x20445e482cf1066 0x4544f6871e97a3 0x16404d810d0822 0x2f3c5e882cf1066) (w 0x1b92408cbc91022 0x20444024bc98c56 0x197c5e486e09023 0x18ac38b4bc98dd2)))) (q (q (q (w 0x1c1416b86ec979f 0x117c3414807900e 0x200e214880297a3 0x201a5e9c617093d) (w 0x90c15348079022 0xa2e57e828b0476 0x201a153c5cb1431 0x20cc14548118362)) (q (w 0x201c40880d700a6 0x414156428b815a 0x2f5650c86889023 0x2a7e45182d3153d) (w 0x9745ebc0d70561 0x2f6614587db100e 0x11c05682c90285 0x201c1508113021a))) (q (q (w 0xa2c3ed809b04da 0x2edc4038bd91022 0x201c14587db0136 0x2f6606b88329023) (w 0xa2c3ed88071022 0x2f6e06d82ac9023 0x26c5eec0270225 0xa2c3ed881117bf)) (q (w 0xab2145c80701ae 0x35c0878807804e 0x2f8611382b09023 0x124a5f1c0430705) (w 0xa44c34be58b96 0x2fa62e4853e97cf 0x2d605e83e70169 0x1eb21f3c2c30551))))) (q (q (q (q (w 0x14c3ed4beb8462 0x2fbe45287da97db 0x2fc645182d11675 0x2fce34082d10d09) (w 0x14225f7c0d717dd 0x2fbc3d64bf58366 0x6c402481ee97df 0xd74069845497ef)) (q (w 0x2fee28f853e97f3 0xeae1d582f70759 0x6245e0802703e1 0x7fc4bb43ad831e) (w 0xb2459f4bfd8a52 0x1ad42cd86a8967f 0x300624189d897ff 0x290251bc5a3146d))) (q (q (w 0xed42a64c0387d6 0xce419687d6980b 0xd342898ab0980f 0x1acc28f85cc9813) (w 0x1a7c34d88d50b46 0xd6c28481b7036a 0x128c1df86a910ba 0x22546048301147a)) (q (w 0x128c35683150622 0x28f61ae83c290bb 0x8c03488710709 0x5a434d8341127e) (w 0x145444b8b99030e 0x28f42ab855d0482 0xc4c1988a9d10ea 0x1a9418182f90656)))) (q (q (q (w 0x128c017850310ba 0xc0442683168483 0x1ab401788310482 0x2132120c85d0946) (w 0x1ab418b8a510946 0x21c61208ab110ba 0x78445a81f500d1 0x1a6c46a852b03ce)) (q (w 0x24fc0da81b70042 0x904284819b0d4a 0x57442e83310656 0x9062518871153a) (w 0x6bc58c8ab71731 0x128c26b818d036a 0x2c620d7c2410fae 0x1a431d469b83b2))) (q (q (w 0x14ec29c81f5073a 0xd6c01186a5112e 0x13ac19a833d127e 0x135c0c684d90d66) (w 0x142c28482410fae 0x6be25181af0a06 0x13aa120c3570719 0x8c442f485d866a)) (q (w 0x19ea42fc2d70522 0x19aa438c4190836 0x10a432d48758852 0x2356455871e916b) (w 0x21d643888750ec5 0x291251ec45f146d 0x7b2528c409065e 0x8a41324c09804e)))))) (q (q (q (q (q (w 0x199421487309817 0x14c0884c0d859e 0xf843e08730981f 0x106439847c191e6) (w 0xbdc19886dd0e42 0x1c9c3e080bb0032 0x59c607813b026e 0x8c404a826b04ce)) (q (w 0x201405682cf0822 0x1a8414882d7181a 0x2e4a16bc2cf05b6 0x6d442042db80ae) (w 0x210660481f08f83 0x1abc5c9c1af0d69 0x7c2604c5710ade 0x14f2606c193031a))) (q (q (w 0xc245144c118412 0x1bcc16887209827 0xbb41828608982b 0x4d431d4609895a) (w 0x46c50c4c17824a 0x306e02286f09833 0x209260ec5250b99 0x4bc17448258a4a)) (q (w 0x230c3d64c1f8572 0x25d660b89749187 0x8ca4b9c48912e5 0x12cc30d42338902) (w 0x279e24189e68c37 0x295a539c42d14e5 0x12241dc4a578906 0x9fe167827e8773)))) (q (q (q (w 0x24d223fc47f14d1 0x168427b49358a3a 0x29a61688ba289ef 0x2782304c3090c11) (w 0x120422449e18916 0x308616981e29747 0x293a504c2d11411 0x148c60044898912)) (q (w 0x30062908b78949f 0x2df2611c48707ed 0xb4c3d94b7d85a2 0x11462ba8450984b) (w 0x1eb2613c4790925 0x11cc5394bed97da 0xee62bc83b894e7 0x2b22075c48101d5))) (q (q (w 0x149427b448188fa 0x2b2623c8b3089ef 0x27a2598c47d1381 0x11f454049e98a46) (w 0x20a624188289503 0x25624f0c51d13c1 0x15dc60049598266 0x28be28d8a2e9803)) (q (w 0x1f5a614c45908a5 0x7244314317862e 0x30b61ab8b749857 0xff62e585c507f9) (w 0x99a617c3091845 0xc642064c31847a 0x30d601787f09867 0x2e8e1c683411745))))) (q (q (q (q (w 0x2c2a61bc1290d09 0xa444028c398056 0xc0c18488d49877 0x5b4017872907fa) (w 0x1c8402981f103de 0x217c16b807f0136 0xb3c148880510f6 0x14c43d8c3b0226)) (q (w 0xff6148887b100a 0x23562698a9d09d5 0x288e2e585c51445 0x18ca61dc05315f5) (w 0x129a23dc47b110a 0x25408646338aaa 0x187e30f84e4987b 0xb6616c82cf0da5))) (q (q (w 0x2fa61fe81f517d1 0xd6461fca190e45 0x259408a81390d0a 0x1c7c02682d70b96) (w 0x265416782d910f6 0xb3c43d86430e3e 0xe4c1d1839905b2 0xcfa4cacbe912cb)) (q (w 0x1e140ad4be98756 0x135e5da84d69883 0x1fc25dac2cf0e61 0x155422b4c4386b6) (w 0x26b43944c458952 0x217c16785c9171e 0x259416c83fd03ea 0x5b43944965976a)))) (q (q (q (w 0x265411d84db04da 0x2594056818f051e 0xb641fe885f059e 0xc0c51443fd976a) (w 0x136c39488db12cb 0xb5c2e2899509b2 0x1c8416c8bb500fe 0x21ec42f83fd0136)) (q (w 0xb3c39642d7859e 0xa2c13342cf85ae 0xb665c1872085af 0x99a1fec3df0815) (w 0x107c511485f8132 0x2656259815a90f7 0x17ca5dac21d02b5 0xb415645f38bbe))) (q (q (w 0x31260d98b66988f 0x1152625c3c10aad 0xd6c2844c4d81aa 0x31460978494989f) (w 0x129a629c35d1491 0x88c1544c5591ba 0x3166516860098af 0x23b262dc9350c75)) (q (w 0x3176167869f0362 0x102c207832d1321 0x317e26c89349323 0xaa2630c41f0465) (w 0x318e167869f18ba 0x2ed40d2889d0559 0xb3c34f88ed0d5a 0x319e1638b9898cb))))))) (q (q (q (q (q (q (w 0x9746324c698486 0x318c167869f18d2 0x318e167869f18d2 0x63c0c48c5d03d9) (w 0x318e3d68c6311da 0xaa4158802512cd 0x319e1618c6698cb 0x319a634c50b0a75)) (q (w 0x1a7c13288ed02ce 0x318e3d68c63059e 0x8240f580490c75 0x24fc3104c6783ea) (w 0x31b60248c5a98d7 0x31b40f5820d18b5 0x319c167889b0d4a 0x196a44dc7ad02ce))) (q (q (w 0x226c3504c5b8132 0x226e35b86af09b6 0x236c31d83031761 0x15c0c9820d0d4a) (w 0x226c46e8b57007a 0x1acc3d685cb0b92 0x1eb435682c7176a 0x172e167869f18c6)) (q (w 0x23b244dc2011269 0x24e415645cb8b96 0x172c167869f1273 0x1eb401288dc9763) (w 0x319e0c988d498c7 0x23c401287d103e5 0x1abc25384db1762 0x17242e288ed18c6)))) (q (q (q (w 0x172c62b82ad0d6e 0x1acc167869f0f5a 0x5b413245cb98ba 0x2ec61d88c2891e3) (w 0x30a6013802f0719 0x99c135816b1769 0x318e0b584d698bb 0x1ac2636c51b0d5d)) (q (w 0x2422637c6b5035e 0x26c5c7490984fa 0x21545e0899498e3 0x31d616182aa98e7) (w 0x261a57fcaff1419 0x56a63bc02b005e 0x1de40ad4c798ce2 0x31f63a4815a98f7))) (q (q (w 0x31fe3a5815f0de1 0x1e1a640c2cf0535 0x1b42641c5290a4a 0x1a32642c00d059e) (w 0xb3c4124c878186 0x322601f88fa904b 0x16840d0852509f1 0x322e2d0829a89f3)) (q (w 0x321a487c59d121d 0xd1c2424c878192 0x5740cd81ec991b 0x16742cc8714991f) (w 0x324e2bf878a9923 0x325604880810cd5 0x131e0af857f098d 0x19f24a4c2cf1291))))) (q (q (q (q (w 0x1bca64bc0c70192 0x20e64a86610106 0x56a64ac2cf03c5 0xfc64a4c998eea) (w 0x1c0c0af878c9937 0x327e1f585cc993b 0x328629281a11935 0xf044d2899108a5)) (q (w 0xcbc19c879a9947 0xcac199879a865f 0x132c1ac8a50994b 0xc0458783e90f36) (w 0x114c4d28987065e 0x122c1c2432f8782 0xc24022838487d3 0x24412c44cb8a52))) (q (q (w 0xa66167829894a3 0xd7428385ad089d 0x1152587c3c118ee 0x9c01285070b5a) (w 0x18cc1584ca786ba 0x292406e81b70a12 0x26860d689a08c67 0x2422654c19b03c1)) (q (w 0x474173490982be 0x5f42724cab84ee 0x11447d417d897e 0x7f44774cad8a56) (w 0x32c616a85ca995f 0x1cb2659c2e10b95 0x1d324bfc97f0f3a 0x83a65ac52b0a4a)))) (q (q (q (w 0x83e03580670322 0xe0a65bc2230ab5 0x268a65cc3090a4e 0x168c22349a382aa) (w 0xfac43a84969977 0x1d7c5fe8720997b 0x33060238110997f 0x4d41744cc3812a)) (q (w 0x1a2c065884e998b 0x494097884f8d4e 0x9e4663c2e9022a 0x33263b1887505ca) (w 0x9e41428cc70cd5 0x203c6648595198f 0x1d8c3af84db0976 0x332e0268afa9993))) (q (q (w 0x4bc35386490d16 0x333608a8125026a 0x14fc29d839f1855 0x167415b8aea9857) (w 0x24e60d9893895d7 0xa0c1408aeb0e16 0x1b0c3ab8ccd05d6 0x327c159875d0932)) (q (w 0x1d7c28d87631992 0x1922575c4bb101e 0x49409a86a71986 0xb92664c1150cd6) (w 0x327a663c763198e 0x1d7c28d84bb101e 0x33462858a7c999f 0x1d7c3ae849917fa)))))) (q (q (q (q (q (w 0x2bae57586d90ec6 0x6cc28185af16cd 0xa0415a82e699a7 0x16740a586170bae) (w 0x333c6668cd30e16 0x7fc10182070db2 0x1b0c3ab8aeb03ea 0x1d7c3ae87630932)) (q (w 0x4625d801095d7 0x281a575caeb0e41 0x1b640d985030b5e 0x1c2c39082d31962) (w 0x12643ae8aeb059e 0xbac247859495d7 0x15945168628999f 0x1644210823719ab))) (q (q (w 0x4211bc2e70b2a 0x335e1f58aeb0a42 0x45409288110d4d 0x336617282eb0566) (w 0x283411185ab115d 0x1d0a66ec88119b7 0x7fc36c89b311f2 0x13bc385853b03ea)) (q (w 0x136c3908cd70b42 0x13be57585210ec6 0x335e34580cd1239 0x454092812f0d4e) (w 0x13bc3af4cdf85ce 0xaac06d83c289df 0x88c4ea86350b56 0x1c2c6588c15141a)))) (q (q (q (w 0x1d842778721059e 0x13be24c8aeb0936 0x1422575c1331991 0x68c0f04cc986ba) (w 0x28762128a1c99c3 0x4bc3538cd70c91 0x335e08a8125026a 0x302a671c16d1081)) (q (w 0x213c3354ce58a82 0x210c0b68c66909f 0x2c0b24c6799c6 0x2052005c1e103c6) (w 0x12646334ce798ce 0xbaa674c4ef0eb6 0x58a675c881199a 0x25245e9400f801e))) (q (q (w 0x210415a815d145a 0x22044a181f505ce 0x1d5c6668ce90de6 0x1d8c3af84ef0d86) (w 0x7fc66341638e16 0x2f4e3af81630db2 0x327c0ae829503c1 0xad42eb817711aa)) (q (w 0x127430b8bd3056e 0x1d6c24c86c30eae 0x147c0ff870b09de 0x28543af81630db2) (w 0x1c2c0b186d90a3e 0x2e5a0b1c75f07d6 0x13bc3ad849918ce 0x1f2c3a14b9799ae))))) (q (q (q (q (w 0x2f4e41783930732 0x12645cb86d90a3e 0x335c3b1875f07d6 0x1b625cbc75d02c6) (w 0x2e5c0fa81ff19a6 0x58c3af84990eba 0x10842b0858e972f 0x2a243b04cc79856)) (q (w 0xfac24c8cd919ba 0x1d7c5cb851902c6 0x33b628c8c9e99a7 0x134a677c75f172e) (w 0x8dc53c84d913d6 0x2d9c67785990ec2 0x319c4408cdf0566 0x7fc10486d90c92))) (q (q (w 0x335c5cb8cd303ea 0x1b0c3ac875702c6 0x1d7c277875b0932 0x4cc42741638ec6) (w 0x8de08a8125025e 0x1ecc15b82b51679 0x1d5c38581ff05d2 0x205467486d90d86)) (q (w 0x15bc24f86170ebe 0x58c2ba823709de 0x3374175449f8ec6 0x1b640ff8237093e) (w 0x15d42b78ce90ec2 0x1d7c3b18163102a 0x303446a41638932 0x9cc2eb449f89a6)))) (q (q (q (w 0x58c390427384f6 0x9ee150826682c7 0x30541698c670db1 0x13bc3ad84990e42) (w 0x6c4632416382c6 0x213e227875489df 0x1d541ab8b230e85 0x14040d9870b0b46)) (q (w 0xfac28d850b0a06 0x1d8c26d853b199a 0x1d6c28d83eb0022 0x337466c49eb98ce) (w 0x16842cc870b0ec2 0xfac00889eb0eba 0x1c84633875b0a36 0x27ae1a084848023))) (q (q (w 0x46390801119d5 0x2f4a59eca9d0601 0x1b6428f824f046e 0x1b25cbc76307d6) (w 0x1d0c0c3818b009e 0xe4c1cc84d315aa 0x14ec29e875b09b2 0x1d8c36c851f197e)) (q (w 0x49432486a719a2 0x22043d98115026a 0x4436c8721172e 0x179c0054b978eba) (w 0x28525e9c5d50017 0xd044274c0d8a3e 0x13d422c83b10872 0x162c29a84930a92)))))))))) (q (q (q (w 0x1d842cc8cc70b1a 0x1cd4606870b19ba 0x147c0b186c30eae 0xa0c14082e907d6) (w 0xe843b182370f66 0x17540d0800a8873 0x14ec66e850f0e16 0x15c42b785870ec2)) (q (w 0x20bc14082830872 0x1b0c3ab82370f66 0x2e3b183eb0a3e 0x336421cca150e15) (w 0x2e5c00582790aea 0x1b6428f83eb0ec6 0x1792005c7210022 0x128c3b04011836a))) (q (q (w 0x13d63b1880f0ade 0x1d0c008c16d0021 0x147c28e875b0db2 0x333417588810a36) (w 0x143e390851f0db2 0x2bac17482b70fe9 0x333c44082810506 0x136c29f853b073e)) (w 0x2a443b084a30eb6 0x2c39086c30eae 0x1d74287876307d6 0xa6b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1842008533760098310),(4,67959012582317134502898406325194252306),(5,8338892153765153456176),(6,95663820357678),(7,10847144907794660253719),(8,1058472919918108847),(65,963870386016215063),(86,12416393279),(90,55617229250801190030196872),(114,9135411188751258165245873797788206449078548275226),(115,87971601817745),(117,517963990832963654),(118,121508115734677),(120,14832607381),(132,716157013416132753),(165,194621209395299),(166,14905419600110310195234),(177,14362107990),(178,10847144912192706764806),(190,13282196230454150496295),(191,119309226336310),(209,1342130966965354539),(215,1094503917570736158),(221,20106967042861848192901968291642802242),(225,6309281903255759478798),(226,113813011087515),(263,62870562861605474578579596),(268,282280554095039643588122443794),(269,11289920815357093109778),(280,12215115830),(281,517963990832963606),(283,963817603619799073),(288,1058466322915647630),(292,13960339654),(313,123617129618052973334986786),(317,6973711534159880741014),(319,292766414929133593),(325,118209916428351),(331,6604483851631446155306),(332,549472143847866394),(339,409875948830457885),(359,516155),(363,7932924208294122405951),(364,8486448143087906242624),(365,968388282986971311),(378,14794739153262386675778),(389,12027736546106405347334),(390,12027736550504451858438),(395,73450914556265487358607560),(407,8966167083895043580058),(420,1486246157188956235),(426,103366643761309),(435,302090618255765989608212660238),(446,1226685282260015467361762109561884892551757890),(469,14027440272),(470,12416573609),(476,517961790601289747),(490,1044962122311000233),(499,102816485359786),(500,4058639521273291726862),(501,95),(505,113261912383542),(510,1103500670391722134),(522,122408203798455938494070850),(536,12214255646),(537,1040450275608510671),(540,529894556218681894098094964798),(544,36876185524866912287866959),(549,129205234262173),(552,571996609764109536384279568406),(563,247616118703174372530829410332),(573,1094500068475076762),(575,549504033107746847),(576,62128581632032),(578,414381198463688735),(580,4353827965996116467737),(590,194620672491619),(591,1040455770481934478),(592,113808983597131),(594,15705358563),(595,16242229475),(596,16242262243),(609,36574359983911165934452806),(611,4058752127206894788655),(613,31133308234819161901359135),(619,1040455773099507878),(625,891353402645471220991630442568),(626,13282196222757367775272),(627,13282196226605859799080),(629,15638003880),(631,102816284008621),(634,1058470721364090966),(635,486447590205251631),(636,486447588594638895),(637,36876296263881447094837295),(647,71032287617790798262157360),(648,269902968788159846498022473772),(651,130307833036972),(662,119687788712478638835613742),(666,529874004295262978719500165168),(680,134706483552362),(681,16443400371),(689,1058460275534569670),(690,1675403390463148084),(691,1675405039931916340),(694,134706416484532),(705,123314861355260900778098742),(715,52593586324488038296068142),(722,14610375311811408511034),(723,8929066404873313271962),(734,2398355985747641892881),(739,1026941125456511118),(741,10603716638),(743,1751936541212688390),(744,508967238280544273),(745,2312442300355490579888528234397714),(746,14315123789751604543522),(747,15089887040847405711394),(749,14499591230488700059682),(750,14647165183078376472610),(751,14794739135668052885538),(752,14499591248083033849922),(753,120897009716031642428686390),(754,113811198918822),(755,3186983),(757,3186987),(759,3186995),(761,11695686131284848214050),(762,544971292731129894),(763,247613398103517356855681761286),(764,3187043),(765,1094504467595583695),(766,3187015),(767,14942313105852063088706),(768,15052993570294320398402),(769,3252579),(770,995415378108162204),(771,3318087),(772,297137346941367964621597106216),(775,4501501008774590865485),(776,62127709175822),(777,3252585),(778,37178785752499914044407826),(781,133056746512539),(783,2434149150677748454006948261855266),(784,1058448728514674830),(785,48383813476369),(786,396364600662482975),(789,544997684231471129),(790,963872580207853600),(791,1040456873416532166),(792,4353927056184646000702),(793,1058472370967756987),(794,133605831123122),(845,1040455772025569327),(860,114904870944799),(878,8412683683694915084441),(973,1094495120471548102),(974,95667176218673),(975,495439944778072134),(976,62127709175878),(977,126457662546031),(978,125359158403281),(979,4501537040870480265278),(980,113813010628689),(981,113813011112078),(982,12215107647),(983,133606502392039),(984,8966104026902922125513),(985,4169256928722756689952),(986,15436464239),(987,33247747651866065744683025),(988,2398355983548618637329),(989,4353823445353052389407),(990,126454038577241),(991,35667370426252419142180911),(992,129758144102575),(993,1040456873416392902),(994,2398355985197953187869),(995,10201464921),(996,1058459725644046478),(997,129207784571087),(998,1058459725644292241),(999,4169256928722756567057),(1000,6161744005855139651682),(1001,544999334170386520),(1002,8523422700980246069390),(1003,1094503917638443206),(1004,1026940026482163865),(1005,12215238719),(1006,65889777875698621601808409),(1007,1058466323519676623),(1008,1026937277300465809),(1009,48383880593439),(1010,48383880863775),(1011,4353927049037618855995),(1012,8412692695292820635790),(1013,120410416423054),(1014,126453501706321),(1015,86871082934302),(1016,1035945575932575886),(1017,119857237327965),(1018,269902968788123804504984715298),(1019,33249260347934903160397866),(1020,1067478470241165512),(1021,119859250684011),(1022,702623118883528763),(1023,545000433883209784),(1024,101167352135703),(1025,544997683627237393),(1026,12483674175),(1027,103366643630223),(1028,126458199482487),(1029,15435948139),(1030,133055739773139),(1031,15436791927),(1032,103366643679391),(1033,12214788183),(1034,14362787959),(1035,15436529783),(1036,761200153763561526),(1037,120960977551503),(1038,4353949547791886106646),(1039,120960977592518),(1040,1040440377856114857),(1041,126458401571015),(1042,481917598943272974),(1043,102266258858047),(1044,531483586009358398),(1045,8043744274978979127376),(1046,36574175502948083540893744),(1047,2454451369739659004851612786491424),(1048,129207784546474),(1049,968374535870169230),(1050,34156212980577554080808998),(1051,118211527385238),(1052,36574359983911165934223398),(1053,4464643552723061112888),(1054,544997684231733304),(1055,129758144053391),(1056,11812593830),(1057,1044962122311065775),(1058,292766964349403167),(1059,103914385440826),(1060,102816283861146),(1061,968361891486441614),(1062,133605831139541),(1064,932341340871843994),(1065,423388398120861725),(1066,102816753819818),(1067,64987179116067311202762888),(1068,292766965087731744),(1069,50582903848991),(1070,15638077608),(1071,968375087236792473),(1072,86322065391674),(1073,2028448957264014187371642338213922),(1074,1040449725382910154),(1075,120410146979904),(1076,120410416455834),(1077,508963937799643153),(1078,292766414593564689),(1079,1058448728716075162),(1080,10201276503),(1081,120410080518298),(1082,14362542169),(1083,113812742340767),(1084,113261912449102),(1085,36573806464478319221088278),(1086,963870386419589150),(1087,96768768712846),(1088,117659958689849),(1089,1040432131183337622),(1090,125359158419656),(1091,117659958714422),(1092,113810192195738),(1093,113812004143263),(1094,932341891634380959),(1095,963869287847886934),(1096,14315123807345938333762),(1097,117660227395642),(1098,117658348347422),(1099,113260301770782),(1100,13825335360),(1101,508963937799495697),(1102,96218677297307),(1103,544992184056086553),(1104,120960977592474),(1105,98967590600768),(1106,96218006151322),(1107,133606032556210),(1108,16309330098),(1109,932356186829086879),(1110,584378730387581885042152300558),(1111,12617998514),(1112,102816283836559),(1113,986391133402873998),(1114,711652312129151006),(1115,87420771614784),(1116,87420771614766),(1117,1058448728581857446),(1118,96217939001494),(1119,102816082550934),(1120,100067236364351),(1121,100065155334207),(1122,1062978718233223343),(1123,932341340804694166),(1124,16241320000),(1125,12214788160),(1126,1094504467595583658),(1127,1040449725382910094),(1128,968388282987126926),(1129,128657491705979),(1130,127008760987814),(1131,120960977617103),(1132,128653464559646),(1133,1044962120432017583),(1134,1040432130981970062),(1135,1040443126635159694),(1136,7896143326083057901743),(1137,8486340029205837258813),(1138,8929061886975671803965),(1139,102816082608270),(1140,113257147269167),(1141,113261375512640),(1142,11678236735),(1143,292764765326147615),(1144,1040432681274720431),(1145,116560246309013),(1146,120409073860751),(1147,16309330130),(1148,113812004274351),(1149,4058499894839288782862),(1150,15704383591),(1151,977394931881607310),(1152,15704899695),(1153,824246703410585742),(1154,117659421843502),(1155,14295900304),(1156,299617156619161784526542594073),(1157,8486484158686758821927),(1158,4464643554371254550553),(1159,4243030393119402549274),(1160,792727553399988360),(1161,14564376781),(1162,968361341596418201),(1163,66528238559257),(1164,113812742193233),(1165,102816753819802),(1166,87971601793169),(1167,128649974456375),(1168,941314451910262832),(1169,797172872333721632),(1170,851216067862134816),(1171,1040450275608436886),(1172,83567246254135),(1173,837765196256469035),(1174,120410080534685),(1175,8929210537655118815386),(1176,8929210537655454359706),(1177,990912328639144095),(1178,508963937799503889),(1179,1062978719844098255),(1180,1058470169864003759),(1181,15772434587),(1182,1058466322848465038),(1183,15772434575),(1184,4169256927622640959519),(1185,4464404833902042415136),(1186,8412701704141745488026),(1187,1058448728581857422),(1188,4353949547791953354790),(1189,8486340022606284447792),(1190,711635265403674654),(1191,129204361674911),(1192,36876591447815424003498039),(1193,1067415241476407344),(1194,34156212967058508525740046),(1195,1026941125658230984),(1196,544971293200973849),(1197,134706416525492),(1198,33249260347934903160397838),(1199,4353683833214512390169),(1200,4464643520833666670617),(1201,981868287690809377),(1202,896281202939060246),(1203,103915594293390),(1204,96218677321870),(1205,7785075503138874343474),(1206,851216067862069280),(1207,7637677213477405655183),(1208,747680009636225049),(1209,396364601467789343),(1210,10604380193),(1211,4464621033075992485936),(1212,1103448437078818872),(1213,1058466323049865370),(1214,95667175825457),(1215,95667175694383),(1216,1103448437078949944),(1217,35188197744665),(1218,972895730905194646),(1219,1094495120404332698),(1220,8486326530506415726742),(1221,1040449725315760270),(1222,13960339611),(1223,4464643554372999766072),(1224,8412710711340798935190),(1225,8412710711340798976150),(1226,124806650757288),(1227,118211594494102),(1228,4501537037571341279294),(1229,99517681959056),(1230,8375353294700285845542),(1231,126456253759655),(1232,129207784399021),(1233,12416557208),(1234,120410617782426),(1235,1035928531555958934),(1236,73449991975806942420074552),(1237,1094477526070509718),(1238,4464621033075656753200),(1239,8523422700980582056135),(1240,1094477526070542490),(1241,62129655578703),(1242,990912328505090250),(1243,837756402579406875),(1244,927828388952268815),(1245,119311374598343),(1246,508958440845213713),(1247,113812742299790),(1248,508958440845598752),(1249,1094495120471548054),(1250,292766414593589277),(1251,553978492321464352),(1252,1058466322915647686),(1253,4353683833214512390166),(1254,968389926616694843),(1255,553991138517336086),(1256,121502343823392),(1257,8080619771263514771488),(1258,1094498968359362743),(1259,133056142303399),(1260,4464630040274307604542),(1261,127007620407462),(1262,14765744338),(1263,986391685037965471),(1264,508950193568473105),(1265,846779546229530781),(1266,932333094467453073),(1267,3948017612972643049501),(1268,4501487493027436552234),(1269,914281307998478367),(1270,396360202146021393),(1271,4501550550019490693175),(1272,1040449725517127830),(1273,1094490172064940138),(1274,4501537030423508926511),(1275,4464643547774251966489),(1276,4381532836666137127547448691654735),(1277,4501550550020094935102),(1278,129207784661197),(1279,129207784562893),(1280,968369587530244159),(1281,716156463458951310),(1282,932332544308986001),(1283,103366643761311),(1284,292764215570333721),(1285,963865983741968409),(1286,1099011914909311159),(1287,1089970077414260850),(1288,4058707078016749789201),(1289,102815746965565),(1291,8929264583050610270409),(1292,423388398657732637),(1293,1094503914618151066),(1294,544987237260533792),(1295,1049400842966925360),(1296,126455716888743),(1297,3800425643785434161174),(1298,5719040153687721467986),(1299,1094477526137757862),(1300,531473140380385302),(1301,48383880978464),(1302,123616834470152191827386402),(1303,544997684231815238),(1304,8966176092744169619654),(1305,113810125045910),(1306,292768064666533913),(1307,3468402267056396263453),(1308,129758144315579),(1309,113813011087519),(1310,423388398255300637),(1311,36875595084923220812709919),(1312,423388948413816857),(1313,423388948413816861),(1314,8486475169637500305608),(1315,4058644027621698166801),(1316,120410617757883),(1317,508967238280798256),(1318,262473513614047507931055063074),(1319,4464630038624838737982),(1320,35666521691354353029660703),(1321,36875705900513246224801823),(1322,941349639705297048),(1323,4243215057748501389391),(1324,531473140380483654),(1325,33249408066022474269712398),(1326,289712427268365160154757873716),(1327,824256049930616982),(1328,508958441114107983),(1329,1044962122311065769),(1330,8560329705974331457736),(1331,2398355985748245848089),(1332,4169256924873861890073),(1333,508963388580814922),(1334,3468402267055859392541),(1335,8375353294700218466342),(1336,69519654644284510375231550),(1337,1094492921246490777),(1338,549489738181656602),(1339,4501501001627026833463),(1340,133605830910133),(1341,6420115491735554424864),(1342,15839617250),(1343,1089973926376063130),(1344,549504033309188158),(1345,113261912137782),(1346,2271889873848535090615370251567138),(1347,1026942225773822109),(1348,4353949575832922734654),(1349,129207382007962),(1350,120960977617099),(1351,4169256928723025125408),(1352,4353949575832050057275),(1353,3948026620171965292614),(1354,4353949575832050294846),(1355,120960976576587),(1356,534855082268661278025188073498),(1357,972895730301067417),(1358,127008761258150),(1359,810743601982406719),(1360,304568917292938240479640084502),(1361,972895731106177177),(1362,125359158263965),(1363,118761684885575),(1364,8929206035155875692742),(1365,7785075489943191248922),(1366,837768498281513018),(1367,824258249557745814),(1368,1094504467595583690),(1369,797172872199495712),(1370,133605830860978),(1371,133605830877365),(1372,129207382007995),(1373,126454038265912),(1374,120960977158287),(1375,87971601793039),(1376,986391134678106271),(1377,1053942376617959478),(1378,544997684231462937),(1379,1040450275608510665),(1380,50033685176349),(1381,1094495120404332701),(1382,8966104026902921928857),(1383,129207448977578),(1384,129207314636970),(1385,15772377275),(1386,8560329705972183711912),(1387,534854176828931903333271257224),(1388,986391685037965469),(1389,1089973376687325334),(1390,8929215044004330725581),(1391,8929070911221921120426),(1392,65288783422205408773849233),(1393,8412701700842472407194),(1394,1094478076094898330),(1395,4464404826203917377561),(1396,725115278295760944),(1398,932332544577454225),(1399,1044962122311327951),(1400,932341891634348177),(1401,8670996651920655474888),(1402,113813011087505),(1403,1040449725382910150),(1404,127008023118031),(1405,87971601817742),(1406,833262149740863630),(1407,73450582312183786861117594),(1408,8412701696994047139994),(1409,8295785332567955545685831299907616),(1410,1058472920455176334),(1411,8080583716078216740896),(1412,47834124779545),(1413,96768768688283),(1414,932345738851197073),(1415,133606435152087),(1416,819690870134980633),(1417,1094503916765667511),(1418,129206576603278),(1419,129206576603281),(1420,1040455772025569454),(1421,73450877653768491484414152),(1422,8523368657784717893785),(1423,6604483882421463040082),(1424,113808983597127),(1425,2454451369739659000348013159120928),(1426,133055538471123),(1427,2454451369739659004851612786483232),(1428,129206509420686),(1429,117269494144196338226946082),(1430,1094503917571096746),(1431,129205167079578),(1432,62128313196576),(1433,122105197422654854925770786),(1434,2398355985747708993565),(1435,851283146058317978),(1436,102816485294234),(1437,819754099772031030),(1438,8523422707027896008870),(1439,120409073991837),(1440,128655075172406),(1441,119856968712281),(1442,133605831155925),(1443,102815746990234),(1444,113813011087535),(1445,1058449279075868826),(1446,1090000317876617386),(1447,1094503917571219669),(1448,1035927981598785678),(1449,8523418188582378356878),(1450,124807925784691),(1451,1040428282691272873),(1452,4243161012352271491098),(1453,8523422699330979070151),(1454,69823878784447326914666650),(1455,134704872964250),(1456,711654505246343185),(1457,8412701704141745504456),(1458,6899906535768877908119),(1459,846779546095444138),(1460,133055739748507),(1461,8486322025807343861928),(1462,56524034363538295227605134),(1463,71031845152639309115424816),(1464,103366643802266),(1465,102815075917966),(1466,8412701699742960402574),(1467,1094498968359354550),(1468,35667554925223303646330918),(1469,96218408771726),(1470,35737819283481),(1471,120407261962382),(1472,8523413693780991590574),(1473,1035946125889749142),(1474,1094498968963571890),(1475,8966135553749580988598),(1476,1089973926376104090),(1477,8744265658174661853201),(1478,968374536943952026),(1479,1040432681274695830),(1480,1040455773166624934),(1481,1058472916629209118),(1482,1040450824424702118),(1484,810742502202261534),(1485,4169256927623446388768),(1486,8929260061856581927062),(1487,6862837375892594237487),(1488,11031603344631304355874),(1489,515045623493308057539496787994),(1490,121510062260368),(1491,423388947809566737),(1492,125908511481958),(1493,12416606375),(1494,129207784300717),(1495,1044962121573064870),(1496,120406858768467),(1497,842269349196808334),(1498,8412557571359201657000),(1499,102815075917974),(1500,1094503917571063974),(1501,1035945567341568064),(1502,1094503917638443174),(1503,102815948423327),(1504,101716571013289),(1505,8929066404873380405418),(1506,13825089553),(1507,101717040857255),(1508,1035923582007836718),(1509,121510666354899),(1510,7453268316782458159133),(1511,6862733787603606634521),(1512,837755298839748666),(1513,1226679837741495606097674426274549346397913122),(1514,62265435517692798535581728),(1515,102816283967647),(1516,968376736504078478),(1517,986391685037899935),(1518,94018915745942),(1519,968374536675516570),(1520,8929066404873380380826),(1521,33248928387619565297066001),(1522,50583440973856),(1523,1094495120403939471),(1524,70125667458940372104904840),(1525,12214329398),(1526,12214984767),(1527,102816552321087),(1528,819754099772031039),(1529,100066027626524),(1530,1058470170803527855),(1531,102816149790865),(1532,129207382007965),(1533,508963937866612783),(1534,4464621031976145002543),(1535,1089990967195295774),(1536,517972787932479526),(1537,50583440990233),(1538,36876591447815424607707186),(1539,1094503917571219657),(1540,1058432781971808286),(1541,8929061902373466046630),(1543,96218006151318),(1544,4169459615996366561297),(1545,4353895520541424082966),(1546,117659958689855),(1547,86871082803233),(1548,423388398657724445),(1549,7600878243190485016591),(1550,4501537037571341140015),(1551,292768064599359517),(1552,4058576456583313965070),(1553,4353827965996922167366),(1554,508942495779250208),(1555,50583642505248),(1556,13960339627),(1557,1260141845240417814580653181965704317525884962),(1558,8670996655768945770638),(1559,4353895520541424107599),(1560,851281496925184150),(1561,8486475169637231820950),(1562,1035945575932321934),(1563,85766202204185),(1564,11812593819),(1565,96218006151325),(1566,824246703410593945),(1567,8043203802885144182813),(1568,98967590600824),(1569,1058472370632253582),(1570,8634098664021563957402),(1571,111613048217770),(1572,1058449279075877039),(1573,1099011914909573335),(1574,990912328102273181),(1575,129207784562858),(1576,423388947876945949),(1577,129207314825403),(1578,8929246549407895470222),(1579,1094478076094898346),(1580,18777373889419200718953653516160606242),(1581,7932924197298468274200),(1582,69823878640316744065187990),(1583,1049400840886288401),(1584,4464630029828476837910),(1585,8523413693231168676009),(1587,127008761110703),(1588,1067415241476603952),(1589,1058470169796796582),(1590,1035914783298019358),(1591,1040418382992457758),(1592,8523364137141049614495),(1593,8375664084311025746090),(1594,102816485359770),(1595,133605361377451),(1596,810742502202212376),(1597,1053941280395296874),(1598,927840490828922958),(1599,8486430115490425069607),(1600,549472143847800858),(1601,128658296397871),(1602,102266259095598),(1603,981870484633411611),(1604,4058499894839288782865),(1605,3947882487940049616922),(1606,3948017612972643278879),(1607,96768767647783),(1608,128655343706227),(1609,1089997561647743031),(1610,4058549434985549742094),(1611,711654509138894875),(1612,1035926881885814886),(1613,33247636971401623487373329),(1614,1035927977906790439),(1615,67078129041470),(1616,3947868970543292342289),(1617,8966144560948835467414),(1618,1094495120404390089),(1619,15772377231),(1620,6309281903255759478822),(1621,2398355985748178755609),(1622,355810761995763743),(1623,2398328957002045448209),(1624,10603733055),(1625,10603716655),(1626,128656685785135),(1627,1099011913835569335),(1628,3800452665383265624078),(1629,3468402267055859392538),(1630,117657945374752),(1632,87971601760401),(1633,824246703410585745),(1634,292768064666468369),(1636,129207784661162),(1637,788217906391654545),(1638,963866533296611361),(1642,2373324208112046637570627813646370),(1643,963873130366378017),(1644,64684430819011534462058544),(1645,133605830910135),(1647,529894859446152868252755656760),(1648,6044430440735662447284741625708582),(1649,127005875372207),(1650,6863017558368784269427),(1651,1040455773099253879),(1654,549504033309417534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8c3a18b170c91 0x335c41783930732 0x1d8c28785350e16 0x13d43ae872107d6) (w 0x10e2287c00b0eba 0x10e61f5850f0a32 0xacc29ac223115d 0x335c66c82e91102)) (q (w 0x13b425487210872 0x235a21cc00b0a1e 0x11643aa85b70a9e 0x30ac249850b08b6) (w 0x161c2c487430a76 0xe64159822f0506 0x20bc17482eb0742 0x170c3b18575046e))) (q (q (w 0x13b428c84a90872 0x1d5c39a800b0a1e 0x7ba005c7210d86 0x1d0c0288237836a) (w 0x7fc36c81f50a3a 0x1c8400582090c92 0x13408744398eba 0x57457887428a1f)) (q (w 0x58c26184c5060e 0xda4288430789b6 0x144649f82368987 0x1c840ff86d90eba) (w 0x130a2a4c00b03ea 0x26cc24084970842 0x7c402887430732 0x1cd4262830702ba)))) (q (q (q (w 0x80c0fa81630eae 0xfac21c82090c92 0x2c0ff86d9199a 0x1d6c3b184db0e42) (w 0x128c548876082c7 0x10e41f5854902c6 0x220466f41638eba 0xb1c161888f02ce)) (q (w 0x6cc5b381ed0566 0x1b640fa81630e16 0x2c104864903fe 0x319a0b1c75d0e42) (w 0x58c40a880f09ea 0x2c0ff86d90eba 0x168467641638e42 0x2fdc385430782c6))) (q (q (w 0x7fc36c81f5060e 0x1c8400582090c92 0x7fc67386d8860f 0x203c18387210016) (w 0x12443f4421860e 0x129467188148873 0x7fc36c81f50842 0x58c27687210016)) (q (w 0x15c0f7400b860e 0x1842183c1b502c7 0xd7431944218682 0x15261ac838c89eb) (w 0x2f5a005c00b0ebd 0xb3c385858b8362 0x1c8416986d91962 0x6c436c45c38016))))) (q (q (q (q (w 0xb3c385872105a6 0x14c0f946338016 0x2ed23abc1670d87 0x170c3198757177e) (w 0x30541698cb10db2 0xb3c38587590e42 0x7d44a1400b8016 0x18ce16782e68b87)) (q (w 0x141a3abc2cf0b99 0x18d41e1484f869a 0x5742fa46358aba 0x23604685ce90ff) (w 0x159a440c2cf0fcd 0x179c2ea43cf879e 0x179e1d18c108acf 0x216246bc2cf121d))) (q (q (w 0x16843ae490f8412 0x1eac5d2838c942b 0x2bc62d0875695d7 0x2a025cbc59d0ec1) (w 0xd1c27c4ba58b46 0x132419084e689f3 0x17044a444c9898a 0x21c04644e783be)) (q (w 0x2360a584c4810f 0x12724a4c2cf1839 0x1140f34bbf8bf2 0x152c1e7854c981b) (w 0x175c2fc8629093a 0x185c04643cf8baa 0xb3c14b408d84e6 0x128c2b48b3c84e7)))) (q (q (q (w 0x127604186a6852f 0x25522a5c2b311ad 0x128c26b4617807e 0x24fc0158b7492ab) (w 0xbd42f14b3d8a12 0x1784306842a85eb 0x72c0ea85068857 0x18362b787608bc7)) (q (w 0x2ada531c19714c5 0xacc4224c118946 0xa5e2898296982b 0x16442ca83d30ac9) (w 0x30ae26d8bfa983b 0x1202591c1ff1645 0xb3c3d34c6588b2 0x8f41218264997f))) (q (q (w 0x33364ec8760998f 0x792667c1671815 0xa42f14cd1897e 0x202c47e878699a7) (w 0x336613c82e699af 0x1e6266ec2790d01 0x17d266fc5730af2 0x6c41aa4ce78426)) (q (w 0x33a603f823286ab 0xbaa675c1fd1089 0x31b2677c275040a 0x6be46c86b3035e) (w 0x31b624983f10889 0x273a15fc5f3057d 0x25a22f9c4930876 0x120437f4cf180ae)))))) (q (q (q (q (q (w 0x33d618487be99e7 0x1eea67bc0130175 0x105c5144cf98b02 0x23ac2e64cfb860a) (w 0x33fe28c876c99fb 0x340629185190e9d 0x2f1432383990ca5 0x16042be86fa978b)) (q (w 0x69410581ee9a07 0x341e59886fe9a0b 0x306c34e4d098de2 0x24a458886609837) (w 0x24a44c186649623 0x20c042865a9253 0xb4c32f498387de 0x25043b64d0b8cca))) (q (q (w 0x213e289884e9283 0x34362cd859f0f21 0x8ca579caf30a01 0x14a44ae4d0f8122) (w 0x1eee13c87ba92bb 0xa0c14082bd0299 0x34460ff87b305d2 0x3aa689c45f184d)) (q (w 0x286434b40eb8606 0x345613c87b29433 0x31b62e685b918d9 0xaa268bc8f70f01) (w 0x16643a841c38386 0x7fc5254d198e9a 0x346e5e284969497 0x1c8a68ec53d0ed9)))) (q (q (q (w 0x167c3a64d1f952a 0x147c3a74d218e8a 0x9e431f4d238a56 0xb9c0fe8d258cae) (w 0xd742834d2785d2 0x1c7c02186429a53 0x34b62cc87789a57 0x1b5c3738a570dc1)) (q (w 0x20a43584d2f8db6 0x34ce240872c9a63 0x279a599c5ff1665 0xaec1734d3588be) (w 0x119423186009a6f 0x1a7466c86b69a73 0x3242d18c6c9a77 0xa6c0ed885898db))) (q (q (w 0x1cc30a41db8b76 0xa6610982988537 0x1aba30ac9c50d11 0x31c3444d3d98de) (w 0x5ac6054d3f8e8a 0x175c69c84929817 0x350650e82e70502 0x12c625884ad0b1d)) (q (w 0x163e34085750d31 0x271a222c48d0889 0x4944774d4384e2 0x77e0ef82589a8b) (w 0x34343b585990edd 0x35260d582ac9a8f 0x33363aa8ccd0ec5 0x31d201cc03901f1))))) (q (q (q (q (w 0x3e26a5c15b176a 0xb544924d4d93a2 0x128c4804d4f824a 0xb3401c4d518f6a) (w 0x354e01683768073 0x3da6aac07901e9 0x9aa6abc0770596 0x17cc23f4d598316)) (q (w 0x24ac3c9447f824a 0x24ae1288cac8be7 0x1d426adcc9d1959 0xa245704d5d8ade) (w 0xa1c10f885e95c3 0x1eee2b987ba9abf 0x3e26b0c03300cd 0x57c2fa4d539aa6))) (q (q (w 0x35962cc86b49ac7 0x359e09781350c71 0x183666f860d0ec5 0x16526b4cd470b99) (w 0x35b613c8d6b8832 0x35be3c7859f0ed9 0x2caa67ac58119e9 0xb045cc45f98bf2)) (q (w 0xb4c6624d71858a 0x337666e8698998b 0x35ce37882790ea5 0x35d659d82791881) (w 0x340c3ad857f0de5 0x340e66e82e48de7 0x25f26bbc45f0901 0xb2c5564d798212)))) (q (q (q (w 0xb4c1744d7b859a 0x1adc2b886ae9afb 0x360606581089aff 0x30126c1c12f0d11) (w 0x1cf44314c05842e 0x1e3a6c2c6cb0ef6 0x546b04d879052 0x362e0c581709b13)) (q (w 0x29ba6accd590179 0x144c5794a6f82ba 0xb1c4514af38602 0x363e46585cc9b1b) (w 0x17da6c8c2330e45 0xd141cb81610766 0x32e41dc8c0107ee 0x15c418484190996))) (q (q (w 0xd1608d868482c3 0x1a121d9c1a1147d 0x167438243b988be 0x132e0e5815a87ef) (w 0x17de2bd85770df5 0x28fe2fb8c930e01 0x324e55685a118f5 0x324438c85a10f21)) (q (w 0x1d842cc875c9b27 0x365e40b85cc9b2b 0x366638485a10e99 0x366e18484191451) (w 0x36763b885750de9 0x367e38d85a10f25 0x368635885a10d3d 0x368e08d81230c71))))))) (q (q (q (q (q (q (w 0x36963c9859f0ee1 0x176030805d06ed 0x369e37585a10df9 0x36a638b81a10f1d) (w 0x2b5e04c8ad710bd 0x2d866d18b610c75 0x368e38480450d3d 0x1e1a5cfcb9f0e2d)) (q (w 0x167435a4dab8aee 0x1a7c2d186a89b5b 0xdac00a83a89b5f 0x1d4a6d8c06b00ca) (w 0x1c6a4f7c6f113de 0x1d4a6d9c6eb0aea 0xbe456b4db58ae6 0x19dc099872c9b6f))) (q (q (w 0x166c2d187189b73 0x49408f86649b77 0x1c342ce876e9b7b 0x4cc32d4dbb9b76) (w 0x168c3314dbf824a 0x15d43cb4dc18cda 0x11fc3b64dc38dfe 0x166c33c447f8ebe)) (q (w 0x168c3754dc58cda 0x37142e64dc78dea 0x372e3be815a9b93 0x1d4a6e6c3090f11) (w 0x1ac26e7c6690852 0x1d9c0ad4d659aca 0x374e214871a9ba3 0x1ca2326c64d02b5)))) (q (q (q (w 0x73c5584dd589b6 0x374c3314dd7965a 0x3766240876c9ba7 0x12546e783990f8d) (w 0x4c432d4ddb8926 0x47c31b4ddd8246 0x1d0a6eecddd0c76 0x15cc3aa4db59b6a)) (q (w 0x15cc3454ddf8ee2 0x15cc3cb4de18d32 0x4a434a4de38ebe 0x3341564de58cee) (w 0x1e3c2d087169bcf 0x122618484889bd3 0xe841b183d70375 0x16843c34deb8fa6))) (q (q (w 0x11646ed4ded8e26 0xdb40184def889e 0x37ce267840e9be3 0x26f43f685710f2d) (w 0x18bc2064df5892e 0xc545d485551bef 0x1c6a6fcc4bb13e2 0x10d26fdc7130ae2)) (q (w 0x15c43c54dfd85fa 0x15c432b4dff8ade 0x173424b8df50fda 0x38062bb87989beb) (w 0x37da701c56f0cad 0x2bd26fbc3151752 0xd644324e0586b6 0x18bc3e1885d142e))))) (q (q (q (q (w 0x12ec18a8ba915de 0x1141cc83828f87 0x37da703cdcf10bb 0x5446054df78976) (w 0x37fc700878c9817 0x382624087949c03 0x1e5a268c4b509a1 0x38363ca8e0b8ade)) (q (w 0x10326aecd5d0ea5 0x6dc2844e0f862a 0x285650a870a9c23 0x1fcc1cc8bd50e89) (w 0x1c242d1874497ab 0x27364e687169c27 0x102c207832d0869 0x1c6c5e787129c2b))) (q (q (w 0x1d3c70689f4979f 0x385e18a87e89c1b 0x1c3250cca190edd 0xff42b64bd197a2) (w 0x12f41c143fd92b6 0x27ec35744bd97f6 0x125c6f5849292b7 0x23ca6f5c4db0ae2)) (q (w 0x217c20580b907c2 0x8045fd4e198132 0x1db270dc4db0746 0x134a54ac795152a) (w 0xc6270ec16b0326 0x1a3c0ad4db79b6e 0x195c2e887969c3f 0x38862bc86a68ba3)))) (q (q (q (w 0x1d7a711c5710ee9 0x1a52712c6770836 0x2222713c6390746 0x15f434548898196) (w 0x106c3854e298d22 0x26f438b4e2b8cc6 0x15458a4e2d8c82 0x2dfe0238b7e9c5f)) (q (w 0x38c6023809b0221 0x1f525e7cbcf0cc5 0x23dc6514e3380aa 0x1e4a71ac3c101b2) (w 0x940884e378ae2 0x38ee04d8e39821a 0x19403583370035 0x38f6065810c8037))) (q (q (w 0x25fa16bc09b05ad 0x12d4197497f83b2 0x10e61058438865f 0x35ea4c1c24f1305) (w 0xb3c14e4d7b8592 0x322e1678c8a853b 0x2a4a243c4871971 0x11e451e44838906)) (q (w 0x39e09c80e6947b 0x29424f4c59f13d1 0x15cc4864a518b02 0x2a4e10e8afe921b) (w 0x287257fc2d11955 0xb4c3dc447d88fa 0x28761688cee8f73 0x33d2655c5751ad9)))))) (q (q (q (q (q (w 0x90c6184cb98a4e 0x187e256861e9863 0x130a4a4c5a11291 0x12e414b44c3895e) (w 0x292e2958a4a852f 0x257260cc4791831 0x484675495d85ba 0x32be0908cae99d7)) (q (w 0x3012677c2dd1a29 0x167c1d94c058b36 0x33d629581e28767 0x27d268ac2d11285) (w 0xb7412d448b8916 0x214e23c885293eb 0x6ea69dc5cb1a75 0x11e44ec41bb8962))) (q (q (w 0x155e251855688f3 0x25da528c2df14a1 0x160460249778a36 0xece16783b2980b) (w 0x122a60fc2cf183d 0x17240ed448b85c2 0x214e08d885283b7 0x24ba688c2d31a21)) (q (w 0x4145ec4d6d8052 0x192c22f8638820b 0x73e0e7815a9c7f 0x192632485730cad) (w 0x1902720cbc50921 0x16743314e438b3a 0x198a723c6791c8b 0x192a724c6750b42)))) (q (q (q (w 0x23ea725c6410b46 0x1942726c03f0402 0x393e0d08da90402 0x792668ccd11135) (w 0x36ec2e64e518a3e 0x39560c3815a9ca7 0x19d272bc39d090d 0x22ea3aec75d083e)) (q (w 0x5b446a48bb82ce 0x396e1678e2c9cb3 0x1d3a385c4190e15 0x1e8e3d187890a4e) (w 0x1c6c3cb8cbf0f19 0x397620c8232997f 0x310a72fc7a70f19 0x8043274e6180ae))) (q (q (w 0x14c5ec4e638f12 0x137c26e88629ccb 0x10a41d1863689bb 0x333e0a88cce90c7) (w 0x2bbc5c8818d0f85 0x399e1e0844e8f87 0x592563cac70601 0x176c10c85e90002)) (q (w 0x12bc27b41658292 0x8ac0bc81650956 0xecc64581e70382 0x32429281a1104a) (w 0x1adc3e986ae82cb 0x168c3b442198d66 0x136c44d44ab8e26 0x17a63f3876889ef))))) (q (q (q (q (w 0x226e38b851b0e25 0x39a644784191881 0x283a6d6cdad0d3d 0x1c5a556caad0b3a) (w 0x39b63ca8e6b8b3a 0x39be3cb84190ebd 0x1e64738c59d0e35 0x10645cb870a9ce7)) (q (w 0x203c72f4b979ce6 0x39d660987089cbf 0x39d42d08c130e99 0x1c2e385871a9827) (w 0x38ac6cf85a10eb9 0x39d64e0874a8ebb 0x1140b2c2cf02c9 0xf041ae8dee9cef))) (q (q (w 0x1e5c28d878c9bdf 0x39ee1ae89869cf3 0x2f9a3e0c50b0f81 0x39f663b81ef1616) (w 0x309273fc049046d 0x36fc3504e81850a 0x26f43214dbd9b7a 0x2f22741c2d30e5a)) (q (w 0x342c74186d3050a 0x1a4019813e9793 0x4c4321406d80da 0x4540298b729d0b) (w 0x4cc3314b739b7a 0x26244d54e878e0a 0xa1431549898446 0x3a2e1ae8b069d13)))) (q (q (q (w 0x172c746c095117d 0x303a747c72d05aa 0xaaa607c115012a 0x33461e4e9192da) (w 0x4bc09286950d66 0x280e0268a029d27 0x280c32082091295 0x39c357494b812a)) (q (w 0x310a74ac6910c9e 0x34c5804e978096 0x3a664fd87289603 0x4d40928c2b1d29) (w 0x123e0ff848f025e 0x1fc04d82330e41 0x3a6e02381129d2b 0x219c4974e9d91da))) (q (q (w 0x3a5439087231446 0x2f2474e807f0136 0x23b406b872f0e52 0x43c023864290cf) (w 0x35c43381150262 0x1c7a098cd0b11da 0x4ec74148679382 0x1b4c0988c3d022a)) (q (w 0x36da098c8ed01ae 0x9ac09b80551b16 0x2f64206828b1c76 0x10a439086650132) (w 0x23b409884110832 0x17144fb8d0a8263 0x4c416986e109b6 0x4ec06b8c3c93ef)))))))) (q (q (q (q (q (q (q (w 0xb4c4fb859711da 0x2f3433f45978262 0xa408a81370902 0x2f6471d88b9004a) (w 0x165c21489051a16 0x4c6476813105a6 0x18d42cbc5b308a9 0x12940178a0d120b)) (q (w 0x27de50d82ab0562 0x4c411182d701ae 0x33c4433413191da 0x2dc415882c7176a) (w 0x1c8a5e4c1b10e4e 0x34406e8685054e 0xb1c6a542a79792 0x2dcc1534bc9855a))) (q (q (w 0x1fc40168bc8854f 0x6c438f805719e2 0x1fc04c87211446 0x1a126dbc7290e4e) (w 0x2f2406880dd187e 0x9ac0d8872702ce 0xd5261fc0ad1b6e 0x30fc1534db78592)) (q (w 0x50421c815a987f 0x9ac70c821d02ce 0x3a3404c80ad04ce 0x106421487210cca) (w 0x38666db87270822 0x30fc607811b0b95 0x36dc3428e19054e 0x35c0298b6c854f)))) (q (q (q (w 0x172c61fc1b1117e 0x2bf45134e1985aa 0xb1c012815b02ce 0x6c462b82b10586) (w 0x38641534e838446 0xa145e741318262 0x396a153c2cf0cc6 0x201415380951406)) (q (w 0x4c438282d50b96 0x252c6e942a7859e 0x252e16a85cb059e 0x252c1538c0f1d0d) (w 0x201438282d50b96 0x7aa098c2cf0262 0xb241318143041a 0x2dc4158810f1792))) (q (q (w 0x1df40d880d700a6 0x1b942e58e8f117e 0x1cb438b82d305aa 0x4c61678131054f) (w 0x1c8c497835910cd 0x252e390872f0466 0x252c4fbc22313ed 0x1fc06b809b179f)) (q (w 0x396e0178b069c33 0x101c44283a70715 0x3a3e1ac845708aa 0x120439584591571) (w 0x33f667e871f0b32 0x33f4747c04b1d1d 0x190c2b88d1f0e4e 0x167c3914cfd937a))))) (q (q (q (q (w 0x1c7467e8dea9a3f 0x30643914cfd8e4a 0x3a7606880dd0d0a 0x1994214809f19fa) (w 0x10a43948e190d42 0x3a6a67ec7b50cca 0x12c0364e1981ae 0x1c7c1c98a211b16)) (q (w 0x20ec4e0849712e2 0x1ca44de86430ae2 0x33f470c86650852 0x199421489bd0c86) (w 0x25c623c872280db 0xb244084cfd81ba 0x4a46de86851c33 0x1b6332806d022a))) (q (q (w 0x4ec70dce1b0c85 0x3a6e39480d7187a 0xb2409e80331a99 0x26474e8bce9a9b) (w 0xe843004e9d80fe 0x124c24b85610c1e 0x1cac2cc849b0fa6 0x1c7c002804b1886)) (q (w 0x252c4e08089011e 0x1afc392871d0e42 0x1cbc39489bd0c86 0x1f6407880ba800b) (w 0x23e1ac886908aa 0x2f24144801310ce 0x11e43918e5b055a 0x190c74e8727000a)))) (q (q (q (w 0x3a744c4872f137a 0x33f40068e9b0d42 0x1a8474e89890e5e 0x32002c00d1d36) (w 0x25c439745619c36 0x252e1448cf68c1f 0x25c65e481ab1a95 0x4c570813d15ad)) (q (w 0x183c1dd89710512 0x26243978cfd0ac2 0x106439080990816 0x1ca439380050822) (w 0x2a043d5871e800b 0x3e43958aa50b32 0xcc225802f004e 0xab415582230e5e))) (q (q (w 0x25d408d86850592 0x4543938c3d0d42 0x46c06886848ac3 0x142b080d70d42) (w 0x4c4394857100da 0xa1431b40058f6a 0x19b2036cc25137a 0x270411986691262)) (q (w 0x3094142866b0cf2 0x158603f809b13ee 0x1584089804700d9 0x15860028131001a) (w 0x1962307c5711b91 0x183c60c82231092 0x2c8c3348e8f0cda 0x309414286710cb6)))))) (q (q (q (q (q (w 0x212674086728cd7 0x19ae04f806d0cd6 0x24c65fe850b0b6d 0x12c6218a890ce9) (w 0x309414289c10cd2 0x116455c86749793 0x37242e684930b32 0x380461282850cf2)) (q (w 0x1ed42b0866b1312 0x15860028131001a 0x196c32c8c190cd9 0x11e433c466b9d02) (w 0x11e43c54bfd8cda 0x3743354cf78ed2 0x158400680d701a2 0x19d22b0c0050262))) (q (q (w 0x2d0c5fe8a1b0c62 0x20ba318c5710852 0x18c2335c1ff10c6 0x2c8c6e786711d1e) (w 0x18c621488750cd6 0x2ff4431c96d18ad 0x7fc31880dd0056 0x2d1c0a146318852)) (q (w 0x44c0868047004e 0xc3c4348300968f 0x2ff41dd8e0710d3 0x10a43388b470cb6) (w 0x21d420683030816 0x3745fe4cfd8822 0x1ef4318898919fa 0x343da85610852)))) (q (q (q (w 0x19622b0c0050262 0x4bc0998dbd1c32 0x15860028561022a 0x44c09d80551a35) (w 0x192a318c095187a 0x1aa25fec65513b2 0x2f524ecc6b513b2 0x9c24984970fe2)) (q (w 0x7fc60a82ad005e 0x18c404c89f713b2 0x1ed400680050ac2 0x4c45fe8d4d0262) (w 0x158404c89f70f6a 0x17345988d188c63 0x2f56497835d06b2 0x4c43da89bd0c62))) (q (q (w 0x158404c89f7101e 0xab40db8d688c63 0x7fc60ac96d17fb 0x33f6700800d0f6a) (w 0x115456b83530fb1 0x124c5c184590776 0x32a41568b3f011e 0x5740b88d8b02a6)) (q (w 0x30941378bd504d6 0x380400681ff0f6a 0x1584318898919fa 0x1d12318c131000a) (w 0xe4c6a3859b0f96 0x2c8c50c87e30b9a 0x203c43184a713b2 0x24c2431c1ff0132))))) (q (q (q (q (w 0x1f4c249855f08b2 0x9bc13d49d9801a 0x262467b8c2513b2 0x34406e802b10c6) (w 0x4c400687b501ae 0x9ee3188561000a 0x17fa318c2230c69 0x1f4c688849307ae)) (q (w 0x1f4e3f1839f0742 0x1ed404c89f71999 0x1d442cd874490c7 0x26247008c1493b3) (w 0x140ff87b510c6 0x10642b08131001a 0xd643a1486384f6 0x2644fb892f1646))) (q (q (w 0x23d647a81128e87 0x2b5a50ccd2d0f01 0x25c44428289002e 0xeec23885cd1432) (w 0x6dc4978a4908aa 0xd746ca4017805e 0x252c0a04ad7925e 0x28624a5c2891ab2)) (q (w 0x252c4b884b71a52 0x2b5c20583bb11e6 0x5c1588b3f0b9a 0x1d0c4c48e0111ea) (w 0x4c400687b510c6 0x10642088561000a 0x264005401784f6 0x2da42a989308e87)))) (q (q (q (w 0x33344d3840b0542 0x3743a1898919ee 0x104420c8017001a 0x1409887b504f6) (w 0x2a0435240178ac2 0x1ad455285990f56 0x9c11186b101f2 0xaac01781b70042)) (q (w 0x35fc35682c9055a 0x15840988c3d0cfa 0x5c092812f022a 0x34433e427b800a) (w 0x4bc092827b01ae 0x28d2002c005002e 0x24bc01782ad0566 0x27dc3ca8c610eda))) (q (q (w 0x173200bc2850ebe 0x1a54164844b1ade 0xafa13dc76d1832 0x2564249823901c6) (w 0x23bc0fb8593014e 0x1fc00b809b0d66 0x1dec3658291001a 0x25c40bb87890ae2)) (q (w 0x9ea00bc2850efa 0x116452042398ae2 0xab213dc02f08aa 0x1acc11c827b1a9e) (w 0x19dc1428017168e 0x1cb43da81310f8e 0x383200bc0050f12 0xd741ac878f0b32))))))) (q (q (q (q (q (q (w 0x1acc3ca847f125e 0x26404a8e6f13ee 0x1cb400687b500fe 0x2ff41598cc48473) (w 0x4246bc88f50ca6 0x1cb4098800d0f6a 0x262400287890ae2 0x1d3c022816084f7)) (q (w 0x24bc1ae83590f1e 0x1dec39e86cb0ebe 0x16643c741618f2a 0x35f40fb8d4088ff) (w 0xacc34a808f0e9e 0x1b2c72d82ad167e 0x362c0bb877b0e7a 0x1e244c4816104d6))) (q (q (w 0x1df44b88289001a 0xb24225878e811f 0xeec18188f31802 0x1044205840d0176) (w 0x5746c5808f134e 0x1acc54a816104d6 0x8e44c4879504f6 0x1ed44b880170512)) (q (w 0x1df43968131001a 0x5e00287890ae2 0x30643e380991cdd 0x1a543b68a951312) (w 0x35c06880dd0d66 0x15c409880170f6a 0x36e200bc0050f12 0x1cb400b81151d26)))) (q (q (q (w 0x3a546f54005800a 0x5e39487250e3a 0x124c38f84591141 0x2eec514408f9382) (w 0x23c39141618e3e 0x37aa00bc01702ef 0x3094142866f0cce 0x1da456486908473)) (q (w 0x9ee72985410472 0x30945e482850cf1 0x11645458dec8ac3 0x8e43488a430b9a) (w 0x39c13d85610a82 0x203c43a801700da 0x4c400687b50136 0x3a3c4334017800a))) (q (q (w 0x26f432187e70e46 0x1c1433285710852 0x183a13dc7270e52 0x309411c82850a82) (w 0x15862f487128473 0x8e46e987e71685 0x15c442442398ac2 0x2c8c33442398472)) (q (w 0x309414286711d1e 0x3a3c6e7406d80da 0x10a4338866b1646 0x17a6591874a8ac3) (w 0x9ec11c856100d9 0x343da8017013e 0x5da00bc0050262 0x1b620c87050fce))))) (q (q (q (q (w 0x5de38487e70e89 0x17347258e9711a5 0x10644de8b2302ee 0x106460985cc82ef) (w 0x2c1c1ae83591cea 0x2c20c806d02ee 0x1fc00b8099101e 0x14098800d0f6a)) (q (w 0x22dc27b8642802f 0x1e74006882f0e52 0x44c0238055178a 0x15c43f3406d8f6a) (w 0x1ed439487050e46 0x8e611c800c82ef 0xe4c1cc8b171c25 0x173472588d317f6))) (q (q (w 0x136c2b881ff137a 0xe8c58b8e4a84f7 0x20bc27bc8d30726 0x158442e8e128ac3) (w 0x103418189fb1b5e 0x9ec20884190016 0x2a9401c460f83fe 0x19ae033820f002a)) (q (w 0x1fb4025813d0066 0xe643a587750726 0x1d0e5648691092e 0x2c9c38985a30889) (w 0x1064005840b0762 0x1da406487430822 0x8e430787130d5e 0x1b400687b502ee)))) (q (q (q (w 0x1b600280170262 0x1cba222ce8b0e55 0x10640058ca31522 0x1ca43828571011e) (w 0xd64583408f8e4e 0x11c452186888e87 0x1d341ae845508b2 0xe643a187090b42)) (q (w 0x15c40ff85cd17f6 0xf045ce474389b6 0x1064005879d8816 0x1d0e00687430822) (w 0x11541ac8b310e95 0x21a42f4484993a2 0x2c205840d0776 0x1dd442484110832))) (q (q (w 0x5c036808f0e86 0x14098800d0f6a 0x2a946aa8300802f 0x12c33583a7074a) (w 0x247431b406d8066 0x30ac357408f987a 0x1ab403686a50732 0x23c6de89750cfa)) (q (w 0x4bc09a81250266 0x340bb808f83fe 0x3a143324177822a 0x45461e891d0bd3) (w 0xe640fa8c2a8cd7 0x115438f80291b62 0x1a14238803300da 0x36f44ba86a10236)))))) (q (q (q (q (q (w 0x3439387290cd6 0x4540478177022a 0x14098800d002e 0xe6458b871e802f) (w 0x26f432184970726 0x2c5668664811f 0x23c20884190852 0x1674391872b0e5e)) (q (w 0x1c1474c85a30b42 0x1064205800a811f 0x4a433241778822 0x32c0888685012a) (w 0x16da335c025022a 0x83c0e88015154a 0xe4c285806b00ce 0x1d0e0068c2b12ee))) (q (q (w 0x1c8c2d18a710e51 0x1a8408d868501a6 0x1ed404787050cd6 0xd161a286a0811f) (w 0x2a9418081d500b9 0xc3c0358067041e 0x1fb43a5813d0716 0x125c53983930732)) (q (w 0x8e42e688091bfe 0xb43b48ac90d22 0x27ec3ba8025003e 0x4c43da8017011e) (w 0xf046ff405d800a 0x274422785cd1012 0x1ed400b802d00ba 0x84c14e405d8262)))) (q (q (q (w 0x2c5c3c389a70342 0xe4c1cc87ed0e96 0x1ef4593800b0132 0x27ec389805d0832) (w 0x23c060800d0f6a 0x1760988005002e 0x384c7258bc517c5 0x44418185610276)) (q (w 0x370404c860f081a 0x104420c84290016 0x83e0ff84ab04f6 0x199c32d87d30cb1) (w 0x3094142866f0cba 0x273c1d889d28473 0x1fc11c80990016 0x168412086508473))) (q (q (w 0x1a213dce2d0c8e 0x9a2034ca211b16 0x1164284844f0aaa 0x1674521874d0ea2) (w 0xe3438486890b42 0xe6411c827b00d2 0x26f45fd826f0726 0xb40ff84db184a)) (q (w 0x34c06c802b003e 0x23c012805d041e 0x4c43da800d000a 0x238c42c4069802e) (w 0x34c0ff80690e26 0x23c012805d041e 0x4c43da800d000a 0x1ec44ab4069802e))))) (q (q (q (q (w 0x391c7248def0782 0x1e7411cc0990ce2 0x104420c84290016 0x9402e820f00d2) (w 0x23c00687b5005a 0x1760988005002e 0x1962034c6150e11 0x256c107c0cb012a)) (q (w 0x8642af874284d3 0x25d406f86af0d5a 0x1ed413481111b7a 0x4bc08a800d03fe) (w 0x23c02e8133024a 0x9400f8131000a 0x123c0064219802e 0x123e069867c84f7))) (q (q (w 0x9413482190222 0x4cc092812f022a 0x5c047805d04f6 0x86609887b5000a) (w 0x83e012820f0221 0x83e107848f1b5d 0x4bc09281330432 0x5c047805d022a)) (q (w 0x1b200bc0050262 0x39bc4e8405d827a 0x1e541ae898708aa 0x16842ce876d0f1e) (w 0x4c43da89fb0b46 0x5c3c480050e2e 0x23e538878880db 0x310c65289cd12ad)))) (q (q (q (w 0x168c3b6877d0482 0x16743ca85a10f1e 0x118c59942198e2e 0xba43f28493072a) (w 0xae43bd873d0d96 0x8e44e68b8284d3 0xa0413484111cde 0x1d3c173895908fa)) (q (w 0x1acc34a82b90432 0x168c3b680d901a6 0x1b40168025011e 0x1c5c3968131001a) (w 0x1ee2002c005002e 0x39c359406d850a 0x4d409286950ca6 0x5c3968005025e))) (q (q (w 0x16842228722800b 0x2f3c38287a70b46 0x44c03f88330e52 0x6c45b6401780a6) (w 0x335c62187a2811f 0x12ac7448dc08433 0xd646098dec8473 0x173411c8b0706ba)) (q (w 0x5c047800b0432 0x1fc04a880f10ea 0x4c402981131066 0x2a243954017800a) (w 0x1cbc28d816718d6 0x88c25387291146 0x1e8a047c1b10562 0x25c211cccd7189e))))))))) (q (q (q (q (q (q (q (q (w 0x31ac2818167096e 0x7d442042698362 0x6c415682b305d2 0x9a450c897102ce) (w 0x380404782390b9a 0xb0c1638223094e 0x23e0d882ad0562 0xe84300827f1605)) (q (w 0x56a13dc2850fc6 0xe403384458026 0xe4c0248033027a 0x19223ec7e31bea) (w 0xcc09e8039088a 0x1dd40fa82090c9e 0x19cc6af847c888b 0x117c22d869104f6))) (q (q (w 0x1da4249845908ba 0x1ce43638dff1012 0x9ee2b887750ee6 0x11c433988e312b1) (w 0xf0465184530132 0x124327447d8eea 0x1a441758209088a 0xec4529845908be)) (q (w 0x1ef404c8d5f02ee 0x11f43b4827b0b12 0x37fc6fd85711afe 0x23c74c85cd1012) (w 0x144c02f83ae84f7 0x7bc1c687ab0062 0x6d41ad850700ae 0x2b3a02fccd70f46)))) (q (q (q (w 0x11161ae8455036a 0x168c2d087230e56 0x13dc709447d8e0a 0x7d43e0448f8732) (w 0x125a27bc53f0a72 0x11146d04539891e 0xd741ac8d988ac3 0x124c1cc845908aa)) (q (w 0x2c3c724460f892e 0x183c29c46159c8e 0x123c26d84f68a73 0x3322247c8d30956) (w 0x129c6c984f7836a 0x185404c81770782 0x1064214800b091e 0x23c02f827b0a72))) (q (q (w 0x5e0028131002e 0xe4c1cc898d0e95 0xbac2c3853e811f 0x14e60fa8b0a84f7) (w 0x125c2e6858905d6 0x4c474c89fb011e 0x23e00b802b000a 0x87c2c3c3bd0ab5)) (q (w 0x129c4ca83010ad6 0x178c67887750a26 0x2c2c3d585070a12 0x335c3d1851b0432) (w 0x15ae0158025005a 0x3747418b4d1a8d 0x3432307c02b005a 0x12e43b38509141a))))) (q (q (q (q (w 0xb406e860f0966 0x82c68d460f8056 0x12946c98ab71926 0x185463485068c2b) (w 0x7cc3f881f502ce 0x20e230ac4db1616 0x9401683910606 0x2e141318b828cbb)) (q (w 0x19be2528d930782 0x1d0e2848b0f094d 0x7cc0ae865d0cde 0x16e40158025005a) (w 0x15ac047860f091e 0x1852247c017000a 0xb4247800b0832 0x23c307802b004a))) (q (q (w 0x123e00280170ad6 0x34c58588e31565 0x123c38987290956 0xac2b5808f0c1e) (w 0x3ca00bc005002e 0x14cc175408f827a 0x1664397448f892e 0x168c39145338e56)) (q (w 0x167438446158e0a 0xee61dc87228cbb 0x19f2247c48f0b99 0xd161a2812f024a) (w 0x19be5b98c0f1b6e 0x1e7638f81250d49 0x27ea3dcc47108a5 0x494357405f80be)))) (q (q (q (w 0x229402f87c18e52 0x5c0028131022a 0x1f9606883448fa7 0x19623f6cb73181e) (w 0x19ac065812f0266 0x27ec3e0466b981e 0x4c43e9856b0cd6 0x22922b5c017000a)) (q (w 0x36ba335c1150cd6 0x19bc23e81250ac2 0x1586092861488fb 0x4543f680d3041e) (w 0xd14052847d01c2 0x5c2b5866b1b7a 0x17c3c4420f800a 0x11f62f1821080bf))) (q (q (w 0x15ae38b85a30ed9 0x17a335c01500cd 0x17e10780050262 0x129c3ca826908fd) (w 0x9a60d882b10446 0x16843b684450f1d 0x17c13487170b46 0x27ca02fc20f000a)) (q (w 0xc040ad821f077a 0x1eac2898515094e 0x864283850919e2 0x173466b880b0f46) (w 0x4c401680250056 0x1e242b8877d000a 0x1f1210cc05f041e 0x34c585869503ea)))))) (q (q (q (q (q (w 0x1c5c2d1876d0056 0x4c402f82190c1e 0x17e107872d000a 0x36e40928c0f0d65) (w 0x14107872d00be 0x17e16987a6800b 0x17c70082231d21 0x1ba40ff82d30f1a)) (q (w 0x17c37441318f2e 0x320202fc7310f2e 0x7fc60f420f8be6 0x1d4a10cc71b0dd2) (w 0x195c01e805519a2 0xb4c28d80e71066 0xe2a134c73103fe 0x2a9418783a713d6))) (q (q (w 0x17403d80fb08b2 0x325432b803d0066 0x17cc4268ab71942 0x146c3c284a50f26) (w 0x1e5c37481ff0f1a 0x1c6c700880f0e62 0x141c28585d080bb 0xe9e32b8c9b0336)) (q (w 0xc042db84ff1099 0x1f2401887ab154a 0x15441d380330096 0x1e1402e84ed06b6) (w 0x1adc70081ff0a36 0x203c10c869904d2 0x1ba4398871b00be 0x12f202ec7970f1a)))) (q (q (q (w 0xe9e28d8399008a 0xe9c3a9896d00b9 0x7fc16982690d6e 0x1e34374805f101e) (w 0x4c43b882190d32 0x17600287970e62 0x17cc35b804519e9 0xd641ae809b0ea6)) (q (w 0x380402e89871946 0x1e343c2805f101e 0x1e5c37481ff05a6 0x17600287310262) (w 0x1cc416a8c3f0d6d 0x1e5c3c6851b0b9a 0x380202fc05d000a 0x6c402f81319362))) (q (q (w 0x1465f805f80ba 0xe9e4e2871a84d3 0x31046af813f0035 0x195c0b381a70042) (w 0x7d4104884103de 0x6e3988699074e 0x1adc24284a110b5 0x13721d3c7710e36)) (q (w 0xba429f82b7056a 0xc3c1a78b1a888b 0x11fe1c7838d162a 0x56c0b383ad04d5) (w 0x69c0da84a5156e 0xe1c18080370062 0x20dc205840d077a 0x175a1c3c05708fe))))) (q (q (q (q (w 0xba413f84df056e 0x19ec21386010a7e 0x125c20883870132 0x1cc43c187410d9a) (w 0x1c6c167878d0a36 0x1e1402b847f0726 0x129455b8c40870f 0x7bc1838167034e)) (q (w 0x116c1c381f51082 0x20cc00d83a708ba 0x17c02e879700ae 0x1dc41348e01101e) (w 0x146c222401b800a 0x9fc62c4307859e 0xcac18c427f884e 0x26409e840d00d6))) (q (q (w 0x195c019827f0cf6 0x1b3418381f50412 0xe643c687830e82 0x125c13fc4110ea6) (w 0x116c22e83990e62 0x1d4c240845f0d32 0x1c6c134880f0036 0x143b8879700be)) (q (w 0x195c1048306870f 0x117422d83870092 0x6c3a983990902 0x1e0c3a086cd0ee2) (w 0x1c6c398878d0f2e 0x6e002805d00be 0x11643a9839910b5 0xf044c3845306b2)))) (q (q (q (w 0x38045c686b70036 0x1743cb8269101e 0x27dc3cc401b800a 0x1762d1859b0e36) (w 0x24bc2cc835d0f25 0x1743b889f70f32 0x195c73f86e880bf 0x307c0fa820903fe)) (q (w 0xd7422a84710d32 0x1dc402f871b1b3e 0x1d4a02ec73100ba 0x1743cb405f8902) (w 0x1e6202ec01b000a 0x168c2cd871b1436 0x1e4a134c7711b4a 0x261c3cc859909ea))) (q (q (w 0x16643cc438786b2 0x2ae422987930782 0x9a41c3875318ca 0x367c73d8e72870f) (w 0x6c02e8269070e 0x275200dc0050f2e 0x16bc283405d9556 0x315c02e84a504d3)) (q (w 0xb5422f85cd1c02 0x37435b86990ee2 0x146c39880d701a2 0x30400287970f1a) (w 0x17600d802b005a 0xb5638d82cf1cbd 0x8640f781f5183d 0x9439880cb0d32))))))) (q (q (q (q (q (q (w 0x17a10cc71b0056 0x1740128219074e 0x17e00287970036 0x1f8a10cc393060d) (w 0xe6435b871b04fe 0x8644c6427f8ea6 0x1c6c3c187410d9a 0x1d4c1cc83068433)) (q (w 0x1d0436681ff0432 0x9fa183c71b0f06 0x1ba40f781f50432 0x117434c80cb060e) (w 0x1dc402f845b08be 0xb5401580250f1a 0x1e5c398801b00ba 0xa645c2405f800a))) (q (q (w 0x146c25287571c02 0x1a6415c87970f1a 0x34c3a187310e36 0xac02e82d500be) (w 0x3040028797005a 0x9a4154405d8036 0x88c6d2802d0056 0x1743b8859b0f32)) (q (w 0x6c06e80050036 0x866022848680bf 0x1ba42848a6f03e5 0x1d4c1cc83090432) (w 0x1e3428d87631886 0x90404c8dee8433 0x113c17b8ca51322 0x1adc10c83c112ae)))) (q (q (q (w 0xb4012802b01b2 0x168c3b887970f0a 0x17c38d8d9f1ce6 0x1400d805d0b72) (w 0x195c07386b68037 0x4bc09a81250d32 0x1600287310036 0x30ca00dc1371879)) (q (w 0x2e0c1e382f907b6 0x1ca4290872a80bb 0x8660648a9880bf 0x24ba120c0551065) (w 0x24ba13fcbdb005e 0x4f405c429986ba 0xcb419880ba8173 0xb5615c8c808177))) (q (q (w 0x1e1a183cbbb0e3d 0x1fc21c3c78b0b32 0x18da1d3c02d004a 0x36ba222c1350266) (w 0x4b4321447f8ac2 0x1c9a242cd670d0a 0x2f6a250c6ad024a 0x208213fc27f17be)) (q (w 0x36c41944bd8446 0x137e06c8a3289bb 0x161a27fc1b10561 0x37449745618ad2) (w 0x174606c88a08b0f 0x26c06c8abd0225 0x19be0d08c208c1f 0x11523a1c2b31af9))))) (q (q (q (q (w 0x26d23d3c35301ba 0x134431747c586b2 0x18be0ff853a89a3 0x2f6411180d71161) (w 0x1f4e5318c0a8f93 0x12723f6c3590b0d 0x25c501449d9306 0x1bfc6b187889013)) (q (w 0x212605081129017 0x1b9242ec0d91515 0x2c44175480b9016 0x219e4d7879a90c7) (w 0xc02450c1b116a1 0x24fc08748b18efa 0x12cc25b850091e7 0x2f4122807c91eb))) (q (q (w 0x15d437e407d816e 0x24c649486ec925f 0x252e680851d0f1d 0x18e24adc1a119e9) (w 0x1a924b6c1210232 0x294a4c1c6a91a62 0x35fc4c1499187d6 0x1d4c2b8874a936b)) (q (w 0x19b45a18c029383 0x26c61949d18e46 0x27ae092872a93a7 0x191a4f9c1250e45) (w 0x1c8a4fdc71f026a 0x194251ac64b026a 0xfac24a4a53826a 0x27ce4f986a894df)))) (q (q (q (w 0x1a32538c9eb0d61 0x1a82544c6a90232 0x45e3428665022e 0x29b2545c11d0cb1) (w 0xfac3ab4a6d87d6 0x258e4b187229523 0x2a5639581330ce9 0x1e4a555c3eb0925)) (q (w 0x3604320492f925e 0x1c147438135012e 0x2af609284809567 0x1a4a566c9c10ead) (w 0x15fc64f4a37946e 0x2b5e1f58ba6959f 0x2c0e38f85230e55 0x1ac2587c3eb1b1d))) (q (q (w 0x149c3944b158882 0x23dc5634b1b8e3e 0x1cc42b88728958f 0x34044a5874c9647) (w 0xfac16785cd1297 0x2d364c886a49667 0x2db63c4857f0dfd 0x9b2545c1191515)) (q (w 0x15c43c44b738aaa 0x29065208668974f 0x3a40884bc98e3e 0x1db2074c09b1066) (w 0x322a5e7c7450732 0x1a243a682b90342 0x28da5eac71f1a7e 0x28de1f582cf1052)))))) (q (q (q (q (q (w 0x2f66205809b16ed 0x2f7e14888d30ead 0x2d343a24be387d6 0x2ff671b8786969b) (w 0x1c7c35281210c8d 0x232c097858e9817 0x24be220892e981f 0x12cc0a984b515a9)) (q (w 0x327c2208bfc9827 0x11644e883eb08b2 0x2e3401588dc8883 0x1d5c64288b910f2) (w 0x252c14888d317aa 0x35dc2c74bd587d6 0x2dcc6334c159b86 0x28944194b7382da))) (q (q (w 0x38ec1d88143008e 0x2ccc60a809b0816 0x2c9c34a4a2587d6 0xb3c5e28c1f0d32) (w 0x1cb2599c3eb1296 0x25fc59986851aee 0x2dcc6428e3b0276 0x25c1d88a37182a)) (q (w 0xa444698a251546 0x3212512c3eb17aa 0x3674551809716e6 0x307c2e6866d03fe) (w 0x1a343b682b912b2 0xb3c51287710e46 0xfac4a5829111a6 0x38ec6078a90944b)))) (q (q (q (w 0xa444698a25022a 0x274c6cb4a259296 0x1294426847705ee 0x234c1678459144a) (w 0x28961f5894b0522 0xc4c36e8dcf1481 0x11643a4871f154a 0x370a51bc3eb08ea)) (q (w 0x12044584a418902 0x290404d840d0626 0x2a8e23a847308b2 0x2a8c08a8e3b125d) (w 0x2b1c1d88459193e 0x252c51b847508e6 0x2742497c3eb059e 0x1d9c55283130dba))) (q (q (w 0xa444698459125e 0x2b3236eca2508ea 0x3b442b492f87d6 0x274c6af8331187a) (w 0x25c2068c9f102e 0xb3c4978441026e 0xec4512894b11a6 0xa4436e84a517b2)) (q (w 0x19a404c821881db 0xae43ab895910f2 0x1c7c3a986890d4a 0x376a10cc3eb059e) (w 0x26454c444187d6 0x234c60a83eb0882 0x252c5f18c970522 0x252c14888d30432))))) (q (q (q (q (w 0x37643a24219868a 0x3b422c83450432 0x35fc6468bfc8433 0xfac4a58bde8dbb) (w 0x215e22c8b4c8eaf 0x215c1f589911629 0xa444698ac70762 0x11ce22c847508e6)) (q (w 0x1d5c23986dd1381 0x86610c80ed08b2 0x1d143b689f30901 0x3b622c80ed0432) (w 0x1eba10ccba70f2d 0xfac44044738b5a 0xdd442684768dbb 0x18ca1bac7af0946))) (q (q (w 0xbdc30246338572 0x1d5e1f580048c0b 0x327c2d18dd91c25 0x11cc3d18757102e) (w 0x3b414882cf08b2 0x1a941cc86b290af 0x24be71187849103 0x1a324c8c4810f2d)) (q (w 0x1b74512c723025e 0x18143d189d3102e 0x3b442b834508e6 0x168c3ab8d9693a7) (w 0x3b416784730f46 0x39c4f940ed87d6 0x215c4e980ed146a 0x11ce22285e881db)))) (q (q (q (w 0x124a2f4cd830e3d 0x124a42bc3eb181e 0x300c33449d3868a 0x20a43bc4a358e3e) (w 0x1f644e84a378e92 0x4bc34a49d18ece 0x17a4540872d1533 0x124a551c3eb0926)) (q (w 0x1a4a563c3eb0bd2 0x1cb2566c72b1592 0x30465d47fd8ffa 0xd1c5558115187a) (w 0x2b1c56689d307d6 0xb3c22c8aa310ae 0xf8c30284350822 0x215e1f585a301da))) (q (q (w 0x270610c8a611381 0x168c42b83751546 0x3b420882cf08b2 0x290c346485787d6) (w 0x104422c88570e46 0x2f2242bc3eb01da 0x1f644e9cdb91502 0xfac2088a370926)) (q (w 0x21e45308dc2946f 0x236c0024a4387d6 0x11c720400587d6 0x29861f5845901d2) (w 0x11645308dbf0925 0x3a44dc4a6187d6 0x1cb41a38611007a 0x146428a610e56)))))))) (q (q (q (q (q (q (q (w 0xce41968a43146a 0x10441488459086a 0x1342002c3eb07c6 0x12cc47b892f0802) (w 0x116451b80050fb2 0x215c23a80ed059e 0x274c24940058b46 0x1df2074c3eb0822)) (q (w 0x3a43ec87491502 0x10d460389c081d3 0xfac1f1841108b2 0x12dc3d7892e8673) (w 0x1407483390fb2 0x3b416784590b46 0x11d44e8885708ea 0x16076845910ae))) (q (q (w 0x2a2c32d81270cf9 0xb4c54740e9822e 0x193c0af863e81db 0xce61f58a10822f) (w 0x1a7a200c1f511dd 0x10d638281251566 0x33d223ac0cd1229 0xacc5b344938336)) (q (w 0x291242bc2e703ea 0x1a721f1c3dd07c6 0x23de37886ff157a 0x24563c4815f0dfd) (w 0x10d44e0c4810e2d 0x1c2422c89c0886b 0x1c140028683025e 0x116421a49c1800a)))) (q (q (q (w 0x164e080050e12 0x1caa091c12315ad 0x279c39544359052 0x20a437e49c18d0a) (w 0x10d439149d18dea 0x252c69089ee886b 0x12043c749d387d6 0x1a4a4f3c4591052)) (q (w 0x279e4f38829025e 0x17361f58da50b99 0x1a343b6839918a1 0x10d41f5845913ce) (w 0x10d46078a40886b 0x1caa21ac45913a6 0x1c7a4e9c693025e 0x116411882d11a66))) (q (q (w 0x10d45f781150f5a 0x4ac31d4435800a 0x30943a749e78cfa 0xbaa508cd7313df) (w 0xdb451c485790ae 0xdd430283e308ee 0xdb600284350b5a 0x12041bacd870ed9)) (q (w 0xd5436b43e38aea 0x33bc1ba44359422 0x15d4092898286eb 0x181609286b688ef) (w 0x1d3a4c1c1250d39 0x1d4a1f1c3e319de 0xd5400683e31322 0x16b43d782c908b2))))) (q (q (q (q (w 0x8c447b43e387d6 0xdb4002845907c6 0x341ba899087c7 0xf8c40b843506aa) (w 0x1164002836d0592 0xb2421a89d107d6 0xf8c40b836d000a 0xdb400282c90896)) (q (w 0x16b43d7847686eb 0x45440889830c0a 0xdb41ba80050592 0x112c09289b487c7) (w 0xdd408a881107c6 0xdd61b680050592 0x232c414844b0e55 0xb241ba87230e3e))) (q (q (w 0x1f6a1bac36d000a 0xdb4164837506aa 0x167c336436d800a 0x2b0c37a43758cea) (w 0x88c2d888ae87c7 0x279a002c36d000a 0x15ec3cc436d92da 0x15bc38144358aea)) (q (w 0x1e4a23bc4350e02 0x1252336c7530a46 0xfac22383eb06f6 0x12561f5849686f7) (w 0x110a223c3eb088d 0xfac248444387d6 0xffe1f583fe8923 0x11221fdc3eb07f5)))) (q (q (q (w 0xfac1fc444987d6 0x125e1f5882e87f3 0xe0a1c0c3eb0701 0xfac1bf438387d6) (w 0xe161f5838486ff 0x29da3d7c3eb1379 0xfac004482987d6 0x20be1f589f88013)) (q (w 0x321bec3eb06f9 0xfac401400d87d6 0x23de1f58af09007 0x25224b6c3eb1909) (w 0xfac636494987d6 0x26661f589989323 0x5a4dac3eb14b5 0xfac247401787d6))) (q (q (w 0x26f61f58b26891f 0x2c1a3f3c3eb0fcd 0x7bc00643eb87d6 0x20c24e869c93a3) (w 0x279e0428a28893b 0x324fcc3b107f5 0x33e437d4a3583e2 0x1bf23adc75b0d5e)) (q (w 0xed41ff4a37868e 0x14f40e4861e9473 0xe4c42d4a418a7e 0x291618183829487) (w 0x24ae0ff892b1849 0x29ba501ca030019 0xcc07a4a5b88b2 0x29de104884494c3)))))) (q (q (q (q (q (w 0x38e2545c2b301d9 0x17141754a8f812e 0x7d4671800c9547 0x12a2559c2e901da) (w 0x2ed40c78a631176 0x5b45c7826d1346 0x100620088409347 0x1d42531c04b071d)) (q (w 0x233e01e8045119e 0x1d42561c1ff0e5d 0xda429e4ac79662 0x1d421b4c39f14de) (w 0x10a41cc8679163a 0x17147008799137a 0x337c3b084110b82 0x10d4380872f024a))) (q (q (w 0x1141c14acd8d6a 0xe5422e8a6e95e3 0x2b365668794960f 0x333a58ac39314dd) (w 0x2b9c33c4b1d831e 0x31c404c86b51b7a 0x1e64306872f171e 0x38040b681ed03ea)) (q (w 0x23ba593c4350e02 0x26c04c86b51b7a 0x2cce39784350e02 0x82c32a813505d5) (w 0x9b40c7823b141e 0x7d4593826f1666 0x183439785c503da 0x10d43808e0102da)))) (q (q (q (w 0xa244d18ada964f 0x38040b6826b0f02 0x2b6a599c4350e02 0x2c9c5998a0f034a) (w 0x5b4135826d0476 0x2c9e21a87011c02 0x19e46de81f515cd 0x26c04c88410d6a)) (q (w 0x18343cc816d164e 0x1cbc21a87011c02 0x2c9e566849495cf 0x19e2599c3930929) (w 0x49409986b5012a 0x2d3639784350e02 0x1c0435a809b0c19 0x5ec0f04b73886a))) (q (q (w 0x2e9e66f876083c3 0x2d34593c393164d 0x2dcc57386e701fe 0x2b9c56686e69793) (w 0x2f244678e00959b 0x2e9c5b98ae70dce 0xc54593838e919f 0x3fc57386e70096)) (q (w 0x2c9e5b98b4d174e 0x10a4213842305e9 0xe0424a8a6f06c2 0xe643ca42f58b82) (w 0x12ec593875105ea 0x19e41f7873f0efe 0x10d43808ba70132 0xbd67008b4d119e))))) (q (q (q (q (w 0x195407f8acd0f5d 0x1e545b98b4d05ea 0x1dfe06b8b4685eb 0x233e2e085c51379) (w 0x2f4a30fc1850c3d 0xa1455141e183c2 0x12a42b187d90cf2 0x1d443e183151c1e)) (q (w 0x125430683930732 0xbd439787810f32 0x2b9c37387951586 0xe6470787509547) (w 0x17042e289bd0c1a 0xbd457386e70e5e 0x1e6455184110f2a 0x360432a49bd9c02))) (q (q (w 0x4d435a86790d2e 0x26f40928133025e 0x327a17ac72f05ea 0x2a8e3ca89bd8a3e) (w 0x24b2561c2f5193d 0x39c32a4acd86ba 0x4bc09a86b50d2e 0x1e9405f4ae7824a)) (q (w 0x2b9c3974b2781ea 0x2d1e2958c9e95cf 0x327a597c0d7165d 0x2c3433c4b4d85a6) (w 0x2cc438082850ea2 0x2b9c17a8cef091e 0x35c6dd4b0d85a6 0x19e409d810f16fe)))) (q (q (q (w 0x1b9c0278ae71d02 0x1e645738b0d158e 0xe6424b4ac78dce 0x2a3e09d8a8e961b) (w 0x106421487610cf2 0xfa2563c799158e 0x22b43c843e9808a 0x142c170834109e2)) (q (w 0xe0429e82f50916 0x7fc3ca44f18a3a 0x2dce28f8b4c915b 0x2e9e199832d1391) (w 0x3fc659851f0c2d 0x283c5da83e68c2f 0x1fc51443e78f02 0x44c4b7810c9793))) (q (q (w 0x2f4e06d845492df 0x19945eac41f0e61 0x26c3908bd9812a 0x1cbc14c87230466) (w 0x26c39080d71436 0x17141fd4bdf80fe 0x2ff60208e5697c7 0x28a2607c7af0e59)) (q (w 0xe741c14c19883e 0x23145c58642983f 0x22ec014804903ea 0x1c7c0b385c90c42) (w 0x1c140d8872d19e2 0x2e2e3d688ed059e 0x1c8c22a85b116e1 0x190c1ce8381068e))))))) (q (q (q (q (q (w 0x83401e80250052 0x59c2e481ed03e6 0x6c43968cf10e3e 0x1eb447682cf0e0a) (w 0x25c25c5cb8b0e56 0xb3c38287ad0e4e 0x30ce1618d8c9843 0x26d261fc2cf0e0a)) (q (w 0x190c02089b5873a 0x2ed40f5820b0e5a 0x9461f82a904c6 0x1a842e487271842) (w 0xb3c38281b10f5a 0x3744b841eb91da 0x1eb439381eb0e46 0x7ae16787051716))) (q (q (w 0xb3c3828c330551 0x7b466981f29843 0x30ce0d88263176a 0xac40128c551275) (w 0x1c9c0f5872b1866 0x1c140d88b8b0f5a 0xb620f5c8ed059e 0x126c2a683b1076a)) (q (w 0xb439185090e56 0xde42e285bf01ba 0x84c5c784a70e52 0x6c439781eb04ce) (w 0x1eb447682cf0e0a 0x2e2c39387ad12e2 0x30820f5c2cf0e0a 0x1c140d881eb0446)))) (q (q (q (w 0x2e2c3d688ed059e 0xb6660c873083d7 0x15c0f982631841 0x23b416787050362) (w 0x7ac38f8b8b0f5a 0x126e5c7875683d7 0x7ae3d688ed03d6 0x1c1439389a30ead)) (q (w 0x2b447687ad059e 0x23b40d889b103d6 0xb3c38280250f5a 0x7cc12e8c209347) (w 0x7ac4d18afd0f5a 0x23b416787050362 0x1c1401282b09347 0x1eb44d1825f059e))) (q (q (w 0x98447681f303d6 0x7ae0f587ad1346 0x7aa3d6c55f1219 0x23b416787050362) (w 0x23b60d98b5083d7 0x24364b48bb302b5 0x6c439382b10442 0x1f6c5c482cf0e0a)) (q (w 0x1c145f7810317da 0x24324d1c1eb059e 0xc0c16c490d8362 0x171454f89f71042) (w 0x254332807f07de 0x26c40e681b10446 0x1c140f580d715ca 0x2f8a4fbc9a3059e))))) (q (q (q (w 0x32dc1d88bd500fe 0x35c57289f70496 0x25433282cf0e0a 0x268a4fbc1eb1346) (w 0x364257ec1eb17b2 0x1fc1f78afd0b0e 0x27dc39782cf0e0a 0x27dc674872e95fb)) (q (w 0x268c04a866517aa 0xc1c16c4b8b83d6 0xd64158826309ae 0x2bf40178b8b0e46) (w 0xfbc2e289f70952 0x25433280d700fe 0xb3c38289a317be 0xe741c042d983d6))) (q (q (w 0x27de20d8b309347 0x5ac61881cd153d 0x26ac4d88ae502da 0x2bf41f78d6c95fb) (w 0xb640f580db0226 0x2bf63ab82cf0e0a 0x43408a841913d9 0x1f6c461804d0c86)) (w 0x1c1406d811315fa 0x1cc40f582d9059e 0x4d8e46 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1094496220117393614),(4,8295777898883607280199393268129810),(5,1753174),(6,11677450286),(7,10847144907794660253719),(8,1058472919918108847),(11,1035928527730253856),(13,824246153520562329),(28,8117346603139205382289),(38,49483862245439),(46,8929260079450915717270),(47,128658296397888),(52,62266542601553249636319264),(54,4464404825654161514513),(62,65289816399338940839149704),(65,963870386016215063),(67,14351864157160289329175),(70,11053922031468704976763639736124109587891098009634),(71,56825306493165181198278796),(86,12416393279),(90,55617229250801190030196872),(92,65288783368158364753363089),(93,7416487435122425118868),(114,9135411188751258165245873797788206449078548275226),(115,10671595665),(116,86871888822305),(117,896279553872953431),(118,508942496047685664),(120,14832607381),(130,7932942225441545248923),(132,716157013416132753),(139,8486322008206566809616),(145,50582836731921),(152,8486344547653435736183),(165,194621209395299),(166,14905419600110310195234),(176,569517103203214340623159525398),(177,113811266068650),(178,2312459644815663473045342135771150),(187,115458788237401),(190,13282196230454150496295),(191,119309226336310),(209,1342130966965354539),(215,133601266884638),(221,2454463750349346649189708462620738),(225,465521978620906287563681423374),(226,113813011087515),(231,1067478468093370536),(237,33550089841283958229434394),(239,292187399250492547794767044630),(240,1226679837741495613525919272475096149085470754),(245,10603724863),(263,579412159856186491689601818650),(268,15436013680),(269,11289920815357093109778),(280,12215115830),(281,517963990832963606),(283,129204428857486),(284,126459005190255),(288,968387731620356250),(292,13960339654),(308,129206173802666),(313,806211407535628330),(317,2454466225927415089936242162663456),(319,73148092607368896418406554),(325,118209916428351),(331,9039999101135031689382),(332,8929282597998741119130),(333,37178785865093753489162280),(334,549471593488007194),(339,100612830650426),(351,247606446115881701997610811420),(359,516155),(362,4501298320399321505818),(363,968374537145278527),(364,83018966892607),(365,968388282986971311),(378,16241320050),(387,1035945575864393792),(389,12027736546106405347334),(390,12027736550504451858438),(395,73450914556265487358607560),(407,1094502817254269082),(412,495439394686361617),(418,10604478497),(420,1486246157188956235),(426,103366643802269),(435,302090618255765989608212660238),(436,508967236200169504),(438,711654512695713825),(442,1053962169773678616),(445,36876333089811752148008986),(446,149741855744620889021833260342896732192834),(447,360331405865566222),(448,495439944778072078),(449,495439944778039310),(450,495439394686681102),(451,1089999768120156262),(467,126458200187035),(469,14027440272),(470,12416573609),(473,3948013091778883608607),(476,119857237172288),(487,1360508812254935739502189928356846109486022690),(490,1044962122311000233),(497,1053962171786944566),(499,73146911993221933660700786),(500,4058639521273291857951),(501,986399379404029984),(505,113261912383542),(507,102262836715584),(508,396364601467912214),(509,531473140380483606),(510,1103514964042612886),(511,531472590289027094),(512,6457108059074372829215),(522,122408203798455938494070850),(528,111608014168078),(533,2434136767347830231678982132613144),(536,12214255646),(537,1040450275608510671),(538,16241319991),(540,11745468561),(544,113259898961952),(545,414381199000682522),(546,83572547919905),(547,549489738181591066),(548,549489187821797402),(549,129205234262173),(552,571996609764109536384279568406),(563,247616118703174372530829410332),(569,10201727009),(570,968376734893449369),(571,16241836151),(572,544998784213147710),(573,1094500068475076762),(574,1058456974986117264),(575,981886983952359457),(576,62128581632032),(577,481935193277063238),(578,10470162465),(579,463918595744325646),(580,35667112104275346087731225),(581,549504031027224607),(583,302093037066671931799896522784),(584,6174736464),(585,6309142291667310993422),(586,5906235424),(587,299615645720110159724353552416),(589,101167352111254),(590,963870386419859479),(591,1040455770481934478),(592,15369224225),(594,15705358563),(595,16242229475),(596,16242262243),(597,1035947773545898086),(600,66528373153880),(606,8966158060200966676649),(609,32947139713123221101887532),(611,4058752127206894788655),(612,7301964598591474088643648282755110),(613,1026919682966642856),(616,127008761389254),(619,1040455773099507878),(622,8080642281021287686286),(623,120410416078998),(625,891353402645471220991630442568),(626,13282196222757367775272),(627,34760712756848120325087279),(629,15638003880),(631,102816284008621),(632,4908625408567767548273741520953358),(634,129208053096635),(635,129207784661167),(636,3984978655114472939567),(637,36876296263881447094837295),(639,102816284008602),(647,788217906391629969),(648,129207784308911),(651,130307833036972),(662,119687788712478638835613742),(665,133056611442752),(666,133603280773303),(668,96218677207089),(676,120410483581070),(677,851243555451494426),(680,134706483552362),(681,16443400371),(683,1099011915513651410),(688,133605092925618),(689,1058460275534569670),(690,1675403390463148084),(691,10884029392041627942946),(693,119859250684016),(694,134706416484532),(705,123314861355260900778098742),(707,1089991520709853371),(709,102816284008607),(711,100066028085276),(715,1103502318786551962),(722,14610375311811408511034),(723,8929066404873313271962),(734,2398355985747641892881),(737,6530692373386382204960),(739,1026941125456511118),(741,10603716638),(742,8634058077193454338110),(743,1751936541212688390),(744,120960977592479),(745,2312442300355490579888528234397714),(746,14315123789751604543522),(747,15089887040847405711394),(749,14499591230488700059682),(750,14647165183078376472610),(751,14794739135668052885538),(752,14499591248083033849922),(753,129206173704365),(754,113811198918822),(755,508967238280683537),(756,113260167282721),(757,3186987),(759,3186995),(761,1053944579064004651),(762,544971292731129894),(763,126456051982451),(764,107295856132375647535620130),(765,1094504467595583695),(766,3187015),(767,14942313105852063088706),(768,15052993570294320398402),(769,3252579),(770,86869472190497),(771,3318087),(772,297137346941367964621597106216),(774,16242098295),(775,990912328974655647),(776,62127709175822),(777,3252585),(778,119859250683968),(779,508932599234945041),(781,133056746512539),(783,297137347494716231541116469282),(784,1058448728514674830),(785,48383813476369),(786,396364600662482975),(789,544997684231471129),(790,963872580207853600),(791,4169459615997977174063),(792,8966135553199758074039),(793,292766415130460189),(794,1094498968896454834),(804,117657408823312),(806,810742502202146832),(814,927843786075037774),(821,62871558931738411075223692),(822,128656685858927),(823,33249407935400490742177806),(845,1040455772025569327),(860,114904870944799),(865,96218677297311),(878,64878568759355),(889,126458199982199),(901,117660227149882),(929,851216066922536992),(939,1884343),(941,69521130654046725679284274),(942,8634040099081110380633),(959,102815008751766),(973,1094495120471548102),(974,113260301500449),(975,495439944778072134),(976,62127709175878),(977,15436726383),(978,125359158403281),(979,120960977576123),(980,113813010628689),(981,113813011112078),(982,1103448434998181913),(983,62128312811537),(984,8966104026902922125513),(985,4169256928722756689952),(986,15436464239),(987,33247747651866065744683025),(988,120410617389210),(989,4464503914743112024095),(990,126454038577241),(991,35667370426252419142180911),(992,126454441230369),(993,1089998118585032911),(994,120960977600719),(995,10201464921),(996,1094492919501873311),(997,129207784571087),(998,1058459725644292241),(999,4169256928722756567057),(1000,6161744005855139651682),(1001,8929264587446643253417),(1002,8523422700980246069390),(1003,1094503917638443206),(1004,1026940026482163865),(1005,12215238719),(1006,65889777875698621601808409),(1007,1058466323519676623),(1008,1026937277300465809),(1009,48383880593439),(1010,102814941667361),(1011,531485235276660795),(1012,8412692695292820635790),(1013,120410416423054),(1014,1089991520709894331),(1015,86871082934302),(1016,1035945575932575886),(1017,119857237327965),(1018,269902968788123804504984715298),(1019,33249260347934903160397866),(1020,1067478470241165512),(1021,119859250684011),(1022,85769423659067),(1023,545000433883209784),(1024,101167352135703),(1025,66528036986897),(1026,12483674175),(1027,103366643630223),(1028,968370137823649937),(1029,69519950026376870955065394),(1030,133055739773139),(1031,15436791927),(1032,103366643679391),(1033,12214788183),(1034,14362787959),(1035,15436529783),(1036,761200153763561526),(1037,120960977551503),(1038,4353949547791886106646),(1039,120960977592518),(1040,1040440377856114857),(1041,126458401571015),(1042,481917598943272974),(1043,102266258858047),(1044,549499633517707319),(1045,8043744274978979127376),(1046,36574175502948083540893744),(1047,534855082600846817327569305679),(1048,129207784546474),(1049,968374535870169230),(1050,34156212980577554080808998),(1051,118211527385238),(1052,36574359983911165934223398),(1053,4464643552723061112888),(1054,544997684231733304),(1055,129758144053391),(1056,11812593830),(1057,1044962122311065775),(1058,292766964349403167),(1059,103914385440826),(1060,7896026206101379940494),(1061,968361891486441614),(1062,133605831139541),(1063,129206509478058),(1064,932341340871843994),(1065,50033148026909),(1066,102816753819818),(1067,56523739193057387202674720),(1068,292766965087731744),(1069,50582903848991),(1070,129207382007967),(1071,968375087236792473),(1072,86322065391674),(1073,6715299425711926149152),(1074,1040449725382910154),(1075,601708682971479263127449272524),(1076,68916852360328629752225946),(1077,508963937799643153),(1078,292766414593564689),(1079,1058448728716075162),(1080,10201276503),(1081,120410080518298),(1082,14362542169),(1083,113812742340767),(1084,113261912449102),(1085,36573806464478319221088278),(1086,963870386419589150),(1087,752167662586880050),(1088,113260301525022),(1089,1040432131183337622),(1090,125359158419656),(1091,117659958714422),(1092,113810192195741),(1093,113812004143263),(1094,932341891634380959),(1095,963869287847886934),(1096,14315123807345938333762),(1097,117660227395642),(1098,117658348347422),(1099,113260301770782),(1100,13825335360),(1101,126456320352314),(1102,96218677297307),(1103,544992184056086553),(1104,1035930730847658126),(1105,98967590600768),(1106,96218006151322),(1107,133606032556210),(1108,16309330098),(1109,932356186829086879),(1110,1089933786348920879),(1111,12617998514),(1112,116561924391024),(1113,986391133402873998),(1114,711652312129151006),(1115,87420771614784),(1116,87420771614766),(1117,8670811988390934077609),(1118,96217939001494),(1119,102816082550934),(1120,100067236364351),(1122,1062978718233223343),(1123,932341340804694166),(1124,16241320000),(1125,12214788160),(1126,1094504467595583658),(1127,36574396877382818128584736),(1128,968388282987126926),(1129,128657491705979),(1130,127008760987814),(1131,517946946456313882),(1132,128653464559646),(1133,1044962120432017583),(1134,1040432130981970062),(1135,1040443126635159694),(1136,7896143326083057901743),(1137,8486340029205837258813),(1138,8929061886975671803965),(1139,102816082608270),(1140,113257147269167),(1141,113261375512640),(1142,8671005645374336917646),(1143,292764765326147615),(1144,1040432681274720431),(1145,1058470167984726170),(1146,15772459210),(1147,64878568890427),(1148,113812004274351),(1149,4058499894839288782862),(1150,15704383591),(1151,977394931881607310),(1152,15704899695),(1153,824246703410585742),(1154,606664069832270126123268325530),(1155,14295900304),(1156,299617156619161784526542594073),(1157,8486484158686758821927),(1158,8412557569709665632398),(1159,4169256927623446265873),(1160,792727553399988360),(1161,14564376781),(1162,1035927977369919527),(1163,66528238559257),(1164,113812742193233),(1165,102816753819802),(1166,87971601793169),(1167,128649974456375),(1168,941314451910262832),(1169,797172872333721632),(1170,851216067862134816),(1171,1040450275608436886),(1172,10201014327),(1173,294663884419202946561789394975),(1174,120410080534685),(1175,15436914807),(1176,100065759199289),(1177,990912328639144095),(1178,508963937799503889),(1179,1062978719844098255),(1180,1058470169864003759),(1181,15772434587),(1182,1058466322848465038),(1183,15772434575),(1184,65889777875697522023071775),(1185,4464404833902042415136),(1186,8412701704141745488026),(1187,1058448728581857422),(1188,64878367170607),(1189,15705161839),(1190,711635265403674654),(1191,129204361674911),(1192,36876591447815424003498039),(1193,1067415241476407344),(1194,8966176092743230144678),(1195,1026941125658230984),(1196,544971293200973849),(1197,32341680539510592244146190),(1198,463901001410535438),(1199,4353683833214512390169),(1200,4464643520833666670617),(1201,119856968712225),(1202,896281202939060246),(1203,103915594293390),(1204,96218677321870),(1205,7785075503138874343474),(1206,12483674158),(1207,7637668204628749254806),(1208,1026923531659968666),(1209,396364601467789343),(1210,10604380193),(1211,544997684567400496),(1212,1103448437078818872),(1213,1058466323049865370),(1214,95667175825457),(1215,9664077871),(1216,1103448437078949944),(1217,819741997962543137),(1218,972895730905194646),(1219,1094495120404332698),(1220,8966153550553756844182),(1221,1040449725315760270),(1222,13960339611),(1223,4464643554372999766072),(1224,272374617294334065620365344799),(1225,8412710711340798976150),(1226,124806650757288),(1227,118211594494102),(1228,549504032906534974),(1229,99517681959056),(1230,8375353294700285845542),(1231,126456253759655),(1232,129207784399021),(1233,4169459600053044912142),(1234,120410617782426),(1235,1035928531555958934),(1236,73449991975806942420074552),(1237,1094477526070509718),(1238,4464621033075656753200),(1239,8523422700980582056135),(1240,1094477526070542490),(1241,62129655578703),(1242,34156213169744683496251406),(1243,837756402579406875),(1244,927828388952268815),(1245,119311374598343),(1246,549504033309048879),(1247,113812742299790),(1248,70727916245988002899689503),(1249,1094495120471548054),(1250,292766414593589277),(1251,553978492321464352),(1252,1058466322915647686),(1253,4353683833214512390166),(1254,968389930844643440),(1255,553991138517336086),(1256,792727002435534894),(1257,128653330300961),(1258,1094498968359362743),(1259,133056142303399),(1260,1089990970416521294),(1261,127007620407462),(1262,14765744338),(1263,986391685037965471),(1264,508950193568473105),(1265,846779546229530781),(1266,932333094467453073),(1267,4353827965996116664345),(1268,481939042305957930),(1269,128649974259743),(1271,7600409874877156548640),(1272,1040449725517127830),(1273,119857371365409),(1274,4353679326865904680982),(1275,508954591950536729),(1276,950324398467506198),(1277,113259361976353),(1278,129207784661197),(1279,129207784562893),(1280,968369587530244159),(1281,5866753748655728476206),(1282,932332544308986001),(1283,103366643761311),(1284,292764215570333721),(1285,963865983741968409),(1286,1099011914909311159),(1287,1089970077414260850),(1288,7600878256385832640544),(1289,102815746965565),(1290,1053959973032124502),(1291,8929264583050610270409),(1292,133056612311163),(1293,1094503914618151066),(1294,292764215100571665),(1295,1049400842966925360),(1296,126455716888743),(1297,3800425643785434161174),(1298,119857237147681),(1299,1094477526137757862),(1300,531473140380385302),(1301,48383880978464),(1302,123616834470152191827386402),(1303,544997684231815238),(1304,8966176092744169619654),(1305,113810125045910),(1306,792724803412279342),(1307,8633895931661332865078),(1308,4353949565386219896854),(1309,113813011087519),(1310,50033282474013),(1311,133056343490679),(1312,163354313698808544749995540239617727201314),(1313,114905139380255),(1314,896276804355612686),(1315,4058644027621698166801),(1316,120410617757883),(1317,508966136822898735),(1318,262473513614047507931055063074),(1319,4464630038624838737982),(1320,391843957598109727),(1321,1053921484755968033),(1322,941349639705297048),(1323,4243215057748501389391),(1324,531473140380483654),(1325,14831714336),(1326,289712427268365160154757873716),(1327,824256049930616982),(1328,8117288054694580748433),(1329,114363102445713),(1330,8560329705974331457736),(1331,2398355985748245848089),(1332,4169256924873861890073),(1333,508963388580814922),(1334,414381198463688733),(1335,6174670880),(1336,128653464518689),(1337,1094492921246490777),(1338,549489738181656602),(1339,4169256927621634318353),(1340,133605830910133),(1341,6420115491735554424864),(1342,15839617250),(1343,1089973926376063130),(1344,549504033309188158),(1345,113261912137782),(1346,2271889873848535090615370251567138),(1347,1026942225773822109),(1348,8043492070646436339745),(1349,851242456342454304),(1350,120960977617099),(1351,118208171548817),(1352,67078129041467),(1353,8966135536155247419546),(1354,128653061865505),(1355,120960976576587),(1356,85769423691809),(1357,972895730301067417),(1358,127008761258150),(1359,810743601982406719),(1360,304568917292938240479640084502),(1361,8928773635708799139887),(1362,125359158263965),(1363,118761684885575),(1364,8929206035155875692742),(1365,6174736416),(1366,8929061900173704495227),(1367,824258249557745814),(1368,1094504467595583690),(1369,69822218100018308717183008),(1370,133605830860978),(1371,133605830877365),(1372,129207382007995),(1373,126454038265912),(1374,508957340729876511),(1375,87971601793039),(1376,986391134678106271),(1377,1089938187684266046),(1378,544997684231462937),(1379,73146432269774778989944897),(1380,50033685176349),(1381,1094495120404332701),(1382,129207314407581),(1383,549499634591449143),(1384,129207314636970),(1385,15772377275),(1386,8560329705972183711912),(1387,50582836740113),(1388,986391685037965469),(1389,1089973376687325334),(1390,8929215044004330725581),(1391,8929070911221921120426),(1392,65288746528717261354746001),(1393,8412701700842472407194),(1394,1094478076094898330),(1395,16241279009),(1396,725115278295760944),(1397,995409330659524750),(1398,932332544577454225),(1399,1044962122311327951),(1400,4058644027621698297887),(1401,8670996659617572446408),(1402,113813011087505),(1403,1040449725382910150),(1404,127008023118031),(1405,87971601817742),(1407,292766964819157017),(1408,1026941125121343645),(1409,128656685785152),(1410,1058472920455176334),(1411,50033081294880),(1412,47834124779545),(1413,96768768688283),(1414,299615645720105656124726181920),(1415,819722209773223998),(1416,100065759207481),(1417,1094503916765667511),(1418,14026506272),(1419,129206576603281),(1420,1040455772025569454),(1421,126457662529600),(1422,8929061901823307538601),(1423,6604483882421463040082),(1424,113808983597127),(1425,15436013632),(1426,133055538471123),(1427,37887237359087562859652910133361606792),(1428,129206509420686),(1429,117269494144196338226946082),(1430,1094503917571096746),(1431,129205167079583),(1432,62128313196576),(1433,14026473504),(1434,2398355985747708993565),(1435,851283146058317978),(1436,102816485294234),(1437,819754099772031030),(1438,8670996659618042208458),(1439,120409073991837),(1440,128655075172406),(1441,119856968712281),(1442,133605831155925),(1443,549504031027347503),(1444,113813011087535),(1445,1058449279075868826),(1446,549504033107746863),(1447,1094503917571219669),(1448,1035927981598785678),(1449,8523418188582378356878),(1450,124807925784691),(1451,1040428282691272873),(1452,4243161012352271491098),(1453,8523422699330979070151),(1454,69823878784447326914666650),(1455,134704872964250),(1456,86871888756769),(1457,8412701704141745504456),(1458,6899906535768877908119),(1459,846779546095444138),(1460,133055739748507),(1461,8486322025807343861928),(1462,126456051982448),(1463,71031845152639309115424816),(1464,103366643802266),(1465,549504033309073455),(1466,8412701699742960402574),(1467,1094498968359354550),(1468,35667554925223303646330918),(1469,96218408771726),(1470,35737819283481),(1471,120407261962385),(1472,8523413693780991590574),(1473,1035946125889749142),(1474,1094498968963571890),(1475,8966135553749580988598),(1476,1089973926376104090),(1478,968374536943952026),(1479,1040432681274695830),(1480,1040455773166624934),(1481,1058472916629209118),(1482,1040450824424702118),(1483,1089988770051088473),(1484,810742502202261534),(1485,4169256927623446388768),(1486,8929260061856581927062),(1487,837748699420827695),(1488,11031603344631304355874),(1489,515045623493308057539496787994),(1490,4353940558186428219451),(1491,1058466323519627465),(1492,125908511481958),(1493,12416606375),(1494,129207784300717),(1495,1044962121573064870),(1496,120406858768467),(1497,842269349196808334),(1498,8412557571359201657000),(1499,102815075917974),(1500,1094503917571063974),(1501,1035945567341568064),(1502,1094503917638443174),(1503,213862125977699),(1504,101716571013289),(1505,8929066404873380405418),(1506,13825605713),(1507,101717040857255),(1508,680108420825276486),(1509,121510666354899),(1510,7453268316782458159133),(1511,119860592590929),(1512,981886983817895994),(1513,990912328102273183),(1515,102816283967647),(1517,986391685037899935),(1518,94018915745942),(1520,8929066404873380380826),(1521,396364601467854870),(1522,50583440973856),(1523,1094495120403939471),(1524,70125667458940372104904840),(1525,12214329398),(1526,12214984767),(1527,102816552321087),(1528,819754099772031039),(1529,100066027626524),(1530,1058470170803527855),(1531,102816149790865),(1532,129207382007965),(1533,508963937866612783),(1534,4169428079254035488785),(1535,1089990967195295774),(1536,517972787932479526),(1537,50583440990233),(1538,4243192539750297198647),(1539,1094503917571219657),(1540,1058432781971808286),(1541,927828394321231905),(1542,33248374904214966652682271),(1543,48382806851601),(1544,1094503917570941109),(1545,127008962429102),(1546,6715317469799195992096),(1547,86871082803233),(1548,4464643538427194843158),(1549,7600878300365559554063),(1550,112434565867713786131447860),(1551,4169459600052776476686),(1553,4353827965996922167366),(1554,508942495779250208),(1555,50583642505248),(1556,13960339627),(1557,4464621029225822289967),(1558,8670996655768945770638),(1559,4353895520541424107599),(1561,581900734135753303782763856023),(1562,1035945575932321934),(1563,85766202204185),(1564,11812593819),(1565,96218006151325),(1566,824246703410593945),(1568,98967590600824),(1569,1058472370632253582),(1570,8634098664021563957402),(1571,111613048217770),(1572,1058449279075877039),(1573,1099011914909573335),(1574,990912328102273181),(1577,129207314825403),(1579,1094478076094898346),(1581,7932924197298468274200),(1582,69823878640316744065187990),(1583,1049400840886288401),(1585,8523413693231168676009),(1586,121503618818080),(1587,127008761110703),(1591,1040418382992457758),(1592,8523364137141049614495),(1593,8375664084311025746090),(1594,102816485359770),(1595,133605361377451),(1596,810742502202212376),(1597,1053941280395296874),(1598,927840490828922958),(1599,8486430115490425069607),(1601,128658296397871),(1603,981870484633411611),(1604,4058499894839288782865),(1607,96768767647783),(1608,128655343706227),(1609,8633913994994351669371),(1610,4058549434985549742094),(1611,711654509138894875),(1612,1035926881885814886),(1614,1035927977906790439),(1615,67078129041470),(1617,8966144560948835467414),(1618,1094495120404390089),(1619,15772377231),(1621,544992735355478071),(1622,355810761995763743),(1623,292764765259030545),(1624,10603733055),(1626,128656685785135),(1627,1099011913835569335),(1628,3800470679781707800623),(1630,117657945374752),(1632,87971601760401),(1633,824246703410585745),(1635,103916131229862),(1637,788217906391654545),(1639,8929061902373466005673),(1642,2373324208112046637570627813646370),(1643,15705358447),(1644,4464404833902378016800),(1645,133605830910135),(1646,819740898450939932),(1647,16241320023),(1648,6044430440735662447284741625708582),(1649,127005875372207),(1650,6863017558368784269427),(1651,806210858115325990),(1653,292766964282286097),(1654,549504033309417534),(1655,4464621008333423632416),(1656,113811198918825),(1657,819705715018350624),(1658,2914864813214439653390),(1660,391843957598208031),(1661,531472590087725078),(1663,119854217388122),(1665,55011880469384689495703580),(1666,842269349196734606),(1667,819703515995095072),(1668,927841584702472224),(1669,95667712679960),(1671,4243161012903638130719),(1673,50033684906013),(1674,544971292731113504),(1675,15369650290),(1676,1089999766509543502),(1678,8043275871476043612208),(1679,119855022694464),(1681,13825335343),(1682,819734301381173264),(1683,55011437747526920466456608),(1684,129758144454826),(1685,927820692370874383),(1687,599232500292460147552742465582),(1690,481935193209561117),(1691,2398355983549021290525),(1692,15052993575241854238749),(1693,6715326447309556023326),(1694,711631420401696798),(1697,4538191809097369034784),(1698,35737886392351),(1699,133056612221051),(1700,103366643785882),(1704,133605897912431),(1705,584374197137547170308611612812),(1707,8117382631936224346265),(1709,69519949783159397037760543),(1710,133054732361806),(1712,7674566196924947480712),(1714,1089999763288317982),(1717,545000433077903416),(1718,8929210537654111912079),(1719,128657491189872),(1720,6973711525362110013470),(1721,927841584031473721),(1722,6715425585332478287929),(1723,508956790973792285),(1725,103915124400186),(1726,292766964349526048),(1730,33853022344527157685223464),(1732,62871558931740610635374734),(1733,126455515504777),(1737,133056611958907),(1740,1053955574985613390),(1741,4464643547224429158422),(1742,119858982215770),(1743,128655343706232),(1744,1053944577990287390),(1745,7600896314764337471503),(1746,128657491189880),(1747,1053944579600900150),(1748,1053944574902657067),(1749,1053968764628787306),(1750,1089973375009251358),(1751,981886983952359454),(1753,102266796171322),(1754,117661569572942),(1755,12550791325),(1756,10201464865),(1757,133055538217083),(1758,10604445729),(1759,86871619674145),(1760,981886983549706264),(1761,12214788208),(1762,1089990966792642584),(1763,981886985562972214),(1765,98967590600816),(1766,1035889492785487943),(1767,113259898937422),(1768,981883686357368922),(1769,102264782659642),(1770,1035894442332856384),(1771,1094503917571096749),(1774,86871620321313),(1775,119861129699418),(1776,117658214129692),(1777,14362271856),(1778,85772108431393),(1779,846779545692659869),(1780,128655343706224),(1782,1053968769125146726),(1784,8154384211972057055372),(1785,8523418197380820164758),(1787,1040455773166624918),(1788,8966158069548157657238),(1789,126456320417850),(1790,119310770569368),(1792,16242229367),(1793,79172824096784),(1794,129206509420689),(1796,1089933788161105952),(1797,7986897008),(1799,1040450275608486038),(1800,129207784521915),(1801,981897980947685454),(1802,968390482211307670),(1803,69823878775441777262977166),(1804,102815075917981),(1806,1040455771018895529),(1807,810742502202245148),(1808,963857189662777374),(1810,117657945636953),(1811,85771571306524),(1812,1035945572509343772),(1813,963872585039945786),(1815,129206576603295),(1816,968374535937319057),(1817,8523422700980246143126),(1818,1094495120403980438),(1821,118209782218911),(1822,87971601817750),(1823,981870490338172944),(1825,837748703783444496),(1826,837753101829955608),(1828,1053944577587634200),(1829,981886983012835344),(1830,4169459582458443063313),(1831,70729023284802011896602667),(1832,4169243410226689130510),(1834,1026919682966651047),(1835,4169428079254035374094),(1836,1040455771018879144),(1838,544998782938046486),(1840,1058472370632253615),(1841,1035907085977919535),(1842,968376736504209567),(1843,1094495670428688586),(1844,963869287847886937),(1845,102262836715632),(1846,133053390217328),(1847,14362214489),(1848,102262836756595),(1851,2312459644815663563120083932143647),(1852,15436021871),(1854,1094495120404119727),(1855,129204428857489),(1856,4464621008332886638617),(1857,1094500066327453871),(1859,102264782405665),(1862,842273747377578137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c12461c39d0e59 0x27b60f582cf176e 0xb641f781eb1056 0x20ae461804d086e) (w 0x1a12461c2d913d9 0x45409c84191a26 0x136461804d03d6 0x136026882b0c85)) (q (w 0x13406b88b70225 0xb640f582cf0e0a 0x303c321404d8e62 0x20ae03183ae85b3) (w 0x2432461ce3b17dd 0x18aa4f6cb71047a 0x27b2315c7311262 0x230c08381030e4e))) (q (q (w 0x26c3ed82cf0e0a 0x40e026872103d6 0x1d5a083ca5b08a9 0x9ac082897102d6) (w 0x1c84461828b0e4e 0xb3c38281eb009a 0x2fb408948c38206 0x35c46181eb0206)) (q (w 0x40e167870503d6 0x1f6c16784ff0e09 0x134390810305ae 0x1c140f580d703d6) (w 0x166c64f404d859e 0x7ae1a384488207 0x30d2461c3930905 0xab24f6c1b900ae)))) (q (q (q (w 0x85c38b4afd858e 0x30a402b80309717 0x231a5dbc359131a 0x2143764bd58182) (w 0x2c444984bd98cca 0x2f7e15c88d69263 0xe024d1c9a30c85 0xbc5f04bed8082)) (q (w 0x303e064844897c3 0x327a610c0d712e1 0x1542a44c319906 0x30d6658804c8a93) (w 0x28223edc7db0019 0xa143344a09823a 0x313e0d98856987f 0x1c7a628c27914a1))) (q (q (w 0x20b41754c559ae6 0x252c25187a2905b 0x318661a8c9e98b3 0x2aaa634c60d193d) (w 0x14dc24a4c6b88b2 0x367229bc59505d6 0x9c4244c15982a 0x32061d18a6e98db)) (q (w 0xf4522ca4509a9 0x5a45ab81f30326 0x271e15989c6990b 0xe341c7834b16b5) (w 0x146c64f434b8fc2 0x111e22f844696b7 0x327a542c1831509 0x13c1c74c8b8a4a))))) (q (q (q (q (w 0x326e2948c9e991b 0x1baa3fbc5290fed 0x2e7a5f7c2cf17de 0x2e7e0f281e71c9e) (w 0x276c6a8815d0562 0x23045718c45001a 0x12c0128b19165a 0xe24609802700aa)) (q (w 0x1c8a460c391007a 0x1802650c72f0b36 0x89a654c413082e 0x117c5364cb18782) (w 0xd1c291838094db 0x252c1a38bec9967 0x194c3c7874f178a 0x32ee0b6875697db))) (q (q (w 0x32fe16182c71b95 0x194c396812105d5 0x7cc0f6804903ea 0x126c45f86b304de) (w 0x30d2662ccbb0362 0x2102662ccc5117e 0x1241084cc9831e 0x2cd2666c84103e6)) (q (w 0x2c2c0fa872d186a 0x34434a86b30566 0x211259ac58b0562 0x1cb43598cd18242) (w 0x1240fa80530ca6 0x2cd413181f303da 0x227259accc50566 0xaa4156889d84c6)))) (q (q (q (w 0x2cd60d88cc5166a 0x1c12662ca890e45 0x1a82669c71b04f2 0x1a62674cc3505d6) (w 0x327a67bc7310232 0x32438b4cfd8ae6 0x33bc3cc4d018eda 0x28fa686c7010e5e)) (q (w 0x6dc2d34a3f8782 0x15ec54845a7965e 0x279e20f89e69a23 0x28b21d7c333075d) (w 0x10645554d13856a 0xd6c0da85089a37 0x34b604883fe9a43 0x2162698c5bb03c5))) (q (q (w 0x34ce0228d31052a 0x13c269fc2df0b95 0x1402278c0450732 0x7fc699495392a6) (w 0x2cf61ab8b3c9a83 0xb3c698829501d9 0xb3c6a04d4b83fe 0x353620c8b309a83)) (q (w 0x351c01784711899 0x344164844b055a 0x353e2388bf8989b 0x31366268dbb1b26) (w 0x346aac1ff0a79 0x357e0ff8bfa9ab3 0x2cc26b1c3570f55 0x166c6e84d678266)))))) (q (q (q (q (q (w 0x10f41c04d69941e 0x35fe2dd8a6f1af3 0x36064ec859b1c11 0x6cc0f781870c41) (w 0x129c2d785029b07 0x3124163815b16ae 0x36ec6a381b30f02 0x363662686969b0f)) (q (w 0x1e5432a83a310a6 0x363e3b78a0f041a 0x2eb40ea861b0559 0x6cc6c38d8f058e) (w 0x1c026c3cdbb1a8e 0xf9c62487990b86 0x361c0a881550586 0x36ec6a381b30b7e))) (q (q (w 0x30845e143e7824a 0x170e0d98781029e 0x36ec6a380531b05 0x36ec2e18d689b0f) (w 0xb0c50345c39a8e 0xf9c35a8d870b86 0xf9e6a38dbb0366 0x195409a83a3092d)) (q (w 0x1e6456385bb0b7e 0xf9c00688ad0f2a 0x379a2e1c6b50b7e 0x214c3b74ac78592) (w 0x16fc1744d878b86 0x26341564d8f824a 0x361c1c98d8f0566 0x1dbc6dd845f1b02)))) (q (q (q (w 0x16fc1f3800d115a 0x6dc6c685c3024a 0xf9e6508d471b76 0x4ac3548ac70d19) (w 0x35c287412b8242 0x166c095864b13e6 0x36ec6a381b307ce 0x360a2e1cca1022a)) (q (w 0x16fc586476f8092 0x170c65088ad8b76 0xf9c2cd87710eda 0x170c02b89d88b87) (w 0xb0c1638d688b87 0x227424d4ac79b76 0x84c5d585f50dea 0x5745638b4b0552))) (q (q (w 0x6cc2e18d830c42 0x1dc46dd8d471942 0x2b1a24dc3e70b36 0x824624864b0ede) (w 0x32843b6849b03ea 0x351c1f3859b1b76 0x344f98c248937 0x166c65085bf0936)) (q (w 0x2a244a045c387ce 0x9415682b30592 0x126c00683e70b36 0x2ffc6dd8ca10b7e) (w 0x1dbe6dd8d47036e 0x192c159812b0b79 0x36ec06b8047055a 0x126c00683e70b36))))) (q (q (q (q (w 0x6dc3b78ca10b7e 0x170a095cd471b76 0x170e3b6877104f2 0x2a2c2dd85bf0385) (w 0xb244f141c383fe 0x141c2858d1c8edf 0x351c2dd83810682 0x1db24a0c3e70b36)) (q (w 0x258c17449e383fe 0x3465089e30566 0xf9c2cd85bf0936 0x36ec5978d4692c7) (w 0x44c04a85a693c7 0x351c4f182a112c6 0x281a4b1cdbb0256 0xa1c6e849e3836e))) (q (q (w 0x258c4f14a078512 0x131a4b1cdbb1a8e 0xe644a044c789b6 0x16fc24d800d008a) (w 0x1db24a0c96317fe 0x258c2e14a8989b6 0xf9c2cd86f51942 0xc161828a408b87)) (q (w 0x5ec0de822f1499 0x78c47d884511de 0x290614885bb0b7e 0x16e42df82850a6d) (w 0x2902526c41b023a 0x1b143b28d4709da 0x1db40ff8dbb17fe 0x16fc24d800d1942)))) (q (q (q (w 0xf9c2cd896313e6 0x14545038c5c9483 0x36ec0db835b0a0e 0x166c2e187671a8e) (w 0x3402289d907ce 0x258c5ff85bf0936 0xe42503c5c30eae 0x281c03f835b12ca)) (q (w 0x10640958d470b72 0x27641f3859b0ee2 0x126c0068a41008a 0x29064b18bff0b7e) (w 0x2ffc5208a4d1b89 0x1dc43b68ca112c6 0x1f72520c3e70b36 0x34650876d03fe))) (q (q (w 0x258c4f985bf0936 0x5a3eec3e70b36 0xa7c2db4a4d8faa 0x12044a0850b08b2) (w 0xff452689d91496 0x26450381c3043a 0x29043aa87dd1b8a 0x1db43b881ff13e6)) (q (w 0x4ac4b18ca10b86 0x166c3b3849b001a 0x4ae2df8dbb07ce 0x125a1f3c4111661) (w 0x28d21fec5bb0b7e 0x29da24dc1f503fe 0x1ed464f459b8242 0x2aac5d883fa8b87))))))) (q (q (q (q (q (q (w 0x1f760958c9e8eab 0x1324a0ccdf193d 0x342c505896385a6 0x281e4b18c9e93b3) (w 0x1b0a505c05511cd 0x276411946c38362 0x281a51ac6d9001a 0xd6c2544a418a3e)) (q (w 0x193a526cb911316 0x29de39486af19d6 0x140a545cb590cfd 0x30943c74ac78366) (w 0x278651b89e0961b 0x14ee29d83250c3d 0x28de0c4891b02b5 0x18be00684d90c5d))) (q (q (w 0x327a5acc16d09ad 0x1325d5c0ff1a7e 0x3345454bb185a2 0x1b6416786d10182) (w 0xb3c06b86d09517 0xbc3d48b0897ff 0x20cc04a86d90cbe 0xab408a80550226)) (q (w 0xb3c3688bff1022 0x1fc4b7465f8dae 0x25451947a9946a 0x1dfe500877e92df) (w 0x134373896f0f52 0x1ea616786d10592 0x1b443f6877f0099 0x31743ab477f859e)))) (q (q (q (w 0x1b6c3bf80ad012a 0x1b4416386df0f52 0xb5c545477f859e 0x1dfc06d82a10db6) (w 0x1b5c16786d10cbe 0x2f345f242a18dce 0x44c04a89d9005e 0x19fc16b812f1362)) (q (w 0x1b4402682230ede 0xa8436b8055059e 0x1b3c16786d101ae 0x258c150cbb10b96) (w 0x2ec411885ca8cbf 0x1b460da88dc8d9f 0x1b5e02c809b1cc2 0x35c0d88b651415))) (q (q (w 0x1dfe32f85cb0d9e 0x1ea62e289651155 0x129431a82330e31 0x7cc46e870d04c6) (w 0x38ac3d4802f06b2 0x25436b877f0016 0x1b3c167807f0136 0x1dfe32f85cb00b2)) (q (w 0x32c4c68bd11629 0x45446382cf01b2 0x1dfc45f80590222 0xe9a3bfc65f0b96) (w 0x26323d4c02b11ba 0x172a463cc3900c6 0x1dfc384865f117e 0x239c384496f859e))))) (q (q (q (q (w 0x197c0ec88b9059e 0x6c45b2877f0b96 0x1dfc384896f01ae 0xb3c2e5865f0d9e) (w 0x197c07f8c348cbf 0x2102367cc9f0cbf 0xe3a3bfc15b02ce 0x1a7a45cc39106d6)) (q (w 0x2562473c6411912 0x2634158496f8566 0x106424a4a019852 0xe4c51ac00b1417) (w 0xb1c1618c7c9517 0x325e6c16b0a6a 0x46407682e90a72 0x34406b86890d4a))) (q (q (w 0x1c7c111865f0562 0x24440878c0a8a73 0xba45f2c115004e 0x346c58a2103fe) (w 0xacc29c82a30362 0x2f3438f874f0cbe 0x32510c223115e 0x6546648be501da)) (q (w 0xa8c0e68c7d031e 0x22bc15982430a72 0x1d3c38f8a21144e 0xfe20cac2230cbe) (w 0x21c42d58cb70762 0x336c252898b0016 0xc6a1fcc53500fe 0x2644ca84eb09a6)))) (q (q (q (w 0x1eac18183f90512 0x6dc013802f0722 0x14d46638a27039a 0x1a1422f885a87f3) (w 0xb9c29cc6a10e46 0x34406b80dd068a 0x289c13783f90562 0x28041c985350566)) (q (w 0x1fcc53743f98446 0x7d461c800d01da 0xacc1a2839305d2 0x37406b80d10a6a) (w 0x28841a285389443 0xe4c06880d701ba 0x275229cc2231402 0xe443f884a5080e))) (q (q (w 0x2a4c25c815a93ab 0x5ac2678a218ab2 0x9c017839113aa 0x14e44d88a1b039a) (w 0xfe629a822307f2 0x28dc29cc995114d 0x62411189b1039a 0x16ac2ac48a78486)) (q (w 0x267a51bc22313ab 0x28dc267899509de 0x229c01680250722 0x9b413381890486) (w 0x654111853507f2 0x229c57241958cbe 0xfe6111826704da 0x49c3588c3d0ce9)))))) (q (q (q (q (q (w 0x1222093c1150232 0x5545e144898b72 0x7fc57383fc89df 0x1f0c3ab43fd8f2a) (w 0x364c453c4a90fda 0xe641fe499f9a8e 0x267c68c87990f2a 0x57c46a838687fb)) (q (w 0x89c2fa815102ba 0x34321c3c4a90426 0x1cbc573879507fa 0x2b9c632879487fb) (w 0x115401481f2933f 0x59c6788d19133e 0x28645c481b112e2 0xff40068d4701ba))) (q (q (w 0x346a1fecd930b7e 0x2acc3c7499f88b2 0x49c15985bf0eae 0xff42cc82c90d26) (w 0x364c2998d4701ba 0x251617c8944824f 0x286606d8be117a5 0x28de13c812f05cd)) (q (w 0x14cc15985bf0f26 0x1bf46c982c90d26 0x49e1fe8599024e 0x3092549c5bf19b1) (w 0x286413c8d6513d6 0x1e4c6c98d470dfa 0x1e3c29985bf001a 0x22b250cc3fd0b32)))) (q (q (q (w 0x229c3a648ad83fe 0x364c6a389eb115a 0x16643c785330f26 0xbc5e9474d87fa) (w 0x28643a68d6517b6 0x364c6a385bf001a 0xdbc28b48a7824e 0x11540d285530b6e)) (q (w 0xdbe15682ab08a6 0x12a428bcc670ead 0x229c06e836e93d7 0xdbe0938d931a8e) (w 0x49c6c981b115bd 0x9fa28bc4a90a2e 0x1d346b2827f81b6 0x346a381271b26))) (q (q (w 0x1bf23a6c5bf0a2e 0x145c006874d19de 0xdbc2388693025e 0x1e3c2998d470b7e) (w 0xdbe1fe85990f26 0x45409288111ac9 0x145e29981271b26 0x49c6c98387115d)) (q (w 0xff42cc86fd0f26 0x1e4c4a186fc870f 0x16fc29983fd0b32 0x7d40d88b6687fb) (w 0x346c9812707fa 0x16fc2998517070e 0xe1c10e88ae870f 0x49e0938d9306de))))) (q (q (q (q (w 0x27521b7c2c30a6a 0x299c33a4387894a 0xff62df826f0512 0xff4513816b070d) (w 0xb243958c7b0d26 0xacc1b78127058e 0x30321b7c1270a6a 0x25c21c3c5bb0b7e)) (q (w 0x49c29a82a30966 0x289c0b58a2102d6 0x49c29a81cd0546 0x14d4419890487fb) (w 0xe1c0ca45178ab2 0x16cc22a86a9070f 0xff425285590a2e 0x6c4013802f001a))) (q (q (w 0x167c2df819b0546 0x289c29a815d06de 0x26409f43fd824e 0x1294325863500ca) (w 0x61c0c5816b19d6 0x3a0c0ad8723001a 0x1aa43b382c3058e 0x218406e8025003e)) (q (w 0xacc1fe89b101ae 0x16fc51382670a6a 0xdbc2cf8291024e 0x1c8c66282e6827f) (w 0x37415983fd8b7e 0x26c414880d710c2 0xdbc2cf812718ae 0x73a28bc13f04de)))) (q (q (q (w 0xb9c39141cf896e 0x167c2df809f18ee 0xacc09f826f06de 0x3a428b81270a6a) (w 0x3a609385350592 0x1c8a299c53902b5 0x16fc346837514ce 0x45443a83ea8a73)) (q (w 0x9c0178539021e 0x167c16480e90136 0xa8c159826f06de 0x90c0e685330512) (w 0x4fc09385170a6a 0x3a406e83f881d3 0xb1c6e841cd824e 0x3228bcc5710aa))) (q (q (w 0x1aa40ae85bf070e 0x26ac0c485170336 0x167c09380e9027e 0x2ad21c3c1cd06de) (w 0x6940b68533094a 0x49c07489ab0312 0x73428b8387027e 0x4fc07489ab0312)) (q (w 0x35c093836f0b3e 0x3a609380e907f2 0x4fe38285a10e55 0x69638b81331d01) (w 0x16843c78a951d01 0x16fc0b6800d034a 0x99c04a8e49027e 0x73607482651b3e)))))))) (q (q (q (q (q (q (q (w 0x73425287ad0ab1 0x2c7248d9f050a 0x4fc133809b012a 0x2c320e6c0e9024e) (w 0x69408685a1022a 0x12940b6800d01b2 0x9840c4828f156a 0x49c469813f0b7e)) (q (w 0x2940e6826f01d2 0xfec1d889a8834b 0x73413785b904c3 0x694136809b0016) (w 0x24b40a141a5824e 0x44c0868029008e 0xdbe07488d301b2 0x1fc04d875d0349))) (q (q (w 0x69607480a506de 0x38d41b7c4190015 0xe1e04a88d3024e 0x2e141e08df30949) (w 0x156c06c8b5e8a2f 0x14ce07488d3024e 0x1562266c4cd17d1 0x2cc266853992f2)) (q (w 0x28cc084847b0162 0x9b413780d9021a 0x129429c40b1812a 0xec452c83030162) (w 0xe1c28b800b0a66 0xa1c1368c9302ae 0x6947248289012a 0x3a409388d30b72)))) (q (q (q (w 0x3a46cf81cd04de 0xc4c44289dc8163 0xf043cd84b3094a 0x234c09380b3970a) (w 0x10444bc410981d2 0x7fc6d441a58ab6 0x16ec2df81e703ca 0x36641ac8390839b)) (q (w 0x734469803d008a 0x3684132815d099e 0x34074813f0162 0x7362df84a511e2) (w 0x1942143c125027d 0xdba1c3c6410b42 0x3a46cf84110212 0x9bc2dc85928213))) (q (q (w 0x3a46cf81cd099b 0x207c6cc41cd8212 0x9b400684cf115a 0x4fc14385bf1106) (w 0x37a40588da11b3e 0x145e07488d3094a 0x16e428b807f07f5 0xf0450a83b10212)) (q (w 0x234c0e6855f0ab6 0xa1c63580e9024e 0x42407480b11b42 0x157c26688008163) (w 0x2e146cf855906de 0x3a409388d30162 0x16e41b783fa8213 0x28542ae83b11b3e))))) (q (q (q (q (w 0x49c46980b1170a 0xe1a058c10901d2 0xa1c09a8da116fe 0x3a608a88d3027e) (w 0x42634185a10d25 0x43a0e6c2c915b1 0xd1406d82b1004e 0x7360748115039a)) (q (w 0xa1e512859f13a5 0x1dbc4f9859f14e1 0x3a60e680e9050e 0x2bc20e6c2a10019) (w 0xb743fb42a18a56 0x145e29583e8899b 0x20e2299c51d183d 0xa4472745398a36))) (q (q (w 0xa6606d82988ceb 0x20d23a6c5a3181d 0x1604696475d85a6 0xbfe17f89448f5b) (w 0x197a3fbca230cbd 0xb840f1480190f6 0xb7e16f8258903f 0x40a41ac2cf12b5)) (q (w 0xb843db41038af2 0x1ede2bc8a2885c3 0x34ca41cc4ad1509 0xa9444e4855859e) (w 0x1ea601287a8854b 0x2432430c2cf1321 0xb4c693487b81ae 0x9ee2e2827a913b)))) (q (q (q (w 0x1d7229cc5710a71 0x3746b6475d8a3e 0x21ee029887a914f 0x9ea456c04d161d) (w 0xa6c2c9427b8b82 0xb8214dc5b907f6 0x347c39542e183fa 0x107c13e8260920b)) (q (w 0x21409385b91b4a 0x9861ba80b107c6 0x98406d8c6d0561 0xfaa130c3ef0162) (w 0x4ec44e87310832 0x34013802f021e 0x98407480b10b7e 0x36c15889df0566))) (q (q (w 0xfae06d82b10362 0x2414087813b1139 0x3a415982a3004e 0x16fc00680b107d6) (w 0xaaa130c2610b16 0x1e1a130c26101ae 0x9845eb42a38b3e 0xfae2e785d484c3)) (q (w 0x1b241f5458b8d7a 0xe1a1f5c58b0b42 0x16fc10281fb1406 0x24b4014810a870f) (w 0xaec08480d3026e 0x1684387458b91a6 0x10644e7489d8eee 0x1cec2d08706921b)))))) (q (q (q (q (q (w 0x7041c383ea9287 0x22742df82e705d6 0x162c17343879286 0x22c0498e49070e) (w 0xec4486807f010a 0x10644d482790b7e 0x9e407481270b72 0x2c41308da71b3e)) (q (w 0x2432045c261027e 0x22c6d080910762 0xdba049c0b11b4e 0x157c3ff426187de) (w 0x16e413c80930ab6 0x2c46d3813f024e 0xb0c4ca40939b3e 0x1f84500436f858e))) (q (q (w 0x11401f87530cae 0x13fa0e1c7850386 0x1e5c0e1800d01ba 0x1adc04980e90b7e) (w 0x36941df87310116 0x31ac4ee41c3824e 0xe1e2088da501d2 0x156c2d489dd1b49)) (q (w 0x2cc20e1c1270386 0x1bfc0e1841901d2 0xfae0e180b104f2 0x3a41f58b310e59) (w 0x1a721f5c1c30832 0xfac3ff44ff929a 0x70c2ad855f0b72 0x7dc41c43eb824e)))) (q (q (q (w 0x3a40588d068b17 0x16a61f780b1110e 0x25cc3ffc4190385 0xfae1f583b10b52) (w 0xfac20c8b310d65 0xfae0e1808b01d2 0x1bb44b983b113b9 0x267c0e184190162)) (q (w 0xc2a2d4c1c301d2 0x1cc1ff430b8982 0x14dc3a7430b8616 0x2c42dc85bf1ae6) (w 0x16a41f581c301d2 0xe4c3e244c18ffe 0x13043ff80e9092a 0x70c0748d1a8983))) (q (q (w 0xc2a260c4c108b2 0x17bc60e821b0002 0x175c2ea86070c52 0x5e411582bd029a) (w 0x294467c82e705d6 0x1592000c2790122 0x17fc23386271a6e 0x164c1b183d7064a)) (q (w 0x16fc68d84950b2a 0x3a409385410b72 0x1aac35186a1086e 0x2c404584c109fe) (w 0x1aa2185c1c30832 0xa6a1b1c6b10b3e 0x107415e846782f2 0xb7c00082e705d6))))) (q (q (q (q (w 0x9e42dc85bf19f2 0x5e415f44c18122 0xb9c175822b0382 0x8ae0488cf905be) (w 0x15042dc85bf0982 0x24c14880e9024e 0x241405883e304f2 0x22c18583630386)) (q (w 0x13062cf87770d92 0x3a42dc85bf0455 0x241413c80930522 0xf8c04583630386) (w 0x1b24058830b0457 0x110a2b2c59f0eee 0x86c2308343076e 0x53414d85f1082a))) (q (q (w 0xaec15e81790bbe 0x33e416f82e705d6 0x1cec2608565018a 0x16fc2cf86c90eee) (w 0x3a409385410b72 0x241413c80930522 0x22c1b180910386 0x5e6058830b07c6)) (q (w 0x1d9436280b10455 0xbaa10dc30b02f2 0xaf4000841d08ce 0x3841fe8cf905be) (w 0x1b143b283eb0436 0x9e41b1809102f2 0x70c18583e3120a 0x16fc04580930522)))) (q (q (q (w 0x49c2a080b10b72 0x2cc005400181d2 0x1e9a045c1270002 0x22c21787d9110a) (w 0x24c413c8da707c6 0x2c4000800b1152 0x6940454093824e 0x400585b90782)) (q (w 0x234a059c093024e 0x3a42df8925115e 0x1a32049c0b30126 0x2412059c6930b3e) (w 0x37415540e98126 0xf042ad85ab01d2 0x3a409380010016 0x22a049c093027e))) (q (q (w 0x400583c1070e 0x22e0498da5024e 0x24e3d587f90719 0x2c6058822311a5) (w 0x1a9a074c0430ca5 0xd7a0bcc6af0afa 0xee44e041a586d6 0x360a0e1c7230e3e)) (q (w 0x7c07e421b927e 0xa1438d422b81be 0x15d464f429b8cc6 0xf540c98b568557) (w 0x7ae06481ea8617 0x2daa1a1cdd31661 0x61c52f435f8352 0xe1e240871e86d7))))))) (q (q (q (q (q (q (w 0xd121dbc08105bd 0x20b21eac11501f2 0x181439843eb8412 0x105627f86b687fb) (w 0x1e5a221ccd30dd5 0x118637f872d04f2 0x1e5a233c615193d 0x18ea260c7531662)) (q (w 0xbaa27fc6b30412 0x15963508c35082a 0x59c45d818f144d 0x175e3e384948b53) (w 0x19a22b2c1ff0ac9 0x50405a45df94d2 0x177e2ef86f0816b 0x17be35980450e9d))) (q (q (w 0x3ea2f8c4290cc9 0x3da00ec01d004a 0x149c3c6422b8456 0x167c3bc46058ea6) (w 0xacc54946078ece 0xa8c48546279b4a 0x20441b142a382be 0x24144698115024a)) (q (w 0xa1e46982870592 0x241413c8c251add 0xa1c6d2822307c6 0xd8e09588d30116) (w 0x241413c81b110ad 0xa1c6d2822307c6 0x3409588d30116 0x36921b1c5bf06c6)))) (q (q (q (w 0xf8a354cd6f19de 0x4ac04582230546 0x203422b42a391a6 0x73c28446ab88aa) (w 0x22dc57d41cf8a02 0x2c023bbc3790d93 0x13464f47f986b2 0x1cbc21a881c8fff)) (q (w 0x1c145a88b2d02ba 0x35c016802b129e 0x1fc08786d70dda 0x2a4221ac0590222) (w 0x4543bb480d8a4a 0x190c096868512ea 0x207610988828eef 0x20b6396851b0e51))) (q (q (w 0x1c0244ecdcd0e9d 0x2ab245dc6eb0b3a 0x242e0ac815302ae 0x2436382859d0e5d) (w 0x1d9e3b385a30e21 0x249639683990e3d 0x324a2c35d1595 0xe6438b494d96a2)) (q (w 0x25e61ae8e6692b7 0x1e7c1b082ef06f9 0x18540998dc086fb 0x1d3c24387888f3f) (w 0x1d2c4bb87529323 0x267e2dd853d0732 0x26a638d85a30ee1 0x1ada4d5c1b51999))))) (q (q (q (q (w 0x26c4e0c65b050a 0x217e137826710be 0x3924e7c09b18b5 0x8345cc40e58646) (w 0x5445fb83238416 0x274c6b8835493a7 0x15bc64f4355868a 0x278431f49d3824e)) (q (w 0x146438a49d58dfe 0xa2c61a49e18e2e 0x280e15185f49403 0x91605e8245016d) (w 0x1a0a50ac0250559 0x321c38680c5192e 0x22b648288ac818b 0x1c7a50cccdf0fb9))) (q (q (w 0x243a510c6890572 0x10fc1ff41218242 0x28c4183443f8a2e 0xa14342490f8606) (w 0x29bc0728aaa9447 0xae4167885905ce 0x1a6409c865681cb 0x288e5118658944b)) (q (w 0x28c609382210115 0x5f252fc3290985 0xca429f417d8b0a 0x12fe25f861e8b0b) (w 0x299e1de842d0815 0x1992542cc03186d 0xee2549c659025e 0x2a165498a850266)))) (q (q (q (w 0x1f7e3ef8ba70601 0x9fa54ac5290f7d 0x26c1fc8bd30b62 0x25c2556c8330052) (w 0x28cc556805d02d6 0x2ad604d83f90e4e 0x1cbc3918a4f0e61 0x293e45b804d0e56)) (q (w 0xb1c5da82890285 0x2f6c1488727108e 0x9b41358047149e 0xfe40868833156a) (w 0x75c41f48478136 0x1c9c5da81ad055a 0x1994401872c835b 0x9b40d682890e62))) (q (q (w 0x26c023864304d6 0x75c62e41ad9066 0xde4014805d0a0e 0xac4156825d116e) (w 0x26c1fc872717ba 0x6b65568833035a 0x26c0d68bdd108d 0x75e68d8730835b)) (q (w 0x206a12ec41907f5 0x75a401c9050052 0x2b5c45b41d7868a 0x75c0238643090a) (w 0x1c84401845908e2 0x940148905130e 0x2b5c238848483af 0x200e02384590c86)))))) (q (q (q (q (q (w 0x1cb21c2cbbb0709 0x200c22a481b8a3a 0x200e06c88b70052 0x41a41fc15f1ca1) (w 0x41e4e4839306ae 0x1c7c58d803d0709 0x9422b834112f6 0x1eb43ab86ec870b)) (q (w 0xfbc3508307108f 0xc0c4234a4f8976 0x293c0258975020e 0x1a8401283850762) (w 0x41e25d83ef1006 0x24fa1c2c7ad0dd9 0x41c39488038946 0x41c5f38720820f))) (q (q (w 0xd6c5a44107804a 0xc02527c315108f 0x1cc2556cb4f180e 0x282c3904ab59416) (w 0x2b5e1bc86ce9597 0x2da56cc3790329 0x106452c40b787b6 0x2b7e0ec85c287b7)) (q (w 0x2b96329803f0d65 0x281a058c0b10255 0xa542de4af18f6a 0x2de1f080b6852b) (w 0x2aac3858d4b1cdd 0x1c6a580c00d007a 0x34c468d8657052a 0x54c0ab8c92852b)))) (q (q (q (w 0x4ac5068766961b 0x49c569812a961f 0x5743ae4ad995b2 0x9470786aa9637) (w 0x2d3e1ac8d63174e 0x2d7e2858d591cd9 0x9430d839311ba 0x221422a87c50056)) (q (w 0x243459e84a7169e 0xde432f81271216 0x2d3e1ac8ad90b76 0x1f125b3cb2d1885) (w 0x368408481191516 0x945b3813f1b3e 0x399c22a80d30056 0x1f161ac8ad90ba2))) (q (q (w 0x344be82950015 0x2d2401e804b1bf2 0x4bc3ab83110f56 0x4fc44284710212) (w 0x2b641bc865f0116 0x2d3c3e2845906b2 0x11c41b68b00852b 0x15c02a804b08b2)) (q (w 0x328c1b6c3790cbe 0x264a580c025020e 0x30b41c68c43089a 0xa5459e84a31602) (w 0x2d3c1ac8ad90f8a 0x12dc2808c92852b 0x564259815302ae 0xa5656c8359052a))))) (q (q (q (q (w 0x15ac0ff89210f95 0x3484280800d0a16 0x18542dd83790cbe 0xa54058835b15b2) (w 0x248425187569243 0xa5614a80b10256 0x38745de8ce30c5d 0x128c608815b02d6)) (q (w 0x18542dd83790cbe 0x1454285812b0ece 0x1d5c56c80b10ad6 0x18bc2fd87568c5f) (w 0xdb2058c12b0162 0x358c5d381070f62 0x1f141ab88f5110a 0x262a1b6c0b115b2))) (q (q (w 0x18be1ab85fb994e 0x186c3d4839316bd 0x129c31786ab131a 0x23d459e836d121a) (w 0x16ec1bc865f06ae 0xe221b6c0b115b2 0x22143ab831113b6 0xa541ac82630f8a)) (q (w 0xdb4093808b0162 0x49c045821f161a 0x2282058cad906da 0x30a4018429580ae) (w 0x12c4c6834f006a 0xdb66918a06806b 0xd140998c3d1525 0x33b434947c5822a)))) (q (q (q (w 0x2a4c023884a9143 0x4541a28133090a 0x7d40ff89d09097 0x243628d8ace91eb) (w 0x337408a89030689 0x1a6417282e91446 0x264e2c78c9e9243 0x6c401288f51241)) (q (w 0x266e0a8899a9243 0x19fc43d81511841 0x258c61a8bf30d06 0x21ea4e8c68f059e) (w 0x2b3e0d880d71672 0x874110812b1325 0xb0c15688af01ba 0xa46c1421d93a2))) (q (q (w 0x7ca457c1b10a0e 0x88c014868110fe 0x1a64059812708aa 0x21fe0d882b10426) (w 0x21fc4c98e8313d5 0x16bc2d88e1f115e 0x87449082ad058e 0x8764e8868f0362)) (q (w 0x12433e81210c71 0x264c3ab88dd00a6 0x147410e868313a2 0x7bc28a8e5490ff) (w 0xd74653850703e6 0x21fc2d181090d1a 0x147410e86830d1e 0x1d5c13988f0915f))))))))) (q (q (q (q (q (q (q (q (w 0x42470f8993075a 0x22bc0cd81b5034e 0x147410e868313a2 0x1a344c38de084e7) (w 0x126425489e9193e 0x4244c9875718ce 0xac01781b50d26 0x147410e89d10336)) (q (w 0x2cb43ab8172915f 0x1a5c34689ab06ba 0x21fc2ce85a30212 0x9cc0a88155115e) (w 0x87628e821d0d06 0x2cb428589770d21 0x1a5c346835d0a0e 0x1a0c084859d0b46))) (q (q (w 0x26b434842738d32 0x311a43fc1ff0d32 0x22be4668b2d0b5e 0x21fc4578ad10255) (w 0x49c1118d0290ff 0x1474139887f0116 0x87400681ff0732 0x233c5b9487f93a2)) (q (w 0x121466186589243 0x196608a83450266 0x248634c89931242 0x21fc01587c501d9) (w 0x274410e800d1242 0x7fc681851d0732 0x8764e8821d001a 0x20443468ba50d05)))) (q (q (q (w 0x4541a2848516fe 0x874159869919de 0x8762c7868112c6 0x1f160ff8963092d) (w 0x1a6410e8659092d 0xe640ff89630a3a 0x21fe1a282ea843b 0x9ca490c68f159e)) (q (w 0x24845408109036a 0x19fc66e858f17e6 0x42464f4273843a 0x82431c8bf71cfe) (w 0x2fcc2c7827303ea 0x9ce10e867f0a3a 0x5b442081f5092d 0x274432c83990eae))) (q (q (w 0x87433f851d0d32 0x2ca10ec68504e6 0x3092139c35906b6 0xa544f1800d068a) (w 0x6dc28388af0b5e 0x2cc09585a30d06 0x1a1466e865f0d1a 0x87434482730162)) (q (w 0x36447a887e8167 0x1a3c6538b750056 0x2c43428cdd0cbe 0x2cc10e868904e6) (w 0x2dd42d888068c73 0x18e408480dd08aa 0x1a2434782730166 0x389c3e240b3843a))))) (q (q (q (q (w 0x15c025800d090a 0x874344865f0d32 0x23743ab42738d0a 0x23d468a86810b63) (w 0x1f1433f802b0d32 0xe3406c8393068a 0x1a3c342827316ea 0x874344865f0d32)) (q (w 0x2d4a32cc5190c73 0xe4433f86910056 0x329c28f851b16ea 0x19643498b3d0c72) (w 0x18e610e86890d1e 0xbac24d815d0a71 0x1d5c3f88cdd1096 0x1a1432f86990d22))) (q (q (w 0x87434483910606 0x28a403f8a048cb3 0x12545428345090a 0x262c3458de10832) (w 0xe441c983030cb2 0x8743448699071a 0x147c00646398c72 0x197c31c805704e6)) (q (w 0x1a12139c21d0d12 0x18e628c853f11ea 0x340af87570d01 0xc0c29c815d03e6) (w 0x136c31c8393071e 0x228229cc6990d22 0x1a24059827306b6 0xbaa059c21d0cbe)))) (q (q (q (w 0x2641a288f51446 0x37843ea88330d0a 0x1a4c29c80b30b1e 0xb4017802906b6) (w 0x87432f868904e6 0x2ce34a86990d1e 0x235210ec3030f59 0x13aa139c4d3032e)) (q (w 0x1a320ccc33d0332 0x136c6b5433d8b46 0x18e626d8caa8a73 0xab232cc4191079) (w 0x114c5bb8c4b0b66 0x25c220467f8782 0x4541ac845308b2 0x36422b8029021e))) (q (q (w 0x15ec17a8e350782 0x42a344c5810016 0x1a2e065810b808e 0x1eb658c840716ed) (w 0x205c2bd880305e9 0x24ec0894803849e 0x24c457448078946 0x144445281f50e62)) (q (w 0x201c04b87ad1276 0x128c40185750b8a 0x2c2bd82f5102e 0x22ba401c24f0b02) (w 0x205c2bd82f5036e 0x2cda401c803049e 0x201e5b8887b0362 0x1d4c2c781291829)))))) (q (q (q (q (q (w 0xc5458a8c8c8253 0x38422f81430882 0x367440b85810016 0x110612781150d12) (w 0x24c422087cf1449 0x93c08a87970b8a 0x1d4a220c5750e62 0x4dc3ea858f1aee)) (q (w 0x205c2c0800b012e 0x1e5c3448d9d0f0a 0x110412781150aea 0xb44c581288883) (w 0x44404b80cb0cf6 0x16040058441021e 0x15d41278689102e 0x11064da86568253))) (q (q (w 0x1e5c22080470251 0x4a401e80550ea6 0x1a246ce88030f26 0x93c2ba85c10d6e) (w 0x1a2645c83008883 0x205a248c4590921 0x15470b47cf849e 0x4e434548038966)) (q (w 0xc545d486888d17 0x18c2344c433077a 0x2014373822305ae 0x280463842d792c6) (w 0x197c1bc816d09ae 0x87c31a484b8952 0x26c40db84a490ff 0x258c3ed86e705ae)))) (q (q (q (w 0x26c02e42d7900a 0x1f6c32f83790db2 0x17616b854112c6 0x7a601e81e91489) (w 0x315a402c5191521 0xba439748a18592 0x258c0d886e691eb 0x248616787190562)) (q (w 0x1c644b18b710dcd 0xb3c38c829f059e 0x200433c429f9242 0x44c03f80950f32) (w 0x253c425878b00a6 0x1c0473281670ec2 0x258c50782d10dce 0x8f4163872f186a))) (q (q (w 0xb3c38c829f055a 0x117c640429f9242 0x1c6406b8c3485a3 0x2b0c14fc29f059e) (w 0x49c64587909003 0x24f2490c29f05ea 0x1f0c18a84a90096 0x264e3cc84190ec2)) (q (w 0x1b24d6c9210dcd 0x30943ca406d8266 0x26d63978ae70dce 0x19e44da82850f31) (w 0x7fc27846798e5e 0x14da278c6e70e5e 0x1e6425382791326 0xa7c17a8781167a))))) (q (q (q (q (w 0x4ac093872f15ce 0x13c43a880b10e02 0xa7c17a851f193e 0x296c22744f18dce) (w 0x1e524c9c3810682 0x186c22a44f189e2 0x32046aa84590a16 0xeac28f835712a6)) (q (w 0x7f457383930f2a 0x1b9c27886550e5e 0x6fc30b461b935a 0x35542c283d10986) (w 0x7f41d187af1902 0x2b9c373873f0f2a 0x13b427886550e5e 0x263435544f1935a))) (q (q (w 0x1e2c3a8835710ca 0x186c27885290a56 0x2a8a278c9ad0dce 0xbd4278861b8256) (w 0x2dfa278c6e7053e 0x13c435a86790276 0x13c42de865489e3 0x4ac5b987948cf3)) (q (w 0x19e439782f50dce 0x1cbc57386e7053e 0xf440e48a5e8cf3 0x32043d78d5517f6) (w 0x1ad61d1851f03fa 0x1e52472cc4d11c9 0x2b9c39f84ed0d6a 0x1cbc27886550cf2)))) (q (q (q (w 0x186c37389210dce 0x13c614f82f50dce 0x1d8230dc429091d 0x12542788419149e) (w 0x1e6428e875115ce 0x19e63ca851b0f16 0x1d841e584190375 0xe3c18883150602)) (q (w 0x14bc32a80510f9a 0xe4c1d183a1073e 0xbd43c0873f0cf2 0x1e2c3cc851d0ea2) (w 0x6ee27887950a36 0x23941e5c0dd1695 0x13c439782b30256 0x6ec14f82f5193e))) (q (q (w 0xd961b287f48a5f 0x19563c885190f29 0x1cbc14f852f05d1 0x49c40287908a5f) (w 0x7d43ca82f50a5e 0x14be28e8a9085eb 0x2e3a11dc23b1105 0xbc1c84679812a)) (q (w 0x1c0467187568d6b 0x2b9c278863304f2 0x1c6462686970f32 0x13d234bc72f1002) (w 0x21bc11e822702da 0x31240d98b0b03da 0x2004093812b0d2e 0xa7c47a422789e2))))))) (q (q (q (q (q (q (w 0xacc11381f515ce 0x4ac09384f10796 0x2b9c17a423d9002 0x89e11e8719044e) (w 0x8f645589d70a11 0x89c32a81bb044d 0x28a459084948377 0x64c0c384d4844f)) (q (w 0xbd60e88c72853f 0xaa20d6c0d70359 0x5b40f688f105ea 0x82c1a089a285eb) (w 0x1c9c0c78bb50bc6 0x14740f68621007a 0x1cb40b685e50e3e 0xe7464243cb8366))) (q (q (w 0x2e3c0248c330c86 0x179438f851d0796 0x1cb40b686210e4e 0xbd449d43cb8366) (w 0xf2e0d983cb10de 0x2f040b6847d03d9 0x2374014804911e2 0x24d426c81e888fb)) (q (w 0x6d423e41e9873a 0x13c60aa89aa88fb 0x11f40b68b1d0452 0x228c0ea88cc8453) (w 0x87c67181930996 0x11f40b68727177a 0x1b4c67183cb0452 0xf2e4a087208453)))) (q (q (q (w 0x12a40b687d311a9 0x1b4c0d886d30452 0x12a41858e5888fb 0x11f6369847d0452) (w 0x1b4a27ac0570da5 0x317c39645e399c6 0xc0c29946558c86 0x7d432a88db0d2f)) (q (w 0x13d438f872d0da6 0x2ad227ac5e30c86 0x1c8432183a30eee 0x236c34b871f062a) (w 0x190c39682110326 0x13d40f888dd0396 0x1c7a27ac6d302da 0x201439645e38082))) (q (q (w 0x195609f87050e56 0x13d401e88dd0362 0x1cb234bc2290da6 0x1b9e395804d19da) (w 0x1cc439085730d2d 0x1a8418a85e28d2f 0xdac0c9809b11b6 0x8440b6803d03e2)) (q (w 0x23740f881cb0d2e 0x5b432184f5007a 0x27a438f41cb8da6 0xbc63b898b0e46) (w 0x1cac02488dd0336 0x5b413984990452 0x228c23e821f11e2 0x72c369820b041a))))) (q (q (q (q (w 0x13d467e872089eb 0x146410f808b0e62 0x82c106872d1146 0x8a439586d3009a) (w 0x5b442081cb08fa 0x15cc50341cb8da6 0x13d606386848453 0x764475804d0795)) (q (w 0x20b21e5c1270396 0x6ea2f1c51f0396 0x15ec64f469793a6 0x1c6604d882e8e03) (w 0x6ea393c92904b1 0x1174448472f9772 0x284345473f88b6 0x2a4c0738dbe8ea3))) (q (q (w 0x2e140dd4445888a 0x18fc02086f08ec3 0x195c02087528eef 0x19dc04286fe8f03) (w 0x1ebc71f8aaa8f17 0x194c02189908f23 0x33e4005479586f2 0x15762ae81ba8f33)) (q (w 0x151e1d884990a8e 0x1d3a249c4930a05 0xb45a447958f2a 0x65470047f5862a) (w 0x1e4c28c87969003 0x1cc15e85d2900b 0xba413a8271076a 0xb7c398825b07fe)))) (q (q (q (w 0x20540ae83030122 0x1a640f983910e06 0x1ea43b18cf70ee2 0x3740688057005a) (w 0x1e0c06b87f50d6e 0xde432f82910d9a 0x1e4a039cb0b03ea 0x6ec2538c0117ea)) (q (w 0x2d240ca815d0606 0x15c016829503e6 0x1ce039878d06f2 0xab462081d102c5) (w 0x1ce0398cf11672 0x7464d888dd1c01 0x1e4c34c8d350ee1 0x1d4c46e8477165a))) (q (q (w 0x34406e802500e6 0x174e06b86b7005a 0x1cc415989231871 0x205c7008c5707fa) (w 0x174e2e280d70ba6 0x195c0fa81e90f2d 0x5b40f681e98092 0x1704039875303a2)) (q (w 0x334439841d18ba6 0x7b402481f50cae 0x31023fac2b303e6 0x5a43fa486f858e) (w 0x110459c82ad10de 0x7462e981d10e06 0x174c0e88131102d 0x1adc3fa82ac8263)))))) (q (q (q (q (q (w 0x7463c28b3910f6 0x2e0c2aa821b0b99 0x1cc302813100fe 0x96c0488763130e) (w 0x1adc15882130262 0x1e1459c887b1a7e 0x7bc014815d0e06 0x7444d88173030e)) (q (w 0x61e0988c9e82e7 0x1e1459c887b1869 0x744095818683a3 0x61e0b980730c0a) (w 0x13dc3c981271331 0x4c43a981d1030e 0x5ce0b984a700e6 0x61e59c886f0559))) (q (q (w 0x2ce46c18bb31881 0x6cc0c341d18366 0x1e5c28e81e8830f 0x5cc0e8818716ae) (w 0x940d980730ea6 0x7460298c34830f 0x7a61e080291491 0x327c098c1b10261)) (q (w 0x19b40e881e9024e 0x49c63441e9830e 0x7a40c3866d03a2 0x2ff4182853283df) (w 0x1e5c1ce82090b36 0x1c0c67c827504e2 0x1b3404582130446 0x4c44cc866d0ea6)))) (q (q (q (w 0x1cc40f4876303de 0x1e4c01e80490cae 0x14c35b81d1030e 0x4c42e641e98ea6) (w 0x7a40c3866d03a2 0x13fc674413180ae 0x2fa0c3c4150d42 0x65e0cc84eb032e)) (q (w 0xc8a0e8c4450cc9 0x7a64788ce3043e 0x5260a4814513e9 0xe343d58b630fc1) (w 0xd6402587750fe2 0x3a43a741ef8e96 0x86e46681ba81d3 0x6ea182c8b50d6d))) (q (q (w 0x87c0dd43238782 0x88611081ba843f 0x6ea1e0c5590375 0x128c0dd44ff8ab6) (w 0x14ce2a0856c8947 0x6ea254c5410951 0x153c0dd45558aaa 0xf1e2a083c68a9f)) (q (w 0x6ea2acc5690375 0xef40dd45518aa2 0xefe1df81ba877b 0xf221e2c5410789) (w 0x88c0dd43c98a82 0x156e2a088c88447 0x129a2b4c9870375 0x286c0dd44a78a82))))) (q (q (q (q (w 0x166e2a08aa88adb 0x6ea2e6c84d0375 0x29cc0dd45d38fae 0x1d8e55881ba8c0b) (w 0x6ea3ebc541142d 0x2d140dd479b8f36 0x1ec63d881ba8fe3 0x2e723facb870375)) (q (w 0x150456d484d8a82 0x22ae2a08b8890df 0x6ea45ac54116d1 0x312c0dd4317862e) (w 0x11ee23d81ba9193 0x6ea466ca0d0375 0x289c0dd48db98ae 0x23d665b81ba91cb))) (q (q (w 0x6ea490cb770375 0x270c0dd492398ee 0xcbe19781ba9253 0x6ea49acca50375) (w 0x29e40dd49879946 0x266660881ba9323 0x6ea4d1cab70375 0x2cb40dd46358c6a)) (q (w 0xa5e14b81ba9357 0x34ba0d7c1af0375 0x35440dd49ad8a82 0x18362a0860c936b) (w 0x38024e1cdd70375 0x15043e149d18a82 0x274e2a08d5c8f87 0x6ea2abc5570375)))) (q (q (q (w 0x150466749d79c6a 0x15862b081ba93d3 0x6ea4f5c5411b59 0x150413f49f59cfa) (w 0x1f4e2a087d284ff 0x6ea502c541172d 0x15042c347c98f92 0x1fb62a087ec8b0f)) (q (w 0x6ea23bc54108ed 0x399c0dd4005800a 0x14d629a81ba941b 0xa62433c8670375) (w 0x26c40dd42998a82 0x283e2a08b1c9363 0x6ea50bcbbd0375 0x15042d348c19182))) (q (q (w 0x286e2a08adc8b4f 0x6ea4a0c5411281 0xfe40dd4195832a 0x289e2a08a7e87f3) (w 0x4aa522c5411649 0x1504093412b8a82 0x29362a08a4c824f 0x13ba454c8a90375)) (q (w 0x150435544ef8a82 0x12f625e81ba8d57 0x22ea4bcc9790375 0x150462648bb8a82) (w 0x28662a08a1894b7 0x6ea4a2c9450375 0x150448549899312 0x243e48781ba9217)))))))) (q (q (q (q (q (q (q (w 0x6ea2d4c5a90375 0x22840dd48af915e 0x21fe43f81ba9143 0x212a52fcaad0375) (w 0x41c0dd484b8a82 0x75e0eb81ba820f 0x6ea3d6c7ad0375 0x2c4c0dd46898d12)) (q (w 0x299e53381ba94e7 0x1f72318c6310375 0x19fc0dd47dd8a82 0x8f62a0823c8cff) (w 0x6ea23ec54108f9 0x15041e5495592aa 0x1a5e2a086968797 0x6ea2a0c541114d))) (q (q (w 0x31640dd41e983d2 0x229e69286428377 0x29e66e382791351 0x1c5a53fc1bf0999) (w 0x205c64f4a858ffa 0xdbc2d583c09527 0x2a8e5d88cd88b57 0x2ec4451895918f1)) (q (w 0x8c44b488070f0a 0xab459c82b3058e 0x35c5c680530362 0x56a403c8bf012e) (w 0x2d42554c20d0416 0x22f2556c053036a 0xbc4464ab18196 0x1c5255bc0591316)))) (q (q (q (w 0x1dc2561c7090a46 0x11dc64f4acf8832 0x1724292800c95a3 0x2b6e51e869895b3) (w 0x33fc3b54add8e36 0x14ee29d853c95cf 0x1112574c577193d 0x2cc438444458266)) (q (w 0x327a589c7171603 0x46c2184b1d9202 0x1bc41c982da8863 0x1bfc2088b31092a) (w 0x1a04403869d0232 0xc545314b218dda 0x2cc41d186f10c7e 0x104424a86ff0726))) (q (q (w 0x327a218c6810862 0x3a0437f4b25824e 0x1c0c37c87d90cc2 0x2bcc34b4b2d8dda) (w 0x136c5fd83990de2 0xbdc17e86ff03fe 0x129c376812f165a 0x3438184310df6)) (q (w 0x1a040bf86f91642 0x5fc568443197d6 0x22ec590cbeb15e7 0xbdc6fe44318862) (w 0x286c3ef8b2485ef 0x1be437f8b310de2 0x15e45f5817f0822 0x1bd422c84310016))))) (q (q (q (q (w 0x130a50dc68108be 0x14fc29e82bd09c2 0x2dfc31f42bd85d2 0x45408d812d0d3a) (w 0x117c37a8a1b0237 0x46c555412d8d02 0x46e09686810822 0x5fc08d81030de9)) (q (w 0x40e218800b17d6 0x2fbc579411b94b6 0x2bc033411b8236 0x8c44c186ec815f) (w 0x205c57c8814825b 0x1cc4097869882ff 0x185409a8e4a8863 0x1c14097868289c3))) (q (q (w 0x58e0d381629307 0x1c8a063c0c717bd 0x3c12a41a789ea 0x2a74357400f84ae) (w 0x2c6227ac15d02be 0xcb45ca49af935e 0x286e0998c36865b 0x14c11b4af383a2)) (q (w 0x1a420b7c15102de 0x1ffa11bc729025e 0xf2a3ffc6d30a56 0x1c8472b872916de) (w 0x14ac1bc81ad1362 0x75a1e5c39d01ae 0x9c0148a271356 0x2c9422087fe964b)))) (q (q (q (w 0xf2c37680d701fe 0x9c023864312fe 0x22dc02986d30052 0x257439447ff807a) (w 0x25fc1e586ed0ffe 0x11c01480270c86 0xf402988b70da6 0x1ffe06e87f48797)) (q (w 0x19fe3ff89230cfd 0x1ffe1918a8d1419 0x1164208812d1555 0x216c34e48b78ffe) (w 0x25ec4c680d90726 0xc8c0968433094a 0x22dc3ff84590cfe 0x11640968cf28cff))) (q (q (w 0x19fe33f86f10ffe 0x182c1a483610901 0x1bbc35d87a10012 0x14742768437025a) (w 0x2c04486ff0732 0x4b468340098cfe 0x2433f800b07ea 0x49c3ef812a8013)) (q (w 0x4b42088b211a12 0x4f408d40898df2 0x22604482f70206 0x18fa081cb810bed) (w 0x1bfc24a83a30112 0x1c5a044c12d0822 0x12d4532411b8a3a 0x2a0438b42f785f6)))))) (q (q (q (q (q (w 0x4b468443498e12 0x22aa1fac88706c3 0x28f434a460b81ae 0x359c0e647df8e2e) (w 0x736374841f01fe 0x342c37286d90da6 0x342a45bc00d015a 0x22dc62e8095039a)) (q (w 0x1b4c36f86d90dca 0x12a20e6c7db001a 0x1b4e0b68c67129e 0x127e24f805909ad) (w 0x7360e686d30c15 0x19c422289f70ef9 0x3994447865f1d1a 0x5640ab82cf0e22))) (q (q (w 0x2fc454f8c3502a6 0x55c0ac81531146 0x182e421877489af 0x327a338c1bf0345) (w 0x12cc58746d38162 0x12cc49b46df8972 0x35d441e46e5896e 0xc5c64c87851cd2)) (q (w 0x12e417d88c9119a 0x5640a988a3096a 0x1f6e37284b302ae 0x5640a982a11731) (w 0x3264184829902ae 0x12dc2598ac7001a 0x223c372874909ae 0xbdc0a9815902ae)))) (q (q (q (w 0x1b943a483990966 0x1ab214cc77d0fb6 0x124c01e804509ba 0x12cc563800d03fe) (w 0x54c45184d7096e 0x1b943a4815702b2 0x140c0cd84cc85ef 0xbdc37c8c131932)) (q (w 0x2b1c00681ff0532 0x54c45184b70966 0x1df426b815702b2 0xc5c6178c988533) (w 0xec411280b10e92 0x22a468b888f1cd2 0x12cc14c890b1192 0x54c25a84b905f6))) (q (q (w 0xa662dc815702b2 0x32640af85f50f09 0x1be46098213001a 0x1d9c36f88a9158e) (w 0x12dc25982990256 0x55c0ac81531146 0x39a441d429989ae 0x55c45187851aea)) (q (w 0x16e464c815302b2 0x55c30388c90efa 0x12e409388cd02a6 0x56414c8b0d0966) (w 0x35ec51b868e85ef 0x1de42d084d70566 0x233445187850df2 0x12e40938159161a))))) (q (q (q (q (w 0x54c0ab84b30532 0x11345b88ad485f7 0x233417b82fb0b6e 0x181c0938b0d1a2e) (w 0x54c25981590532 0xa6625b84b50972 0xbde0ac82251151 0xbee26b89490019)) (q (w 0x12cc18bcb1b09a5 0x5640a988a3096a 0x2522249c77d02ae 0x1de40d08493125e) (w 0x1c4425b84b314fa 0x1d5a249c4d7001a 0x133625984b51086 0x339217bc49305ee))) (q (q (w 0x1e1465d865904de 0x12cc0ac88431932 0x1df425a815702a6 0x1064247449385ee) (w 0x14743a444d384f2 0x135c4868c9f1752 0x1be426ec77d0532 0x15ec26e4503899a)) (q (w 0x137426686f889bb 0x1e12266c2f70eb2 0x5640a988a309a6 0x1df414c84d702ae) (w 0x332c32644dd8af2 0x4bc09a84a10d1e 0x124c37c84dd022a 0x55c0ac81531146)))) (q (q (q (w 0xbea249c4cd05ee 0xc5c3ba42fb8aee 0x228c25a84b305f6 0x1df40ab815902a6) (w 0x1de426b800d0342 0x12dc259849314fa 0x1be217bc2f70e22 0x12cc2bd85770c16)) (q (w 0x15bc3c242fb896a 0xbdc25c84b3119a 0x15fc6098774862f 0x1e1218bc3170df2) (w 0xbec46686f90aea 0xbdc25c84b3062e 0x228a18bc50305f7 0x55c0ac815316e6))) (q (q (w 0xbec3be8317001a 0x5a18bc29909ae 0x2dcc37c800d1086 0x1a3c3c2812f09a6) (w 0x12e425985b70592 0x135c45184b7096a 0xbec17b877d0532 0x5640ab8317111e)) (q (w 0x39a200bc45902a6 0xc5c0ab815302b2 0x193200bc0171556 0x4d4250868f01ce) (w 0x54c4518017025e 0x25d200bc15702b2 0x19bc34f41538096 0x1b3c710819518de))))))) (q (q (q (w 0x55e350863b03fa 0x2b6463786ab0791 0xa4012803d02ae 0x1ada0abc65f001a) (w 0x1d5c0ab89cf00da 0x3431d86a10162 0x1b602b83790cbe 0xde40ca87ed0791)) (q (w 0x1adc44a825c82af 0x5661d8807f0d4e 0x186a12ec56f0d6d 0x197c35986b71382) (w 0x273c35080b106f2 0xef412e80991b7a 0x1f84531425d82b2 0x1ada17bc0170533))) (q (q (w 0x1d5c46e800d0f8a 0xa446c82f70fde 0xde432f835b005e 0x1acc04c8dbd0d42) (w 0xbde0ac840704ba 0x101c17b806d0721 0x1f841c5406d82b2 0xbdc03682fb8096)) (q (w 0x5c0ac840704ba 0x36a450f8bae80db 0x240447d881f02ba 0x1d5c57c89ab0726) (w 0x25fc013803d032a 0xde432f8057001a 0xacc06d15ea 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,128654806835287),(2,995415378846400626),(4,581898013867880926772034002967),(5,1753174),(6,11677450286),(7,5963320608152758503055371069145128),(8,1058472919918108847),(11,229),(13,824246153520562329),(14,990895282651824271),(26,114363102503057),(28,8117346603139205382289),(38,524351),(46,69521278191971071582453823),(47,128658296397888),(52,62266542601553249636319264),(54,7785458344844214853662),(57,932347938948333688),(62,65289816399338940839149704),(65,963870386016215063),(67,14351864157160289329175),(68,119309226369078),(69,15704932475),(70,11053922031468704976763639736124109587891098009634),(71,56825306493165181198278796),(73,8744783628215493673102),(86,12416393279),(87,537328847096122236276697055372),(88,13893034107),(89,1277980),(90,455616341948776372432534634632),(91,7859263322892843270280),(92,65288783368158364753363089),(93,7416487435122425118868),(98,8043618172539943247899),(99,4243161000257375363101),(114,2028468761282069918467342052073498),(115,10671595665),(116,927820695592099855),(117,896279553872953431),(118,508942496047685664),(120,14832607381),(129,68312241840523433579831411),(130,7932942225441545248923),(131,1058466318552809536),(132,1053944577856069660),(133,720663361889681553),(139,8486322008206566809616),(141,102262031114298),(144,4169256927623446257681),(145,50582836731921),(147,15704481907),(148,87420704841783),(149,14630740083),(150,12214255649),(152,102816082419832),(159,128655343706176),(164,531454995753885718),(165,194621209395299),(166,14905419600110310195234),(169,113810057846817),(171,963886332627083447),(172,35727282487714218910522138988960145522),(176,569517103203214340623159525398),(177,113811266068653),(178,2312459644815663473045342135771150),(183,8670789469293285531807),(185,8486344543255389225080),(187,115458788237401),(188,1035945572643561502),(190,13282191719156867989543),(191,114363102314615),(195,819742003263963166),(202,102816619053134),(203,8597155625830064529556),(204,1908873),(209,1342130966965354539),(210,1053962173599563979),(211,981870484969185307),(214,968376736504078400),(215,86869069914142),(221,124808395112559),(225,8634058124475004092447),(226,113813011087515),(229,127005874454574),(230,69823362131476081516896302),(231,1058470170803470504),(232,10200817688),(235,1053920936141406272),(237,33550089841283958229434394),(239,292187399250492547794767044630),(240,1226679837741495613525919272475096149085470754),(244,571983915489844507729067917342),(245,36876185511350615042121759),(247,1035948320550076494),(263,579412159856186491689601818650),(268,15436013680),(269,1062978720179241074),(270,896264160105914399),(271,100617462112370),(272,102816485367922),(273,102816619585650),(275,62567150571847133683777558),(276,549505682375368751),(277,544759510679549847462653173908),(280,12215115830),(281,517963990832963606),(283,126454307012641),(284,126459005190255),(285,8523229028602338467990),(286,581894387828566615445524963443),(288,968387731620356250),(290,7969808679346279465096),(292,13960339654),(304,8120901719),(308,129206173802666),(313,127008761127078),(317,36574396877382818128592928),(319,8080520683831348682867),(323,128657491189793),(325,118209916428351),(330,1035941726299537583),(331,9039972078437486870642),(332,1026937277166174353),(333,837753097937174585),(334,549471593488007194),(335,127006882013353),(336,360331405596942367),(337,8634112174265387573287),(338,6899906540717217112215),(339,100612830650426),(341,549505682375163959),(350,11053866274160525901752028621857046273754243792925),(351,247606446115881701997610811420),(359,516155),(360,508956787819651089),(362,4501298320399321505818),(363,69521278191971071582683199),(364,79170743304224),(365,968388282986971311),(367,4353683833213707083798),(368,4058576456033222516753),(378,69823841746828046554751146),(381,8412670174545569169553),(383,120410953392282),(386,86871619870750),(387,1035945575864393792),(389,1040455770481967273),(390,12027736550504451858438),(401,120410953375858),(406,127008157278374),(407,1049459124130234482),(412,495439394686361617),(414,981870488928608284),(417,6862873404691022561312),(418,10604478497),(420,7600896294977154826298),(421,69823878784447326914224270),(426,6899870500373311791134),(431,71032878224385271357874344),(432,113261912195126),(433,15705260155),(434,269902968788146322503121567778),(435,302090618255765989608212660238),(436,508967236200169504),(437,100617193595030),(438,113257885909039),(439,124807254859944),(442,1053962169773678616),(445,36876333089811752148008986),(446,18279035125076699032666660217813532742),(447,360331405865566222),(448,495439944778072078),(449,495439944778039310),(450,6715006701082532904991),(451,927803651819831328),(467,126458200187035),(469,14027440272),(470,12416573609),(471,119311039037584),(473,3948013091778883608607),(475,4353683833213707083801),(476,119857237172288),(478,118211795902578),(479,120410819158130),(480,134155586650226),(482,117661972979827),(483,119860996235379),(484,119861130453107),(485,842260551090184256),(487,1360508812254935739502189928356846109486022690),(490,8117414156033902870561),(493,545000431937011782),(497,1053962171786944566),(499,119304595562528),(500,4058639521273291857951),(501,2454451369739474537410875690844177),(505,113261912383542),(506,117661570089014),(507,102262836715584),(508,842273745968218226),(509,531473140380483606),(510,10604183585),(511,531472590289027094),(512,6457108059074372829215),(522,100066161795102),(528,111608014168078),(533,2434136767347830231678982132613144),(536,10469965857),(537,1040450275608510671),(538,8670902055984361103424),(540,11745468561),(543,2495028562604699297414883911655446),(544,7986405406),(545,102266795671609),(546,10201079841),(547,549489187284557850),(548,549489187821797402),(549,129205234262173),(552,571996609764109536384279568406),(560,12214730809),(563,8043618150546623955006),(569,10201727009),(570,968376734893449369),(571,12214788211),(572,544998784213147710),(573,1026941124986749042),(574,1040432126954569774),(575,981886983952359457),(576,62128581632032),(577,481935193277063238),(578,10470162465),(579,463918595744325646),(580,37178269378793632556113945),(581,549504031027224607),(583,302093037066671931799896522784),(584,14831779920),(586,5906235424),(587,299615645720110159724353552416),(589,6124958605745427300401),(590,963870386419859479),(591,8523413693229088161951),(593,129208120270962),(594,15705358563),(595,15436898419),(596,15705333875),(597,1035947773545898086),(600,66528373153880),(606,8523287577596651708530),(607,2434183813904509724143495172907042),(608,113257751445536),(609,32947139713123221101887532),(611,36574175502955779451183151),(612,7301964598591474088643648282755110),(613,1026919682966642856),(616,127008761389254),(617,2474753588802491888389215127789600),(623,120410416078998),(624,981886983012835361),(625,891353402645471220991630442568),(626,13282196222757367775272),(627,34760712756848120325087279),(629,15638003880),(631,842273197487636595),(632,1058445429979807910),(634,68311725110943160459386910),(635,129207784661167),(636,3984978655114472939567),(637,36876296263881447094837295),(639,134154512908402),(647,788217906391629969),(648,129207784308911),(651,355825057190502431),(662,119687788712478638835613742),(663,549504033309188155),(665,134704402956403),(666,103366643867762),(667,299617156988101171250098274336),(668,4464643552723061104696),(669,19940712121438404135620792215157440546),(672,986405978688839795),(675,97863179329587),(676,120410483581087),(677,851243555451494426),(679,134705409843314),(680,134704066871402),(681,16443400371),(682,124808731189362),(683,1099007517198532722),(684,16443416690),(685,7986896960),(686,124258908258418),(688,118211795632242),(689,1058460275534569670),(690,55011954472535414842589214),(691,10884029392041627942946),(692,986406529451376754),(693,119859250684016),(694,1058448729051447410),(705,123314861355260900778098742),(706,4169459605551006162992),(707,986405979695833203),(709,2271889873847502041422045460684834),(711,100066028085276),(715,1103502318786551962),(717,8043753311868605218931),(722,14610375311811408511034),(723,8670811987840037240947),(724,8670811988390866919538),(725,851283145856974962),(728,100617059385486),(734,2398355985747641892881),(737,1035923579995078718),(739,1026941125456511118),(741,10603716638),(742,124259244089458),(743,1751936541212688390),(744,120960977592479),(745,1058473471284658290),(746,14315123789751604543522),(747,83570400559136),(749,14499591230488700059682),(750,14647165183078376472610),(751,510086307918688286936800813088),(752,14499591248083033849922),(753,100612898152512),(754,113811198918822),(755,508967238280683537),(756,113260167282721),(757,3186987),(759,927828392173494287),(760,83571004612672),(761,1053944579064004651),(762,544971292731129894),(763,126456051982451),(764,107295856132375647535620130),(765,8671010166568365187274),(766,3187015),(767,14942313105852063088706),(768,15052993570294320398402),(769,3252579),(770,968391028410359922),(772,297137346941367964621597106216),(774,14362271859),(775,990912328974655647),(776,62127709175822),(777,3252585),(778,119859250683968),(779,508932599234945041),(783,297137347494716231541116469282),(784,1058448728514674830),(785,48383813476369),(786,396364600662482975),(787,70730204079119897985474592),(789,6715299452102956810265),(790,963872580207853600),(791,1058472920723677391),(792,8338910223695779127410),(793,292766415130460189),(794,1017933376915914866),(796,4464621029226292191287),(804,117657408823312),(810,128655343665216),(814,927843786075037774),(815,639039),(821,62871558931738411075223692),(822,128656685858927),(824,1342132619454136363),(826,8633724777281293246507),(828,8523224525002308313241),(831,986406528108871734),(836,571993588077137183757495582822),(837,87421711728785),(843,1053908840976597054),(845,1040455772025569327),(852,70730203781850436070662176),(853,986405979695562867),(858,113812742430862),(860,114904870944799),(865,102816082608287),(868,720663362090418240),(871,67078129041486),(872,1058472918307430542),(873,932345736099381310),(875,8670902060383414247575),(878,64878568759355),(883,128651048697920),(889,126458199982199),(896,549502383840280631),(901,117660227149882),(908,534855083486313053062787891279),(915,5608341657252285169686),(919,1058472919313989746),(927,14315123812294747291714),(929,851216066922536992),(934,409872651033993247),(936,7896026206101581267089),(938,66194370752548790237134870),(939,1884343),(941,69521130654046725679284274),(942,508942495175229478),(944,1017933926738837618),(945,1062978720179503218),(951,102816283877533),(955,7600878292668978028559),(959,8412539555311223431340),(960,927820696128839695),(965,819738702582046743),(968,8043483056851655524384),(970,69520835334979470712504367),(972,963801110274261023),(973,986407080079966322),(974,113260301500449),(975,981886983549706273),(976,62127709175878),(977,15436726383),(978,125359158403281),(979,120960977576123),(980,963884131993116827),(981,113813011112078),(982,571996610391591634844800704626),(983,62128312811537),(984,8080646800015688802418),(985,4169256928722756689952),(986,15436464239),(987,517962341498273814),(988,120410617389210),(989,4464503914743112024095),(990,126454038577241),(991,35667370426252419142180911),(992,126454441230369),(993,1040455773166624883),(994,36574175502943134731853856),(995,10201464921),(996,968376736504078450),(997,129207784571087),(998,1058459725644292241),(999,15436013623),(1000,6161744005855139651682),(1001,8523413677836462268531),(1002,8523422700980246069390),(1003,8523377665534265466995),(1004,1026940026482163865),(1006,981849597671227454),(1007,837755300114817106),(1008,1026937277300465809),(1009,48383880593439),(1010,102814941667361),(1011,531485235276660795),(1012,8412692695292820635790),(1013,120410416423054),(1014,986405980031377523),(1015,86871082934302),(1016,124259378307186),(1017,119857237327965),(1018,8338914727845095194738),(1019,463919145969770518),(1020,1026941125456887965),(1021,119859250684011),(1022,85769423659067),(1023,120960977657970),(1024,1035930730914308174),(1025,69823841881953629843873951),(1026,15704457327),(1027,118210050777247),(1028,968370137823649937),(1029,69519950026376870955065394),(1030,549504032906371119),(1031,15436791927),(1032,103366643679391),(1033,12214788183),(1034,14362787959),(1035,15436529783),(1036,761200153763561526),(1037,7449731136),(1038,1040432130981806131),(1039,4058499894839557218318),(1040,1040440377856114857),(1041,126458401571015),(1042,481917598943272974),(1043,102266258858047),(1044,549499633517707319),(1045,941364485729689761),(1046,15435948096),(1047,534855082600846817327569305679),(1048,129207784546474),(1049,968374535870169230),(1050,3947959048583220944910),(1051,118211527385238),(1052,277330306866150144393750085666),(1053,4464643552723061112888),(1054,544997684231733304),(1055,34155954712645875041427470),(1056,11812593830),(1058,292766964349403167),(1059,129206509420719),(1060,7896026206101379940494),(1061,70730683667472810280640575),(1062,8486340044054076768371),(1063,129206509478058),(1064,932341340871843994),(1065,50033148026909),(1066,304557128347483404903075020831),(1067,56523739193057387202674720),(1068,292766965087731744),(1069,50582903848991),(1070,129207382007967),(1071,7932924208287813410846),(1072,33248854650187263668125727),(1073,6715299425711926149152),(1074,1040449725382910154),(1075,571997215002210520882378014834),(1076,68916852360328629752225946),(1077,508963937799643153),(1078,292766414593564689),(1079,837770147146154099),(1080,10201276503),(1081,120410080518298),(1082,14362542169),(1083,113812742340767),(1084,113261912449102),(1085,1026923531458699423),(1086,963870386419589150),(1087,8338910223695510675570),(1088,113260301525022),(1089,1040432131183337622),(1090,125359158419656),(1091,117659958714422),(1092,113810192195741),(1093,113812004143263),(1094,932341891634380959),(1096,14315123807345938333762),(1097,117660227395642),(1098,117658348347422),(1099,113260301770782),(1100,13825335360),(1101,126456320352314),(1102,1035941171509780551),(1103,544992184056086553),(1104,842273747042017394),(1105,98967590600768),(1106,96218006151322),(1107,100065222270992),(1109,842273197621723251),(1110,1053962171786838080),(1111,1058472918575825010),(1112,116561924391024),(1113,986391133402873998),(1114,121510196109427),(1116,113813212414094),(1117,837769594504372278),(1118,96217939001494),(1119,102816082550934),(1120,571994494476331470455060152434),(1121,941311152100073542),(1122,1062978718233223343),(1123,932341340938920081),(1124,1099002568590942322),(1125,12214788160),(1126,1099002566443196530),(1127,36574396877382818128584736),(1128,968388282987126926),(1129,128657491705979),(1130,127008760987814),(1131,517946946456313882),(1132,128653464559646),(1133,846779546565165170),(1134,1040432130981970062),(1135,1040443126635159694),(1136,7896143326083057901743),(1137,8486340029205837258813),(1138,842274297670320242),(1139,460561452497193961191295541286),(1140,113257147269167),(1141,113261375512640),(1142,8671005645374336917646),(1143,292764765326147615),(1144,1040432681274720431),(1145,1058470167984726170),(1146,1098993770350174322),(1147,64878568890427),(1148,113812004274351),(1149,4058499894839288782862),(1150,15704383591),(1151,977394931881607310),(1152,15704899695),(1153,824246703410585742),(1154,128657491189824),(1155,14295900304),(1156,299617156619161784526542594073),(1159,581900735131981078095286820928),(1160,792727553399988360),(1161,14564376781),(1162,1035927977369919527),(1163,66528238559257),(1164,113812742193233),(1165,102816753819802),(1166,87971601793169),(1167,128649974456375),(1168,1017928976990388338),(1169,120410953048178),(1170,13825089600),(1171,1040450275608436886),(1172,986407080079573106),(1173,294663884419202946561789394975),(1174,120410080534685),(1176,12215058489),(1177,990912328639144095),(1178,986406529921523826),(1180,1058470169864003759),(1181,15772434587),(1182,1058466322848465038),(1183,15772434575),(1184,549502383840485438),(1185,128655343706179),(1186,1058466323385000050),(1187,1058448728581857422),(1189,15705161839),(1190,8486322022506593501230),(1191,129204361674911),(1192,36876591447815424003498039),(1193,71032730740470035249758256),(1194,8671010163818981802098),(1195,1026941125658230984),(1196,544971293200973849),(1197,102260017848378),(1198,463901001410535438),(1199,4353683833214512390169),(1200,4464643520833666670617),(1201,516143),(1202,896281202939060246),(1203,103915594293390),(1204,96218677321870),(1205,7785075503138874343474),(1206,12483674158),(1207,851246854389088281),(1208,1026923531659968666),(1209,396364601467789343),(1210,10604380193),(1211,544997684567400496),(1212,1058466873409724530),(1214,95667175825457),(1215,9664077871),(1216,1103448437078949944),(1217,102265050841121),(1218,972895730905194646),(1219,8412701704137785655410),(1220,8486344547653704138866),(1221,1040449725315760270),(1222,13960339611),(1223,4464643554372999766072),(1224,124257364779122),(1225,66196436751851850104569870),(1226,124806650757288),(1227,118211594494102),(1228,1058472918307479666),(1229,12148154512),(1230,8375353294700285845542),(1231,8486430083057181360176),(1232,129207784399021),(1233,124257096343666),(1234,120410617782426),(1235,1035928531555958934),(1236,119859250684024),(1237,1058472919582457970),(1238,569518312129286171674941251630),(1239,571997215260460432664879874222),(1240,842273747041992818),(1241,62129655578703),(1242,124806247628911),(1243,837756402579406875),(1244,927828388952268815),(1245,119311374598343),(1246,549504033309048879),(1247,113812742299790),(1249,1058472919582482546),(1250,292766414593589277),(1251,851247953900666912),(1252,1058466322915647686),(1253,4353683833214512390166),(1254,968389930844643440),(1255,968374535332282392),(1256,15436013683),(1257,113257684557902),(1258,70728875710867016419557407),(1259,986406526565662834),(1260,963865987970179135),(1261,127007620407462),(1262,14765744338),(1263,986391685037965471),(1264,128655343607866),(1265,129205234262175),(1266,932333094467453073),(1267,4464643538427195088921),(1268,6863017558368448749683),(1269,837756400364838942),(1270,70730646913613845308473515),(1271,7600409874877156548640),(1272,1040449725517127830),(1273,119857371365409),(1274,986406527706718322),(1276,950324398467506198),(1277,113259361976353),(1278,129207784661197),(1279,129207784562893),(1280,14429921343),(1281,4746653365563557767140825700384815),(1282,963872583094001753),(1283,67078129041455),(1284,292764215570325529),(1285,66526292607008),(1286,990912328974811250),(1287,6863013051470286495859),(1288,7600878256385832640544),(1289,102815746965565),(1290,103366643761295),(1291,1058473471284396146),(1292,981847948068053054),(1293,10469253145),(1294,292764215100571665),(1296,927827290380279867),(1297,702645112874147868),(1298,725166959234351120),(1299,842273197286178931),(1300,531473140380385302),(1301,48383880978464),(1302,123616834470152191827386402),(1303,544997684231815238),(1304,128655411290235),(1305,113810125045910),(1306,117655864999968),(1308,4353949565386219896854),(1309,113813011087519),(1310,50033282474013),(1311,8486488680436449329271),(1312,67078129066031),(1313,114905139380255),(1314,119861331779699),(1315,4058644027621698166801),(1316,120410617757883),(1317,508966136822898735),(1318,8523364149784292212851),(1319,1058472920455176367),(1320,391843957598109727),(1321,1053921484755968033),(1322,941349639705297048),(1323,4243215057748501389391),(1324,531473140380483654),(1325,10537099379),(1326,289712427268365160154757873716),(1327,8671010171516301705330),(1328,8117288054694580748433),(1331,968391028141899890),(1332,4169256924873861890073),(1333,508963388580814922),(1334,50032745603101),(1335,6174670880),(1336,128653464518689),(1337,1058466321506164850),(1338,549489738181656602),(1339,8486213921819201077295),(1340,8043618185731868467257),(1341,6420115491735554424864),(1342,15839617250),(1343,4021854109070092787757),(1344,549504033309188158),(1345,113261912137782),(1346,102265051283517),(1347,1026942225773822109),(1348,981851246267523162),(1349,117661770915872),(1351,118208171548817),(1352,67078129041467),(1353,1035927978041524286),(1354,4353895526037841174575),(1355,120960976576587),(1356,85769423691809),(1357,972895730301067417),(1358,127008761258150),(1360,304568917292938240479640084502),(1361,544971293066715168),(1362,125359158263965),(1363,118761684885575),(1364,1026919682966675601),(1365,6174736416),(1366,1058472368484507807),(1367,824258249557745814),(1368,96217939026070),(1369,69822218100018308717183008),(1370,47834125041696),(1371,8523364149784963571871),(1372,129207382007995),(1373,126454038265912),(1374,508957340729876511),(1375,87971601793039),(1376,986391134678106271),(1377,1053955574985515066),(1378,544997684231462937),(1379,1062978719843836079),(1380,50033685176349),(1381,963836846080000032),(1382,129207314407581),(1383,119852807954519),(1384,819722210109145150),(1385,15772377275),(1386,8560329705972183711912),(1387,113807641722990),(1388,11677851755),(1389,702627518675042363),(1390,837755300651688018),(1391,1035894992423862319),(1392,65288746528717261354746001),(1393,8412701700842472407194),(1394,711647913478316047),(1395,128657491091546),(1396,549502383840616510),(1397,995409330659524750),(1398,932332544577454225),(1399,1044962122311327951),(1400,1035923579995078703),(1401,10470228001),(1402,113813011087505),(1403,1040449725382910150),(1404,127008023118031),(1405,87971601817742),(1406,102815948423322),(1407,292766964819157017),(1408,7600896290027339202592),(1409,128656685785152),(1410,1058472920455176334),(1411,50033081294880),(1412,47834124779545),(1413,96768768688283),(1416,100065759207481),(1417,927843783725760544),(1418,14026506272),(1419,129206576603281),(1420,1040455772025569454),(1422,1053937978504560702),(1423,6604483882421463040082),(1425,15436013632),(1427,37887237359087562859652910133361606792),(1428,129206509420686),(1429,117269494144196338226946082),(1431,129205167079583),(1432,62128313196576),(1433,14026473504),(1434,102816619552880),(1436,102816485294234),(1437,819754099772031030),(1438,1058471271926030543),(1439,120409073991837),(1440,128655075172406),(1441,119856968712281),(1443,549504031027347503),(1444,113813011087535),(1446,549504033107746863),(1448,1035927981598785678),(1450,124807925784691),(1451,1040428282691272873),(1452,8523413693231168676015),(1453,549504033309384766),(1454,69823878784447326914666650),(1456,86871888756769),(1458,6899906535768877908119),(1462,126456051982448),(1464,103366643802266),(1465,549504033309073455),(1466,8412701699742960402574),(1468,35667554925223303646330918),(1469,96218408771726),(1470,35737819283481),(1472,8523413693780991590574),(1473,1035946125889749142),(1477,837732760126152755),(1479,1040432681274695830),(1480,1040455773166624934),(1481,1058472916629209118),(1485,4169256927623446388768),(1487,579412158749327772184790482958),(1488,11031603344631304355874),(1489,515045623493308057539496787994),(1491,1058466323519627465),(1493,549504033107664927),(1494,129207784300717),(1495,1044962121573064870),(1496,516151),(1497,842269349196808334),(1499,986402681496395916),(1503,213862125977699),(1504,101716571013289),(1506,13825605713),(1507,101717040857255),(1508,680108420825276486),(1509,121510666354899),(1511,119860592590929),(1512,981886983817895994),(1513,990912328102273183),(1514,932341340804661275),(1516,819738700904136727),(1517,986391685037899935),(1521,396364601467854870),(1526,8634004047191662616607),(1530,1058470170803527855),(1532,129207382007965),(1533,508963937866612783),(1538,4243192539750297198647),(1540,1058432781971808286),(1543,4501415426636164587551),(1547,86871082803233),(1548,4464643538427194843158),(1549,7600878300365559554063),(1550,112434565867713786131447860),(1551,4169459600052776476686),(1552,1026923531659968671),(1553,4353827965996922167366),(1554,508942495779250208),(1555,50583642505248),(1556,13960339627),(1557,4464621029225822289967),(1558,8670996655768945770638),(1560,8634112121488494018607),(1562,1294399),(1564,11812593819),(1565,96218006151325),(1566,824246703410593945),(1567,7600743172037384085561),(1569,1058472370632253582),(1570,8634098664021563957402),(1571,111613048217770),(1572,1058449279075877039),(1575,71031291772808704465240096),(1576,4464503914743111925791),(1577,129207314825403),(1578,113261912113209),(1582,69823878640316744065187990),(1584,86869606842478),(1585,8523413693231168676009),(1586,121503618818080),(1587,127008761110703),(1592,8523364137141049614495),(1594,102816485359770),(1599,8486430115490425069607),(1600,62128581246993),(1601,128658296397871),(1604,4058499894839288782865),(1605,549504032906395695),(1607,96768767647783),(1608,128655343706227),(1610,4058549434985549742094),(1613,549504032637960239),(1614,1035927977906790439),(1615,67078129041470),(1620,15052993573043837698114),(1621,544992735355478071),(1622,355810761995763743),(1623,292764765259030545),(1624,8080642294215360282803),(1625,481935193277063182),(1626,128656685785135),(1628,3800470679781707800623),(1629,12282355879),(1630,117657945374752),(1631,103916399558768),(1632,87971601760401),(1635,103916131229862),(1642,2373324208112046637570627813646370),(1643,15705358447),(1644,4464404833902378016800),(1646,819740898450939932),(1648,6044430440735662447284741625708582),(1649,127005875372207),(1650,6863017558368784269427),(1651,806210858115325990),(1653,292766964282286097),(1654,549504033309417534),(1655,4464621008333423632416),(1656,113811198918825),(1658,2914864813214439653390),(1660,391843957598208031),(1661,531472590087725078),(1662,549505682375368766),(1664,981886980864598043),(1666,842269349196734606),(1669,95667712679960),(1671,4243161012903638130719),(1672,549502383840256055),(1673,1012669107979486760398422941730),(1674,544971292731113504),(1677,66526628208672),(1680,129207784562863),(1681,13825335343),(1684,129758144454826),(1685,927820692370874383),(1686,4353823459647710224415),(1692,15052993575241854238749),(1693,6715326447309556023326),(1694,711631420401696798),(1696,304567404733485990960005644319),(1697,4538191809097369034784),(1698,35737886392351),(1700,103366643785882),(1702,544997683157917728),(1703,15772377245),(1705,584374197137547170308611612812),(1706,4169459615996366561327),(1707,8117382631936224346265),(1709,69519949783159397037760543),(1711,508963937866752047),(1712,7674566196924947480712),(1719,128657491189872),(1721,927841584031473721),(1724,37178527655730861717446670),(1726,292766964349526048),(1727,4538308913684407386126),(1729,1058448728514699406),(1730,33853022344527157685223464),(1732,62871558931740610635374734),(1733,126455515504777),(1740,1053955574985613390),(1741,4464643547224429158422),(1742,119858982215770),(1743,128655343706232),(1744,1053944577990287390),(1745,7600896314764337471503),(1746,128657491189880),(1747,1053944579600900150),(1748,1053944574902657067),(1749,1053968764628787306),(1751,981886983952359454),(1753,102266796171322),(1754,117661569572942),(1755,12550791325),(1756,10201464865),(1758,10604445729),(1761,12214788208),(1763,981886985562972214),(1765,98967590600816),(1767,113259898937422),(1769,102264782659642),(1770,1035894442332856384),(1774,86871620321313),(1775,119861129699418),(1776,117658214129692),(1777,14362271856),(1778,85772108431393),(1780,128655343706224),(1782,1053968769125146726),(1784,8154384211972057055372),(1787,1040455773166624918),(1789,126456320417850),(1793,79172824096784),(1794,129206509420689),(1797,7986897008),(1799,1040450275608486038),(1800,129207784521915),(1801,981897980947685454),(1802,968390482211307670),(1804,102815075917981),(1810,117657945636953),(1812,1035945572509343772),(1813,963872585039945786),(1815,129206576603295),(1816,968374535937319057),(1817,8523422700980246143126),(1821,118209782218911),(1822,87971601817750),(1825,837748703783444496),(1826,837753101829955608),(1829,981886983012835344),(1830,4169459582458443063313),(1836,1040455771018879144),(1838,544998782938046486),(1840,1058472370632253615),(1841,1035907085977919535),(1842,968376736504209567),(1845,102262836715632),(1847,14362214489),(1848,102262836756595),(1851,2312459644815663563120083932143647),(1852,15436021871),(1855,129204428857489),(1859,102264782405665),(1862,842273747377578137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c57c89db15c5 0x23ec64f815d13a2 0x97605883790cbe 0x9743da862f1201) (w 0x25fc0ac80250b36 0xde432f8057001a 0xf40368af50806 0x5661c48af5120e)) (q (w 0x97638285770329 0x6520acc1590721 0x303c32042f795d2 0x14a417b83178c96) (w 0xde432f864f06b2 0x1c4a17bc3410162 0xe2e6d58577104a 0x36a429f827b097d))) (q (q (w 0xe2c1de8301063a 0xd6c00b81470726 0xb846448c9f1002 0x8bc05883790cbe) (w 0xfc02d81c7195e 0x16e67581fd0726 0xbda0a3c35b1905 0x16e0a383b100b6)) (q (w 0x1c8c64f874d04b9 0x197c02d872906b2 0xd0405883b106f2 0x156c0ca405b828e) (w 0x1d3456c8c9f0e0a 0xde432f87230e56 0x7641a080b10762 0x564036835b06b2)))) (q (q (q (w 0x29344ed8688838f 0x240447d425d8976 0x9ee0ec81fd007e 0x98c13d82b1062d) (w 0xb40e3825d02ba 0x16c1ac835b005e 0x25d41a080b10762 0x100c0ac88b9071e)) (q (w 0x15c43b8405b80da 0xde432f8769193e 0x37ec63041c78162 0x25c41d880b1181e) (w 0xb446e8cf1038e 0x16c0068359005e 0x1b40ac83410cbe 0x237466b801706f2))) (q (q (w 0x16c006835b005e 0xa40ac83790cbe 0x303c382405b82b2 0x1f0c3ab41c78e46) (w 0xe3c3f083bd0952 0x5641ad805b0096 0x30c4006405b802e 0xd640a9839082b3)) (q (w 0xcc4df80f484f7 0xd1408a815312ea 0x8c01680f485ef 0xf0c1f082f6863b) (w 0x16c213dc27b1796 0xb5217bc029005e 0x1dac386868d0342 0xb5606284490e46))))) (q (q (q (q (w 0xacc18b8ceb038d 0xb5418e80fb027a 0x8c01682f7001a 0xde432f834106b6) (w 0x1b404f80b10762 0x55c1e183e11796 0x67c15f41c780b6 0x3224170822f02f6)) (q (w 0x190467581fd195e 0x1c1438a8ad915ea 0x2d24006870f0d7a 0x1c8a0cfc3790cbe) (w 0x327c170857d02ca 0x3401f8ad90342 0xacc00e839083fb 0x340fe872b19d6))) (q (q (w 0x7f61bc865f1692 0x194456c8649193d 0x2c058824f03fa 0x67c1bc865f1692) (w 0x326a070caf501c2 0xacc53b819f8afa 0xe44013801d1356 0x2c0588af501c2)) (q (w 0xde432f8b49001a 0x1ca44718a76803b 0x9c4d5819f01c3 0x2d2400683910096) (w 0x224a0cfc3790cbe 0xec40fec77115b6 0xf8400e800b0ae6 0x55c0e38bcb0786)))) (q (q (q (w 0xafe036805b0792 0x1c5434982b903b5 0x327a16acad90e56 0x3140cf82d5057e) (w 0x71c5a4800d003a 0xf241f081570016 0xde432f8bcb0786 0x1b402d827b0162)) (q (w 0x31658a8248803b 0x3120cfc01705f5 0xd640e2845508b2 0x7160698872818b) (w 0x7402d827b0189 0x26ac2f982e0803b 0x15cc40786490e62 0x327c006805b8016))) (q (q (w 0x197c0258057004e 0x2dd41ac80b106f2 0x31600b844d06b2 0xec406285c107fd) (w 0x382062c00b0606 0xd2c02d40e183de 0xffc2e0857d01c2 0x9401580d3001a)) (q (w 0xefc06284550f52 0xc0c1d883790cbe 0x31600b800b06b2 0x2c062857907fd) (w 0x1b41d8807f02ae 0x31600e84070606 0x652070c13d14c1 0x83c44941c786f2)))))) (q (q (q (q (q (w 0x26ac09e822b0566 0x1ea4016802b01be 0x15cc0e380b10182 0x37c07081fc81bf) (w 0xf841d881c70ae6 0xf0c17c831b0016 0xc0c1ff8bcb0792 0x1cb206fc00b0762)) (q (w 0xd0460741fd824a 0x327c6ef889300b6 0x2384614800d0a3e 0x16e05883790cbe) (w 0x16c7378de307f5 0x2c17c83b1120e 0xf0c1e480df038e 0x27c036807f018a))) (q (q (w 0x30aa00ec01d080e 0x57c726405b8726 0x1e3c37e86510f0e 0x1db428d876880db) (w 0x37e00e80a2818b 0x37c1de84070531 0x14f448a41c7802e 0x1aca107c03d11f6)) (q (w 0x83c34e86af107e 0x25fc01e83790cbe 0x26d400683930a16 0x15c01383890a0e) (w 0xde432f835b127e 0x293c2518b18841f 0xa640e3820e8533 0x2ca400e80df080e)))) (q (q (q (w 0xe220e3c0df080e 0x71c2cd890706b6 0x381406f8403080e 0x29ba0e3c0df080e) (w 0x115422c847116c2 0xe4c49e8357004a 0xeec4e487e11392 0x5c06f8407038e)) (q (w 0x24040818c9e838f 0x741bc865f1692 0xc8c2548127080e 0x40e1ac81c701be) (w 0xde432f8441193d 0x1a74081836311b2 0x1baa107c1c7003a 0x2b9a14cc6f5181e))) (q (q (w 0x15ec5e88c9f181e 0x5d214cc29910b6 0xa6215fc8ab1702 0xb407082bf068a) (w 0x241c02583910682 0x197c04e82490726 0xd8c00e83b106f2 0xf840e384a9041e)) (q (w 0x100c203859b07ba 0xd12070c10301be 0x7ca14cc115063a 0x197c0ac80570d6a) (w 0x40c203836306f2 0x37c0708b910bee 0x38600e81c70952 0x335c1bc865f1525))))) (q (q (q (q (w 0xafe2aa82b082b3 0x1a24017833515de 0xb5657b84bb0722 0x15c01382bf1701) (w 0x944df42bf85aa 0xd8c2018159057e 0x101c07081c70206 0x36720acc01d01be)) (q (w 0x18fa15fc01d0206 0x19d4100829d04a6 0xeca16ac5c10a7e 0xb5437f878f04a6) (w 0x2e7c0ae8baf09b2 0xde432f898b007a 0x3440b80c90b82 0x197c60783411692))) (q (q (w 0xd040cf425386f2 0xafc6d98c0f04a6 0x5641de83630762 0x71c081820f01c2) (w 0x38600e80df080e 0x74070839302fd 0x2b9c60789e081c3 0x197c5a48341193e)) (q (w 0x2c741b183b106f2 0xde432f815901c2 0x83c0e3810306c6 0xc0206fc0df080e) (w 0x67c1a780230cd6 0x8e00b87e10096 0x1acc35084150f65 0x40e2e883c881c3)))) (q (q (q (w 0x2a0acc40710ed 0x27b20bfc0df0136 0x22340f8816302da 0x171c1e1416380b2) (w 0x20ac470419f802e 0x58c0cf82f905fa 0x1b5c0ab87a9021e 0x58e06f809b00b2)) (q (w 0xec45058add0ee1 0x26c0ab839302fe 0x37c04a80e715e6 0x40c00b87e1077e) (w 0x37c3f083dd0136 0x3640cf4103802e 0x26c08189070786 0x40e06f805501be))) (q (q (w 0x263408781151979 0x40c04d8055012a 0x28f4512419f81be 0x378c4498ddf0746) (w 0x26340878c9f0ae6 0x5fc05883b10a92 0x55c02a83790cbe 0x40c71789010136)) (q (w 0x40e0cf816301be 0x9620abc87107f5 0x1ca20b1c07f1262 0x57c48a867314d2) (w 0x24c43d9416382c6 0x25340b186ed0dfe 0x15408183790cbe 0x1c9c118416381be))))))) (q (q (q (q (q (q (w 0x9740ae83790cbe 0x40c03f816315f2 0x58e06f80550806 0x58c02a81290461) (w 0x28408180df005e 0x189c15641298206 0x58e1f188d3120a 0x2d440068147140d)) (q (w 0x1541bc865f0de6 0x16041184147805e 0x84c1e0417f8016 0x67e0ae84cf04b6) (w 0x8c40cf89070491 0xf7c1bc865f03e6 0x2b5c480802f00aa 0x4ec0b1814702fe))) (q (q (w 0xf24081807f021e 0xbc01680550786 0xd6c06f8129012e 0x28fc379412986b2) (w 0x101c1ff800a828f 0x58e1d8807f0606 0x58a0bfc1371875 0x40c203800b1026)) (q (w 0x4a606f81291476 0x45408181590141 0x21da0acc0df0252 0x2c2c08163022a) (w 0x4b406f8159012e 0x1a8206fc1030252 0x10b43f441039a76 0x1022094c017080a)))) (q (q (q (w 0x1b74375415981be 0x37c407c41638dea 0x296c64f4037806e 0x71e00b8300833f) (w 0x2212107c0170fb1 0x5c0ad4253802e 0x97600b87a482b7 0x2a9215fc017150d)) (q (w 0x5c3ea42d5802e 0xbde00b8b7485c3 0x2d7217dc01712ad 0x5c23d4301802e) (w 0xc6e00b8c5c862f 0x38ca18ec017130d 0x5c4b84335802e 0xe2e00b8868869f))) (q (q (w 0x2c9a1d9c01710cd 0x5c43d43df802e 0x101600b8c208807 0x1f82226c0170995) (w 0x5c59e447b802e 0x128600b877e8927 0x1fe2049c0170125 0x5c1a544b3802e)) (q (w 0x12d600b8c2c8697 0x297a25bc017121d 0x5c55444b9802e 0x5e00b89ae897f) (w 0x34f2265c07701e5 0x172c0068ad90a52 0x5f42798c9e899b 0x178430c81e50c2e))))) (q (q (q (q (w 0x14f45fd84af0a1a 0x29bc100858507a2 0x2b6427d417d8f5e 0x250c17982ef12da) (w 0x383a100c70709da 0x1a8a219c43301be 0x135e17782ed0a2e 0x25421bfc39b06fd)) (q (w 0x137617882f30b3a 0x13ee17882ef181d 0x1ccc17782ed0a2d 0xbc417683da8a07) (w 0x145e2d184fa87b7 0x1a8a27dc4fb0d45 0x2f5435145498a2e 0xbc417785170892))) (q (q (w 0x145e26c89808893 0x166e17982ed1529 0xacc40881250d45 0x7fc61282e5022a) (w 0x1d02172c73d0e3a 0x9e417245b1945e 0xb963a0871d05ba 0x1cf22e3c5750e81)) (q (w 0x166c39c45cb937a 0xb9617286d48b37 0x174617782ed0f41 0x181e28f87e70e6d) (w 0x181c3fa84a30b35 0x1cf436a82dd049e 0x171c100873b0e0e 0x1c1c2e384dd05ca)))) (q (q (q (w 0x16041ed42dd85ca 0xb743a082e58e6a 0x166e251849285bb 0x1ec2303c4a31701) (w 0xc8c1ab82fb174e 0xbcc17685b08c17 0x1cf22d8c7390e7a 0x293c2c346178ba2)) (q (w 0x1c1c30b873306ae 0xb742ce81270256 0xc2c0ad45878b62 0x128c0d989911342) (w 0x1cdc3fa82e48c37 0x186c38385a30e82 0xb9616e824f0946 0x1c741a2827910ad))) (q (q (w 0xb746db81b10806 0xb944a18a310e82 0xb962d885bf0b0e 0x1ccc16e84a31a41) (w 0x146439d85b10a3a 0xb9464f84dd0e7a 0x33c41b744dd9762 0x153410982a91a42)) (q (w 0x137438381b30c36 0x146428e873b0e66 0x1cf417882f3193e 0xb9416e85b11762) (w 0x128c30d87f485bb 0xb762e382dc85cb 0xd1438389c50d0d 0x1c7406c80dd01a6)))))) (q (q (q (q (q (w 0x1bbc2e8819489bb 0x1b4c377458785ba 0x4439d45c785ba 0x171c28f85190daa) (w 0x1ce22e3c2dd0dde 0x1ccc05885c716b6 0x161c38382cf0ba2 0x1d022c3c2dd0dde)) (q (w 0x1cd439e85870ae6 0x171e22c8a428b0f 0x2edc36a81ff09b9 0x34c35183450b8e) (w 0x27742b480d9003e 0xc8c30b873306b2 0x7e38e873d0b0e 0xc6a1edc57307b5))) (q (q (w 0x220c0dc85350486 0x1bba0dcc21f02aa 0x90e30b82dd032a 0x1d0226ec74d0d45) (w 0x161e39a83db87b6 0x112226ec05509b9 0x90c38385a30136 0x161c399801f0e6e)) (q (w 0x1c1c2a482dd0dde 0x112600f87370486 0x1ce2100c2430401 0xd6c4c5838d00b6) (w 0x161c39982010e76 0x112436a81ff0e82 0xbbc26e873d0e3a 0x1c1c00f873705e2)))) (q (q (q (w 0x1cf42e887330486 0x28ac2088718803f 0x45409c86450736 0xb74377809b021a) (w 0x15bc3a0405b8196 0x2c4121cc9f0403 0x7c02d865f0e66 0x1cf202dc2dd0dde)) (q (w 0x137636a84498a3e 0xdfc399454980b2 0x4e4322805b0a92 0x32c419810d007a) (w 0x1bbc17782ed0136 0x147439e405b85ba 0x199c20d8a5886ff 0xdfc3998889026e))) (q (q (w 0x1cd42bc82f105da 0x1b3a2a4c01f00b6 0x1bbc2c3c3790162 0x16c39a857905ba) (w 0xbb461145d1803e 0x16c39a857905e2 0x17462e88733003e 0x1cd42e884190e81)) (q (w 0x3a34333405b80b6 0x1b5416787070836 0xb74377871d05a6 0x152402d45d19846) (w 0x39942e8873480b7 0x197c16987070daa 0xbc417682cf0b8a 0xb4e16e86ef0e3a))))) (q (q (q (q (w 0x15322a4c7a10e79 0x174600f82f105e6 0xbb405885490e65 0xb7437782ed85de) (w 0xbbc10085d085df 0x56a177c01f0426 0x36c4ef8c75058e 0x7c2ce812b0e0e)) (q (w 0x99c13681890486 0xf6c39a809b05de 0xb74377801f05a6 0x229452a8c288313) (w 0x237404a88410056 0x137402c888302da 0x1bbc02d837f0e66 0x1cf202cc18905ba))) (q (q (w 0x1ce202dc1890a36 0x170458f805b00b2 0xbc417981890b76 0x16e6308059803e) (w 0x1cd20c4c05909f5 0x7c02d85790bf6 0x62439b83570b62 0x1a8c28187070892)) (q (w 0x16426b405b80b2 0x10cc12e88648313 0x92402583ae8487 0xc541ad884f0722) (w 0xb4e0db85b10866 0xb4c39a85790b95 0x16c02c8c35003e 0x7a02dc1890e66)))) (q (q (q (w 0x357c39e41899282 0x2bbc12484d90726 0x30d40c48735062a 0x1cec56c871d00b2) (w 0x16c25485b103b2 0x1643518503003e 0x327c100801e80b7 0x2c7a0c4c059186a)) (q (w 0x170400f82f105e6 0x8061378400803f 0x1a8c092801f11e2 0x1bbc0b6871d00b2) (w 0x16c402d86d505ba 0xb7437782ed0312 0x16603f881c803f 0x1a141a385a3088d))) (q (q (w 0x1c5a02dc437034e 0xa945094189966a 0x9bc132826b05d2 0x6cc0f681f505d6) (w 0x69e0b681d90396 0x129c09584f7024d 0xa9604c886e84cb 0x6245988a051ba6)) (q (w 0x9940b681a70cba 0x626058859d024e 0xe640ff84630579 0x296c7358683157a) (w 0x167473885990b76 0x2c41fb865d003e 0x16420c4c189001a 0x69e2dc85bf1542)))))))) (q (q (q (q (q (q (q (w 0x30920bbc1771661 0x2ce40ad426598aa 0xaf60d98d831766 0x38c2169c12b15a1) (w 0x53c1af42dd8272 0x1e4c676879685db 0x117422d8a5c85df 0x16e421f42f1803e)) (q (w 0x285c28b83c085e7 0x84c0ae808b0946 0xd7e2ba825704b2 0xc744cb802d05f5) (w 0x249a1bfc3630646 0x1d8a1edc1c70972 0xf6c2898831005e 0xdfc1edc4a30b9a))) (q (q (w 0x125422f8bce86ff 0x76457844019556 0x158a223c817087f 0xc54208820f1666) (w 0x19dc0058e0f0893 0x1bfc03f80810122 0x135c0ef88ee89af 0x1bfc0ec8b4d1202)) (q (w 0xa9a0efcadf08c2 0x38ac3fb42a7859e 0xa6c41d44d78016 0x1342e282cf0e36) (w 0x1366167870a8537 0x2ec416787570dd5 0x13645f1800a89bb 0x2dec41981b900fe)))) (q (q (q (w 0x210402988dd089a 0x209c0b6894f1096 0x2ec437584dd186a 0x13fa0dcc2cf009a) (w 0x23c412381b90762 0x2374425844d043e 0x5b4029894f1082 0xb3c3758c3509ba)) (q (w 0x6e602688271762 0x2c715896509a9 0x19e4638819300fe 0x17141d684a1171e) (w 0x1bac0b3814f02a2 0x1344138c351762 0x135a0c9c2cf0372 0x9ac03f80950136))) (q (q (w 0x1bac0dc8167186a 0xb3c02688271762 0xa9a026c2cf0e26 0xa245008e2b0536) (w 0x6e40c98713009a 0x1365d882cf0dd6 0x134472816b0809 0xb1c13f4193986a)) (q (w 0x30d40c981cd0792 0x10120c9c04d12c6 0x30d40e6814f829e 0x56a0dcc04d12c6) (w 0x35c1258b650356 0x2394133816b0a6a 0x64c0dc88f50446 0xc6a0c9c04d186a))))) (q (q (q (q (w 0x30d40c9809b029e 0x2ec19f414f809a 0x94c0a1842f106e 0x9fc0c680f101de) (w 0x17402381710c1e 0x26240828d8b1066 0x26c71d880704d6 0x53c0268c3507de)) (q (w 0x11c60f863c80bb 0x258c32f85c9007a 0xc241538113186a 0x258c370805d0db2) (w 0x30d402680d70cbe 0x2de437140bb829e 0x171405d8263165e 0xc240268c350b92))) (q (q (w 0x258c370805d0db2 0x2ee0ae865f029e 0x3be02688b31869 0x1fc04a8c191a15) (w 0x171405d826b0dd2 0x17436c8309186a 0x197c0a789630dc2 0xbc2cb88cc80bb)) (q (w 0x15b416b89b1094a 0x13461a853501ae 0x13202ec05d029e 0x1740b38c35080a) (w 0x30d402e804d0d86 0x30d414589d880bb 0x2ee52b805d015a 0x3c661a80d70099)))) (q (q (q (w 0x30d402e828b0015 0x53e0d8804c820b 0x1fc0ad89650979 0x17140e683f91236) (w 0x4140788c350516 0x258c02681ab00ba 0xfe407789ac82cf 0x3c4026865f06f2)) (q (w 0xc245e48963020a 0x171420f81670dc2 0x2b468581050cbe 0x1ba40a7896300ba) (w 0x2b6013814f12c6 0x197c2a080bb0db5 0x30d402e828b009a 0x30d40898963020a))) (q (q (w 0x2b4078804d1362 0x13205dc9630dc2 0x2bf40e640ef8562 0x258c077825f0176) (w 0x2b44d88c350516 0x2ee026805d01e2 0x30d4158825f117d 0x3c402680ad00ba)) (q (w 0x30d45d882310176 0x20a202ecc9f009b 0x10643f140ad809a 0x3be50587528177) (w 0x95a078c04d06cd 0xa143cb4105809a 0xa1454282e68227 0x4742b58797128a)))))) (q (q (q (q (q (w 0x53e026872d0d66 0x59e0958ad31cd5 0x53c0db88af0ead 0x26433b809b02ce) (w 0x22c1118de8829f 0x2cd44d34171824e 0x5c40a783db0446 0x13f44b785b6831b)) (q (w 0x83c3f883e50cee 0x94c17d8351038e 0x27343cb8929132e 0x53c396818d0ad6) (w 0x5c20a7c04d02e2 0x5d20a7c14f02ce 0xb409589ab11da 0x6dc158802501ba))) (q (q (w 0x16d42834167829e 0x37455c835d055e 0x2c5a0bac12b036e 0xaec66c418d88f6) (w 0x184c2ee814b0992 0x7dc0d185ed0c06 0x16ec0f281e703f6 0x2b920c9c04d0b72)) (q (w 0x24540c985ef031a 0x18844d5800d0f12 0x940168695068a 0x2cbc39682b101a2) (w 0x1dec36583bd036e 0xa44276814f0dfe 0x6342f741b9809a 0x245465781930ca6)))) (q (q (q (w 0x1a541a28621001a 0x118439680d1004a 0x6dc35985610562 0x1bfc3bd86cb165e) (w 0x1e2414884ed029e 0x6e42ae84a3009a 0x5a0b3c16702ea 0x86c25185130b9a)) (q (w 0x202c3cb40178c36 0x84c0a780170e5a 0x9a450a416782ce 0x5c0b388ed0052) (w 0x53c6b7812b036e 0x14ac6e18c9e802f 0x1340068017009a 0x59e18a84d0829f))) (q (q (w 0x1720bac52900b9 0x1344a041939b86 0x79e10e89c88373 0x2aaa10eccd700b9) (w 0x143a123c7f31bca 0x389412341398272 0x92e0268908848f 0x29ea12bc04d1431)) (q (w 0x1342e1425f809a 0x9a610b810484cf 0xbc2135c57b0e2e 0xc7c2c98aab045a) (w 0x160431287e319f2 0x1cb4230812504ff 0xa263cb86ff0ef6 0xbc2145c75f1cde))))) (q (q (q (q (w 0x1654555822d064a 0xa6e3f181050b26 0x79200bc0170ad5 0x1340f141e5809a) (w 0xa9e02682ea83c7 0x962157c04d05d1 0x1341734259809a 0xb5e0268496859f)) (q (w 0x96a12ac04d04a9 0x134540425b809a 0xba600f85fe85cf 0x1802175c01f1121) (w 0x7c2f042f1803e 0xc7e00f85ce8637 0x2562192c04d08f1 0x134006433f809a))) (q (q (w 0xd9e0268450801b 0x33d21e4c04d19c1 0x7c04343e5809a 0x107e00f84c2810f) (w 0x123a228c01f1a71 0x1344314479809a 0x78602681e0891f 0x33f224bc04d1565)) (q (w 0x7c21544bd809a 0x130e00f8ca88857 0x14da264c04d189d 0x1345ad44d5809a) (w 0x136602685bc89af 0xaaa1f5c04d07d5 0x7c07242ab809a 0x126e026849a81cb)))) (q (q (q (w 0x322a26ec04d0fb9 0x13423344fb809a 0x13f60268b4688cf 0x1a5a27fc01f0e7d) (w 0x1340704503809a 0x134e02684d281c3 0x67a1a4c04d0691 0x134007419f809a)) (q (w 0x145e0268cec801f 0x7e00f804d02f9 0x6220bec04d0e01 0x1341694189809a) (w 0xbbe02682ee85a7 0x77a1afc04d06bd 0x26d4280404d809a 0x35bc02e41df9202))) (q (q (w 0x14de5b682668a03 0x172089c1130e59 0x37418e45419296 0x157610981048a93) (w 0x2bfc05380e31555 0x38e09282770102 0x19dc159833f0f2d 0x1524396809717b6)) (q (w 0x12fc4fa433f9246 0xc0c1f4800d1672 0xce410786530812 0x1d3c19f86b3013a) (w 0xd041ac89b11296 0x115c4d2892318a6 0xce619180dd0a92 0x14da19fc35f00b9))))))) (q (q (q (q (q (q (w 0x11d435943e9852a 0x1cb454c8db9024a 0x10cc0ca83e88a93 0xfa619c801706f2) (w 0x9b429a8819197d 0x12ec6e185750446 0xf6c4a5805d0f2e 0xfa419c80170632)) (q (w 0x86402e426d881a 0x5c13683130f46 0x86619c840d07d2 0x3446db83f9029d) (w 0x152419c84010d2a 0x53e3a782190822 0x15c359804d0019 0xb844f883bd1006))) (q (q (w 0x32136cdc31bee 0x9b421f83e9852a 0x6546e180170e5a 0xce410c814f06f2) (w 0x65414a414f8a92 0xce400b853706f2 0x64a10cc379032a 0xce400b8b81136a)) (q (w 0xa5610c8379032a 0x201c04e80570251 0x65410c8433052a 0x252a10cc14f06f2) (w 0x64a14ac7a30c36 0x86414a8339002e 0xce400b8a068327 0x370c10c874f0a56)))) (q (q (q (w 0xb3a0c9c193001a 0x1acc159811d0226 0x26404d85350cee 0x44e396814f0326) (w 0x1f9208ec571131d 0x15cc4f3414f81ae 0x8662c0825a8327 0x366a19cc1b7115d)) (q (w 0x15ec40644018ae2 0x158e08f8b088a93 0x131a125c5710495 0x14741c144c78a36) (w 0x106e20d84888b2f 0x732244c57309a5 0x398466b41cd900e 0x9449e44d38f6a))) (q (q (w 0x240424986ab099e 0x134e269835902da 0x36426f80df08ad 0x11ec4c644df86b2) (w 0x1cb454284d90ca6 0x193a2ccc7a9001a 0x1a440f78e6310da 0x34c1bc87130e52)) (q (w 0x320f7c7a9001a 0xae438d45b181da 0x2c2b985b10166 0x1a8401f801e8b63) (w 0x16c400fc6430e56 0x26ac1c6834b0726 0x2c1ac857d03de 0x166428f80250056))))) (q (q (q (q (w 0x137c1df80d3068a 0x1ea40068379032a 0x147c00f403f8646 0xd2c1c98b73003f) (w 0xac1ac89ab071a 0xd142cc803f004a 0x65426f83bf01a6 0xc8c3d4800d06f2)) (q (w 0xfe19183a70162 0x14a40f7c57d00b9 0x193a2ccc7290697 0xae426c81db03de) (w 0x5d434840c38186 0xd2c38941759c52 0x30e00581750186 0x30c266817900b9))) (q (q (w 0x3400583450b32 0x1cb42f185868187 0x190c1d1801e82eb 0x72c17b804b020e) (w 0x137c0ba857d0e52 0x1cb41ac85690016 0xcc1988066803f 0x9ec0a9847b0966)) (q (w 0x7c08a8975068a 0x115c1df856909be 0x11ec6c4401f86b2 0x12cc60b8dbd02a6) (w 0xbda0bac115068a 0xd64439417986b2 0x3094511869883b7 0x239c6be87fd0572)))) (q (q (q (w 0xcdc4ed807d02ba 0x26ac1c4890104ba 0x34061897d0622 0x654058802700ae) (w 0x5e4025814106f2 0x5d400e856903b6 0x115422b83bf003e 0x7618b84df06b2)) (q (w 0xbec00e80250fd5 0x761ac801d007e 0x84200fc55b00b9 0x6e4005403f941e) (w 0x5d606f884c8187 0x99a0dcc8370711 0xdac12188f913a2 0x29241a7845501be))) (q (q (w 0x2c41ac87ed01ba 0xe2c0dc41db803a 0x115417f80df04a6 0x741ac86ab08ae) (w 0xe3c19984088373 0x7be45a8253061e 0x262c0f78175089d 0x940ed801d06b2)) (q (w 0x134c02e41758372 0x2c2bc80b110de 0x76c0ba844f01be 0x94a0bac359003a) (w 0x6e401281750f56 0x274402e417586b2 0x237425382390373 0x5d402b82f70056)))))) (q (q (q (q (q (w 0x761ac80b1003a 0xd644c5802b16a1 0xd6417b801d00ae 0x21c4514417580ae) (w 0x204c0c380b50106 0x2d8400c899b051a 0xe3418187ab08f6 0x36405180d30016)) (q (w 0xac61c8969003a 0xd6402b81751692 0x127443887b68033 0x2c17d83bf016e) (w 0x6448388c700c2 0x28c1c683030f56 0x2d2461c801d01b2 0x661ac805702ea))) (q (q (w 0xbda030c8d900b9 0x661ac80570032 0x20e37f8c810c7d 0x4b205ac12700b9) (w 0x1540a940b782fa 0x320c05a417582f2 0x129c24981db8bee 0xd642b484550486)) (q (w 0x7be00e8019001a 0x51c03e849d02ad 0x2c18088230662 0x5e402a801d0146) (w 0x115c1ee83b103de 0xd6422a847104a6 0x1acc640863a80fb 0x45c2f3891482af)))) (q (q (q (w 0x17447d84f303ae 0x25fc01e806d103e 0x23043da814702ae 0x34238814100fa) (w 0x5e402a804b0032 0x7bc355801d02ea 0xd6422b845508b2 0x20c58a81e680db)) (q (w 0x116403681570016 0x7bc22b83b108aa 0x5e4025805502ea 0x2832036c359003a) (w 0x310c253809308d2 0xac1ac84930a0e 0x17203ec06d004a 0x1fd41d340839922))) (q (q (w 0x1b406e801d0106 0x3403e8c83094a 0x1fd437940838032 0x1f425280830bee) (w 0x1f600e806d01ba 0xd12041cda11521 0x45e03680d901a6 0x124c24c896b05f5)) (q (w 0x27ac2a482170d62 0x51e1d882fa8283 0x1eac00c81410019 0x262c00e887d0d3a) (w 0x1a7c012835900fa 0x50603680dd01b2 0x5044d584cd0105 0x6400e887d0d3e))))) (q (q (q (q (w 0x262c06c80dd0056 0xd64036802500fa 0x24c0ef805c8107 0x1b401283590032) (w 0x641df82fa8033 0x1b41ac80250f56 0x944c588148033 0x1f40368359003a)) (q (w 0x367c13086248127 0x26ac04980191b4e 0x262c00580dd0056 0x1f41c88303003a) (w 0x20c036802506b2 0x24e56c8a908033 0xc0c3d581471a59 0x642bc80830722))) (q (q (w 0x941ac898b0016 0x125200cc07d00da 0x45c00c8083910e 0x1f44c5838d0726) (w 0xd6400e806d004a 0x7619184528033 0x129a036c57700b9 0x6d4690805711ba)) (q (w 0x45e2b8805c80fb 0x50627282e90c39 0x14fc29e81850a1a 0x164c2a28104828f) (w 0x203c02e415784f2 0x5e60fa82a682eb 0x1720ebc52700b9 0x1dc04741df87ee)))) (q (q (q (w 0x23f402e408f897e 0x20413541e78af6 0xb8400541ef84ee 0x85c1358cf900fe) (w 0x79c3c442398e2e 0x79c3e1854083cf 0x2c73584a90af6 0x79e38b821719f2)) (q (w 0xf6403a831f0bb1 0x2a4053800700e2 0x245c12c822d023e 0x1e214808112be) (w 0x60422e845b1b09 0x8d41538aab0382 0x29c3f182cf064e 0x10a4359811f0152))) (q (q (w 0x4cc40d40718e5a 0x1d43648a1a80eb 0x1c7a03ac133022a 0x1d46de40a7886a) (w 0x29c3954075814a 0x147c28c851d001a 0x5fc4ba40a78e5a 0x45444440a9890a)) (q (w 0x128a08fc48512ea 0x191a0c0c499180a 0x2a4006852b023e 0x23aa054c07503a2) (w 0x2a409a888902fe 0x4540e88975090a 0x14742f440a980ea 0x128c490411f9532))))))))) (q (q (q (q (q (q (q (q (w 0x3461d811e8383 0x47e08a80a71a46 0x2cc08a804f15f5 0x2a408a80a7025e) (w 0x7f435940a7823e 0x4b40c0850883fb 0xc5446e89f30016 0x211c0da801906b6)) (q (w 0x147c00683550d3e 0x60605480a703fa 0x2444f98a391355 0x2c0da801906b6) (w 0x29c2e08303062a 0x4942f1812d108e 0x7f428f800d0302 0x2a6054804b014e))) (q (q (w 0x1e740c0c51d03f9 0x2a605380a9045b 0x8d638281250d3d 0x264a0e7c995039d) (w 0x98602282438732 0x172133c0911cb9 0x28c05e427b8de6 0x16b40da8d288147)) (q (w 0x2e2c37f428d90ba 0x8bc194861e85ef 0xc0615782a71662 0x172188c89700b9) (w 0x14743b643178ade 0x8ec5c7431f8e8a 0xc9e10b89608477 0xa762fa8c8f0539)))) (q (q (q (w 0x80c272841f1365 0x7241804331840e 0xcc4157853f0a7a 0x17f430c830d0006) (w 0x2c1c53782eb0636 0x109c21183831966 0x338c00640038732 0xc3623b805c85d7)) (q (w 0x67a18dc079038d 0x290400643378af6 0xd3e2ce805c8697 0x110402e43598af6) (w 0xf6c203872e86d7 0xe2e2518ad48707 0x9621d3c36300b9 0x4a421943d980fe))) (q (q (w 0xaac096412985c2 0x108e18981c687bb 0x193a213cdfb00b9 0x17221ac729026a) (w 0x63c226444f8f9e 0xd12226c1f103e6 0x13d412d41c5838a 0x4b4022857b042e)) (q (w 0x68403f809907ca 0x12fc0c7800d017a 0x56c00a806503ea 0x29c4254820f038e) (w 0x1dc03c879d0072 0xd740148353003a 0xcc14c801901a6 0xd146de811508e2))))) (q (q (q (q (w 0xe60e2823512ea 0x4b44fd857b09f9 0x25c00d831d0d16 0x45461d800d0032) (w 0x74403a833681a7 0xecc19d806680eb 0x11bc15f84a5126a 0x743fa894508d6)) (q (w 0x11c019812d00ea 0x45406984731c62 0x25c08540758072 0x45403a8af3090a) (w 0xe601c80d90072 0x2bcc04b8cc10909 0x10442194075822a 0x42e073807481a7))) (q (q (w 0x38f20d0c997038d 0x42c2398097022a 0x46434f407580ea 0xbf41e3410b8d06) (w 0xf1c17e83a88233 0xb2c0ad41c587b6 0x120c5384299859a 0xe44f98393038a)) (q (w 0xcac18c83030f3a 0x71603a8dbd0132 0x1e7401c88c313e5 0x21ba165c0750606) (w 0xc92166ca7d099e 0xb341ed42fd8a3a 0x83c1b982cb14e2 0x36f404c81c50816)))) (q (q (q (w 0x716195831900ea 0x67a165c57507f9 0x29c453e84a30302 0xc0c09682cb0906) (w 0xc644f9879d0726 0xe403a83450656 0xb341b983a8859b 0x21020e2c32b038a)) (q (w 0xb3611d816d097e 0x153c41082990b6d 0x4b43ab84d10aaa 0xd1420781190556) (w 0x83c1b9825d07fa 0x2641ee41199b7a 0xff40e280390232 0x1e740c080751b7a))) (q (q (w 0x1d4116411980ea 0x2a6c09682cb00ba 0x71403a81191b7a 0x60640b805c8233) (w 0x26453341c58eae 0x8b62bf8577025a 0x1f0411684d703f9 0x11ec1078dbd0866)) (q (w 0x1d46de8975074a 0x45c1fe41198232 0x29c208bc0750f82 0x25d408b8521162e) (w 0x45e03a87c10232 0xff43e0857103ad 0x45e03a81170f3a 0x10cc00287d705a9)))))) (q (q (q (q (q (w 0x1d41a281170072 0x1e414c822a83af 0x264570840b078e 0x25d41a28039022a) (w 0x152a116c1d700ea 0x30607a822b0182 0x941bb85af01f1 0x102c05580670052)) (q (w 0x45403c83c7038e 0x25d41a280330232 0xe43eb81d700ea 0x8b409680c1022e) (w 0xcc11a8039022a 0x75c03a8975068a 0x19c00982988183 0x3d41158025045b))) (q (q (w 0xcc01c8119022a 0x75c03a8975068a 0x26ac41a8a7081eb 0xf40148027001a) (w 0x1bc03381f5097e 0x8d408c81150156 0xcc08b84330f3a 0x3d403b80c112ea)) (q (w 0x2f2055c075068a 0xa64009806f031e 0xcc08c81150156 0x1be03a834512ea) (w 0x56c0e381d51aa5 0x19c0358013002a 0x1e403783d5004a 0xcc0eb80f500ee)))) (q (q (q (w 0x1d408a834512ea 0x94057406b8232 0xd1408a83d501fa 0x10bc16a406f92ea) (w 0xcc08c806f068a 0x1d40358975068a 0x2ae16a834480df 0x142c28984f914e1)) (q (w 0xcc11a80ab06ee 0x1e740068975068a 0x4640a980290092 0x10bc0e3803913e6) (w 0x1d40358975085a 0x25d4019806f045a 0x46403a8115068a 0x7201cc0751b7a))) (q (q (w 0x2bcc0678a5b08e2 0x1ae01c8dbd0f3e 0x1384345833d1305 0xe44eb8615025e) (w 0x260a035c06b012e 0xe40358a5b0b3a 0x167408583f680d7 0x2514538406f94b6)) (q (w 0xd1411a847f0b42 0xe601c806b00de 0x5449a80291ac1 0x35400e8569057e) (w 0x25d41a28dbd022a 0x1407c40158072 0x454068818d0066 0x25d400a82c90072))))) (q (q (q (q (w 0x36f43028039068a 0xb241ea401d868a 0x54c037c00500d7 0xcc06880150062) (w 0x1d61a2803912ea 0x1de03b82c101e5 0xf7c03c847b00dd 0x4c4888067031e)) (q (w 0x540d5802702b6 0x3444ba803300ee 0x45401c8dbd068a 0x11ec03c83de80df) (w 0x19c03281a5031e 0xc3c0e340658026 0xdc00280790046 0x56c16280f901e6))) (q (q (w 0x1bc03a802900ca 0x344019801d00ee 0x36f401c8115002a 0x352200ac975068a) (w 0xd1401c82c501a2 0x8e1568038803b 0xde1a282c90071 0x8a032c09915c1)) (q (w 0xe41a280d1006e 0xccc03280b68047 0x544ba8dbd022a 0xdc403540378a4a) (w 0xf7c03c8037038e 0x29c40938067031e 0x6dc0138911001a 0x56c00980230362)))) (q (q (q (w 0xe408a80d100ee 0x544ba83451b7a 0xd144ba8033003a 0x25c0a7810c8027) (w 0xe4009811515e6 0x760738472802b 0xe4009801508ea 0x5613b82588027)) (q (w 0x294c09780e70d25 0x1eda011c72b14e2 0xe4c246838f0606 0xe62ae808a806f) (w 0x5f2032cc250019 0x2ecc00640678256 0x1be6c1800c80d7 0x32e412d82130a8d))) (q (q (w 0xadc42c407582be 0x2ae1d6828e80ef 0x1e5a057c4b10535 0x309437f40b7984a) (w 0x3ce14481ae8183 0x3207ac4c90019 0xe402e40f9857a 0x55c1fd403984fa)) (q (w 0x45e30d800c8217 0x2a08ccb590019 0x2fd4006412f84ae 0x42e048810a82a7) (w 0x39bc20c85190f25 0x6363e98e5882af 0x3243c184ff14e9 0x2b3c20c8417076a))))))) (q (q (q (q (q (q (w 0x12243b6418f8016 0x6ae4f5805c834b 0x39bc3c6851b0db9 0x11e435941af8832) (w 0x5ca0ebc6a1082a 0x1e22116c1b101ba 0x1c2c58942579662 0x9f6573805c84bb)) (q (w 0xa3e37f851b0df5 0x125a14cc9e100b9 0x11345c7429b8572 0x9fe385827e857b) (w 0x1e4215fc20b05d9 0x145c37f42c18832 0xacc15742cb8dfa 0x24400486f085db))) (q (q (w 0x120468d87528013 0xe6c02080f08633 0x3e2b3800e8083 0x3c60b6823b0579) (w 0x2a15ec3250e35 0xc9603f809107b6 0x2a195c6dd0e11 0xa946e740d381a6)) (q (w 0xe4c07583888667 0xed43a684950682 0xcde20887e281d7 0xd6c43f89c3039d) (w 0x1ad446e41cf8946 0x15cc36e433b80ae 0xd4e18a833a867b 0xc22e85850855)))) (q (q (q (w 0x824091851d07a2 0x1e0432b8797092a 0xa943e340038f06 0x17428e86530c46) (w 0x12ec1f780030ade 0x188a091c16d178a 0x17428e86531cde 0x15bc27e42a58c1a)) (q (w 0xfbc0918003001a 0xe5e284bb054a 0x48e0b683330fc5 0xfea152cd230f89) (w 0xed420c854d00b2 0x48c633800b0932 0x1d4c4e982a5001a 0xe5e280030e9e))) (q (q (w 0x12a402cc0490da1 0x6fc1804123831a 0x7fc5258bfb03c6 0x15bc70586cd0732) (w 0x34295804509fa 0xd2a0f1c4bb0246 0x78c3a789d30246 0xd2e2b782e683c7)) (q (w 0x21ba001c1e30005 0x34005809902da 0x2cc41528a0b1686 0x1d143b8876d0732) (w 0xd22001c12b0006 0x14bc3cb41e388ee 0x8146c2434988ee 0xdc631182a7084a))))) (q (q (q (q (w 0x102c1e383e10455 0x934299422b827a 0x144c01d85b701fa 0x4f4115820f085a) (w 0x116c22e83710ca6 0x2c36e837b08b2 0x1ff415b82b500fe 0x9ac67c86770566)) (q (w 0xbdc0f788d703ce 0x11dc07f86ff08c2 0xbf409583490192 0xa9a01dc12b0692) (w 0x8ac32380fd8412 0x104403f87d705aa 0x19a41598a210016 0x235c2448479020a))) (q (q (w 0x1bc462a8217064e 0x3fc01d874f0ea6 0xc0f180c908ee 0x147436e403b8256) (w 0xec18f805c83c7 0xe095800308ee 0xad443583210c3d 0x291c09082a7056e)) (q (w 0x1b3432b8209073a 0xe8c16b403b8a3a 0x10cc38541218412 0x4400641ef8822) (w 0xaf428f89e10457 0x266c672424d8e2e 0x934386426b99c6 0x1ebc32b424d8006)))) (q (q (q (w 0x14436842bd8822 0x14ec22d841e85ab 0x7fc24a83a11556 0xbdc15a849685ef) (w 0xf464a82a7033a 0xb5400681ff160a 0x104425484ed057a 0x1b343b884330f86)) (q (w 0x17042b7860d1c16 0x67612680030976 0x146400680110f25 0x463cb86dd0a3e) (w 0x1f60c6807d0951 0x10cc1078027109d 0x2c73780ea804f 0x3ac013812881d7))) (q (q (w 0x240412f82850cee 0x1b44254402780fa 0x3aa03ec18d00a2 0x1f4480804b160a) (w 0x2a013c6dd004e 0x104420c807d8866 0x9bc13540eb88f2 0x12a416a816d01d6)) (q (w 0x137428f800d031a 0xc0958011004e 0x1372008c19d049a 0x6a401f4027833a) (w 0x5b402b88dd03e2 0x147c573800d05aa 0xc008876d004e 0x14b410285dc8023)))))) (q (q (q (q (q (w 0x13b432986dd054e 0x79c15b82b500a2 0x118446b800d0472 0x1b2c3bd8d01009a) (w 0x4ac25d86ff0e2e 0x4423b800306f2 0xfe2218478804f 0x4bc21984110dba)) (q (w 0x4423b80030256 0x7bc01f412f804e 0x6a610b83ce833b 0xad40d48275054d) (w 0x12ec10482af056e 0x15345df818e8353 0x4ac00583b51a1e 0x63e381821708ee))) (q (q (w 0x10cc18a8919066d 0x6a432b8051031e 0x12ec3c186cd0e06 0x4bc28f800d0a32) (w 0x4423b8027033a 0x28d20c7c12b0006 0x229c04483a30866 0x34c23c41a984f2)) (q (w 0x3f431f848901a7 0x2e20d4c4770352 0x1fc23d868100f2 0xed41198ba3147a) (w 0x224094800b110e 0x32413782791622 0x22403f82688173 0x11e20f3c43305c2)))) (q (q (q (w 0x2e40f3800b0832 0x6740c781a900a2 0x9c097851f001a 0x4423b80030256) (w 0x122413c80d2804f 0x1dc43b686f50173 0x11dc001812b004e 0x1c7a001c1250022)) (q (w 0x9e095801185ce 0x4a2069c5e30db9 0x1124219412f807a 0x146439582670016) (w 0x1bb419386650dba 0x9c382872301a6 0x11f42f18a06804f 0xc2ad872d0256))) (q (q (w 0x4c72e800a81a7 0x2c069812d0122 0x156c39680270026 0xe00187230e62) (w 0x2fb41ed80990bad 0x9e6f18dc3178a 0x345c7823b0155 0x1fc1ed878f1cee)) (q (w 0x3fc33b828500e2 0x1db438b80030976 0x1e5c2ba8de31b86 0x39dc166800c80e3) (w 0x1c404c83db0f1e 0x370c6f18575004e 0x1db438b874f0976 0x319a013c0030f2e))))) (q (q (q (q (w 0x13f4006805d0376 0x39bc0ae838280e3 0xc940e080af05be 0x1bfc23086dd1296) (w 0x1c5c3a7802700e2 0xc3cb876d0ad6 0x9cc2aa8176804f 0x5b438d8b8f1106)) (q (w 0x2ac04c83428157 0x224c1cc82a5001a 0x14fa055c7090e36 0x160a069c3990602) (w 0xad40698a2d0986 0x1f8c22e8497056e 0x93c2e084bb10b6 0x3c400641778732))) (q (q (w 0x1b340bb8752831f 0x7d467141778f06 0xe6415282d7001a 0x6a605581770b82) (w 0x19a4420828502f1 0x5e6166816d0132 0x2aac0a6845b05d1 0xe7c1d085890506)) (q (w 0x5e400682a5184a 0x125c32382b7056a 0x1b043a385c10242 0x5dc2b9800b0352) (w 0x24fc01840ab8156 0x24ec1a08033036a 0x128c49083b1181e 0x7ac55384828063)))) (q (q (q (w 0x10442c780310f26 0x16e442d87e308be 0x24ac0068db3102a 0xe6425d87030076) (w 0xbc2018cdb310f2 0x109416b82cf1a26 0x1f8c22d845d0b12 0x1bdc35d85c110b6)) (q (w 0x36cc1cc80310aea 0x319a018c0ab10f2 0x2d0c598403b8946 0x2641008b8e8157) (w 0xa94006816d0156 0x1dc46ef8d9d179e 0x2af2018c0310e8a 0x34055cda31af2))) (q (q (w 0xe6403888d30076 0x1b7428e803101fe 0x32038c0310a3a 0x147c4a5814d8076) (w 0xc403887090dba 0x264166864a80e3 0x2d0c1f5800b001a 0xc7c5988a0b054a)) (q (w 0x1c45e787710e8a 0x5de192835e80e3 0x110c173817991a6 0x1b74001871b0dd6) (w 0x9c03880310a3a 0x57439741a98006 0xf6c49082df080e 0xcac4a581bb064a)))))))) (q (q (q (q (q (q (w 0x1bc462a84890016 0xc40d487531c26 0x6a6001802700e2 0x1bd413c817900b9) (w 0x1c40d4831f0ee2 0x9e01380030062 0x2be2018c07f01e1 0x1c621984110d72)) (q (w 0xe4c12441799bc6 0xd4c00681a98f8a 0x1c6c44981bb862a 0x142c10d41e78b82) (w 0xad40f0853b0336 0x12ec24b8c25056e 0xec00681ff049e 0x79c2e087830d9a))) (q (q (w 0x7ae001802702f2 0x2c0b3c1670865 0xc25181eb0ae6 0x105c0a341eb804e) (w 0x8241d187af054e 0x51e430845b0976 0xac010808f013d 0x14446e80f103e2)) (q (w 0xd4c00581470cae 0x1e4c3c180ff02da 0x125c15c86990566 0x7fc0f08c24811f) (w 0xad4047800d0be6 0x93c25d8497056e 0x79c2e086cd0f06 0x23e0f5802702f2)))) (q (q (q (w 0x2be40068393119d 0x23c2b9800b06a6 0x377a047c02702f2 0x23c3b8876d0376) (w 0x1f8a047c0270b82 0x24fc1c9898b1cde 0x51e251835b0f96 0xc0c02b80311451)) (q (w 0xd4c19d800b1cde 0x1c5c0a3878f0126 0x2dcc00640318162 0x51e058803b0127) (w 0x2e3c03f89650675 0x2c0ab847904de 0x24c058805d06a6 0x2c40018031028e))) (q (q (w 0x2052018c08f004e 0x1c6018802700e2 0x110c38b81770339 0xc4013871b0dd6) (w 0x39ba047c00300e2 0xc9406f80af07b6 0x1e5c37f84611242 0x128c0388031004e)) (q (w 0x348400640938006 0x23c03886dd0a3e 0xc25180270126 0xe8c02888a6811f) (w 0x11e2049c7e3044e 0x1c414c4147910e 0x9b20abc08f11a6 0x10cc20880af00fe))))) (q (q (q (q (w 0x118414586ff0f2e 0x1c401880270006 0x1b720bbc08f11a6 0x6ee3c981798a32) (w 0x78613c8b410db9 0x79e219841108f2 0x2c0f08489028d 0x9c0bb81bb03ce)) (q (w 0x23c46980710062 0x2b3c26a408f82ae 0x1db425181670016 0x9f20a3c77104f2) (w 0x23c37a814711a6 0xc013803100e2 0x2cc404c85f0804f 0x15cc395800b07b6))) (q (q (w 0x93c0e5805d1cee 0x1c1430a87230976 0x232c23340318a3a 0xc38f851d0062) (w 0xc6013872d0e62 0x59401e86b9071d 0x59c20884a30e56 0x93c25d8433062a)) (q (w 0xcf400540718396 0x1c8c00185e300e2 0x9c39687310e0a 0x24c05740718062) (w 0x2c28f8419001a 0x128c19281670dba 0x1cc438287230006 0x232c37680310e5a)))) (q (q (q (w 0x1caa018c02700e2 0x1c4465803102f2 0x9c39187050e5a 0x27c66384ca804f) (w 0x3c425f802b0066 0xae0b681f111ba 0x65a018c125004d 0x128c50b8a9d0636)) (q (w 0x145410d40718972 0x5ac3ae815b0336 0xd2047c99902ba 0x1440154035874a) (w 0x1cb430a80108127 0x2c01887310ae6 0x73a008c0270026 0x45401a807102d6))) (q (q (w 0x25d46de83450026 0x4b40548baa806b 0x185400180ff006a 0x2c01887310ae6) (w 0xe00880270026 0x15cc00185170e55 0xc430a87310e5a 0xe01380130016)) (q (w 0x1c6a008c0590019 0x1c5c38480278696 0x109422840318312 0xaec516885b0fc6) (w 0x1a0c01acaa3054e 0x1bac221802714b6 0x1c6c35e870f0062 0x9e38b87090732)))))) (q (q (q (q (w 0xadc018c51d01a5 0x125c3cb86cd0976 0x48c32b40598f2e 0x1640ff8209001a) (w 0x353c3fe40598f2e 0xc01382af00e3 0x7d427e82ea8133 0x15bc013859d0132)) (q (w 0x167402c856f05ce 0x353c4db4059804e 0x1c446b409981fe 0xb9c00186ff0132) (w 0x9c2ce805908ee 0x1064199800a80b3 0x27a427840718ea6 0x1c423c826f19ca))) (q (q (w 0x1c64e9874f02da 0x3a04cc59d1481 0x2a8c1018207056a 0x1bc462a8217054e) (w 0x274c04c800d00e2 0x1d3c3a386c10ea6 0x9c2ce84bb00b2 0x9e0c6800c801f)) (q (w 0x1660ff842112a5 0x14741cc80ff1b46 0xec172862c80e3 0x1c5c1cc8071001a) (w 0x1c600784a30006 0x346a04cc57309f9 0x16204fc4e307ae 0x16602287970732)))) (q (q (q (w 0x3612057c5cd0765 0x12541cb8395013e 0x12ec14085db0c32 0x2bc00585730832) (w 0x1b2c25189fd0972 0x27e0fb81fb0ef6 0x165416782b51071 0x7dc04f8495072e)) (q (w 0x2646a088550d96 0x2bc00584190ae6 0x128c25d89fd0972 0x16401d800d0006) (w 0x128c01d800d1a46 0xc201dc071001e 0xad46a1405980ee 0x80c10386190bb6))) (q (q (w 0x216c20980590662 0x1e5c1cc82e70fc6 0x12ec3c186cd0e06 0x70203bccfb09da) (w 0x2c20c881513f2 0x1dc00184a30fea 0x128c3fa800b102a 0x1fd400580090006)) (w 0x3c25180030076 0x3b80e2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,128654806835287),(1,127008224264223),(2,995415378846400626),(3,299617154885023711014995329049),(4,581898014753630906328421752855),(5,1753174),(6,1425454),(7,581901641531107765162734780447),(8,1058472918307184686),(9,1761313),(10,4353724365610353369110),(11,119861196841072),(12,1794255),(13,824246153520562329),(14,87421711745057),(15,67077927714880),(17,15704342561),(19,8523413677836461826094),(21,4685766512095163339147367293264014),(24,2434168957717602225312854431776800),(26,164715442963613728671541631301064172232733),(27,62567150558339083581136918),(28,70726625091006877292240918),(29,581901641531107745371525480479),(31,3772978833330102016076978070175776),(32,36876296173799006368161809),(38,4198909435006787090463625127919647),(44,2434168957717602225318902014165024),(45,5755866086190589935675),(46,8188248174),(47,128658296397888),(48,1053929182411538462),(50,783688461931970592),(51,119854485848119),(52,62266542601553249636319264),(53,842268248410013742),(54,67077927714919),(55,1058448728111824942),(57,932347938948333688),(58,292184982321312132606376402966),(62,127008090218582),(65,963870381184565280),(67,1751930493898842135),(68,119309226369078),(69,15704932475),(70,11053922031468704976763639736124109587891098009634),(71,581901640682471968832641048623),(73,4685766519349013472295415683719313),(81,534854781291855223646099546248),(83,10671218721),(84,129208119320609),(85,18818907765017733486477566560715920777352545951775),(86,67077591982135),(88,13893034107),(89,1277980),(90,128650780237934),(91,540467693170843680),(92,4685749162496502157164533623742496),(93,544983389036609567),(96,6714907607596005711904),(97,117655932395630),(98,126458467835994),(99,4243161000257375363101),(111,14161666199),(112,819741996754403358),(113,3246919721187310542873),(114,247615815549269652104945049626),(115,10671595665),(116,927820695592099855),(117,4685749162496502157164533623750688),(118,508942496047685664),(119,927789357363478560),(121,450657931076115310908728344663),(122,8670811923511693918240),(124,1058448727105191982),(126,508942495779127313),(129,819741997626818590),(130,531455546046693398),(131,1058466318552809536),(132,1053944577856069660),(133,299617157061888159639765704735),(137,118210050277488),(139,1058472918575366190),(140,8523413693231168675886),(141,102262031114298),(142,544999334170386488),(143,113260368879649),(144,4464621033073106223121),(147,15704481907),(148,1040449725315358862),(149,14630740083),(150,12214255649),(151,1040449725315358735),(152,102816082419832),(156,788217356501598353),(159,128655343706176),(160,297137347494842347175700660264),(164,531454995753885718),(165,194621209395299),(166,1058472918306930734),(167,12550627361),(169,1058470170803527726),(172,972895730905170071),(173,12081004712),(176,569517103203214340623159525398),(177,8043618185731533291574),(183,8670789469293285531807),(184,128655142379632),(185,8486344543255389225080),(186,126458199490670),(190,67077927714871),(191,96217939026073),(192,126456052007022),(195,819742003263963166),(198,8523413677836462317683),(199,1040432129304018990),(201,544983388365709337),(202,102816619053134),(204,1908873),(206,38385657297646106966366154704464330784),(207,86319582568558),(208,968390482211733654),(209,1342130966965354539),(210,539778733830441483683139870752),(211,37178933583186820344504342),(212,512567022556839391025491730464),(213,6862900429039982198814),(214,968376736504078400),(215,69521130365779515015880763),(220,126452025417838),(224,8671010161618616500338),(225,8634058124475004092447),(226,15436038254),(227,14228750536),(229,127005874454574),(230,69822365953252905672663086),(232,10200817688),(235,55011954513096951298523166),(237,1053968768856645679),(239,837734409595371584),(241,531486884544241723),(242,495422350444249102),(244,571983915489844507729067917342),(254,10604118049),(263,119311441690777),(268,391843407506751510),(269,1062978720179241074),(270,128658296488054),(271,100617462112370),(272,102816485367922),(273,102816619585650),(276,549505682375368751),(277,1058472919918108718),(278,1035948323369246840),(280,12215115830),(282,102265185058849),(283,126454307012641),(286,581894387828566615445524963443),(288,968387731620356250),(289,66196436765379141661097998),(290,7969808679346279465096),(291,981902376981168240),(292,13960339654),(293,4464575984431777832985),(297,14832853192),(298,531455546046693414),(299,1035883995294457888),(300,531455546046595094),(301,531454995955236886),(302,963883582437670944),(304,542281209981985928488721580063),(306,62266394833945875982966816),(317,1035945574254198894),(319,2386432926430651732918321603446711877491752991),(323,128657491189793),(324,55010331154567625177751583),(326,129207314538655),(327,126456051916854),(330,927844339320504431),(331,9039972078437486870642),(332,1053944575574327354),(333,69822218100018308515627037),(334,3570137406133145780789373523345434),(335,127006882013353),(336,360331405596942367),(337,8634112174265387573287),(338,62264144331169982929297440),(339,35737886392352),(341,67078330368055),(350,977360292030586912),(351,8671005642625088069777),(352,65892213201733161780437024),(357,1053942376551071798),(359,35738154893344),(360,508956787819651089),(361,119858982183022),(363,36574175502943134731862048),(364,79170743304224),(365,968388282986971311),(366,968374535870193809),(371,67078129066063),(374,103908211294240),(375,128651048714358),(377,304560755936689072120994717718),(378,69823841746828046554751146),(381,120410617757896),(383,120410953392282),(386,86871619870750),(387,1035945575864393792),(389,1040455770481967273),(390,100063746351214),(392,927828392845164574),(395,67078330409070),(396,927803651820019744),(398,986406526230118514),(399,119860592762970),(401,120410953375858),(406,127008157278374),(407,1049459124130234482),(410,1040449725315408022),(412,129208119943282),(415,571964872509834101765802745878),(418,10604478497),(423,64878904459323),(425,1040449725315604655),(426,6899870500373311791134),(428,63229301055543),(431,69820004526785198222139414),(432,113261912195126),(433,15705260155),(434,269902968788146322503121567778),(435,69823804902845401987997718),(436,508967236200169504),(437,67077591719966),(438,113257885909039),(439,124807254859944),(442,1053962169773678616),(446,18279035125076699032666660217813532742),(447,1040449721489907826),(448,495439944778072078),(450,6715006701082532904991),(451,927803651819831328),(453,71032952232041246404968562),(467,128657491148910),(469,14027440272),(471,119311039037584),(473,69823546729544850863652978),(475,4353683833213707083801),(476,119857237172288),(478,118211795902578),(479,120410819158130),(480,134155586650226),(482,117661972979827),(484,737845512785097024938428432422),(485,842260551090184256),(490,8117414156033902870561),(492,680108418677530662),(493,1058472920454709362),(497,1053962171786944566),(499,119304595562528),(500,1035941726299537454),(501,299615645720150700367538290705),(505,113261912383542),(506,117661570089014),(507,102262836715584),(508,842273745968218226),(510,10604183585),(511,531472590289027094),(512,544992185599778838),(513,102816418226335),(514,102816619495583),(522,100066161795102),(525,4538362960728226521113),(529,1040449725651321031),(531,1035930177064779834),(533,297135835857889432578000748568),(536,10469965857),(537,127008090284239),(538,126453501706273),(540,11745468561),(543,126452025442351),(544,7986405406),(545,102266795671609),(546,10201079841),(547,126456052006959),(549,129205234262173),(551,126452025376823),(560,12214730809),(563,981886981267898432),(569,10201727009),(570,968376734893449369),(571,12214788211),(572,36876591438802726049742880),(573,116562259992721),(575,981886983952359457),(576,62128581632032),(578,10470162465),(579,463918595744325646),(580,36876702119266618551230496),(581,549504031027224607),(583,819738699427610656),(584,14831779920),(585,129207784661199),(586,5906235424),(587,8523219982912391184416),(589,747675611052908593),(590,963870386419859479),(591,8523413693229088161951),(592,824257699667894444),(593,129208120270962),(594,15705358563),(595,15436898419),(596,15705333875),(597,1035947773545898086),(602,1058466322848104590),(603,71032288036674493754171456),(604,1058472920589369458),(606,67078330368087),(607,98967926202513),(608,113257751445536),(611,4464621029225151258671),(618,36574359983899068756066336),(619,67078129066087),(622,119854687215726),(627,34760712756848120325087279),(629,15638003880),(631,842273197487636595),(635,129207784661167),(637,67078129016879),(638,67078128787503),(640,1053962167491887214),(641,128650981564526),(647,788217906391629969),(648,129207784308911),(651,67078129066091),(666,103366643867762),(667,1035927981531283568),(668,4464643552723061104696),(669,19940712121438404135620792215157440546),(672,128656685875318),(680,134704066871402),(681,16443400371),(682,124808731189362),(683,1099007517198532722),(684,16443416690),(685,7986896960),(686,806209208243904534),(688,118211795632242),(689,47834124771353),(690,55011954472535414842589214),(693,119859250684016),(694,1058448729051447410),(707,113811735363694),(709,2271889873847502041422045460684834),(715,508950743660150798),(717,1058472920723611762),(722,14610375311811408511034),(723,8670811987840037240947),(724,8670811988390866919538),(725,851283145856974962),(739,121510060883999),(742,124259244089458),(745,1058473471284658290),(746,14315123789751604543522),(751,510086307918688286936800813088),(753,100612898152512),(754,113811198918822),(757,3186987),(759,927828392173494287),(760,83571004612672),(762,544971292731129894),(763,126456051982451),(764,107295856132375647535620130),(769,3252579),(771,71032915266509249380204658),(772,297137346941367964621597106216),(773,1058466323385409650),(774,14362271859),(776,62127709175822),(778,119859250683968),(784,1058448728514674830),(786,396364600662482975),(789,6715299452102956810265),(790,963872580207853600),(792,8338910223695779127410),(793,292766415130460189),(794,1017933376915914866),(796,4464621029226292191287),(804,117657408823312),(810,128655343665216),(814,927843786075037774),(822,128656685858927),(824,1342132619454136363),(831,986406528108871734),(845,1040455772025569327),(852,70730203781850436070662176),(875,8670902060383414247575),(883,128651048697920),(889,126458199982199),(901,117660227149882),(929,851216066922536992),(936,7896026206101581267089),(938,66194370752548790237134870),(939,1884343),(941,69521130654046725679284274),(942,508942495175229478),(944,1017933926738837618),(951,102816283877533),(955,7600878292668978028559),(965,819738702582046743),(970,69520835334979470712504367),(972,963801110274261023),(973,986407080079966322),(974,113260301500449),(976,62127709175878),(977,15436726383),(979,120960977576123),(982,571996610391591634844800704626),(983,62128312811537),(986,15436464239),(988,120410617389210),(989,4464503914743112024095),(990,126454038577241),(991,35667370426252419142180911),(992,126454441230369),(993,1040455773166624883),(994,36574175502943134731853856),(995,10201464921),(996,968376736504078450),(998,1058459725644292241),(999,15436013623),(1000,6161744005855139651682),(1007,837755300114817106),(1015,86871082934302),(1017,119857237327965),(1018,8338914727845095194738),(1021,119859250684011),(1022,85769423659067),(1023,120960977657970),(1025,69823841881953629843873951),(1026,15704457327),(1027,118210050777247),(1028,968370137823649937),(1031,15436791927),(1032,103366643679391),(1034,14362787959),(1035,15436529783),(1039,4058499894839557218318),(1046,15435948096),(1047,534855082600846817327569305679),(1048,129207784546474),(1050,3947959048583220944910),(1053,4464643552723061112888),(1054,544997684231733304),(1058,292766964349403167),(1059,129206509420719),(1060,7896026206101379940494),(1063,129206509478058),(1064,932341340871843994),(1065,50033148026909),(1070,129207382007967),(1071,7932924208287813410846),(1079,837770147146154099),(1080,10201276503),(1082,14362542169),(1083,113812742340767),(1084,113261912449102),(1088,113260301525022),(1091,117659958714422),(1092,113810192195741),(1093,113812004143263),(1098,117658348347422),(1099,113260301770782),(1100,13825335360),(1101,126456320352314),(1102,1035941171509780551),(1103,544992184056086553),(1104,842273747042017394),(1105,98967590600768),(1107,100065222270992),(1109,842273197621723251),(1110,1053962171786838080),(1112,116561924391024),(1113,986391133402873998),(1117,837769594504372278),(1118,96217939001494),(1119,102816082550934),(1122,1062978718233223343),(1124,1099002568590942322),(1125,12214788160),(1126,1099002566443196530),(1127,36574396877382818128584736),(1128,968388282987126926),(1129,128657491705979),(1130,127008760987814),(1132,128653464559646),(1133,846779546565165170),(1134,1040432130981970062),(1135,1040443126635159694),(1138,842274297670320242),(1140,113257147269167),(1143,292764765326147615),(1145,1058470167984726170),(1147,64878568890427),(1149,4058499894839288782862),(1151,977394931881607310),(1152,15704899695),(1153,824246703410585742),(1154,128657491189824),(1155,14295900304),(1161,14564376781),(1162,1035927977369919527),(1166,87971601793169),(1167,128649974456375),(1169,120410953048178),(1170,13825089600),(1172,986407080079573106),(1173,294663884419202946561789394975),(1174,120410080534685),(1176,12215058489),(1177,990912328639144095),(1180,1058470169864003759),(1181,15772434587),(1187,1058448728581857422),(1189,15705161839),(1191,129204361674911),(1194,8671010163818981802098),(1197,102260017848378),(1198,463901001410535438),(1203,103915594293390),(1204,96218677321870),(1209,396364601467789343),(1210,10604380193),(1211,544997684567400496),(1212,1058466873409724530),(1215,9664077871),(1217,102265050841121),(1218,972895730905194646),(1221,1040449725315760270),(1222,13960339611),(1224,124257364779122),(1225,66196436751851850104569870),(1227,118211594494102),(1229,12148154512),(1230,8375353294700285845542),(1231,8486430083057181360176),(1233,124257096343666),(1236,119859250684024),(1241,62129655578703),(1243,837756402579406875),(1244,927828388952268815),(1245,119311374598343),(1251,851247953900666912),(1253,4353683833214512390166),(1255,968374535332282392),(1256,15436013683),(1257,113257684557902),(1258,70728875710867016419557407),(1259,986406526565662834),(1262,14765744338),(1263,986391685037965471),(1264,128655343607866),(1265,129205234262175),(1266,932333094467453073),(1269,837756400364838942),(1271,7600409874877156548640),(1272,1040449725517127830),(1273,119857371365409),(1277,113259361976353),(1278,129207784661197),(1279,129207784562893),(1281,4746653365563557767140825700384815),(1283,67078129041455),(1284,292764215570325529),(1285,66526292607008),(1288,7600878256385832640544),(1290,103366643761295),(1291,1058473471284396146),(1294,292764215100571665),(1296,927827290380279867),(1299,842273197286178931),(1300,531473140380385302),(1302,123616834470152191827386402),(1304,128655411290235),(1305,113810125045910),(1310,50033282474013),(1312,67078129066031),(1314,119861331779699),(1320,391843957598109727),(1325,10537099379),(1331,968391028141899890),(1332,4169256924873861890073),(1333,508963388580814922),(1334,50032745603101),(1335,6174670880),(1336,128653464518689),(1337,1058466321506164850),(1340,8043618185731868467257),(1342,15839617250),(1343,4021854109070092787757),(1345,113261912137782),(1346,102265051283517),(1348,981851246267523162),(1349,117661770915872),(1351,118208171548817),(1355,120960976576587),(1356,85769423691809),(1358,127008761258150),(1361,544971293066715168),(1366,1058472368484507807),(1367,824258249557745814),(1368,96217939026070),(1370,47834125041696),(1371,8523364149784963571871),(1372,129207382007995),(1373,126454038265912),(1375,87971601793039),(1376,986391134678106271),(1377,1053955574985515066),(1378,544997684231462937),(1379,1062978719843836079),(1380,50033685176349),(1381,963836846080000032),(1382,129207314407581),(1386,8560329705972183711912),(1388,11677851755),(1390,837755300651688018),(1397,995409330659524750),(1398,932332544577454225),(1401,10470228001),(1408,7600896290027339202592),(1409,128656685785152),(1410,1058472920455176334),(1412,47834124779545),(1413,96768768688283),(1417,927843783725760544),(1418,14026506272),(1419,129206576603281),(1425,15436013632),(1429,117269494144196338226946082),(1431,129205167079583),(1432,62128313196576),(1436,102816485294234),(1437,819754099772031030),(1439,120409073991837),(1440,128655075172406),(1446,549504033107746863),(1450,124807925784691),(1451,1040428282691272873),(1464,103366643802266),(1465,549504033309073455),(1469,96218408771726),(1470,35737819283481),(1472,8523413693780991590574),(1473,1035946125889749142),(1481,1058472916629209118),(1485,4169256927623446388768),(1488,11031603344631304355874),(1494,129207784300717),(1504,101716571013289),(1506,13825605713),(1507,101717040857255),(1513,990912328102273183),(1516,819738700904136727),(1517,986391685037899935),(1532,129207382007965),(1533,508963937866612783),(1540,1058432781971808286),(1549,7600878300365559554063),(1550,112434565867713786131447860),(1554,508942495779250208),(1555,50583642505248),(1556,13960339627),(1557,4464621029225822289967),(1565,96218006151325),(1566,824246703410593945),(1567,7600743172037384085561),(1569,1058472370632253582),(1570,8634098664021563957402),(1571,111613048217770),(1572,1058449279075877039),(1576,4464503914743111925791),(1577,129207314825403),(1578,113261912113209),(1585,8523413693231168676009),(1586,121503618818080),(1587,127008761110703),(1594,102816485359770),(1599,8486430115490425069607),(1601,128658296397871),(1608,128655343706227),(1614,1035927977906790439),(1621,544992735355478071),(1622,355810761995763743),(1624,8080642294215360282803),(1625,481935193277063182),(1626,128656685785135),(1629,12282355879),(1642,2373324208112046637570627813646370),(1643,15705358447),(1646,819740898450939932),(1651,806210858115325990),(1655,4464621008333423632416),(1660,391843957598208031),(1661,531472590087725078),(1666,842269349196734606),(1672,549502383840256055),(1674,544971292731113504),(1677,66526628208672),(1681,13825335343),(1685,927820692370874383),(1686,4353823459647710224415),(1696,304567404733485990960005644319),(1698,35737886392351),(1702,544997683157917728),(1703,15772377245),(1706,4169459615996366561327),(1707,8117382631936224346265),(1709,69519949783159397037760543),(1719,128657491189872),(1721,927841584031473721),(1726,292766964349526048),(1727,4538308913684407386126),(1730,33853022344527157685223464),(1740,1053955574985613390),(1742,119858982215770),(1743,128655343706232),(1744,1053944577990287390),(1745,7600896314764337471503),(1746,128657491189880),(1747,1053944579600900150),(1751,981886983952359454),(1753,102266796171322),(1754,117661569572942),(1755,12550791325),(1758,10604445729),(1761,12214788208),(1763,981886985562972214),(1765,98967590600816),(1767,113259898937422),(1769,102264782659642),(1770,1035894442332856384),(1774,86871620321313),(1775,119861129699418),(1776,117658214129692),(1777,14362271856),(1780,128655343706224),(1782,1053968769125146726),(1789,126456320417850),(1793,79172824096784),(1797,7986897008),(1800,129207784521915),(1802,968390482211307670),(1804,102815075917981),(1815,129206576603295),(1821,118209782218911),(1825,837748703783444496),(1826,837753101829955608),(1829,981886983012835344),(1840,1058472370632253615),(1845,102262836715632),(1847,14362214489),(1848,102262836756595),(1852,15436021871),(1855,129204428857489),(1859,102264782405665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98c50b893b065d 0x1c625183db0ec2 0x1d3c24b8d4f1441 0x1de01d80030e12) (w 0x1fd4005841909a9 0x1d3c03b887918aa 0x3c251803b0ea6 0x3e00180190006)) (q (w 0x7a01dc4fd0e3d 0x1c7c396851d07ee 0x2ad4005401f801e 0x2494001807100ef) (w 0x1da038c01f001e 0x7c25180710fea 0x640078003124a 0xefc0e0400f8006))) (q (q (w 0x1c613c833e803f 0xc5fc84710689 0x3e00780ff068a 0x1e5a04cc3170e35) (w 0x2d204fcd1b0632 0xa6c38d40af88ee 0x3c60ff805881a7 0x1b343a9871b0f2e)) (q (w 0x6342818123801a 0x51e00784a90976 0x55e25684af1365 0x252c0078147015d) (w 0x67c1a240af801e 0x4c30680ff028f 0x2bc538879d0a46 0x172057c00f01fe)))) (q (q (q (w 0x49c057855b1606 0x1f0c06140af801e 0x59e0ce871682cb 0x2be0018019015d) (w 0x192409e80490055 0x2c07f88750082 0x11c43ff8b3100ba 0x1e5c09180d30d32)) (q (w 0xc25d87530cda 0x367c07f83fd015e 0xae0018019001e 0x2054020cc650ffd) (w 0x1d4c3cb82e70ea6 0x3fc1fe80af0006 0x64015800f1b3e 0x248c46e402b8006))) (q (q (w 0x264c01e8da3001a 0x2b0c38480ff0646 0x1c2438b83990c5a 0x12600180af001e) (w 0xeca069cd9900b9 0x11b41298469065a 0x5c2091c32313ba 0x106402e8d991662)) (q (w 0x5b4091800b0ae6 0x116407241239296 0x1dec34a89b713ba 0x1144c983990d96) (w 0x2e6c3a740e581fe 0x3964a580e51442 0x394191847113b9 0x15cc2a040e58646))))) (q (q (q (q (w 0x36646a08170827b 0x34072800b027a 0x2bc00780030246 0x12609280490056) (w 0xdfc109807f0209 0x1c2072c2ab0116 0x9e407240718122 0xfd2072c67f0aea)) (q (w 0x394005881500e2 0x12401580af0006 0xc00c800f1296 0xfb411f82248057) (w 0x264c191800a8093 0xc0578925156a 0x1c7c007872b0a4a 0xac0e580ff1372))) (q (q (w 0x4c114800a80e3 0x149409f873100e2 0x3c015872b0396 0x1952001c0030032) (w 0xac00188cb001e 0xae09f805c8007 0xa9c038c1f50539 0x262057c0c904f2)) (q (w 0x39609580031136 0x48e09580030371 0x1ed40958217015d 0x39e43ab828f018a) (w 0x2be00180e50246 0x2744072ce7100b9 0x1bac22180348247 0x26452d86830eae)))) (q (q (q (w 0x1c3c09187090732 0x124c00187170d7a 0xd3c00180af094e 0x1e8a01ac00313a2) (w 0x2bc01a80998032 0x335c05a40358006 0xc4e88035015f 0x48e4e8821c806b)) (q (w 0x25dc29f81c906c9 0x136c140828305c6 0xc1fb81b8827b 0x20b402e4171806a) (w 0x5c4001882c82ef 0xc2134035806a 0x5e6001875682e3 0x2aa0c4ca831415))) (q (q (w 0x2ae384839901fe 0x392a0c6c27f0015 0x340fa82091cfe 0x234c38680ab054e) (w 0x38c00340ab8e2e 0x1c6c35e86631ba6 0x234c2e38b16800f 0x11ec46881c681c7)) (q (w 0x15640248560832f 0x83c0718197077a 0x19446987cd00a2 0x1c0c680fd1c96) (w 0x1bac386871b0e1e 0x1263148c1c800f 0x110c38b80070155 0x5c401a8dfb0eae)))))) (q (q (q (q (q (w 0xc0e240078006 0x19610f8aae80a3 0xf4c15a8cd50ad5 0x2a242ca8aa30b22) (w 0x1b144d485b9054e 0x371c53c85a30eca 0x14400184ab0eae 0x412003c035000e)) (q (w 0x2ae2dc82cf0526 0x2e0a071c35105f5 0x11644bc41718646 0x38c107418d8902) (w 0x65e0c6879681c7 0x1fc055818d0e2d 0x19fc13c837902e2 0xe641be4171832e))) (q (q (w 0x18941e6809f19f6 0x1e5c38183091a5a 0x10dc00187830f1a 0x5e402885b9000e) (w 0x100412b409f86f2 0x2404f81978832 0xc1bc81710016 0xd4003817900a2)) (q (w 0x643a9409f89da 0x265c071866882e3 0x2ac03f80811252 0x19fc30582790e12) (w 0x2405540e38646 0xd4378870918aa 0x5c4071800b0032 0x1c0bc8051013e)))) (q (q (q (w 0x9e43cc4009806a 0x22c6d387f50426 0x5e400484a51b3e 0xd4001800700a2) (w 0x1c001889a800f 0x28b429880488013 0x17043b986c70f12 0xd3418788b08093)) (q (w 0x3612028c38d071e 0x11743298425143a 0x2c5423d849508b6 0x146c02b80510726) (w 0x1ed43d182a70092 0x1c2024c27919ae 0x1242b082a70426 0xadc13c87b50b76))) (q (q (w 0x9e406482cf056a 0x12240794049851e 0x3fc024800b035e 0xd473c85c10b76) (w 0x240038003051e 0xc0038757018a 0xc04c80068013 0x26140e340078012)) (q (w 0x18540bb4009841e 0x12600180071646 0x249405d818d0015 0x1cc401a871f0e5a) (w 0x12400c80070092 0xd402f802a806b 0x1e00180071646 0x11fc001801302e9))))) (q (q (q (q (w 0x1a015c00701fe 0x10043944035824a 0x4042cb40498e3e 0xc1c39689250092) (w 0xd439880030e3e 0x6400380130016 0xc01a882d0056 0xae10382a6800f)) (q (w 0xaa01ac95b0e11 0x10e4250402b84ea 0xeec2114049897e 0x1c22028c40b081a) (w 0x83c02840578236 0x17e48984b880a3 0x1c63cb851d0ea5 0x2b204ccad90045))) (q (q (w 0x564004409f8a3e 0x260e3830f041e 0x172055c9ff0b9a 0x15e403e40ad851e) (w 0x55c1be407d8112 0x104c1cc84810612 0x24ec4794089882e 0x3266e98b12818b)) (q (w 0x2260c680890015 0x1ef2071c4410621 0x3ce43a84110866 0x1efa080c2250781) (w 0x6d4006411b913a 0x5c60d9800c82b3 0x320bbc1ed0019 0x7cc006417983e2)))) (q (q (q (w 0x6be0d8800c833b 0x1ed20b6c16d0019 0x14c00641b183b2 0x5a60b4800c80a7) (w 0x320d9c20d0019 0x76448041b58416 0x7164b3800c8377 0x320e4c94f0019)) (q (w 0x76456a41cf92d2 0x79e462800c83c3 0x320f5c2db0019 0x7645c041ed9156) (w 0x7c65ab800c83df 0x320f9cb0b0019 0x188400641f79782 0x8065b8800c83f7))) (q (q (w 0x32101c8dd0019 0x1444006420598ce 0x82e682800c840f 0x32106c8bd0019) (w 0x39fc006420f9cc2 0x89e45f800c843f 0x32114c50f0019 0x2eb400642339272)) (q (w 0x8ee201800c8473 0x3211fc8510019 0x3124006424d958e 0x95e404800c84a7) (w 0x3212fc9470019 0xd5400642638dae 0x9a62f2800c84cf 0x32135c30b0019))))))) (q (q (q (q (q (q (w 0x7643d6426d8b52 0x9f661d800c84e7 0x3213fc2f50019 0x8f4006417382e6) (w 0x4c6098800c847b 0x32039c0730019 0x7a400642839b6e 0xa1665d800c83d3)) (q (w 0x32145c49f0019 0x211c006417f82fe 0xa6e556800c851f 0x3214ec8070019) (w 0x2ac400641cd839a 0xabe5bd800c8557 0x181a15acab70019 0x13dc00642b783b2))) (q (q (w 0x4e609c800c8577 0x32166c1d90a6d 0xa340064295852a 0xb560ec838a851b) (w 0x262116c22d0019 0x237c006409983b2 0xafe15f800c83b3 0x3216dc3530019)) (q (w 0x24c00640498092 0x24e009800a801b 0x86216fc0551885 0x6aa10cc07f02ba) (w 0x32ac00541ab8a36 0xae4238867c85c3 0x24c3538aa312f2 0x135c6d7883b0832)))) (q (q (q (w 0x1a7c3e786b30356 0x105435086af0d6e 0xa6a0d5c24f000e 0x1f3c127805d0362) (w 0xb8e00c812b0356 0x77a172c1371111 0x8a2173c7a30f9e 0x3914721813b01b2)) (q (w 0x260c5628c2501fa 0x1c5c26b812b14b6 0xb9c13c87cf0e26 0x1e8c0d587cf069e) (w 0xb8c3d180e505c6 0x95c32040e58f9e 0x6ac127829a8453 0x110c612870485c7))) (q (q (w 0x32ac04942e7849e 0x1c1426d82e305ce 0xb9e38987170e36 0x20b402e80190c29) (w 0x6c422742e98f9e 0x33bc00c856a85d7 0xbae17182e905d6 0xd5c496883d046d)) (q (w 0xbc441e84aa85e3 0xd5c49642f184f2 0x10fc178856b1532 0xbac04987cf0832) (w 0xbae17481ab05c6 0x24b434c82b91af9 0x7fc02e89a906ae 0x4c16f42f18f2e))))) (q (q (q (q (w 0xbac73c82e305e2 0x6ac3e782e705d2 0x18540c68aca85cf 0x1cb4492871f00ba) (w 0xb8a0c6c7a30f9e 0x1ff455142e9984a 0x1c5c2b5885d08e2 0x111c13c81ab05d2)) (q (w 0xb8c17380e5031a 0xc1c263418d849e 0x281a174c7290e5a 0x12aa175c7a30f9e) (w 0x15aa11bc237159a 0x8dc31c8a99159a 0x24c17481ab05d6 0xb9c171818d0026))) (q (q (w 0x2260448b30831b 0x93c22389a90b46 0x1d4c38d87a309da 0x26a211bc7970f1a) (w 0x8dc218805d159a 0xb9c3d182e3031a 0x39607281ab0f9e 0x12d2004ca670011)) (q (w 0x30942b540d981b2 0x46e08d8788831b 0x4d432080cb0271 0x4aa09ac7051306) (w 0x1a7c0b3805501b2 0x75a06cc00f0e0a 0xa3a0b3c6b70832 0xdc58441ab862a)))) (q (q (q (w 0xee4172866517b2 0x1cc43918419184e 0x1dc201bc055049e 0x28415541a5834a) (w 0x8de12781d785ca 0x1f7c51e84890d31 0x2c2ce81a5076a 0x59c01b8237034b)) (q (w 0x3642ce80190016 0x93c072800f0882 0x8a201bc0e50356 0xfc064825d07d6) (w 0xd438b87050e36 0x87c721403f80ae 0xfc15381f50412 0x1c1422187170d3e))) (q (q (w 0x3c071403f801e 0x1c8a02bc59d01ca 0x326396871f03c6 0xfc02b828d00cd) (w 0x3c2208037049e 0x14743e3406781ca 0x2f140bf84951b9e 0x31c05940d981ce)) (q (w 0x324033831f01b2 0xdc01f8057051a 0x93c072800f0882 0x1cb46a6871e806f) (w 0x17202bc731007f 0x27ac01b84410152 0x722033c0e5001e 0x8fc0168159047a)))))) (q (q (q (q (q (w 0x4d408f83588153 0xdc08a80670152 0x1acc4f58a40806f 0x33bc38b40678882) (w 0xdc054c71b0e0a 0x1674520872c818f 0x39400780370882 0x139c68840c9818e)) (q (w 0xdc13c859d054e 0x1e5a06cc0c9018e 0x32406c80e396e6 0xdc072800f0882) (w 0x67a063c0c70b3a 0x110438b89830a3e 0x31c01b80e5001e 0x324053834e8193))) (q (q (w 0x3c01b80670882 0xd9a01bc0c701ca 0x25c0e08931080e 0x128c12783db00fe) (w 0x39400780371726 0x83409d80a080cf 0x5bc49d80c50422 0x8e4145816902b6)) (q (w 0x2df439840a18946 0x81c033867b03ea 0x2e4c05083db012e 0x93c07284a3001e) (w 0x2860548067806e 0x2a6251827307b5 0x15c251849308cd 0x19c054800b0882)))) (q (q (q (w 0x93c0728037001e 0x28a4181869a818b 0x17d414982ce818f 0x71c54e815d00ba) (w 0x128c220801f13fa 0x93c0728037001e 0x7e06282790142 0x9e400f818d00b9)) (q (w 0x3c0338441018a 0x13ac16a401f81ca 0xf0c11282f902a2 0x348c24981c10c6a) (w 0x19a050c0a90946 0x3152054c731016e 0x281c4d4859b00b2 0x1b343cb81ff0152))) (q (q (w 0x12ec00f871b0e62 0x19c050800f0882 0x7e12780e5006e 0x166c492849110b9) (w 0xdc072800f1726 0x2a600f80930832 0x66450b818b03c1 0x2a423340c58946)) (q (w 0x28400784410e62 0xdc12780e500ce 0x2f41228bc68143 0x3c220815d07b2) (w 0x19c062801f022a 0x2a612780e5006e 0x54453e82970201 0xdc25180a911aa))))) (q (q (q (q (w 0x2bca054c24f01ca 0x2a405ec4730ea2 0x17c0078b9304f2 0x93c072801f0026) (w 0xf0a064c0a1006e 0x2fc03c81c1159a 0x4cc0e880a904de 0x17c05080c90862)) (q (w 0x4c08a800f1726 0xdc03380c5003e 0x14ea007c24f01ca 0x32440be401f8a16) (w 0x15ec10e4037801e 0x1b9a02fc00f1922 0x19e0078c910af6 0x278400c81d70349))) (q (q (w 0x12a43e1800311b2 0x93c02f800f1296 0x2362001c03700ce 0x864157405f800e) (w 0x17c02a823f0222 0xdc4a589e1042e 0x3c00181150126 0x1cb428c872a8007)) (q (w 0x3dc1f083c4806f 0x17202fc4710f72 0x324400180678376 0xa62001c00f0af6) (w 0x1fd41704079801e 0xc6f684a509b6 0x1fec6cf87170e0a 0x286127800f0e2a)))) (q (q (q (w 0xc1bf807f06bd 0x2c02001c00f1b3e 0x284001870b0032 0x93c03c87fb0886) (w 0x36cc38b800f0e2a 0x200c2194003849e 0x33c6ab822480f3 0x93c143808b08e2)) (q (w 0x260c02e8115001e 0x3c4f082351d0e 0xe00180930b02 0x335c050c00706d5) (w 0x33c09c40a9801e 0x194416782b90212 0x9e40118c2501fa 0x37a42d088d31b42))) (q (q (w 0x2a405fc13f1b3e 0x2a60038003001e 0x1c220800f00c1 0x110400786e680c3) (w 0x10a423c40c5800e 0x2cc0bf80e70c6e 0x9e468a86330412 0x2cc47b87928167)) (q (w 0x252c05c88048167 0xc00780c50166 0x18405480070882 0x1c220800f00ce) (w 0x21dc03188fe80c3 0xc5421982b503d6 0x2a1455140b380aa 0x2844a580b303ae)))))))) (q (q (q (q (q (q (q (w 0x1e5c396800f049e 0x18403380070d66 0x2a40038441001e 0x1c220851680c3) (w 0x8e00780610046 0x2a64359806704f9 0x18408a80230e5a 0x2fc0038441001e)) (q (w 0xe001800f000e 0x1d5c34e400f815a 0x8c2011c0070006 0x18600180230eae) (w 0xc40b8da7001d 0x8ac34e400f8eae 0x28603080070006 0x63a054c0030461))) (q (q (w 0x28402a80a904c6 0x2d0418640a180c2 0x28464884a9004e 0x2e4a050c0610006) (w 0x7a2056c14d0462 0x282c07587ef04de 0x1a8416d800b112a 0x1a743598da10d6e)) (q (w 0x1c03080a1015a 0x2a605480a18006 0x241c03d82ed01f5 0x18c0a18aeb1336) (w 0x84614823f03ea 0xabc0ec8179012a 0x5b40e5818f0406 0x18405080550152)))) (q (q (q (w 0x84009820e8043 0x341a2400f801e 0x4b4009811512ea 0xabc11f400d8006) (w 0x3c0b6800d00a6 0xc0108115025a 0x30245b986b2801b 0xc006869d0162)) (q (w 0x3e00386b70d42 0x225418a81a90d65 0x1a7405886b700ba 0x3400786b10a4a) (w 0x1c350800300c2 0x2254520800c801f 0x1a74058800f0026 0x1c35980070006))) (q (q (w 0x1bb445d8b72801f 0x166c0b140218006 0x3428f80030042 0x1f415b88148043) (w 0x3400186ff0042 0x262c545402180c2 0x1841ad8e2f00aa 0x24ec5194055801e)) (q (w 0x128c2a8855701be 0x18e007806109da 0x3402a80e30e61 0xaf2010c0210162) (w 0x18345828433009e 0x18c0108e0b0ade 0x3a010c00f00c2 0x6a027c0030462))))) (q (q (q (q (w 0x19c006401b8196 0x3602780b10042 0x2b72010c09b0669 0x12ec1f880f30036) (w 0x2c2b980191bbe 0x3c0278021001a 0x1ebc324405580c2 0x2b246f080cb15da)) (q (w 0x1e5c00c8ddf00aa 0x8400585730e62 0x34030800f009e 0x864818af2801b) (w 0x1214579809513c9 0x4b408a8889022a 0x36001800f001a 0x27c2007c06d0e51))) (q (q (w 0x4431d404f8136 0x2cc41cc83eb0eae 0x1a8435286b3112e 0xc00386b70d3a) (w 0x1c34e4011801a 0x1c35040558006 0x18e15286b680c3 0x1acc036c6a50732)) (q (w 0x4403dc061000e 0x9c3ab4011801a 0x18c02a80110952 0x1c35286b30732) (w 0x18ea013c00d00c2 0x3f44e780650092 0x1a842c48429060a 0x1adc505800b00ba)))) (q (q (q (w 0x1a943598da10732 0x1acc598800d1296 0x4401380550d4a 0x3403d8007001a) (w 0x178c0e5800e8023 0xc39686ed07ee 0x18fc12b8660801f 0xfd41b081210852)) (q (w 0xc37f83f30e06 0x3e0078011001a 0x1d5c04d816d10dd 0x12a408c8756804f) (w 0xa140e44049801a 0x4400780270092 0xc1188010801f 0x3c69181de804f))) (q (q (w 0x3c5b98049801a 0x2cc42c68bfa80ab 0x167432e8035184a 0x1240ff80551ce2) (w 0x3c201ac00d001e 0x156c2bb871b0d9a 0x3c01a89d30ade 0x340344035801a)) (q (w 0x1561f3882e8093 0x39ac030ce0b00b9 0x340078d23006a 0x1bb40e58756801f) (w 0x14c0c740358006 0x9c031c09b0eae 0x1d5c01340658022 0x13045988c3e80d3)))))) (q (q (q (q (q (w 0x126c04a8871054e 0x2c01a8053031e 0x9c008816d00ca 0x111a013c00d00d2) (w 0x1d5c001867f1b8e 0x20a01ac027001e 0x3400180659506 0x16a01ac757006a)) (q (w 0x19943918e3b026e 0x1cac20884291252 0x1cc4598809b07b6 0xc382871f0dda) (w 0x1f14381405b801a 0x3469180031506 0x2f1416e804880f7 0x3469187530f8a))) (q (q (w 0x9c02d807b03fe 0x12601a800f0022 0x1c6c02cc6cd00b1 0x7fc02483990f8a) (w 0x348c007801100b6 0xd425d800d004e 0x16e04d89d68093 0x34492804900ed)) (q (w 0x1bc44438b3080ef 0x124006800300f7 0x20e00680d280fb 0x20c006808f12a9) (w 0x34691800f1b6a 0x20c1cc862c8107 0xd4024807700fa 0x282c02c408f804e)))) (q (q (q (w 0x2c25d839903fe 0x12403b807d0106 0x9e0478027006a 0x17201ac14d0ead) (w 0xd44a580499bd2 0x3c00680631bc6 0x4400180270dfe 0x25fc0748834806b)) (q (w 0xd1c536869505ba 0x16c1ed876d0f1e 0x1c5c00186ff0136 0x29f202cc00d0e9e) (w 0x268c6e5805b8a2a 0x1bfc00684a318c6 0x3469180490006 0xd403480591bc6))) (q (q (w 0x3e0138011001e 0x3444b81471725 0x368425e4011801e 0x3400388970d6e) (w 0x2254008800f0126 0x8c003800f0026 0x11c0738020800f 0x3c0968007022a)) (q (w 0x6c239400d8006 0xc007812d090a 0xc72001c00d000e 0xa4400140078136) (w 0x37544d9871e801b 0x142c1ab872d0e62 0x5c4253824d0a12 0x52c3e8400f8006))))) (q (q (q (q (w 0x41c30184db033a 0x169439687310e52 0x205c0b884ed086e 0x3c0c0800d0006) (w 0x1824215400f8eae 0x14f419081830b1a 0x2940ab846508c6 0x26cc3d08b310902)) (q (w 0x31544988cdd0732 0xd5c00180f508c2 0x93428585090682 0x5c42538b3f068a) (w 0x3152008c003001e 0x3d423080190112 0x13b421b8b3f068a 0x3d200dc00302e2))) (q (q (w 0xd1437d878d04f2 0x3c0b88b3f0036 0xa007c0030022 0x118407a401187d2) (w 0x129c15d401b8006 0x9b411185aa8043 0x5c4007802111b6 0x654008400f8006)) (q (w 0xde41ab8153094e 0x1e8c00740218006 0x17dc057800f8042 0x8e11080028043) (w 0xa013c2c30005 0x3740014035836e 0x16606a80028093 0xa031c0db0005)))) (q (q (q (w 0x344001406981ae 0x1f6066800280ef 0xa041c2a90005 0xb240014089855a) (w 0x2861588002811f 0xa052c00d0345 0x6bc00140a98446 0x2be1638002815b)) (q (w 0xa059c2c50005 0x2ae400140b98ada 0x3162258002817f 0xa064c1e70005) (w 0x2f6c00140cb83da 0x33e0fd8002819b 0xa035c06b0005 0x80400140d1967e))) (q (q (w 0x356629800281a7 0xa06bc8cd0005 0x239400140d9988e 0x37600683c881b7) (w 0xa06fcc750005 0x82c00140e39322 0x3a63d3800281cb 0xa075c2270005)) (q (w 0x11d400140f18a6a 0x3de708800281e7 0xa07dc2330005 0x24cc00140fd965e) (w 0x41e11d80028203 0xa084cbd30005 0x20440014111880a 0x47e12980028233))))))) (q (q (q (q (q (q (w 0xa037c06f0005 0x169c00140f581ea 0x4ce4f180028243 0xa09ac1950005) (w 0x97c001413986de 0x50e1fc8002827f 0xa0a3ca270005 0x277c001414d8ede)) (q (w 0x54e277800282a3 0xa0abc2670005 0x285400141639462 0x5c619c800282df) (w 0xa0bcca730005 0x1f24001417f8c62 0x6360d680028307 0xa0c7c27f0005))) (q (q (w 0x2ce4001417382e6 0x4c60988002832b 0xa039c0730005 0x2b0400141999c32) (w 0x53e0a78002833f 0x19c20d1c2830005 0xa74001400d801a 0x6a60e68002834b)) (q (w 0xa0d5c88b0005 0x45c00141ad8796 0x6be4508002822f 0xa0dbc8b30005) (w 0x44c00140f981f2 0x70614a80028227 0x56a001c22d0005 0x1ae03581c9839e)))) (q (q (q (w 0x4720e5c8170439 0x1043a5875318aa 0x129408988c90abe 0x840078cd704f6) (w 0x16cc06940418032 0xc8c464804913ba 0x860078021094a 0xc245358a971a59)) (q (w 0xc640cb84590f1a 0x24467c846118aa 0x1adc20a8538823b 0x19408e86b30d5e) (w 0x2c04582130b72 0x6400780410042 0x2b406883448043 0x2a404540218042))) (q (q (w 0x3460918041824e 0x344054876102e9 0x8402084a519ae 0xd8c0e5400f801e) (w 0x602010c00f02b2 0x322068c0110f46 0x3e408ec5af0052 0xf8c551890481f3)) (q (w 0x6e00d872c8247 0x1e8c0c080f90245 0xd1415981730022 0x84044800f011e) (w 0x205c00784dc8043 0xe1a07cc0110f46 0x23c55181238772 0xb406441738566))))) (q (q (q (q (w 0x47c0fa899f0a16 0x8c04140c982e6 0x1bc15f81391676 0xf60ac803d0eee) (w 0xf41c0843d0901 0x32454186f50de2 0x47a01ec93b0f46 0x2a8c15382b303ea)) (q (w 0xf434e84150d42 0x116c215403d8036 0x29bc24a80910652 0xda4109825b098a) (w 0x4e40fa8a090106 0x1bc09f839902ba 0x1cc43a98771019e 0x1adc098878d0e06))) (q (q (w 0x205c00d803d0f06 0x24ec24c81590f46 0x44010800f01a2 0x205c00783a701f2) (w 0x55a007c0110f46 0x25d420c83090c4a 0x24c1fe87c10f3a 0x3e008800f025a)) (q (w 0x3a008c0770689 0x12c072400f8eae 0x8620c80028037 0x1fc1598aa302c1) (w 0x194075800301a6 0x18c0108019101e 0xe00781a50016 0xc08a8053021d)))) (q (q (q (w 0x3d2001c00f00c6 0xa6c007402184f2 0x1a44e380d2807b 0x24141f18da504f2) (w 0x3c01e800301a2 0x14c0a7810e8007 0x1d5c0078003022a 0x3e00e8af28007)) (q (w 0x37a00ec19500d5 0x62c0bb403d8046 0x2b405040538322 0x1be40a854080d7) (w 0x1de05680af0111 0x345443c89d51b39 0xd8c08181c300ba 0x4c404482b30346))) (q (q (w 0x9a40e081b303ea 0x7c40148c4502d2 0x56c1358117003a 0x32c035802300ee) (w 0x28a00ec0ad0006 0x6cc14f8ddd1376 0x7c40fb805304d2 0xd14059815b02d2)) (q (w 0x22400e81150026 0x1ac05680cb0046 0x1fc4e5401d8006 0x42c2448e6e8053) (w 0x11dc165805d006e 0x2c17781670016 0x940e4403788ee 0x2b400e8153004e)))))) (q (q (q (q (q (w 0x9a45aa839080a7 0x14c07d816f01b2 0x12400e4053815a 0x1c4010889880d7) (w 0x4ac23b805d07e6 0xda010c05300d6 0x8425487c3024e 0x8409385410006)) (q (w 0x4400e402188ee 0x9c04140218042 0x12c0e480238046 0x2ec005401b8036) (w 0x944c6898b0726 0x6c0c38073005a 0x740018021015a 0x7405681f28037))) (q (q (w 0x6d4011815a804f 0x8405680270366 0xc4c21784088047 0x15640d081c7013a) (w 0x141bb85b70aa6 0x45c1b1806f0756 0x36404181d503a6 0x6740b4815b038a)) (q (w 0x8c01280271336 0x7400180490036 0x7400880ad0042 0x56408e8088800b) (w 0x5b410284a9019e 0x33c0128003000a 0x14102816d0952 0x2b40c740118006)))) (q (q (q (w 0x1410280110152 0x4608380058006 0x440aa81a90079 0x1403480050006) (w 0xc1c1c286a08007 0x17dc21f40058016 0xd40ed40118006 0x2904026401b8006)) (q (w 0x6e00d8146803b 0x860de8ba101b9 0x360df8ba10019 0x8e10a827104a9) (w 0x962012c08f00bd 0x8c68a8b2b010e 0x26e462a87470d82 0x15943504023808a))) (q (q (w 0xb603a83fe804f 0x6c00880490255 0x1d7401080ec8023 0x6e13881ff0056) (w 0x1d4c01181dd1a29 0x86022857b0e3e 0x15ec09380670005 0x11dc27d80028047)) (q (w 0x8e01186fd024e 0x141a015c0e10005 0xa01bc35d006a 0x11b4074403d86da) (w 0x3094095867700a2 0x126001807f0102 0x69c2c983290b15 0x272c0ff8543042a))))) (q (q (q (q (w 0x12ec024814911de 0xc05b80030af6 0x6f4006853a8093 0x1b343c1881f108a) (w 0x9e413a827103fe 0x13b425d804908c2 0x15ec01e80031a46 0x3600880230056)) (q (w 0x164c2c8841d0b15 0x30942a182150f2e 0x1262bd8cf911de 0x3b440f81bd0061) (w 0x35cc230827903fe 0x2c04881490092 0x4425d803d001a 0xc691802b0af6))) (q (q (w 0x4ac63280be801b 0x1c7c0018d2302fa 0x84011800d0e5a 0x4aa006c0030056) (w 0x15ec02e80118032 0x34001872d0a3e 0x74008800c8043 0xac006857b0006)) (q (w 0x17ac052400d8042 0x5ec14081bd0baa 0x32b44778845103e 0x13b437f81ff0a56) (w 0x1c0c37686f70d76 0xc60d80030de2 0x7600680230d3a 0x11dc00180111481)))) (q (q (q (w 0x3600686ff003a 0x4605f85ad006d 0x1a6400ec08f0189 0xdb42b7877110a6) (w 0x2dca010c12b0732 0x8438f802393a6 0x184008812b0006 0x4409580031a46)) (q (w 0x1a8403680028043 0x122a010c0210d66 0xc6093871f0ab6 0x14340c283290281) (w 0x29bc6aa8bfb07a2 0x1e0c1cc8c25092a 0x49c02e856f0f26 0x348c01184bb03fe))) (q (q (w 0x348c01881b9024e 0x18401081270006 0x8409380031a46 0x348c28186b68047) (w 0x8600180230042 0x380a011c00d0b0e 0x10cc20887af0096 0x8c705860d160a)) (q (w 0x12a40b240238042 0x3401080b10046 0xc61ad80f68047 0x8405880230371) (w 0x213c1d7400d801a 0x10cc01a804b0492 0x6ec0108b05062a 0x8e00680030362))))))))) (q (q (q (q (q (q (q (w 0x39bc613801d0fe5 0x8c00c801d8eda 0x3428f80210376 0x164012400d8006) (w 0x340098115068a 0xc52081fc8043 0x4ac00680930af2 0x11c424400d8042)) (q (w 0x1372010c91d0276 0x48c396402380c6 0x8e2bc8022804b 0x24a01bc1ad0e59) (w 0x48405a40238046 0x17c201ec477001a 0x943988b3101e6 0x123a012c71f0e5a))) (q (q (w 0x3094166404783fe 0xf403182d28093 0x44093403d801a 0x274c1cc80548023) (w 0x34061809b00ba 0x18401e8011009b 0x13401e40118022 0x4ac03080110256)) (q (w 0x291421940118022 0x1744e8860d009e 0x3400880b10032 0x460068069007a) (w 0x72026c1210019 0x13400680190482 0x147c69181bb00d2 0x4600680030022)))) (q (q (q (w 0x3e08a8c3d001d 0x440068023007a 0x360068011014e 0x4663f80150cd1) (w 0x6aa00ac3090059 0x106c330401d822a 0x1a6a011c9cb0eb6 0x3400184a30626)) (q (w 0xf604e83da805b 0x44c01e8c251575 0xc6de8931001a 0xc25180c6807b) (w 0x13640a800b001a 0x1acc37f891514a1 0x36f44988abb184a 0x2c24e8875009a))) (q (q (w 0x314201ec003007a 0x1363cb86ff122a 0x1d5c027c00d02e1 0x158a01ec03d00a3) (w 0x86a029c665124a 0x66c0de822f003e 0x32b440f8845028a 0x7fc25d800d008a)) (q (w 0x9dc378401f8006 0xd7c01d40558cd2 0x3400186ed0e62 0x1e5c1af86fe8077) (w 0xc24588ef03fe 0xec508805f801a 0xee0068b930006 0xc13b80150ce5))))) (q (q (q (q (w 0x198420d86fa802b 0x56001848b002a 0x412030cc250225 0x122c04582131262) (w 0x1e6c39140678006 0x125465983030822 0x232c033406b8542 0x1bb43508081007a)) (q (w 0x2a036c6650e3e 0x1ac001405380a6 0xa433f406b801a 0x22c1b1837f0426) (w 0xc65a893100ba 0x24c402f4029801a 0x1bc02a89ee80df 0xc01e8029093a))) (q (q (w 0x233a014c06d1b7a 0x24ac037c7031506 0x177c00681130006 0x205400680030226) (w 0xa60368dbd0052 0x1fc70a8323074d 0x12942e68cb500ce 0xc006803d0052)) (q (w 0x19c33f83a680cf 0xc01e8cb5001a 0x31fc02a83b680cf 0xc03386690de2) (w 0xa440b802900da 0x4109802280ab 0x2c001848b002a 0x1bc200ac6f3093a)))) (q (q (q (w 0x127437980150022 0xf4001802900aa 0x3094359401180da 0x196c34e8277002b) (w 0xc6de806d0022 0x4402085408023 0x24940354023807a 0x3409a8003008a)) (q (w 0xf439580530053 0x36a029cdbd0022 0x30940f2826f02ba 0x156006800303fe) (w 0x19e6f1800d0225 0x32d4022805300aa 0x4409a8003007a 0xf60118dbd001a))) (q (q (w 0x2a4001885f0029 0x1a846de800d0022 0x8c01e8895007a 0xc02280548023) (w 0x44a00ac00d026a 0x10a4009871f1662 0x8e00686650e62 0x8c00580bd00ad)) (q (w 0x34ac4ae40238022 0x1164084403d92fe 0x2a407e801080a7 0x1c8202ac00d0046) (w 0x154020818d097a 0xc47480110e62 0xc8c06a40238046 0x34009806080ab)))))) (q (q (q (q (q (w 0x15e49880030046 0x19dc44e81930f2d 0x11140018c250dfe 0x2c4988023009e) (w 0x18c3aa406b80ae 0x21d4612878b0a02 0x15c0058815017a 0xc691806b1262)) (q (w 0x33202bc0230022 0x16cc080406b9246 0xd8c65888c900d6 0xa035c08b02c6) (w 0x19da030c00d00c2 0x29a41ba406d984a 0x30946f140719ade 0x5ac06d826f00ba))) (q (q (w 0x3409a852b0222 0x35c25280410006 0x2e401781090b66 0x67c0a8800f000e) (w 0x2a4011801100c6 0x15a003c00d00ae 0x60c008402f80a2 0x91a039c00d00ae)) (q (w 0x5ac09c4075984a 0x1d413780db01e2 0xbc039817f094a 0x8c0088003029a) (w 0x1c00680570152 0x2bcc03e800e800f 0x1e02b8011000e 0xadc332862b0e51)))) (q (q (q (w 0xc0068379026a 0xc0898047000e 0x340038379026a 0x342518030801f) (w 0x1ca412587308023 0x3094011c6650dda 0x1aca017c00b1262 0x2c011802f009a)) (q (w 0xde409a8003001e 0x3e0038011001a 0x232c02e801906c5 0x6ec6128379026a) (w 0x4d449880030226 0x3c006800706f2 0x1bb401c87308047 0xbe1bc81350cca))) (q (q (w 0x6ec5a6855d0001 0x30400140018006 0x1274005802f0002 0x24c400780030376) (w 0xde409a8023102a 0x66de800d000e 0x1e403482ff1159 0xde409a800303de)) (q (w 0x1c008800d0002 0x2c5ec8038801f 0x3fc2208011001e 0xde409a80010462) (w 0x1cc4332800d000e 0x309401c8796801f 0x1840058003010a 0x3fc2208011001e))))) (q (q (q (q (w 0x4d400082311262 0x1b4006800706f2 0xde409a89310006 0x6ec0078007001a) (w 0x3e00380030022 0xde409a8931113d 0x1ca43988665001a 0x5a011c007001e)) (q (w 0x24c40018055184a 0x8c0068379026a 0x92c3cb4017800e 0x8c4988c250f12) (w 0x5c0058003001e 0x340038379026a 0x4d4498800300da 0x8c006800706f2))) (q (q (w 0x3c49880030092 0x340038379026a 0x4d400082310046 0x5e006800706f2) (w 0xc024801900e1 0xde409a800f1262 0x5c011800d000e 0xde409a8230801f)) (q (w 0x1c000800f001a 0x60038001003a 0x205c0018c9d04b5 0x3e109825a800f) (w 0x17e200bc1b10235 0x294447d814b04e2 0x1b2c48a877b002e 0x5e359872d0bde)))) (q (q (q (w 0x1c7c00283b10485 0x5a002c0031372 0x5e00181b1001a 0x356a011c00d00a9) (w 0x7fc6a28c5504f2 0x5c00181b1000a 0x121a002c00b102e 0x1bc437d8c1b1506)) (q (w 0x5c00280e0802f 0xc02780230016 0x340bc801909da 0x8e1cc8d7e800b) (w 0x23ba017cb4d0005 0x122a018c8fb04a2 0x26e438f80030046 0x440068b930006))) (q (q (w 0xe6002872d0e46 0xb40e380351061 0xb600684a30b9a 0xec62a8279003d) (w 0x348c0068b930122 0xb400580030022 0xb4008803900f6 0x1184048803a803f)) (q (w 0xb4005801f0dfe 0x7e0068b930022 0x7e00f802d1029 0x8e4dc80230e3d) (w 0x4011899d0155 0x1ca40af805d09b6 0x8e00181b1001a 0x10644b9843b1a35))))))) (q (q (q (q (q (q (w 0x1c8c02e80230016 0x6c400286ed0e62 0x8e00f88170006 0x1b3464e801b1a89) (w 0x33bc00181ff0f06 0x8c00f81b109da 0x4f4422401b8006 0xc27681ff11de)) (q (w 0x1bec38186f70d76 0xc0d880230036 0x6e0018027003e 0x39bc3b682890015) (w 0x6c00686b30226 0xd12002c051000a 0x174a00dc0051a9e 0xbcc18184b709d2))) (q (q (w 0x228c00d89f3013e 0x16c071879d03fa 0x4c00184a30022 0x140498091001a) (w 0x14a4006808c8023 0x1604001815f0b2a 0x7e453f89768037 0xc20c84db0036)) (q (w 0x1afc39280110f82 0x7f41fe809309da 0x140968125000a 0x2e4c31c86ae8023) (w 0xff40fe80110d42 0x14049812d001a 0x3401a81ae8023 0x1600283450022)))) (q (q (q (w 0x14ea008c2610005 0x207c13881bd09e6 0x6e0ff8cf9108a 0x4400fc0190e3d) (w 0x7a011c00d0646 0x8c00584191662 0x1cb439880030376 0xa9c00c8c548047)) (q (w 0x44c19181ff0022 0x6a013c00d0006 0x9e462a86cd008a 0x84c0ff82a7123e) (w 0x118402f401b8116 0x6ec25d801b0e9e 0x6404885b90006 0xc0dd80270016))) (q (q (w 0x24ac43c401b8046 0x6c0178dc30032 0x6e00181bb0046 0x1400181bb1159) (w 0x21e409780308047 0x20546e1892b03fe 0x6c01186a9005e 0x1400181bb0002)) (q (w 0x2c00c81888037 0x6c381800d0cfe 0x402581288047 0x9c40a8a40804f) (w 0x1f1454183a30c7e 0x1c0c37f802307c6 0xc0dd801b0dda 0x44396401b800a))))) (q (q (q (q (w 0x7e00f800d0646 0x44c001801104c9 0x320c006801f0646 0x6400d80050006) (w 0x57c007808a8023 0x24400187290dce 0x31fc2fa8752801f 0x84c0488006803f)) (q (w 0x22c10987bb0116 0x205c0018c8300ba 0x14008800b001e 0x2a003c01b102e) (w 0xc003867f002e 0x1e00c800d0036 0x140018c83074d 0xac003801b102e))) (q (q (w 0x15cc0148720800f 0x281c1bc87310e56 0xc00681350a56 0x54033400f8082) (w 0x4d42958a07001e 0x1c0208003001a 0x22043e2400f800a 0xde429586b70d66)) (q (w 0x1a84001800d026a 0xf52003c007001e 0x27cc02c84710066 0x29c41a2859f011e) (w 0x281c0038975000a 0x160400280030132 0x160038093025a 0xd14002808f01e1)))) (q (q (q (w 0x14a002c00d000e 0x1e3088a6f0682 0x25c0058019007d 0x24143988037036e) (w 0x462007c0050002 0x4600181ff0e86 0x4006809713ad 0x10c45382a6802b)) (q (w 0x3bc003c1ff000e 0xc008813b178a 0x2c027800f0002 0xa9a008c005002a) (w 0x1fc086813b12fe 0x4437f8461020a 0x84c2dc80010006 0x18c027800f0116))) (q (q (w 0xf8a008c019000a 0x3c00880030d52 0x1a4010400f809e 0x5e40a8a068023) (w 0x6ec0078005002a 0x7ba00ac003009e 0x94533801b80f2 0x14000800d012e)) (q (w 0x39c1dc40238006 0x2c20c8d1b05b2 0x5400287310046 0xdb4220806e802b) (w 0x25c0898a670036 0x3fc000800d0006 0x5400b800f000a 0xc02781bb001e)))))) (q (q (q (q (w 0x12140a78020801f 0x3c08a80130332 0x2a3c002400f800a 0x4600280110002) (w 0x4e376803d0e51 0x1a643b882d10cad 0x15408982d7002b 0x14000800d01e6)) (q (w 0x4c5e2897f0362 0x141200bc003001e 0x217401a85550b6a 0x3f409980d506ba) (w 0xb0400a401b801a 0x5c00580050036 0x4dc0cc40158022 0x543ca401b8002))) (q (q (w 0x445e280170016 0x1400d800f0006 0x2401a884e802b 0xb7c000800d012e) (w 0x260028015001e 0x409d80691239 0x280c6d24015800a 0x1e54032801f000e)) (q (w 0x22c03582130016 0x345e28013088e 0x5400784a5000a 0x30aa003c0030012) (w 0x1cc439686430746 0xf8a005c97f0e52 0x22c6d282a319ce 0x1c00c800b00ba)))) (q (q (w 0x6c440b8009002a 0x2afa001c00f0006 0x27ec5e2848700fa 0x740088435090a) (w 0x1400181150126 0x1a40a14003801e 0x340028003012a 0x2)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h67 h69 h73 h95 h126 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1192,Z2198,Z3641⟩,⟨Z518,Z1407,(R u63 Z2394 63),Z3944⟩,⟨Z729,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2747 u119 119) u125 125),Z4047⟩,⟨(R u18 Z982 18),(R Z1982 u167 167),(R u63 Z3037 63),Z4148⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),Z1268,(R u48 Z2235 48),Z3813⟩,⟨(R (R Z562 u67 67) u73 73),Z1479,Z2513,(R Z3966 u96 96)⟩,⟨Z785,(R u34 Z1802 34),(R u63 Z2817 63),(R Z4068 u96 96)⟩,⟨Z1038,(R u48 Z2028 48),(R u63 Z3139 63),Z1038⟩⟩,⟨⟨Z309,(R u82 Z1323 82),(R Z2297 u173 173),Z3902⟩,⟨Z618,Z1532,Z2604,Z3993⟩,⟨(R (R Z827 u96 96) u112 112),Z1852,Z2912,(R Z4099 u124 124)⟩,⟨(R u18 Z1087 18),Z2102,(R u63 Z3241 63),(R u18 Z1087 18)⟩⟩,⟨⟨Z398,Z1375,Z2338,Z3923⟩,⟨Z671,(R u63 Z1573 63),Z2664,Z4028⟩,⟨Z936,(R u34 Z1910 34),Z2968,Z4121⟩,⟨(R Z1151 u151 151),(R u98 Z2152 98),Z3493,(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1202,(R (R Z2217 u111 111) u123 123),Z3661⟩,⟨Z525,Z1428,(R u63 Z2401 63),Z3949⟩,⟨(R Z771 u95 95),Z1763,(R (R Z2752 u119 119) u125 125),Z4053⟩,⟨(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),Z3081,(R Z4154 u120 120)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1286 u73 73) u81 81),(R u48 Z2242 48),Z3849⟩,⟨(R Z590 u140 140),(R (R Z1495 u95 95) u125 125),(R (R Z2539 u81 81) u97 97),Z3971⟩,⟨(R u48 Z790 48),(R u34 Z1813 34),(R u63 Z2824 63),(R Z4073 u96 96)⟩,⟨Z1053,(R (R Z2058 u112 112) u120 120),(R u128 (R u126 Z3215 126) 128),Z1053⟩⟩,⟨⟨(R u69 Z329 69),(R u82 Z1331 82),(R Z2302 u173 173),Z3907⟩,⟨Z634,(R u126 Z1536 126),(R Z2620 u179 179),Z4007⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1877 u5 5),(R Z2933 u185 185),Z4107⟩,⟨(R u18 Z1094 18),(R (R Z2116 u73 73) u97 97),(R u63 Z3245 63),(R u18 Z1094 18)⟩⟩,⟨⟨Z402,(R Z1391 u123 123),(R u126 Z2361 126),Z3928⟩,⟨Z701,(R (R Z1630 u64 64) u160 160),Z2683,(R Z4032 u124 124)⟩,⟨Z950,(R u34 Z1922 34),(R u126 Z2997 126),Z4127⟩,⟨Z1161,(R u98 Z2160 98),Z3500,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1234 u96 96) u120 120),Z2223,Z3756⟩,⟨Z531,Z1447,(R (R (R u48 Z2456 48) u64 64) u176 176),Z3955⟩,⟨(R (R Z775 u95 95) u111 111),Z1778,(R Z2778 u62 62),Z4058⟩,⟨(R u82 Z1008 82),(R (R Z2010 u111 111) u119 119),(R (R Z3093 u64 64) u188 188),Z4159⟩⟩,⟨⟨(R u69 Z244 69),(R u18 Z1302 18),(R (R Z2270 u112 112) u124 124),Z3866⟩,⟨Z608,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3976⟩,⟨(R u48 Z795 48),(R u98 Z1829 98),Z2866,(R (R Z4077 u96 96) u124 124)⟩,⟨(R u69 Z1063 69),Z2064,(R u128 (R u126 Z3219 126) 128),(R u69 Z1063 69)⟩⟩,⟨⟨Z336,Z1350,(R Z2324 u111 111),Z3913⟩,⟨(R u69 Z652 69),(R u63 Z1560 63),(R (R Z2641 u119 119) u123 123),Z4018⟩,⟨(R u82 Z907 82),Z1886,Z2947,Z4111⟩,⟨(R u82 Z1113 82),(R u34 Z2128 34),Z3318,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z414 1),Z1395,(R u126 Z2365 126),Z3933⟩,⟨Z716,(R u34 (R u1 Z1668 1) 34),Z2708,Z4038⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1942 98),(R u63 Z3023 63),(R Z4131 u124 124)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2173,Z3559,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1259,(R u48 Z2229 48),Z3794⟩,⟨Z548,(R Z1470 u157 157),Z2488,(R Z3959 u124 124)⟩,⟨Z780,(R (R Z1795 u67 67) u97 97),(R u63 Z2808 63),Z4062⟩,⟨(R u82 Z1012 82),(R u48 Z2019 48),(R u63 Z3135 63),(R Z4165 u124 124)⟩⟩,⟨⟨Z287,(R u18 Z1308 18),Z2281,Z3896⟩,⟨Z614,Z1503,(R u98 (R u82 Z2587 82) 98),Z3981⟩,⟨Z805,(R u98 Z1839 98),(R (R Z2880 u64 64) u184 184),Z4091⟩,⟨(R Z1071 u81 81),Z2080,(R u63 Z3237 63),(R Z1071 u81 81)⟩⟩,⟨⟨Z346,(R Z1366 u155 155),Z2329,Z3918⟩,⟨(R u69 Z659 69),(R u63 Z1568 63),Z2647,Z4023⟩,⟨(R u82 Z914 82),(R u69 Z1893 69),(R (R Z2960 u123 123) u125 125),Z4117⟩,⟨Z1129,(R u34 Z2137 34),Z3412,Z1129⟩⟩,⟨⟨Z498,Z1401,(R u63 (R u48 Z2385 48) 63),Z3937⟩,⟨Z721,(R u98 Z1736 98),(R Z2724 u181 181),Z4043⟩,⟨(R u18 Z971 18),Z1958,(R u63 Z3030 63),Z4144⟩,⟨Z1186,(R Z2192 u171 171),Z3633,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1197,Z2200,Z3642⟩,⟨Z519,Z1412,(R u63 Z2396 63),Z3945⟩,⟨Z751,Z1746,(R (R Z2748 u119 119) u125 125),(R Z4048 u124 124)⟩,⟨(R u18 Z983 18),(R Z1983 u167 167),Z3042,(R Z4149 u124 124)⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1274,(R u48 Z2236 48),Z3821⟩,⟨(R (R Z564 u67 67) u73 73),Z1481,Z2525,Z3967⟩,⟨(R u48 Z786 48),(R u34 Z1810 34),(R u63 Z2820 63),(R Z4069 u96 96)⟩,⟨(R Z1048 u5 5),(R u48 Z2031 48),(R u63 Z3140 63),(R Z1048 u5 5)⟩⟩,⟨⟨Z310,(R u82 Z1325 82),(R Z2298 u173 173),(R Z3903 u96 96)⟩,⟨Z621,(R u126 Z1533 126),(R Z2615 u179 179),Z3995⟩,⟨(R (R Z829 u96 96) u112 112),Z1854,Z2919,Z4103⟩,⟨(R u18 Z1088 18),(R (R Z2112 u73 73) u97 97),(R u63 Z3242 63),(R u18 Z1088 18)⟩⟩,⟨⟨Z399,Z1381,(R u48 Z2342 48),Z3924⟩,⟨Z690,Z1617,Z2670,Z4029⟩,⟨Z940,(R u34 Z1916 34),Z2969,(R Z4122 u124 124)⟩,⟨(R Z1153 u151 151),(R u98 Z2154 98),Z3495,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1211,(R (R Z2219 u111 111) u123 123),Z3670⟩,⟨Z528,(R Z1441 u96 96),(R u63 Z2402 63),Z3950⟩,⟨(R Z772 u111 111),Z1769,Z2753,Z4054⟩,⟨(R u82 Z999 82),(R Z2006 u111 111),Z3086,Z4155⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u18 Z1293 18),Z2247,Z3854⟩,⟨Z593,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3973⟩,⟨Z791,(R u98 Z1826 98),(R u63 Z2826 63),(R Z4074 u96 96)⟩,⟨(R u69 Z1057 69),(R (R Z2061 u112 112) u120 120),(R u128 (R u126 Z3216 126) 128),(R u69 Z1057 69)⟩⟩,⟨⟨(R u69 Z330 69),(R u82 Z1332 82),Z2307,Z3908⟩,⟨(R u69 Z646 69),(R u126 Z1545 126),Z2623,(R Z4009 u120 120)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1880,(R Z2934 u185 185),Z4108⟩,⟨(R u82 Z1103 82),Z2117,(R u63 Z3246 63),(R u82 Z1103 82)⟩⟩,⟨⟨Z403,(R (R Z1392 u95 95) u123 123),Z2362,Z3929⟩,⟨Z703,(R (R Z1631 u64 64) u160 160),(R (R Z2699 u120 120) u124 124),Z4034⟩,⟨Z952,(R u98 Z1932 98),(R u126 Z2998 126),Z4128⟩,⟨(R Z1176 u95 95),(R u98 Z2161 98),Z3517,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨Z184,Z1235,(R u48 Z2224 48),Z3765⟩,⟨Z532,Z1454,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3956⟩,⟨(R (R Z776 u95 95) u111 111),Z1780,(R u126 Z2787 126),Z4059⟩,⟨(R u82 Z1009 82),Z2011,(R (R Z3094 u64 64) u188 188),(R Z4160 u124 124)⟩⟩,⟨⟨(R u69 Z275 69),(R u18 Z1303 18),(R (R Z2274 u112 112) u124 124),Z3868⟩,⟨Z610,Z1500,(R u98 (R u82 Z2577 82) 98),(R Z3977 u120 120)⟩,⟨(R u48 Z796 48),(R u98 Z1836 98),Z2869,Z4079⟩,⟨Z1064,Z2067,(R u126 Z3222 126),Z1064⟩⟩,⟨⟨(R u69 Z340 69),Z1356,(R (R Z2325 u111 111) u125 125),(R Z3914 u120 120)⟩,⟨(R u69 Z653 69),(R u63 Z1562 63),(R (R Z2642 u119 119) u123 123),(R Z4019 u96 96)⟩,⟨(R u82 Z909 82),(R u69 Z1887 69),Z2948,(R Z4112 u124 124)⟩,⟨(R u82 Z1114 82),(R u34 Z2131 34),Z3324,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1398,(R u126 Z2374 126),Z3934⟩,⟨Z718,(R u34 (R u1 Z1669 1) 34),Z2709,Z4039⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1943 98),(R u63 Z3024 63),Z4141⟩,⟨(R (R Z1181 u95 95) u119 119),Z2178,Z3602,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1260,(R u48 Z2230 48),Z3795⟩,⟨Z557,(R Z1471 u157 157),Z2499,Z3963⟩,⟨(R u48 Z781 48),(R (R Z1796 u67 67) u97 97),(R u63 Z2811 63),(R Z4063 u124 124)⟩,⟨Z1023,(R u48 Z2020 48),(R u63 Z3136 63),Z1023⟩⟩,⟨⟨Z288,(R u82 Z1316 82),Z2282,Z3897⟩,⟨Z615,Z1512,Z2594,Z3983⟩,⟨Z808,(R u98 Z1840 98),(R (R Z2881 u64 64) u184 184),Z4093⟩,⟨(R u18 Z1077 18),Z2091,(R u63 Z3238 63),(R u18 Z1077 18)⟩⟩,⟨⟨(R Z377 u136 136),(R Z1367 u155 155),(R u48 Z2330 48),Z3919⟩,⟨Z660,(R u63 Z1569 63),Z2652,Z4024⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u69 Z1894 69),(R (R Z2961 u123 123) u125 125),Z4118⟩,⟨Z1133,(R u98 Z2145 98),Z3488,Z1133⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1403,(R u63 (R u48 Z2388 48) 63),(R Z3938 u124 124)⟩,⟨Z722,(R u98 Z1737 98),(R Z2726 u181 181),Z4044⟩,⟨(R u18 Z972 18),Z1961,(R u63 Z3031 63),(R Z4145 u120 120)⟩,⟨Z1187,(R Z2193 u171 171),Z3635,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1199,Z2205,Z3644⟩,⟨Z522,Z1413,(R u63 Z2398 63),(R Z3946 u96 96)⟩,⟨Z752,Z1751,(R Z2749 u119 119),(R Z4050 u96 96)⟩,⟨(R u18 Z985 18),(R Z1984 u167 167),Z3079,(R Z4150 u124 124)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1282 u73 73) u81 81),(R u48 Z2240 48),Z3823⟩,⟨Z565,Z1490,(R (R Z2537 u81 81) u97 97),Z3969⟩,⟨(R u48 Z787 48),(R u34 Z1811 34),(R u63 Z2821 63),(R Z4071 u96 96)⟩,⟨Z1051,Z2041,(R Z3149 u62 62),Z1051⟩⟩,⟨⟨Z320,(R u82 Z1328 82),(R Z2299 u173 173),Z3904⟩,⟨Z622,Z1534,(R Z2616 u179 179),Z3997⟩,⟨(R u18 (R u1 Z833 1) 18),Z1855,Z2922,Z4104⟩,⟨(R u18 Z1089 18),(R (R Z2114 u73 73) u97 97),(R u63 Z3243 63),(R u18 Z1089 18)⟩⟩,⟨⟨Z400,(R (R Z1389 u95 95) u123 123),(R u48 Z2344 48),(R Z3925 u96 96)⟩,⟨(R Z694 u142 142),(R (R Z1628 u64 64) u160 160),Z2671,(R Z4030 u120 120)⟩,⟨Z941,(R u34 Z1917 34),(R Z2990 u62 62),Z4125⟩,⟨(R Z1154 u151 151),(R u98 Z2157 98),Z3496,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1214,(R (R Z2221 u111 111) u123 123),Z3726⟩,⟨Z529,(R (R Z1442 u96 96) u124 124),(R u48 Z2446 48),Z3951⟩,⟨(R (R Z773 u95 95) u111 111),Z1770,Z2756,Z4055⟩,⟨(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),Z3091,(R Z4156 u124 124)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u18 Z1297 18),Z2253,Z3855⟩,⟨Z597,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3974⟩,⟨(R u48 Z792 48),(R u98 Z1827 98),Z2829,(R (R Z4075 u96 96) u120 120)⟩,⟨Z1058,(R (R Z2062 u112 112) u120 120),(R u128 (R u126 Z3217 126) 128),Z1058⟩⟩,⟨⟨Z334,(R u82 Z1334 82),Z2309,Z3911⟩,⟨Z647,(R u126 Z1546 126),Z2624,(R Z4013 u124 124)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1881,(R Z2938 u185 185),Z4109⟩,⟨(R u82 Z1107 82),(R u34 Z2119 34),(R (R (R u63 Z3247 63) u64 64) u191 191),(R u82 Z1107 82)⟩⟩,⟨⟨Z404,(R (R Z1393 u95 95) u123 123),(R u126 Z2363 126),Z3930⟩,⟨Z704,(R u34 (R u1 Z1663 1) 34),Z2700,(R Z4035 u96 96)⟩,⟨Z961,(R u98 Z1936 98),(R Z3015 u124 124),(R Z4129 u120 120)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2166,Z3521,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z185,Z1239,Z2226,Z3769⟩,⟨Z544,Z1456,(R (R (R u48 Z2459 48) u64 64) u176 176),(R Z3957 u120 120)⟩,⟨Z777,Z1789,(R u126 Z2788 126),Z4060⟩,⟨(R u82 Z1010 82),(R u48 Z2013 48),(R (R Z3096 u64 64) u188 188),(R Z4162 u120 120)⟩⟩,⟨⟨(R u69 Z277 69),(R u18 Z1305 18),(R (R Z2275 u112 112) u124 124),Z3869⟩,⟨Z612,Z1501,(R u98 (R u82 Z2583 82) 98),Z3978⟩,⟨(R u48 Z797 48),(R u98 Z1837 98),Z2871,Z4081⟩,⟨(R u69 Z1065 69),Z2076,(R u126 Z3223 126),(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 Z341 69),(R Z1363 u155 155),(R (R Z2326 u111 111) u125 125),Z3915⟩,⟨Z654,(R u63 Z1563 63),(R (R Z2645 u119 119) u123 123),Z4020⟩,⟨(R u82 Z910 82),(R u69 Z1888 69),Z2958,Z4114⟩,⟨(R u82 Z1115 82),(R u34 Z2132 34),Z3327,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z484 u2 2),Z1399,(R u126 Z2375 126),Z3935⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),(R Z2721 u181 181),Z4040⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z1948 98),(R u63 Z3025 63),Z4142⟩,⟨Z1182,Z2179,Z3613,Z1182⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1262,Z2231,Z3799⟩,⟨(R (R Z559 u67 67) u73 73),(R Z1473 u157 157),Z2511,Z3964⟩,⟨Z783,Z1799,(R u63 Z2814 63),(R Z4065 u96 96)⟩,⟨Z1025,Z2021,(R u63 Z3137 63),Z1025⟩⟩,⟨⟨Z300,(R u82 Z1319 82),Z2284,Z3900⟩,⟨Z616,Z1514,Z2602,Z3985⟩,⟨Z814,(R u98 Z1841 98),(R (R Z2883 u64 64) u184 184),(R Z4095 u120 120)⟩,⟨(R u18 Z1081 18),Z2093,(R u63 Z3239 63),(R u18 Z1081 18)⟩⟩,⟨⟨Z391,Z1369,(R u48 Z2331 48),Z3920⟩,⟨(R u69 Z664 69),(R u63 Z1571 63),Z2653,Z4026⟩,⟨Z917,(R u69 Z1898 69),(R (R Z2964 u123 123) u125 125),Z4119⟩,⟨Z1135,(R u98 Z2148 98),Z3489,Z1135⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1404,(R u63 (R u48 Z2390 48) 63),Z3940⟩,⟨Z723,(R u98 Z1739 98),Z2732,Z4045⟩,⟨(R u18 Z974 18),(R Z1979 u167 167),(R u63 Z3035 63),(R Z4146 u120 120)⟩,⟨Z1190,(R Z2195 u171 171),Z3637,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1200,Z2211,Z3649⟩,⟨Z524,Z1423,(R u63 Z2399 63),Z3947⟩,⟨Z755,Z1752,(R (R Z2750 u119 119) u125 125),Z4051⟩,⟨(R u82 Z997 82),Z1985,Z3080,Z4153⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1285 u73 73) u81 81),(R u48 Z2241 48),Z3848⟩,⟨(R Z588 u140 140),(R Z1494 u95 95),(R (R Z2538 u81 81) u97 97),Z3970⟩,⟨Z789,(R u34 Z1812 34),(R u63 Z2823 63),(R Z4072 u96 96)⟩,⟨(R u69 Z1052 69),Z2044,(R u128 (R u126 Z3214 126) 128),(R u69 Z1052 69)⟩⟩,⟨⟨(R u69 Z328 69),(R u82 Z1329 82),(R Z2300 u173 173),Z3906⟩,⟨Z628,(R u126 Z1535 126),(R Z2619 u179 179),Z4005⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,Z2932,Z4106⟩,⟨(R u18 Z1093 18),(R (R Z2115 u73 73) u97 97),(R u63 Z3244 63),(R u18 Z1093 18)⟩⟩,⟨⟨Z401,(R (R Z1390 u95 95) u123 123),(R Z2354 u62 62),Z3926⟩,⟨(R Z695 u142 142),(R (R Z1629 u64 64) u160 160),Z2673,Z4031⟩,⟨Z948,(R u34 Z1918 34),(R Z2991 u62 62),Z4126⟩,⟨(R Z1155 u151 151),(R u98 Z2158 98),Z3498,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1230 u96 96) u120 120),(R (R Z2222 u111 111) u123 123),Z3745⟩,⟨Z530,(R (R Z1446 u96 96) u124 124),(R u48 Z2453 48),Z3954⟩,⟨(R (R Z774 u95 95) u111 111),Z1777,Z2757,Z4057⟩,⟨(R u82 Z1007 82),(R (R Z2009 u111 111) u119 119),(R (R Z3092 u64 64) u188 188),(R Z4158 u120 120)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u18 Z1299 18),Z2258,Z3857⟩,⟨Z606,(R Z1498 u125 125),(R u34 (R u18 Z2560 18) 34),Z3975⟩,⟨(R u48 Z793 48),(R u98 Z1828 98),Z2865,(R Z4076 u96 96)⟩,⟨(R u69 Z1059 69),(R (R Z2063 u112 112) u120 120),(R u128 (R u126 Z3218 126) 128),(R u69 Z1059 69)⟩⟩,⟨⟨Z335,Z1341,(R (R Z2323 u111 111) u125 125),Z3912⟩,⟨Z648,(R u63 Z1557 63),Z2636,Z4017⟩,⟨(R u82 Z906 82),(R u69 Z1882 69),Z2946,(R Z4110 u120 120)⟩,⟨(R u82 Z1109 82),(R u34 Z2125 34),Z3317,(R u82 Z1109 82)⟩⟩,⟨⟨Z405,Z1394,Z2364,Z3932⟩,⟨Z713,(R u34 (R u1 Z1666 1) 34),Z2705,Z4036⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1937 98),(R u63 Z3019 63),Z4130⟩,⟨(R (R Z1179 u95 95) u119 119),Z2170,Z3553,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z187,Z1248,(R u48 Z2228 48),Z3774⟩,⟨Z545,(R Z1469 u157 157),(R (R (R u48 Z2460 48) u64 64) u176 176),Z3958⟩,⟨Z778,(R (R Z1794 u67 67) u97 97),(R Z2802 u120 120),(R Z4061 u120 120)⟩,⟨(R u82 Z1011 82),(R u48 Z2016 48),(R (R Z3097 u64 64) u188 188),(R (R Z4163 u120 120) u124 124)⟩⟩,⟨⟨(R u69 Z282 69),(R u18 Z1306 18),Z2276,Z3895⟩,⟨Z613,Z1502,(R u98 (R u82 Z2586 82) 98),(R Z3979 u124 124)⟩,⟨Z804,(R u98 Z1838 98),Z2878,Z4083⟩,⟨(R u69 Z1069 69),Z2077,(R u126 (R Z3228 u125 125) 126),(R u69 Z1069 69)⟩⟩,⟨⟨(R u69 Z342 69),(R Z1364 u155 155),(R (R Z2328 u111 111) u125 125),(R Z3916 u124 124)⟩,⟨(R u69 Z658 69),(R u63 Z1566 63),(R (R Z2646 u119 119) u123 123),Z4022⟩,⟨(R u82 Z912 82),Z1892,(R (R Z2959 u123 123) u125 125),Z4116⟩,⟨(R u82 Z1120 82),(R u34 Z2134 34),Z3328,(R u82 Z1120 82)⟩⟩,⟨⟨Z497,Z1400,(R Z2377 u112 112),(R Z3936 u120 120)⟩,⟨Z720,(R u98 Z1735 98),(R Z2722 u181 181),Z4042⟩,⟨Z970,Z1955,(R u63 Z3029 63),Z4143⟩,⟨Z1184,(R Z2191 u171 171),Z3632,Z1184⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1265,Z2233,Z3800⟩,⟨(R (R Z560 u67 67) u73 73),Z1478,Z2512,Z3965⟩,⟨(R u48 Z784 48),(R u34 Z1800 34),(R u63 Z2815 63),(R Z4067 u96 96)⟩,⟨Z1027,(R u48 Z2025 48),(R u63 Z3138 63),Z1027⟩⟩,⟨⟨Z308,(R u82 Z1322 82),Z2293,Z3901⟩,⟨Z617,(R Z1525 u62 62),Z2603,(R Z3987 u96 96)⟩,⟨(R (R Z826 u96 96) u112 112),Z1850,(R (R Z2884 u64 64) u184 184),Z4097⟩,⟨(R u18 Z1083 18),Z2096,(R u63 Z3240 63),(R u18 Z1083 18)⟩⟩,⟨⟨Z395,Z1370,(R u48 Z2333 48),Z3922⟩,⟨(R Z667 u73 73),(R u63 Z1572 63),Z2654,Z4027⟩,⟨Z935,(R Z1899 u97 97),Z2965,(R Z4120 u120 120)⟩,⟨Z1136,(R u98 Z2151 98),Z3491,Z1136⟩⟩,⟨⟨Z512,Z1406,(R u63 (R u48 Z2392 48) 63),Z3943⟩,⟨Z724,(R u98 Z1742 98),Z2733,(R Z4046 u120 120)⟩,⟨(R u18 Z981 18),(R Z1980 u167 167),(R u63 Z3036 63),Z4147⟩,⟨Z1191,(R Z2196 u171 171),Z3639,Z1191⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
