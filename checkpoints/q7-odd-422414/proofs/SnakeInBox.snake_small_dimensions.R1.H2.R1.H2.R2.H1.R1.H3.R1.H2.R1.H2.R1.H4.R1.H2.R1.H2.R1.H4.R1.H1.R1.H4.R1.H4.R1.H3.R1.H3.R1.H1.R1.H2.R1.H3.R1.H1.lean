import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2394832 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16107061360) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005338443943) (lf 62127843434513) (lf 778303)) (node (lf 25840603766799) (lf 62126769446953) (lf 53332287348821) (lf 126453501706256)) (node (lf 117110136348821) (lf 1116998273120764072) (lf 4722803383716721393696) (lf 12886237248)) (node (lf 990878240020267148) (lf 127008023109831) (lf 7584210991) (lf 123158187999296))) (node (node (lf 10134610055) (lf 12416524425) (lf 123709085524113) (lf 3293443)) (node (lf 96217938911371) (lf 132504104607913) (lf 136903762043081) (lf 117657945423896)) (node (lf 118207768879239) (lf 106115557073053) (lf 1941733) (lf 16643981347)) (node (lf 10671571094) (lf 14027399305) (lf 64329148555347) (lf 1015875))) (node (node (lf 900812294115631238) (lf 11879686315) (lf 117661972979858) (lf 3178821)) (node (lf 114908697059469) (lf 12685058227) (lf 14832787611) (lf 10469531676)) (node (lf 101715094446217) (lf 35738222010417) (lf 66527500755017) (lf 136351119769646)) (node (lf 53328528777241) (lf 6241787981) (lf 8121147479) (lf 131955757547606))) (node (node (lf 15944059559947) (lf 4058562945784431853582) (lf 52232641470487) (lf 3252619)) (node (lf 5570453523) (lf 1515577) (lf 15101305045) (lf 10603749406)) (node (lf 10671595675) (lf 11953940565911115726914) (lf 58830516477995) (lf 12885426234)) (node (lf 1384611) (lf 4058707078566841499662) (lf 1121530463204868280) (lf 16107044965)))) (node (node (node (node (lf 1204363) (lf 1015922) (lf 1204363) (lf 1204363)) (lf 1035923583015338118) (lf 132505178595533) (lf 8658067553)) (node (lf 25840603750407) (lf 97318524526737) (lf 66526426882073) (lf 136349106503696)) (node (lf 30238650343447) (lf 279256166205571098) (lf 123709890961617) (lf 14362632278)) (node (lf 990895282651824268) (lf 963883583378350214) (lf 7449927759) (lf 131954281152576))) (node (node (lf 13355901063) (lf 1400875) (lf 8265082710607389065360) (lf 3178789)) (node (lf 113810124955783) (lf 8855301943827497320616) (lf 123709622493337) (lf 10201415704)) (node (lf 963857191877664914) (lf 103915929829532) (lf 4353927054535982596134) (lf 11677417518)) (node (lf 18144022470681) (lf 8560262142083443769480) (lf 531488535422320690) (lf 15369617486))) (node (node (lf 2885902347) (lf 12685025453) (lf 14564368595) (lf 3342661)) (node (lf 97316510998665) (lf 12685058197) (lf 1728715) (lf 15369207836)) (node (lf 828746454143238280) (lf 4722659250934311682080) (lf 132506789404873) (lf 548918)) (node (lf 35736342700049) (lf 15906480331) (lf 7986896951) (lf 15033213024))) (node (node (lf 112710479093899) (lf 97318524477583) (lf 4353854987594686316566) (lf 85771570872336)) (node (lf 14161191059) (lf 66524816023607) (lf 14832738461) (lf 15369224222)) (node (lf 10671579275) (lf 1745101) (lf 495454789460115498) (lf 15033172026)) (node (lf 1482921) (lf 114912858300559) (lf 576529479565672508) (lf 16643981413)))) (node (node (node (lf 1543626759) (lf 7046897705) (lf 114912858284177) (lf 8658034753)) (node (lf 96216999387275) (lf 132503030849705) (lf 53332287234073) (lf 10200834072)) (node (lf 47830836371475) (lf 35738222026781) (lf 15101264080) (lf 15435874339)) (node (lf 52228882915343) (lf 7047028807) (lf 62129856946225) (lf 13825065027))) (node (node (lf 22541666230281) (lf 58827831894059) (lf 8855446076609772716176) (lf 3309861)) (node (lf 7600842271574581174410) (lf 63225878470707) (lf 136904298930329) (lf 10201563160)) (node (lf 1253401) (lf 4362592287) (lf 127558852821190) (lf 117659421818926)) (node (lf 18144022437905) (lf 12175328511995280900106) (lf 68727329415253) (lf 13825359950))) (node (node (lf 13624254603) (lf 15906349229) (lf 14832836821) (lf 3342667)) (node (lf 792713258540826760) (lf 31339772796951) (lf 120960373571738) (lf 10469916700)) (node (lf 972878684850667656) (lf 106115490054320) (lf 128108608430249) (lf 827446)) (node (lf 319523) (lf 14027432077) (lf 2039929) (lf 131956428636256))) (node (node (lf 774704907479523466) (lf 96768768688270) (lf 118211661586583) (lf 9664118800)) (node (lf 14161240211) (lf 106115288703129) (lf 6510338127) (lf 10604134430)) (node (lf 121506572230805) (lf 1630279) (lf 62129722712109) (lf 868410)) (node (lf 1876149) (lf 936862535504150670) (lf 1056879) (lf 131956831289446)))) (node (node (node (lf 9597689991) (lf 15637749927) (lf 132506252353741) (lf 3162371)) (node (lf 113809185431687) (lf 106114751766673) (lf 119311441764505) (lf 10201022488)) (node (lf 87421443301523) (lf 68723839311925) (lf 827491) (lf 16107044899)) (node (lf 3468267126078467915790) (lf 15638012103) (lf 132506990739632) (lf 868419))) (node (node (lf 92919001391241) (lf 95669055742114) (lf 12470386349580669698066) (lf 3211569)) (node (lf 2951695242168969052172) (lf 7852171315) (lf 9150562459341049888920) (lf 95667980976156)) (node (lf 119307280507029) (lf 4228309039) (lf 127558852591782) (lf 126455514972206)) (node (lf 53328528793617) (lf 13893197963) (lf 136355885383892) (lf 14362124374))) (node (node (lf 11476885643) (lf 26941189349415) (lf 14832803989) (lf 3318163)) (node (lf 936845489248239752) (lf 4353710855362368127014) (lf 68725987057741) (lf 95668115193886)) (node (lf 32437673615379) (lf 581699) (lf 9150666052579048063144) (lf 16107044918)) (node (lf 1400995) (lf 1695823) (lf 136904835801273) (lf 15435874405))) (node (node (lf 1171471) (lf 35737416622097) (lf 972895731106496662) (lf 113259361976336)) (node (lf 99516339626131) (lf 136902151184553) (lf 6375989279) (lf 442403)) (node (lf 121506572181645) (lf 118211393167559) (lf 130307430383788) (lf 1015866)) (node (lf 56628003282983) (lf 1712209) (lf 974943) (lf 16107044970))))) (node (node (node (node (node (lf 1138823) (lf 136355548954736) (lf 1138823) (lf 1138823)) (lf 127005338427527) (lf 53331750363153) (lf 576525630872207422)) (node (lf 43432789811215) (lf 62126769446929) (lf 53332287348809) (lf 9664544784)) (node (lf 954862087250813074) (lf 1116994424494424216) (lf 4722803383716721328160) (lf 13825064995)) (node (lf 990895282651873428) (lf 118211393151111) (lf 7449960551) (lf 15369502784))) (node (node (lf 11208351879) (lf 15637881001) (lf 132505178546321) (lf 3326211)) (node (lf 113810124955787) (lf 132503030800529) (lf 119311441666201) (lf 123155503644696)) (node (lf 118208171532435) (lf 105565801316524) (lf 2007269) (lf 16644333688)) (node (lf 10671571086) (lf 15638143177) (lf 64329148424243) (lf 117661569302606))) (node (node (lf 900812294652502150) (lf 12684992683) (lf 1744981) (lf 3195205)) (node (lf 97316511015049) (lf 12685090997) (lf 1810635) (lf 113260167282716)) (node (lf 119307280490633) (lf 35738221944865) (lf 108807456308923179341512744) (lf 11677958190)) (node (lf 35736342732817) (lf 7315628109) (lf 8121147447) (lf 14362230870))) (node (node (lf 24740957921293) (lf 4058562945784431820814) (lf 4353854988144777773126) (lf 3187075)) (node (lf 10134659219) (lf 35737953558581) (lf 15101305037) (lf 113260301500446)) (node (lf 10537361555) (lf 1679561) (lf 495455339820105802) (lf 548922)) (node (lf 1417379) (lf 4058707078566841466894) (lf 136904768684216) (lf 16108003440)))) (node (node (node (node (lf 1335435) (lf 16644014200) (lf 1335435) (lf 1335435)) (lf 3825541159) (lf 114912858316945) (lf 8658067521)) (node (lf 43432789794823) (lf 132503030849709) (lf 66526963769429) (lf 9664692240)) (node (lf 47830836387863) (lf 279255615845777434) (lf 123709823844560) (lf 15033172003)) (node (lf 1302559) (lf 1035941177416278150) (lf 7449927727) (lf 12885835840))) (node (node (lf 13356032135) (lf 32438747504683) (lf 8855378520966094717072) (lf 3195173)) (node (lf 113811198697607) (lf 8855234388183685070992) (lf 136903762026649) (lf 131951596797976)) (node (lf 963853893275631750) (lf 4362592315) (lf 4353927054535982366758) (lf 105564793733166)) (node (lf 18144022470673) (lf 1663051) (lf 531487984525656114) (lf 126457662455886))) (node (node (lf 9597722763) (lf 11879686285) (lf 14832804051) (lf 3211591)) (node (lf 114908697043081) (lf 16443220149) (lf 14161633435) (lf 126454307012636)) (node (lf 972861642219094152) (lf 4722659250934043246624) (lf 132506789404841) (lf 13825065014)) (node (lf 53328528744465) (lf 13758980237) (lf 7986798679) (lf 15369764960))) (node (node (lf 95118293082253) (lf 792729753094504590) (lf 119311441748167) (lf 86871082516496)) (node (lf 10403111059) (lf 66524279136281) (lf 123709890928797) (lf 126454441230366)) (node (lf 1286173) (lf 1876173) (lf 1941613) (lf 827450)) (node (lf 1876137) (lf 114912858267791) (lf 576529479565541436) (lf 16644874360)))) (node (node (node (lf 2617368583) (lf 11879653543) (lf 132506252353743) (lf 8657969249)) (node (lf 113809185431691) (lf 106114751783057) (lf 66526963769369) (lf 10939990040)) (node (lf 30238650327047) (lf 68723839311931) (lf 123709823844560) (lf 15436374118)) (node (lf 3468267126628559306774) (lf 7047094345) (lf 132507057660081) (lf 14362001475))) (node (node (lf 84122371432583) (lf 58827831861259) (lf 1728595) (lf 3326245)) (node (lf 7600842271574581174406) (lf 12081062050) (lf 136903761928345) (lf 86871887822876)) (node (lf 3246879176145877778452) (lf 4228341815) (lf 127558852821158) (lf 123156980039726)) (node (lf 35736342749209) (lf 13893214411) (lf 68727597867093) (lf 136353267253326))) (node (node (lf 10403045515) (lf 15906218125) (lf 16443449557) (lf 3162451)) (node (lf 936828446616682632) (lf 31339772698647) (lf 1810525) (lf 136349911810076)) (node (lf 972878684850651272) (lf 12953551032) (lf 136905372803273) (lf 1876022)) (node (lf 352291) (lf 15906611405) (lf 4722911483303528562776) (lf 15033319520))) (node (node (lf 918828891648401546) (lf 96768768655502) (lf 118761685926086) (lf 9664151568)) (node (lf 7748434236364146507923) (lf 136902151184565) (lf 6510338079) (lf 136350046027806)) (node (lf 103914386186381) (lf 47834058006599) (lf 68726792233005) (lf 16107044922)) (node (lf 1026919682631073954) (lf 114363102478478) (lf 1056863) (lf 15435972710)))) (node (node (node (lf 10134560903) (lf 12416589993) (lf 123709085556881) (lf 3187075)) (node (lf 96217938927759) (lf 132504104607917) (lf 123709622509769) (lf 105563317338136)) (node (lf 118207768879251) (lf 68723839311917) (lf 860261) (lf 16107462768)) (node (lf 87421577519247) (lf 13490512009) (lf 132506990543024) (lf 16107044931))) (node (node (lf 110511187435657) (lf 94569476931722) (lf 14430150867) (lf 3211577)) (node (lf 2951695242168969052168) (lf 4094107701) (lf 9150593986187843141784) (lf 10469425180)) (node (lf 101715094462601) (lf 4228309023) (lf 127008761233574) (lf 11677810734)) (node (lf 53330676293663) (lf 113263389532298) (lf 134705476960436) (lf 15369683030))) (node (node (lf 13624369291) (lf 25841409253391) (lf 16443416725) (lf 3211625)) (node (lf 1204243) (lf 4353710855362368126998) (lf 53332555702301) (lf 10603642910)) (node (lf 32437673615371) (lf 614467) (lf 8855486620552901755048) (lf 933942)) (node (lf 1466531) (lf 44535523139655) (lf 136905574121688) (lf 15436914790))) (node (node (lf 17043571204107) (lf 62126769446959) (lf 118761685827734) (lf 117657408552976)) (node (lf 99516339658901) (lf 136902151184537) (lf 1843297) (lf 1335350)) (node (lf 121508719730837) (lf 127007486189767) (lf 7584211051) (lf 12885450816)) (node (lf 30239724199943) (lf 53331750412361) (lf 974911) (lf 933994))))) (node (node (node (node (node (lf 1204359) (lf 16107143280) (lf 1204359) (lf 1204359)) (lf 783718705347707014) (lf 62128917192721) (lf 8658067577)) (node (lf 43433863553039) (lf 91882494582086001678942224) (lf 66526963769431) (lf 131951059927056)) (node (lf 954862087519248530) (lf 279256166205636650) (lf 4722803383716452892704) (lf 13825761358)) (node (lf 990895282651873420) (lf 127007486173319) (lf 7449960527) (lf 126456722931776))) (node (node (lf 13355835527) (lf 15637749897) (lf 132506252353681) (lf 3350935)) (node (lf 113811198697611) (lf 132504104607889) (lf 136903762043033) (lf 15369175064)) (node (lf 118208171532423) (lf 105565801316508) (lf 1892455) (lf 1335420)) (node (lf 10671538318) (lf 14564270217) (lf 531488535422451794) (lf 123159127523406))) (node (node (lf 1138699) (lf 11611234445) (lf 6241820755) (lf 3260741)) (node (lf 114908697059465) (lf 12416622741) (lf 14832722075) (lf 117658213859356)) (node (lf 119309428007061) (lf 4722659250934311747632) (lf 108807751488355205353373736) (lf 475190)) (node (lf 53328528777233) (lf 14027432139) (lf 7986896999) (lf 136353804124246))) (node (node (lf 86321394720907) (lf 4058562945234340462606) (lf 4353854988144777773078) (lf 3219847)) (node (lf 10403094675) (lf 35737953558569) (lf 15101304989) (lf 117658348077086)) (node (lf 10537361547) (lf 1745097) (lf 495455339820105770) (lf 13825065018)) (node (lf 1482915) (lf 4058707078016750108686) (lf 68727329366109) (lf 933989)))) (node (node (node (lf 1335443) (lf 7046766631) (lf 123709085573321) (lf 8658034801)) (node (lf 43433863667727) (lf 106114751783081) (lf 53332287332377) (lf 85772107743256)) (node (lf 47832447000599) (lf 1548349) (lf 15101296856) (lf 15033720928)) (node (lf 18144022454295) (lf 1035945575462789254) (lf 7449731119) (lf 136352327729216))) (node (node (lf 7305658333200028598407) (lf 58827831877675) (lf 8855446076609906966672) (lf 3227941)) (node (lf 113811198828687) (lf 8855301943827363070096) (lf 136904298930377) (lf 10201481240)) (node (lf 963857191877664902) (lf 4362592311) (lf 4353927053985891008550) (lf 11677491246)) (node (lf 35736342749213) (lf 58829174300683) (lf 2007157) (lf 13825294414))) (node (node (lf 10403029131) (lf 15906250925) (lf 16443416787) (lf 3162443)) (node (lf 114910844559501) (lf 16443154581) (lf 1728667) (lf 10469851164)) (node (lf 972878684850667668) (lf 106115557171377) (lf 136904835915977) (lf 14362001462)) (node (lf 53330676293657) (lf 14832771277) (lf 7986798647) (lf 126458870415456))) (node (node (lf 112710479126669) (lf 96768768688294) (lf 119311441748119) (lf 10939924496)) (node (lf 12013723795) (lf 66524816023577) (lf 123709890863261) (lf 10604068894)) (node (lf 86322065875085) (lf 1876181) (lf 68727060930667) (lf 1876026)) (node (lf 1482925) (lf 113813078204559) (lf 576529479028670524) (lf 1876092)))) (node (node (node (lf 4764852231) (lf 12416524455) (lf 123709085573265) (lf 8657969217)) (node (lf 87420906365063) (lf 132504104607919) (lf 123709622509781) (lf 95667712540696)) (node (lf 47830836371463) (lf 68723570860077) (lf 63229100089443) (lf 868387)) (node (lf 3468267126628559306766) (lf 14027399367) (lf 132506789224625) (lf 15033172035))) (node (node (lf 92919001325703) (lf 90068884478223274941366282) (lf 63227757764691) (lf 3309863)) (node (lf 1187857) (lf 12013813906) (lf 9150593986187843240136) (lf 10469269532)) (node (lf 84122774184073) (lf 4228341807) (lf 1044962122311188646) (lf 11677769774)) (node (lf 53328528793625) (lf 113813212455051) (lf 68727597867061) (lf 13825441870))) (node (node (lf 11476787339) (lf 8707709976289488486540) (lf 14564368533) (lf 3277139)) (node (lf 936845489248256140) (lf 65424767508519) (lf 68725987057749) (lf 10469998620)) (node (lf 1269787) (lf 12953551024) (lf 136905372803241) (lf 15435874358)) (node (lf 811043) (lf 14832738445) (lf 4722911483303528431672) (lf 136354475212896))) (node (node (lf 918828892453707914) (lf 96218677297294) (lf 972895731106496662) (lf 105562780467216)) (node (lf 10182981059645553156114) (lf 136901614280857) (lf 6376054863) (lf 10604216350)) (node (lf 121506572230797) (lf 56630687948871) (lf 132507057627309) (lf 933946)) (node (lf 1368103) (lf 114363102445710) (lf 1056831) (lf 136354877866086)))) (node (node (node (lf 11208302727) (lf 11879653513) (lf 132505178579089) (lf 3195139)) (node (lf 113810124972175) (lf 132503030833297) (lf 136904298930391) (lf 10201096216)) (node (lf 87421443301511) (lf 68723839311901) (lf 1876195) (lf 933923)) (node (lf 87421510402190) (lf 14564335817) (lf 132506722107568) (lf 933955))) (node (node (lf 110512261177481) (lf 1417261) (lf 14295916691) (lf 3277113)) (node (lf 79724190736521) (lf 7852204085) (lf 14832787659) (lf 10469457948)) (node (lf 119307280507017) (lf 4228243487) (lf 1908841) (lf 131953073193006)) (node (lf 18143888220177) (lf 1679437) (lf 8121147507) (lf 126458199326806))) (node (node (lf 13624500363) (lf 61026049777679) (lf 1761367) (lf 3309929)) (node (lf 1812127763) (lf 4353710855362368028694) (lf 68725987057693) (lf 10603675678)) (node (lf 87421711769747) (lf 680003) (lf 9150634525732254580904) (lf 16643981366)) (node (lf 1859747) (lf 44535523106831) (lf 136905574121656) (lf 868453))) (node (node (lf 17043571204103) (lf 62125695688721) (lf 118211594469526) (lf 123154966773776)) (node (lf 117108525703317) (lf 136901614182553) (lf 53332555800609) (lf 475171)) (node (lf 121508719730829) (lf 127008023060679) (lf 7584211047) (lf 113262583201856)) (node (lf 56628540203047) (lf 62128917192783) (lf 909407) (lf 16643981418))))) (node (node (node (node (node (lf 1335431) (lf 16643981426) (lf 1335431) (lf 1335431)) (lf 1035920284480454790) (lf 123709085573325) (lf 8658067569)) (node (lf 43432789794827) (lf 106114751783085) (lf 53332287348761) (lf 9664610320)) (node (lf 1237015) (lf 279256166205636634) (lf 4722803382616941264928) (lf 14362001443)) (node (lf 8117414155484147122316) (lf 127008023044231) (lf 7449960495) (lf 12885770304))) (node (node (lf 11208417415) (lf 8560118009301034123400) (lf 8855446076609906966728) (lf 3178773)) (node (lf 96217938911367) (lf 7084346957107568115856) (lf 136904298930389) (lf 126454038577176)) (node (lf 711652314142883974) (lf 105565801250972) (lf 4353927054535982596166) (lf 11677384750)) (node (lf 87421510402190) (lf 15638012041) (lf 531488535422451762) (lf 13825253454))) (node (node (lf 5033287691) (lf 15906218155) (lf 7852433491) (lf 3293509)) (node (lf 114910844559503) (lf 16443187381) (lf 1810587) (lf 123155772080156)) (node (lf 119309428007049) (lf 4722659250934311747616) (lf 136905372803303) (lf 12885426230)) (node (lf 53330676293661) (lf 14832738507) (lf 7986896983) (lf 14362312790))) (node (node (lf 95118293049483) (lf 97318524510375) (lf 4353854988144777674774) (lf 83572547584016)) (node (lf 12013707411) (lf 35737953558553) (lf 14832803997) (lf 123155906297886)) (node (lf 10671579283) (lf 1876169) (lf 495455339819909162) (lf 14362001466)) (node (lf 1417385) (lf 114912858300615) (lf 576529479565672540) (lf 1876082)))) (node (node (node (lf 89070240874630) (lf 3825606697) (lf 132505178595529) (lf 8658034785)) (node (lf 87420906365067) (lf 97318524493969) (lf 66526963769417) (lf 86871619387416)) (node (lf 30238650327059) (lf 35738222026805) (lf 15101296848) (lf 1876131)) (node (lf 52228882915351) (lf 5436416071) (lf 1974385) (lf 12885917760))) (node (node (lf 13745036271623) (lf 32438747488267) (lf 8855446076609906933904) (lf 3260709)) (node (lf 6420178585566483398790) (lf 1466419) (lf 123709622395033) (lf 136349643374616)) (node (lf 963857191810515078) (lf 4362592303) (lf 128108608413863) (lf 113261375242286)) (node (lf 53328528793629) (lf 12175202411205714526218) (lf 68727597867123) (lf 131955220676686))) (node (node (lf 11476770955) (lf 12684992653) (lf 14295916693) (lf 3244363)) (node (lf 114910844559497) (lf 9002857885867424759956) (lf 1663131) (lf 131951865233436)) (node (lf 7969822186296669536392) (lf 106115490054320) (lf 136904835915945) (lf 15033172022)) (node (lf 53330676293649) (lf 15906513101) (lf 7986667575) (lf 15033253984))) (node (node (lf 112711552966797) (lf 792729753094504590) (lf 119311441649815) (lf 95667175669776)) (node (lf 14161207443) (lf 94300641436780481642561560) (lf 6510338135) (lf 131951999451166)) (node (lf 103914386186389) (lf 125358554317000) (lf 62129722712141) (lf 15435874362)) (node (lf 1876141) (lf 114363102478534) (lf 1056887) (lf 15435907174)))) (node (node (node (lf 2617434119) (lf 11342766217) (lf 132505178595473) (lf 8657838145)) (node (lf 96216999387271) (lf 132503030849681) (lf 136903762043093) (lf 10200989720)) (node (lf 47832447049751) (lf 68723570860061) (lf 15302680738) (lf 1335402)) (node (lf 3468267126628559273998) (lf 14564270279) (lf 132506990739664) (lf 15435874371))) (node (node (lf 110511187370119) (lf 96218878664843) (lf 63227757748243) (lf 3244331)) (node (lf 44532435656719) (lf 1482805) (lf 8265118743802991411352) (lf 10940022812)) (node (lf 101715094462613) (lf 4228341791) (lf 1044962122311188646) (lf 15369355310)) (node (lf 35736342749201) (lf 13758980235) (lf 136905641074869) (lf 123159664394326))) (node (node (lf 13624270987) (lf 1433647) (lf 16443482325) (lf 3342675)) (node (lf 936845489248256136) (lf 65424767508503) (lf 53332555767837) (lf 10940039198)) (node (lf 32437673631771) (lf 12953518256) (lf 136904835670185) (lf 868406)) (node (lf 1368227) (lf 8707854109071898132620) (lf 4722911483302723125304) (lf 15033401440))) (node (node (lf 918828892453732493) (lf 1450033) (lf 118761685926038) (lf 9664225296)) (node (lf 86321931657363) (lf 106115288604825) (lf 6376054815) (lf 11678277678)) (node (lf 103914386137229) (lf 98531217821732469624815622) (lf 131957302001836) (lf 16643981370)) (node (lf 30239724216359) (lf 113813011087502) (lf 974959) (lf 15436054630)))) (node (node (node (lf 13355786375) (lf 15637815465) (lf 132506252353737) (lf 3227907)) (node (lf 113811198713999) (lf 106114751733905) (lf 123709622509721) (lf 113259898847256)) (node (lf 118208171548823) (lf 106115557138589) (lf 1908965) (lf 1335410)) (node (lf 87421510402190) (lf 15638077641) (lf 1085497268139327664) (lf 16643981379))) (node (node (lf 110512261243017) (lf 3288703019) (lf 14430134419) (lf 3350935)) (node (lf 97316511015053) (lf 12416622771) (lf 1810643) (lf 105563585773596)) (node (lf 119309428007063) (lf 1581121) (lf 66528037642343) (lf 11677876270)) (node (lf 35736342732825) (lf 6241755211) (lf 8121147495) (lf 14362165334))) (node (node (lf 7453250302387237781643) (lf 4058562945784431853606) (lf 48934106488855) (lf 3285391)) (node (lf 5570256915) (lf 4353710854812276670486) (lf 68725718491165) (lf 105563719991326)) (node (lf 87421711769739) (lf 811075) (lf 9150666052578913616040) (lf 1015862)) (node (lf 10773348927599370633250) (lf 4058707078566841499718) (lf 136905573990584) (lf 1876074))) (node (node (lf 43431850270727) (lf 35737416605713) (lf 1777753) (lf 15369109520)) (node (lf 117110136316053) (lf 864792845361676440) (lf 4722803383716721393744) (lf 1335354)) (node (lf 846763051944411276) (lf 118210990497927) (lf 7584211023) (lf 117660629778496)) (node (lf 88859811084653856798556166) (lf 53331750412305) (lf 909375) (lf 1015914))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203633e827d0e65 0x203e13e82830e55 0x203c337827b0ce9 0x15f42bf87aa901f) (w 0x204e1ce836e9023 0x20561fb839507e5 0x205e3f885810e71 0x205c2be858b0e79)) (q (w 0x20660408260902f 0xfca40dc1fd0a59 0xd2a40ec09f0816 0x128c1b7481f8506) (w 0x14fc2df85d29043 0xcbc19687269047 0x209e1988196904b 0xb62414c57d0c05))) (q (q (w 0x157a415c32d05d2 0x841fa482d8432 0x20c61e28812905f 0xed4007483387ea) (w 0xed61bc838306de 0x20d6205841106dd 0x141241bc1fd04bd 0x9ec1a5483987f2)) (q (w 0x20f629e85d29077 0x20fe20281cb0a09 0x1d12420c12108f5 0x1fc2421c32b065a) (w 0x1d72422c57b0b06 0x1d32423c5c10b9e 0x211e42387c50b86 0x1d52419c83307ed)))) (q (q (q (w 0x1fd2424c5bf0b86 0x2126424875d0b9a 0x19f2425c23104c1 0xd12426c1bb036e) (w 0x9ec12f484f8626 0xf3c2cc4851866a 0xe7423d48538b3a 0x14fc2eb4855872a)) (q (w 0x21662df860510af 0xe2c42dc40906dd 0x4240cb485d872a 0xd1a42fc33b036a) (w 0x18240dd88618626 0x2196209859690c7 0x178a433c4491061 0xcc41a44869894a))) (q (q (w 0x21b617881f290d7 0x692437c4130a21 0x47c0d04871823e 0x21d636c873110e7) (w 0x21de0d0811f0e99 0x3a43cc0ad0345 0x2b43a5487b8e12 0x284007487d8e4e)) (q (w 0xd2243fc7270df6 0xa841ab48818656 0x221620f85109107 0x3a443c3330db9) (w 0x1f5a444c16302ca 0x1bfc444488b8c16 0x223e392800e911b 0x3a448c701001d))))) (q (q (q (q (w 0x1bfc00748938e1a 0x225612483288dff 0xdba44bc35306ae 0xe041f74899881a) (w 0x226627188989137 0x1df2436c2f710d9 0x1264410489d8772 0x224c05187a49043)) (q (w 0x1e8c051800e913f 0x228644f84ef0e12 0x228e27884f50f6d 0x2b439948a19142) (w 0x13bc3bf48a58f4a 0x2b439848a78f02 0x229645284ef0f46 0x1df4454c40706dd))) (q (q (w 0x13dc3e348ab8f06 0x13dc3d148ad8dea 0x13dc3bf48af8dc6 0x13d437248b18dbe) (w 0x3a457c8af09f2 0x22ce1b7870f8e1e 0x22d60b38169001d 0x3a45bc4f50e12)) (q (w 0x8dc13848b98df6 0x22f614383549177 0x1dfc3a682e90f89 0x1d34242875c917f) (w 0xba43ea48c18e9e 0x18aa461c74f0f02 0x18ee0ef863b0cca 0x68a462c4e106dd)))) (q (q (q (w 0x2b413848c78146 0x1eec38481f29193 0x232e32083608e13 0x1c963f6872503e5) (w 0x233624f84b1108d 0x233e377857f0dc5 0x18960ef86250c65 0x682319c0a10345)) (q (w 0x13bc37348d18232 0x13bc3b348d389ee 0x28c44848d58ed2 0x236605081a691af) (w 0x1caa46bc8d70ef9 0x2b40d348db8672 0x1e342de878a91bb 0x1d3c2e187d491bf))) (q (q (w 0x238e14a835091c3 0x1e32472c1670341 0x2012473c60b0c0a 0x1ef2474c7b50826) (w 0x1f52475c7c10a8e 0x14e2476c6090c0a 0xd52477c2010a96 0x181c35548f18536)) (q (w 0x5ec08248f38d62 0x1cc247ac2c908b2 0x2ba47bc6d909ee 0x2be1fa83ef00ae) (w 0x23e637484f70f75 0x1ca247dc0e311e9 0x1b7247ec6d9066e 0x23f447fc33d066a)))))) (q (q (q (q (q (w 0x1bbc2bd86ec91fb 0x1bac2c486e29203 0x1b8c2c286ec9207 0xc4c18886d4920b) (w 0x1b441888774920f 0x1cac2c6877c9213 0x1bcc27c87b29217 0x1bcc27b87c4921b)) (q (w 0x244637b800e921f 0x22de45b816711ad 0x39422c81710209 0x5c6382800e81cb) (w 0x234c3db84f30dc9 0x1f3427986ea8e0b 0x244e28a86ec91a7 0x14543e749158de2))) (q (q (w 0x245648a84f30fa6 0x245e37484f30f95 0x1c3638684f30dad 0x98a48cc4e90301) (w 0xe7c2ae491b867a 0x1fe248ec59b0b32 0x1f0a48fc5830afa 0x248e2e589218b8a)) (q (w 0x1dbc37581570d95 0x147c29185dc924b 0xe741d1859c924f 0x1fe42c3873c9253) (w 0x16042bd873a9257 0x12143a0492b9256 0x161c3e7492d8e62 0xda4218492f8e66)))) (q (q (q (w 0x16bc2ea493186ca 0x24d61c283f49267 0x24de18b82310611 0x5540b087690d8e) (w 0x7b418149398c02 0xac4183493b83ce 0x16641e78578927b 0x24fe0f582230b3a)) (q (w 0xc024a0c43b08e9 0xb24a1c1e703da 0x2a400749458706 0x252624985d4928f) (w 0x169a4a5c56d0bcd 0x88c1d4494d8562 0x25461618328929f 0x254e0928123001d))) (q (q (w 0x215a4aac5210af1 0xc5c18448578be6 0x256615882de92af 0x17f44adc23104c9) (w 0x198c30c495d8c02 0x77c000862912bf 0x258e2d786f292c3 0x18042d4846105b5)) (q (w 0x259618685ea88c3 0x1e1a4b3c3a50081 0x1bd24b4c7fd05d2 0x9e4130496392c6) (w 0x17aa4b5c6010bfa 0x25be26e896d862e 0x186630d86190001 0x252230dc3950719))))) (q (q (q (q (w 0x15b42f6494985d6 0x25ce2d785ea92e3 0x17a24bac02907e9 0xbac23049778b5a) (w 0x180418449798b5e 0x25f60b3889292f7 0xfca4bfc2eb05b9 0x8ea30dc3f70c36)) (q (w 0x9dc1a449818482 0x18042f988609307 0x261e0fa82dc930b 0x262617382e90d5d) (w 0xd424c5c5150ad1 0x79c0f482a10652 0x1ddc1188740931b 0x1f4c27887b0931f))) (q (q (w 0x1d3c278874a9323 0x1ed427887d69327 0x265e28a894c932b 0xdba4ccc2eb0ba9) (w 0x3ac007499b881e 0xac4185499d8042 0x7f4132499f8c02 0x268e2f9896e9343)) (q (w 0x1b1a4d2c0a90349 0x180449e496d92da 0x166c1cf8428934f 0x16bc23049a98b32) (w 0x1e9427787a29357 0x26be0fe8262935b 0x1b8a4d8c2e90695 0x1b9a4d9c4f109e6)))) (q (q (q (w 0x26ce4d987a509f2 0x26d60fa822904e9 0x1a8a4dbc2b105b1 0x1b7a4dcc68f09e6) (w 0x13cc36d49bb85d2 0xac42d549bd8e9e 0x27064068260937f 0x26b24e1c27d04c1)) (q (w 0x270439949ad9146 0x26824e0c6010bfa 0x3a4e2c6010bfa 0x42416d470d8e1a) (w 0xb6a4e4c2eb138f 0x7f44ae49cb8562 0x1ccc27986d8939b 0x274608382dc939f))) (q (q (w 0x274e3e784f30dd9 0x2756121824904e1 0x158a4ebc21304e1 0x13c40b849d98ad6) (w 0xa7c06849db9126 0x18042fe89c293bb 0x277e2fe85689387 0x278630085fd04c1)) (q (w 0x1bec4c980a3128d 0x1f3427887aa8df7 0x194e3318652928f 0x19324ecc9d90b2d) (w 0x43416d464d8cc6 0x278e2d787b48cc7 0x144444cc4e11131 0x142a4f3c50d13cb))))))) (q (q (q (q (q (q (w 0x2b448849e98826 0x59c37f49eb8152 0x27be1d280d893db 0x207e30085f3103d) (w 0x27c645880ad0e55 0x9ec39e82790d09 0x17e442b49f384ae 0x138421e84d090af)) (q (w 0x235c206840706de 0xfdc1f780a9116e 0x1df445888a70f06 0x22c245bc77f09ea) (w 0x1df445b83eb0346 0x142a4fac77f09ea 0x134445389f50892 0x22c445b802b116a))) (q (q (w 0x256c4f849f58e02 0x110407781a700f2 0x18042fe84d113ea 0x1e1c27a877d03ea) (w 0x22c445b802b116a 0x22de3bf87610e02 0xfcc03c895d13e1 0x1384271836f081a)) (q (w 0x7d43c18761116e 0x1dfc27a877d114e 0xbac3c648b78f0e 0x277e11889de93eb) (w 0x129c34d89790f19 0xdec285836f0952 0xecc3c185f907ce 0x69a4bcc4f50efa)))) (q (q (q (w 0x14c24fbc0a9004e 0x82410289790432 0x1c0428b84c3114e 0x133c4fb878f0f06) (w 0x22c427a877d116e 0x1d843c587470562 0x41c16f49798efe 0x25e405681a713f3)) (q (w 0x18042fc87470562 0x133c3c5876103ea 0x1dfc27a877d116e 0xecc1b748b79162) (w 0x27ee24a849b12f3 0x11dc1bc849506dd 0x22d40d049fd88fa 0x132e26581a693ff))) (q (q (w 0x22aa500c38107ed 0x142a501c77d081a 0xde4235836f09c6 0x281650183ef0876) (w 0xdba503c37906dd 0x13842854a0989c6 0x138c2874a0b892a 0x283e270850c941b)) (q (w 0x2562508c3170d7d 0x284e3b0878b020e 0x1e0c30085f913fa 0x101c3a388b703ea) (w 0x9c015847c942b 0x2866228836e942f 0x286e1e6885508ee 0x1e2c3b082b113f2))))) (q (q (q (q (w 0x1b7c50b88b509a2 0x17e450a878109e6 0x7d438087830c02 0x82250ac747116e) (w 0xfcc1f780ad0702 0x1e0450b84f30dbe 0x287650a88b70e02 0x13442718a0707dd)) (q (w 0x2b41f94a079416 0xf5c4298576943f 0xdbc44484e300e2 0x27c1bc8a0b140e) (w 0x8641f983ef014a 0x82410381e70426 0x226c50e87010f06 0xfc22bbc8b7142a))) (q (q (w 0x28542bb80230056 0x126c4fc84768aef 0x22dc0fa86010bf2 0x1d8415888c50e8e) (w 0x22d4268878b09c6 0x13c436f8781142e 0x1e0c2bb877d09f2 0x15de3a388b70e02)) (q (w 0x1caa444c37907dd 0x281e448895d0142 0x11b40d380790046 0x281a50ac8b703ea) (w 0x69c23d8079004a 0x28544fc88b703ea 0x18042fc84f90dbe 0x1e1c266843f03ea)))) (q (q (q (w 0x1e2c3a387610562 0x1df24fcc8b70aee 0x22dc3c189f9140a 0x2a446b49f98aee) (w 0x10ec4fc48d78efa 0xfda4fcc577116e 0x10fc46b877d0056 0x1e0427986df09e2)) (q (w 0x281645b857713f2 0x22d41fb8471034d 0x1b7c21f88d7140a 0x1e0427884f30efa) (w 0x22dc380857713f2 0x27e60b381a68aef 0x9c402e800f12a6 0x28162bb88b70e02))) (q (q (w 0x1e041d98a0b06dd 0x84c50286df09e6 0xf9c1bc8209040e 0x22dc38087830702) (w 0x69a502c02b0aee 0x281e380802b116a 0x16b42d785db0f19 0x1b7c5098a069417)) (q (w 0x17e4502877d09f2 0x28163a381f50c02 0xfb41c583630775 0x143a503c02b00ae) (w 0x1254418836f078e 0x10fc503837d08ee 0x13c436f878112a6 0x15c3be800f09f2)))))) (q (q (q (q (q (w 0x1e0c0158a0507da 0x28162bb88b70e02 0x1e043be849512f1 0x48c36f84f309f2) (w 0x1e0c21f847d08e6 0x3c5028577116e 0x1c042bb805712f3 0x1b7c2798780940f)) (q (w 0x11f423981230936 0x281445b8a07087e 0x1c042bb8057001e 0x25e63808978940f) (w 0x1e043be8a0307e9 0x281c50284f309f2 0x285642a83f49427 0x10fc3c0849b08e9))) (q (q (w 0x254c50a877d09e2 0x25e41b28a130dbe 0x281445b8701001e 0x13242394979940e) (w 0x281427887810936 0x15dc44e88b70aee 0x13c444e4a0792f2 0x10ec24a8472913b)) (q (w 0x22dc3c183b706de 0x22743c08a07140a 0x11ea44ec57712f2 0x1e0c50b886790ce) (w 0x9c5028577116e 0x8c50283f5113a 0x132c50b4979913a 0x9c0118577116e)))) (q (q (q (w 0x1df427c86df113a 0x87c2ae44cb92f2 0x255a2bbc5970b36 0x126c1b7489d8c02) (w 0xbac3a348b7892a 0x25e61c1847c92af 0x13e4502c1a70dbd 0xe944a24a07899e)) (q (w 0xed41b7889108f6 0x1c043c1843b087e 0x28121dac3b30772 0xed44fe878109e6) (w 0xecc26784cb0f06 0xdba1daca070efa 0x69c4584945895a 0x1e121dac4cf076a))) (q (q (w 0x1e2c28b853b1316 0x132c38087830bfa 0x1e1c1da83ed0756 0x28141188760940b) (w 0x130c28588b713e2 0xfa43c183b30f0e 0x10fc46b49f1876a 0x1e0423e84f30dbe)) (q (w 0xf641f689f1114e 0x132423e49f1876a 0x27c43be84f50efe 0x281e499878e940b) (w 0x1a6c3c689570f16 0x11dc23f849f093a 0x94007843f1427 0x1c042fc85f3140a))))) (q (q (q (q (w 0x13c43c083b500ae 0x27c43be84f50efe 0x27c645b847a876b 0x17e42f98957140d) (w 0x1e3434d847f0f16 0x255e23d849f093a 0x134445a80a907ed 0x280c21e88d6940b)) (q (w 0x28143be83ef07ee 0x1dfc45884f50efa 0x255e1da870112ae 0x1df436f88d707ed) (w 0x11f427884f3087e 0xed44ab88a70f02 0x2154225836e92af 0x255c3c183cd08fa))) (q (q (w 0x281e1da877d07de 0x13c43c084e313e1 0x27c64ab8783140e 0x1df42708a0307dd) (w 0x27c43bf88a709ea 0x16ea4abc3b512ae 0x27c62ed85e3058e 0x281e3c58a0b0bd5)) (q (w 0x284a44ec2311139 0x2822509c5f90be6 0x17cc5034a1589c2 0x255c1cc839709a6) (w 0x138c1b78761062e 0x139435f878309c2 0x1caa503c50f0f1e 0xfac0d2489d913a)))) (q (q (q (w 0x28763be8a0712ae 0x284a510c08504c1 0x287427a877f099a 0x1344235850c9427) (w 0x287427a877f1426 0x27f21dac957076a 0x1df450184070876 0xed436f88b109f2)) (q (w 0x23121daca070f06 0x281c1ca83b5079a 0x27fa1dac9570f06 0x1c0427986df0706) (w 0x255c3c084f10efa 0x68a1dac3b5114e 0x254c051895782d2 0x13c4279877d0dbe))) (q (q (w 0x27f61da87010f02 0xb6a294c1fd0a51 0xc124ffc5df05c2 0x265c3b04a07862e) (w 0x1e2c50585f90f0e 0xe641be87850f1e 0x22dc3a384bf08e6 0x1e0c27084e306de)) (q (w 0xecc1f8499793fa 0x126c24a88b71156 0x3ac448802908e6 0x1df43808783133a) (w 0x26761f384729157 0x13441d988b70a16 0x1b7c27c877d1156 0xed4380878312a6)))))))) (q (q (q (q (q (q (q (w 0x1432455c99713fa 0x1e0c26883b7116e 0x265e455899713fa 0x9d43c7889d0f0d) (w 0x16402987610d7e 0x22ac4cb815502ca 0x26fc3a3489d8996 0x1d8429d87850a2a)) (q (w 0x1e0c2fc87870a2e 0x10cc3c584cb0e02 0x132e44e83b508e2 0x156a44ec53d0a55) (w 0x22ae2ed85df0446 0x17b24cbc21f0bc5 0xfa40d149bf8be6 0x229c26184cf0a1e))) (q (q (w 0x22c43bf84f50efa 0x235c0d143e98996 0x22c41da80ef099a 0x235e265877f09ea) (w 0x134450280291169 0xfbc1cb8510916b 0x13842718a0306de 0x1df41f488d7116a)) (q (w 0x1dfc45388b109ea 0x1e0c38083b50996 0xfa620688a8876b 0x132e20a809d07e1) (w 0xfba380c0ad07ed 0x1a4c00748a78826 0xd5c16183548d27 0x7a40f682ab1153)))) (q (q (q (w 0x44af86409163 0x14fc294464186c2 0x19c190817e916b 0x17f42fc88b480cf) (w 0x7860f0800e916b 0xd541a9821b0605 0x257e20f836e91af 0x27f62ed852313e1)) (q (w 0x1432501c08f0345 0x12e4502c511079a 0x692505c36306d2 0x28760d18a1381d6) (w 0x288e3dd84f50f51 0x28961ab824906a5 0x289e287839d0a19 0x28a63d684f50f7d))) (q (q (w 0x28ae33d84f50cf1 0x28b639784f50e61 0x28be3e084f50f5d 0xf60f5803d06dd) (w 0x28c63d684f10f9d 0x1e3a519c0ef0255 0x141251ac6090c2e 0x20844204a37880a)) (q (w 0x28e618888809083 0x28ee2ed82230bbd 0x64a4a4c5c31291 0xc1a51ec4f70216) (w 0x143a51fc3370626 0x16f43014a418836 0xe7c1ca85389487 0x291e0ab8a3c948b))))) (q (q (q (q (w 0x15e2524c611068d 0x15b42b1457987a6 0xe6c0214a4b8af6 0x151c2ce4a4d803e) (w 0x294619b8192949f 0x294e25784a906dd 0x257a4a2c4a71289 0x9342bc495f8832)) (q (w 0x7ca52ac59d0b2e 0x80c100800f046e 0xcdc0ab819294af 0x199c0d5868c94b3) (w 0x35400c804294b7 0xe0423e4a5d81b2 0x275e4eb827494bf 0x298602d805307e5))) (q (q (w 0x119a531c1610345 0x23c0ce4a65821a 0x29a6041819694cf 0x64a535c11708cd) (w 0xd5a536c33b022e 0x14f42934a6f853e 0x29ce0da869494e3 0x6bc53ac4dd0a01)) (q (w 0x1926324836094ef 0x1cf253cc0330291 0x4ec0684a7b9046 0x271e19d89c694fb) (w 0x140a53fc079032d 0x6e42824a8187f2 0x21b643683569507 0x11da53dca7b0e71)))) (q (q (q (w 0xfba542c4730052 0x13fa543c3f3004a 0x841fb4a8987f2 0x2662545c9790706) (w 0xa41fb4a8d8912 0x2a461708356951f 0x2a4e542838b08e5 0x2a56337809d0db1)) (q (w 0x2a5e1f78a870719 0x142a54cc49d1155 0x29c42f14a9b893a 0x2a7e1898304953b) (w 0x19bc34a82a510d9 0x6ec0dc81b50e56 0x178a436c7370dee 0x2a862a78533042a))) (q (q (w 0x14c4299802b0711 0x2a961c2853a9547 0x20b6298882d0a75 0x1b62553c5470bb5) (w 0x254c08d8a7394e6 0x1ca237bc6f7001e 0x4240c949538666 0x191e32383609553)) (q (w 0x14fc2df860d0ba5 0x14b410685449557 0x73c54a420d8a4e 0x29c42cb45458376) (w 0x2ab623f8500952b 0x6e439582a50cdd 0xdd42934aaf8376 0x2ace24a8a929563)))))) (q (q (q (q (q (w 0x2ad628784510a21 0x165a55bc38108e5 0x181c3014ab98a8e 0x2af64a987269577) (w 0x81255fc2e70695 0x75c104420583ae 0x16e629185b88413 0x145a2ddc5230b75)) (q (w 0x76411c451783ba 0x8ee0ec823a8473 0xad2103c1d7040d 0x76c15942b583b6) (w 0x156628f85588567 0x157a2adc51f0ab5 0x147c2ae455f8a3e 0x27ae05189ea8abb))) (q (q (w 0x8d24c0c1d91301 0x146c2a1423583a6 0xdde1ac83768a37 0xeba1d8c35b0761) (w 0xd7421c43af86b6 0x7fe0e881fe8873 0x1c122a1c4f310bd 0x2284382485f914a)) (q (w 0x229630789489143 0x20fa37dc6fb1379 0xcac427483f8c26 0x25263098a36909f) (w 0x26aa230c5c908c1 0x17242d345c18b82 0x28de0ec8a569357 0xb7a198c33110c5)))) (q (q (q (w 0x17244a648638666 0x272619d89c8929b 0x119a52bc33b05b5 0xcdc5234ac189de) (w 0x2b0e30b8500948f 0x64a562c4f10a09 0x15f42934ac789e6 0x29ae2e78a6a9593)) (q (w 0x180a532c48714c9 0x18840004acb8b9e 0x188e31180008c43 0x230ec61d0001) (w 0x18a40ef40018c3e 0x18a631581de8c3f 0x77a315c62d03bd 0x18c40ef462d8c5e))) (q (q (w 0x18be321836083bf 0x18721b0c64506c1 0x1994314461d8cca 0x18be332862e8c53) (w 0x18aa000c6610001 0x197c316462b8cc2 0xd8632f83608c5b 0x191a310c6590c41)) (q (w 0x18fc31146318cb2 0x75e0eb800e8c47 0x3a0f2c1e5001d 0x76400741dd83ba) (w 0x76e0ed800e83b3 0x3a0f1c1e3001d 0x1c4c007463f8dae 0x191638f800e8c87))))) (q (q (q (q (w 0x3a323c71b001d 0x1c8c00746598d6e 0x198638b800e8cbf 0x7ca007c66d001d) (w 0x2c0f94007800e 0x3600681f28017 0x217a0f9c51d0a2d 0x182c42745179146)) (q (w 0x19b62e1882a8ccb 0x24da35bc4f714d9 0x160442846d7866a 0x1c5e0d48a468e27) (w 0x299238dc4f714d5 0xdc41f7471f8b9e 0x20ae2c186028e47 0x9340f3855d0b39))) (q (q (w 0x21462bb884f92aa 0x2a5a42fc3131101 0x45c52b48818766 0x24de49586029147) (w 0x165c2ce824d12a9 0xc6e18d8624849b 0x57c0d1804b0301 0x291e19083548c4b)) (q (w 0x61407182c90205 0x2902532c1a10302 0x1c4884a6b89da 0x2b360058a6d801a) (w 0xd5417b82f10536 0x180a567c73706a6 0x151c52a4ad18b86 0x151c4c1859c95a7)))) (q (q (q (w 0x2b5608b81969307 0x169256bc1610db1 0x160c5584ad98a2a 0x231639b88c49563) (w 0x180a56dc9eb0345 0x41c23d4add8afe 0x29ee2d78a7a95bf 0xd2a570c02303ad)) (q (w 0x16f44994ae38392 0x2b9e04a81a495cb 0x28f2574c5af1555 0x15b42f44a3d8362) (w 0x2bb6462850c95d7 0xa6c150831f14d9 0x29b639b835706a6 0xaaa577c1070349))) (q (q (w 0x2bc61ab83530492 0x2bce2f4830d06a5 0x1cbc2c28abd0c05 0x2bd63a0873f0b7a) (w 0x2bde0b481671221 0x23f408581b10325 0x13440aa8af70db2 0x29ec41683e7070a)) (q (w 0x2bd420a84130cde 0x143c39d81f30e86 0x11fc39f8741118a 0x1a5424a87310892) (w 0x1cdc1b78aed0952 0xe1457b84d091fb 0x1d0c53d882d07ce 0x23dc516841303e6))))))) (q (q (q (q (q (q (w 0x143c23f84950892 0x1cdc1b7873f0a1a 0x231647e8741118a 0x180a47bc5151591) (w 0x29ee39888fd8b8e 0x2a8a57ac5c50c05 0x16b42ef4af98a8e 0x129c5764afb85c2)) (q (w 0x231639b836f118a 0x602576c4a70a19 0x11f257ec1a10272 0x192c1bb4aff804a) (w 0x192e39b8acc86ef 0x146a561c1c71585 0x47c23b42118422 0x2b3611281508a37))) (q (q (w 0x2c061be85490a61 0xd52581c0270409 0xdf42984b05854a 0x166c1cf8598960f) (w 0x2c2e152859c9613 0xefe1e083bf07bd 0xf7c02380110c45 0x8442ea401187c6)) (q (w 0x18bc32d80478ba6 0x16a416887268423 0x1694070843885a3 0xc7c00540e18b4e) (w 0x4940908a728c5f 0xb44232465b8dee 0x1bde2d7894a85a3 0x252e29d83990a65)))) (q (q (q (w 0x11ea539c3fd0a09 0x46c4884b0d870e 0x257c2874b0f8242 0x2c4e1d1824c9623) (w 0xd4c0a888fb02a5 0x2c4424a850c91f7 0xd8c2a4824c962b 0x2c664958a42962f)) (q (w 0xc1a58dc4dd0a05 0x58435c4b1d82aa 0x2c861b289f0963f 0xdba591c2e1068d) (w 0xd5a592c4e909ce 0x2a044c14b27854a 0x18ac31b82349307 0x18de0928b0c846b))) (q (q (w 0x19ba540c3fd0a05 0x196c34a808f0396 0x1b640d088750346 0xbec47d48758e62) (w 0x17962f285629653 0x180c595c5c90e4d 0x1cec2c2873f165b 0x2cc60b081a0965f)) (q (w 0x14cc298802b0409 0x128424b836e9667 0x2cde2a68530966b 0x2a8a583c54d160d) (w 0xdba59cc531072e 0x1c9a59dc4b30956 0xbec1ab4b3d822e 0x2d0622b89f0967f))))) (q (q (q (q (w 0x204a5a1c547154e 0x27c2409c451079a 0x178a5a2c3650aa6 0x2a845994b4785f6) (w 0xf6c2f280e09693 0x2b02106c20d06ea 0xe7c4f843db8216 0xb2c2dd45e586ca)) (q (w 0xd941b488c49697 0x156c0f485ba969b 0x2d461898982969f 0x68a5a9c39d162d) (w 0x151c39c4b55813a 0x2d5e39d85831256 0x70436c8b1f10e9 0x1a542808875836a))) (q (q (w 0x29ec23f845d094a 0x1cfc3998b57163f 0x2d6e1c0853096b3 0x19bc5aec16116a9) (w 0x7040e586d90d72 0x2d2c1a94b5f836a 0x1cac17d85dd16c3 0xdbc1d983f30a8a)) (q (w 0x2d7c34a84b30956 0x2c7c39f44b38e6e 0x2bdc59e86d8963f 0x295412683c909a2) (w 0x2ab257bc7370b2e 0x2d8e597872f0966 0x19bc25581cb0d29 0x2d8c204841706de)))) (q (q (q (w 0x24ac39c8b53155a 0x2d6439d8b1f0b06 0x1ccc597872f0e6e 0xfbc1cb8a968957) (w 0x1ce428a8526955b 0x2c7e1f7889b06e2 0x18e25a9c5b70bbd 0x11ea142c2850c52)) (q (w 0x1ce2314c383105e 0x7cc5ab858316b6 0x2c0c29d46398e76 0xe045ad854f08f6) (w 0x2cb45ab8b48905f 0x12ae255873f03e6 0x12ac39c882b0e75 0x102255c73f1656))) (q (q (w 0x11ea581c357043a 0x2c3c34a465b8cb6 0x2c3e23f849308f6 0x2c3e58780030409) (w 0xfd4595c0230409 0x2a24596c2190702 0x2d6c29d8219161e 0x12ac3a087330702)) (q (w 0x2d66597872f03e6 0x1a543958965159d 0x16bc2808b5f0a8a 0x1cbc1f98b190e86) (w 0x20f24b2c73f165e 0x16f43a1824d0b5e 0x1cbc4b283b31632 0x24b4544873f165e)))))) (q (q (q (q (q (w 0x12ac3a0873316b2 0xee4410865a92cb 0x1a5439b83ef0766 0x1ce232dc45d10ea) (w 0x1cec4b288759056 0x1cfc25587410b7a 0x259608c8ada8957 0xfba544c3c71431)) (q (w 0xf242cb4adb8732 0x10242a3889b16b3 0x266e204899a96c7 0xdbc20785530499) (w 0x2d9e207888896cb 0x12d25b4c3b31135 0x68a5b5c36306d2 0x213a02dc3f700b6))) (q (q (w 0x2d64126484f8792 0x15de427857696b3 0x2d6c29d88391659 0x24ac57a48398702) (w 0x41c53f83f6909f 0x11fc239847b0992 0x1cbc39983811072 0x213c39c8a7b165e)) (q (w 0x151c5ad48399256 0x17143a0873914f7 0x14f41264a7f8b7a 0xfcc1b883b30a4e) (w 0xfb42684b2d87ea 0x18e43014b6d88fa 0x1cfc0f9883914fe 0x2d6a5b7cb2f0e5e)))) (q (q (q (w 0x180c2c18739107a 0x1cec5b787410b5e 0x1d0c0f9883914fe 0x20f6597872f0e7e) (w 0x2d9421d899d09a1 0x1e40aa8b2d0812 0x2c7a4cec1970326 0xe0c4f8885d0a7a)) (q (w 0x11dc23d843b0992 0x1ce428a899d020e 0x1cec39b863914f6 0x1cbc39f81f314fe) (w 0x152c5874639965e 0x21761c08b5b0a76 0x217439c851501c1 0x16bc24788cb0ca6))) (q (q (w 0x20f423f86390e82 0x1cb439a873114fe 0x1cbc26c84d509a6 0x7cc41c873b165e) (w 0x1d0c39f87330956 0x18e647e873e81c3 0x14c41b88b3d1581 0x18e42c18b570e72)) (q (w 0x1cfc2e381f30e76 0x174c1c88ac08c73 0x163c39687350422 0x16bc3018583167a) (w 0x136426a86390e82 0x12ac0f988390e76 0x3842e387430e66 0x2d2439c46398e7e))))) (q (q (q (q (w 0x24b447e858316ae 0x38422e863908fe 0x1cfc399873b03e6 0x48c21f8b6c81c3) (w 0x18e60b081a313d6 0x2bda329c5c7126d 0x41c21981a707d6 0x1cfc2e3846708c6)) (q (w 0x20e61c283710a8e 0x14c241ec0a314d9 0x194c0f985471072 0x1b6431c873102c2) (w 0x134c26e86b901c2 0x12ac39f8b2f0e5e 0x69a41cc7330e86 0x10cc08384d107da))) (q (q (w 0xe44168853108ce 0x174c10885d50a7a 0x14942e3872d0e6a 0x7cc41c87410b5e) (w 0x1cc40b086530b1e 0x1ae407086d90c72 0x2cbc39784d309ba 0x12ac26a84d90e7e)) (q (w 0x1cec43a87330e86 0x1b6431c87310b8e 0x134c26e86b901c2 0x12ac39f8b2f0e5e) (w 0x682168c7330e86 0xb44243869512ca 0x1cbc26986390e62 0x38436c8161165e)))) (q (q (q (w 0x12ac3a184dd0d72 0xe1429c40e18e66 0x11ec0778ab685a3 0x3ac52f45398702) (w 0xe8c416463981e2 0xbf42f146538a62 0xdec59b48398a9e 0x21d6109820490bb)) (q (w 0x12ce0f984b31691 0x1d0439884a5105d 0x24dc417c5bd0b8e 0x2d7c34a873f03e6) (w 0x2cbc397873301c2 0x12ce2a384b2925b 0x134232dc3810cb5 0x10cc1d98aaf15ae))) (q (q (w 0x14f4231824d10a6 0x1cd410885d30722 0x38427e84d30e5a 0x137435c84d909aa) (w 0x12ac3a18b2f0e5e 0x1b62108c58f0e66 0x93c436807316aa 0xdbc07e81810306)) (q (w 0x1cdc26883b90766 0x1cc21c8cb5f0d2a 0x1d042d7865b0422 0x7cc41785250966) (w 0x3845af86950e7e 0x2cbc39787330e86 0x3bc4f54211925a 0x5840d181a10722))))))))) (q (q (q (q (q (q (q (q (w 0x103c33781b90db2 0x134c4968211082e 0x1d0c26e86b901c2 0x2cbc39787330956) (w 0x1b6417b883c8423 0xc7c190886d0c96 0xe462a2872b159e 0x19bc0dc8a630db1)) (q (w 0x160c1c88b2d082e 0x1ce42e2884f0a2a 0x137435c873b0422 0x12ac0708b5f0d2a) (w 0x1cfc597872f0e66 0x139428740e18e86 0xe4618f817e8423 0x138c4a28b190e81))) (q (q (w 0xfa4287873701c2 0x2cbc39780e1169a 0x2c4c46244ab8e6e 0x12ce39b8b4d07d2) (w 0x12ca2a2c44109a1 0x2d341f484ab141a 0x1cdc597872f01c2 0x12ce39b8b448957)) (q (w 0x2d341f484ab0a21 0x1cdc597872f01c2 0x115c1b740e18e7e 0xdbc1e985968957) (w 0x196e15888628c97 0x384337c6090e85 0x1b662a385308d73 0x251425384e31621)))) (q (q (q (w 0x181c302873d0e82 0x1ae439987430e6e 0x101c4a246b981c2 0x181c259873c8e57) (w 0x3843a186050e82 0x142c27084e306de 0x38439b866f0e66 0x283c4af44b38d72)) (q (w 0x12cc39b86070e7a 0x1d0c30487330d72 0xbe42f140e181c2 0xd4c22b8b4a8967) (w 0x23c4ab466f8bbe 0x1cd62028b1a8d73 0x16ea39ccabd01c1 0xb2c2ee473b88a6))) (q (q (w 0x1d0626e85ea8e7b 0x6923a1c5f50bd1 0x3bc0eb482f813a 0x16143a5483d804e) (w 0xe04424484f8eae 0x57445c486d908e 0x24de24f847a925b 0x1d724b2c83f0d2d)) (q (w 0x1640ec499d85da 0x283e1498272941b 0xe0c23d84491065 0x57c4964a6d92f2) (w 0x5640ad8622925b 0x13b4275836e94ff 0x3400588b8955f 0xffc3384abd8ea6))))) (q (q (q (q (w 0x15ec1268758959f 0xe741d183630eae 0x8c134887495af 0x14d43ac859d04d3) (w 0x1d543ab81f30af6 0x1d2c1fa87570b06 0x1aea43ac7570b0a 0x94c128818712de)) (q (w 0x1d7c4aa87450b5e 0xdbc2288455099e 0x14ec134859b0792 0xfbc56b85f10ea6) (w 0x1d742c2874b07ea 0x15ec3ac88750a8e 0x1d6c3ab85830eaa 0xaca43ac74f03e6))) (q (q (w 0x4b44aa80f303da 0x22dc22a8449099e 0x166c1e4836f14a6 0x7cc43a853b04d2) (w 0x15ec3ac8ad70ea6 0x22e443e85830eaa 0x15c2c387270156 0x16143a583f507de)) (q (w 0x1c55e48758eae 0x2af604b827292df 0x9c257bc29704e1 0x48c45c4b0f8516) (w 0x69a58cc47d024a 0x69258fc1670232 0x2c7c45c8b2f823a 0x151c0f98530966f)))) (q (q (q (w 0xee458c8b370976 0x161c393887d0e02 0x112420985830eaa 0x15ec3ac840906de) (w 0x1d2c3a98ad710ea 0x1b6a25dc7570b0a 0x105c33884bb1506 0x104c3a7847f0bfa)) (q (w 0x16143a583f90be2 0x21d43ab857b0eb2 0x21d605283f68977 0xa5426e8ac30e8d) (w 0x59413886bb0ebe 0xdbc22484d100b2 0x11fc20984090e9e 0xfcc4098ad70bfa))) (q (q (w 0x1d5a541c753014a 0x2a0c58cc7590af6 0x275c10382749507 0x2a0e1dc8a82966f) (w 0x2a0c39385870ead 0x2cf6209850e9507 0x2d263ab857b0eb2 0x9d2504c4511411)) (q (w 0x14bc5a6c2731302 0x28245a44b57849a 0x1c9a5a4cad70ea6 0x15ec3ac858716ae) (w 0x2a0c3ab85830eaa 0xecc25d83e707da 0x214c134853296af 0x12d4204854707e6)))))) (q (q (q (q (q (w 0x1d6456b875306de 0x7cc5a483810af6 0x1d5c2c1875516ae 0x29dc35d4b5f8976) (w 0x13440b381630db6 0x2d5c3af8b5f0892 0x22e42fe85f108fe 0x1d5c2c18755070a)) (q (w 0x2d243a78a830976 0x204c56984b494ef 0x1d4c5a48a7708a2 0xe042bd875915ae) (w 0x12ec3ab85830eaa 0x29de14b82728977 0xfd225dc4bb109d 0x289c25c4a83815a))) (q (q (w 0x25be3a9896e95a7 0xd5a56bc4150a1d 0x2d5e14f8b4985ee 0x2d7e18f82f106a5) (w 0xd4a5b6c299148d 0x8745264b6f863e 0x25ba526c0d301aa 0x29725b8c321063e)) (q (w 0x2dce06c8225074e 0x2b3a5bac219040d 0x2b3e393887d0136 0x6040c1824f00e5) (w 0x1d64200867096ef 0x2dee18b897096f3 0x2df60758a611171 0x2dfe17882f712dd)))) (q (q (q (w 0xd1a5c0c37b06dd 0x9d25c1c6010be6 0x13345454b8583ea 0xe041fb80530e1a) (w 0x18e64d987050c72 0x26f25c3c1c50d65 0x17f4300826303fa 0x20b457488d29713)) (q (w 0x11cc23f8b350de6 0x10ec37789b307ce 0x1bd4382891706de 0x234a5c5c1f30de2) (w 0x1bcc4b186391046 0x11fc4098b3509a2 0x2e3638289170be6 0x22ac2d6894d1379))) (q (q (w 0x2454564853f0de6 0x11cc55b837111a6 0x1b743788b8b171a 0x105c1b786ef0876) (w 0x245c2fc840b0822 0x1c32564c9b30e0a 0x24c5c5c4d101d6 0x245c45583f308ae)) (q (w 0x11dc54289b31136 0x17e447b4b8d8e0a 0x14fe37886f30a7e 0x26cc44d88d313a6) (w 0xdc437787051592 0x2b243828473171a 0x14fa47bc91706de 0x23dc59a89d30e46))))) (q (q (q (q (w 0x2b244d9889b11a6 0x14fe48b86ef0e0a 0x25ec0b183170d65 0x298436e82310e1a) (w 0x13444e98155150e 0x2dec4e947239366 0x2c9435985f30dba 0x20744e7872309a6)) (q (w 0x1bbc48b86f50a7e 0x1c1444489b31592 0x159229fcac91366 0x24c1f947238462) (w 0xfc2444cac91366 0x29c247bc3830132 0x17f42688a55122a 0xdc444d88d30bf2))) (q (q (w 0x245c38289b307de 0x2dee36b89d292f7 0x5540b186dd0d66 0x27c4e786f512f6) (w 0x26cc21f853f07e6 0x1c3229fc7051592 0x1c1447b853f1112 0xfd229fcac91366)) (q (w 0x2cb2444c3830132 0x245447bc5f90bfa 0x2b241fa838111a6 0x14ea596c7051366) (w 0x1b742bb895d03ea 0x1e44e98b1303e6 0x11cc59a809f139e 0x2cb41f689170766)))) (q (q (q (w 0x2b24444870d087e 0x26cc29f83b90e0a 0x234c48a8a4a92bb 0x26cc1d587050702) (w 0x274c4ae86ef0dea 0x2ba43784b138a7e 0x11cc23f8b350de6 0x22243864ae9887e)) (q (w 0x2b24382891715d2 0x14fc4d983b90766 0x2c4c37a895d0dde 0x2cd40f9865295d3) (w 0x245c444870d0a72 0x234a444c9b30e0a 0x2574589888915d2 0x2b2429f83b30772))) (q (q (w 0x2a2c5c5453f9366 0x2532444c9b30e0a 0x1bc448a86dd12c6 0x1c142398b35137a) (w 0x14c268495d922e 0xee41f783f71026 0x222640988889517 0x25741d983ef1516)) (q (w 0x1c1448b847308fa 0xfe4283495d9366 0xf5c12580708a0f 0x15ac4df40718b36) (w 0x25c4377850700e2 0x1acc18b81c509ba 0x268a038c5f30cd6 0x1c459a850792c6))))))) (q (q (q (q (q (q (w 0x58c36e86f10d66 0x14fc373891709a2 0xe0c38689d30dea 0x1c144ae847f1366) (w 0x25c454a86ee80e3 0xf4c48a86dd062e 0x1144592836f0d66 0x11bc03884d31436)) (q (w 0x245c2fc85fd0be6 0xde41b889d30dea 0x1c64d9870512ba 0x25342d689ff12c5) (w 0x1bc448a86dd0562 0x1c423b8107137a 0x1c638285f90c02 0x141c29fcb410bb5))) (q (q (w 0x17f423785270a7a 0x1acc1b886f50bf2 0x1c144d98379164a 0x245437886e7122e) (w 0x25c44bd86ee8a0f 0x1b7418b85071436 0x134c4e986f50be6 0x25741bc8b250d66)) (q (w 0x131c48b87051366 0x9d436b89ce8a0f 0x17e42fe852d03ea 0x1acc37a86dd06e2) (w 0x59402c8053122a 0x1c428384d102aa 0x26ca038c95d13a6 0x292c377450791ee)))) (q (q (q (w 0xf9c1f689150a0e 0x26cc4ae80710756 0x22aa038c9d30dea 0x26f2283c9f1169e) (w 0x22ae2fc85ab0562 0x23de05280ab0e19 0x1bc448a88ab0db9 0x193a038c0710866)) (q (w 0x15c41d782b90c56 0x16942d581f90ade 0x180412f85650ad2 0x7e611885f90bfa) (w 0xae6239883d08f5 0x2cd437989630ba5 0x14ec29e82b908fe 0x17cc37881f30a62))) (q (q (w 0x1bac1c089170bf2 0xee41d9870500e2 0x10fc26845659366 0xae401188130e1a) (w 0xe041fb889b122e 0x159431c89b30e0a 0x14ea2b7c0710dd6 0xe042b7857183e6)) (q (w 0x1c1403886eb1366 0x1c141c085708adf 0x18ae4d980710dd6 0x180436e895b13a5) (w 0x2944e780790bfa 0xe042b283f70ade 0x26cc03886eb0e0a 0x14ea038c62b03ea))))) (q (q (q (q (w 0xbac0f98565930e 0x126424b89b90faa 0x26f408385f90c02 0x1c42798381156e) (w 0x15be4d9870514be 0xdbc1d988891135 0x15bc0f985310746 0xe0452f8ab71516)) (q (w 0x15be4d98705122e 0x2a2c23e888907dd 0x245c4d9870508e6 0x18e615887688c57) (w 0x41c2fc860105b6 0x26f459a87d505d6 0xecc41089b908fa 0x13cc48b89b30c56))) (q (q (w 0x1f4c382847300e2 0x15a2315c07109e6 0x2dec36348898462 0x1da43eb815502c6) (w 0x15da4a6c07109e6 0x91c138457787ce 0x24722c9c9550b26 0x2cda48ec1e70516)) (q (w 0xfac2c9891d0476 0x13444a689cf10a2 0x16bc55587d10aee 0x11fc59a84510faa) (w 0x1f4c1bc891708ee 0x1c342b788d306d2 0x1c144d9862b0706 0x15de03884f30fae)))) (q (q (q (w 0xb6a2c9c5af1355 0x2a72428c5f90c02 0x164c3ea885105c2 0x41c23789bd0562) (w 0x17f43eb87690aee 0x1c1431583710bf2 0x245403884f30fa6 0x25b22bbc56f11a6)) (q (w 0x2a722c9c4d309ce 0x24541b885f90bfa 0x125c315856f11a6 0x17cc57548518e0a) (w 0x2044b5491d862e 0xa6c4e783b50462 0x166410d800b0516 0x105c33e85e90ad6))) (q (q (w 0x1b1c18b891d0fa2 0x16dc268816514c2 0x17cc2ed853f0b5a 0xee442884970fae) (w 0x1c427987051366 0x29c44e98577122e 0x24541b885f90bfa 0x2146315856f11a6)) (q (w 0x1c427985f30b25 0xebc4ef45938b5e 0x232c13a864d139e 0x149c296854103ea) (w 0x26cc1ec85f90bfa 0x1c427987c90f2a 0xc5c2f585e90786 0x14c02c81650d8e)))))) (q (q (q (q (q (w 0x1f542d7859309a2 0xee43eb876910a2 0x274c48a8577008a 0xdc42b788d30be6) (w 0x13cc3e989b30c56 0x26f21e1c44300e2 0x1da418b87d3134e 0x110e03884f30fae)) (q (w 0x13440b281630e19 0xdbc1d98383164a 0x1c1431583790786 0x110a1e1c9b3122e) (w 0x1da41e186c702ae 0x98a1e1c07109e6 0x95c40685fd0c02 0x110c05289ce8887))) (q (q (w 0x1c341d983ef0816 0x194c0fa8023166a 0x245c41980790a76 0x10fc03884f31366) (w 0xf0c382846b0876 0x23dc41944438b1e 0x10ec21f89b3122e 0x149e1e1870508d6)) (q (w 0x24c40681f90ed1 0x1f244d983d9008a 0x273c3e984330e16 0x234c48a89d30a4e) (w 0x1c427981f30886 0x2e244e741f98786 0x20340f9844311a6 0x26403884f30a4e)))) (q (q (q (w 0x10fc4d981f90e1a 0x20cc03c87050786 0x11ac21d89b3122e 0x27620fcc3c30e0a) (w 0xe8c46989150bfa 0x274c0f9836f1602 0x1f441d583b31062 0x26cc48b843b03f2)) (q (w 0xf0c382807109e6 0xfbc5b3885a8887 0x11ac0fc87d10886 0x1c427989b3122e) (w 0x7e638283c30876 0x20344e9884b0ed1 0x8438680a5139e 0x180423d83f700f2))) (q (q (w 0x1c141e1843f0bfa 0x10243e8840b03f2 0x110e03884f31366 0x1f4c21988ab0ed1) (w 0x245403884f30786 0x26cc221838111a6 0x1c141e1843b06de 0x1c8c3b44443922e)) (q (w 0xf5c4e989150ad6 0x234c052804b139e 0x18a444d83f30e1a 0x245c2fe836f0886) (w 0xf0c21d843f1366 0x7e403884f30e0a 0x1da411889c08887 0x1c3405289cf13a6))))) (q (q (q (q (w 0x1f4403c80210822 0x2d9c23d83f707de 0x13cc4d9844306f2 0x1c141e1843f00e2) (w 0x13241e1407183f2 0x1c61e184bf00e2 0x276c0fcc12311c9 0x95c28b80ad0142)) (q (w 0x6821e1c071014e 0x48c4fc44118246 0x276c50b8b4c8887 0x1c44d6844302d2) (w 0xd1a28bc4cd0786 0xc4430085f305ce 0x14b617382da8a4f 0xf0c03885170345))) (q (q (w 0x145e09288928787 0x2d320edc0ed03b5 0x79c11d4541804e 0x15be5a68b37040e) (w 0x2d3401584cf0e01 0x2cdc02c856e8aef 0x9d402c8b4c8adf 0x18ae43383f48b27)) (q (w 0x19361c189790e02 0x68c092816913b5 0x26b40388443034a 0x17e4300852c8887) (w 0x1c16141885e8a5b 0x1c40b4816713b5 0xeee1dd84d08e17 0x1c3603888790785)))) (q (q (q (w 0x9d23e4c1f505bd 0x15dc406c1d903ae 0x2b4386816902ce 0x19321e1c0710786) (w 0x16622bbc0ad024a 0x17459b464d848e 0x1c361fa83f30702 0x81202dc0a300b5)) (q (w 0x816298853b0432 0x149a428c2310f9d 0x70c51c4527837e 0x72440f485b84f2) (w 0x219e0b4897c903f 0x2b8a428c8510ed1 0x68408c86a305ce 0x227c3a786010be6))) (q (q (w 0x19f413c83d90152 0xf0c3998071013a 0x1a8a44fc0710346 0x694038811d0a4e) (w 0x219c3b486c70152 0x227c3a7807102c2 0x25442d867c8a4f 0x58438587690d8e)) (q (w 0xf0c39980710be6 0x264431c852c90b7 0x41c08f89930d46 0x26b4221885b0342) (w 0x1cca293c0710a4e 0xc12296c3c313c2 0x14b413b8355061a 0x264431c876910a2)))))))) (q (q (q (q (q (q (q (w 0xf0c39986011326 0x149c3c0844300f2 0x94266847c8a4f 0x1f5a296c70b0336) (w 0xf0c39981a31272 0x1b1a31cc7cf00e2 0xdec2688b25140e 0x27143e6820507da)) (q (w 0x1da43e981f30562 0x1f2c30087d710a2 0x1e43a783c30e66 0x224c43381a101de) (w 0x149c31c80a90146 0xac437f452780e2 0x1a8409186928c73 0x1cce1c0853a8e17))) (q (q (w 0x1bfa428c231106d 0xdba42dc5f90cb6 0x2a3c43d489f86fa 0x6940b48167099e) (w 0x281c36248ab8346 0xfb41bd84d1164a 0xac44e287bd040a 0x59c0d0874d01de)) (q (w 0x22ac03c80a91142 0x1f0c3e381f30462 0x1eec39888d50f7e 0xf0c0388601135a) (w 0x812450c52709de 0x271432188d38702 0x77403c83c30df6 0x1bfc4f586610462)))) (q (q (q (w 0x22840fc80a90146 0x14b403848d580e2 0x1b0a296c8d51142 0xdf42688b25140e) (w 0x27144a3820508e2 0x5c437d80570562 0x8c429681a10042 0x28c44c8899503e6)) (q (w 0x23543d4872f0eca 0x13c41e1860100f2 0x1c445081f90a4e 0x216c0fe86428a4f) (w 0xfdc45c86450702 0x133c08381251222 0x110c0d181a502d2 0x1c445081f90a4e))) (q (q (w 0x9f433940718786 0x110e4bb85de8787 0x1f6a293c3cd0861 0x14b628e851f16b6) (w 0xe04500862b14bd 0x112423588328c57 0xd7c28c89608df7 0xe8c1cc847a8a33)) (q (w 0x216e11883048e5f 0x228601180250a75 0x235600180090255 0xfd22e0c2b10b81) (w 0x23de207824d0732 0xe32488c5470a65 0x13ac1f44915881e 0x25fa48ec511122f))))) (q (q (q (q (w 0x2a449a4939821a 0x17e42f98932928f 0x2536395850e9267 0x2b624aec0710a1a) (w 0xe641c6496b8bf2 0x132e52684ca92db 0x68a4bbc3970719 0x18c4b0497982be)) (q (w 0x14542d3406180c2 0x214046866a80c7 0x1b8c040867892c3 0x236c3a3496192c2) (w 0x184c5394825904a 0x25ee046819691b7 0x25f608b85cf08c9 0x1e0436f81b90ce9))) (q (q (w 0x1b8c0ab86c292ff 0x55c36749918eca 0x1b1a4c9c7730dde 0x1854402499582ae) (w 0x1a1c149878a9347 0x2c0038644934f 0xa1c00349ab8fce 0xcdc3a249ad851a)) (q (w 0x1db400643378676 0x2c00386fe9367 0xccc4d9c9b30eda 0xccc37f49b992de) (w 0x474050887f137b 0x26fe12b81a10346 0x270608e80a70349 0x5a44dec9bd1171)))) (q (q (q (w 0x26fe4df89c1138b 0x2342443c8870db5 0x221c4df89cf82ce 0xce44a949bf866e) (w 0x1d1419a872692a7 0x26fe4df89d392a6 0x1c0ec81d704d9 0x14c57049d98016)) (q (w 0x221a4edc27104da 0x344ec49df866e 0x1c005863e93b3 0x2786374800d0dd2) (w 0x1c005800d1121 0xa2c4ed49eb8f06 0x27fe053889093f3 0x16642ce83cf12a9))) (q (q (w 0x1d1c1998760940f 0x28405381e4942f 0x27fe05089fe9437 0x9b21c4c94b0711) (w 0x15c2518c21b042a 0xdc0a543898712 0xffc20287ae9473 0x27b60b489ec949b)) (q (w 0x182530c1690dfd 0x10fc52f40318062 0x297e4218a1680c3 0x26f605380a11379) (w 0x48c4e2c1251389 0x21fa539c1a50346 0x1c9c53980a703f2 0x81a43fc333066a)))))) (q (q (q (q (q (w 0x9c413680a7042a 0x2a3e0fc89bc94e7 0x2982208c15d0821 0x6940d18123024a) (w 0x21fc3a28953151e 0x143c1e8818890ff 0x284007495389da 0x1ec2530c0a70136)) (q (w 0x16bc34349e393c6 0x14543aa4a8f8d16 0x60c1ea8072952b 0xbe41ab4aab82fe) (w 0x11dc54281269593 0x2b86101827295b3 0x2b8e20d842106dd 0x2ba6010802704e5))) (q (q (w 0x10b62168363085d 0x8ea217c3690851 0x28c4575c27300aa 0x28c610d821503ce) (w 0x2c5a589c03b0295 0x166258bc36512be 0x1e41384b2d8a8e 0x2d3e4af850a9683)) (q (w 0x157a5bdc42306dd 0x2e262ec82230746 0x2e2e20a809f07e5 0x11fc24285e30de5) (w 0xc940f68326971b 0x181c2b68442864b 0x1f5c307880a864f 0x222c3c0444391da)))) (q (q (q (w 0x122434b488b946a 0x17ac3af48ed8eba 0x25bc1438355061a 0x176c17c82f30b5a) (w 0x134c2fa839f0bc6 0x10aa2d6c5110a1a 0x27542a380ad0136 0xa1c1aa824314e6)) (q (w 0x176c2ef82f312de 0x16b41b784571476 0x1d4c50285110a1a 0x28d643f874c8b5b) (w 0x11fc2d6874f090e 0xac15c4b8f93be 0xcac5c787469723 0x2e3e19983350e4e))) (q (q (w 0x28d25c9c39f0abd 0x1a5c4ef8b8f11da 0x122435148ed8666 0x121c3ea4a35890a) (w 0x1a8251aca350d5e 0x12aa5c7c7b70926 0x1444502850d073e 0x2e560b481a68957)) (q (w 0x2e5e1b283690855 0x2e660b3816903ad 0x2e3e51a8b8f0f89 0x2e6e27183b709a1) (w 0x2a4a5cec3b909a1 0x1aa25cfc4730732 0x1f4a5d0c7cf090e 0x27625d1c6ad090e))))) (q (q (q (q (w 0x1541364ba584a2 0xe2e1f5838a974f 0x102476c9bf11d9 0xc7c4f04ba98742) (w 0x2943864bab8642 0x2e9e5d382728e1b 0x2eb61b18a531109 0x2ebe10f821904e5)) (q (w 0x281a47bc36311ed 0x6a45544bb18aaa 0x2ece17d83529553 0xe6623983990bc5) (w 0x213433581cf0dcd 0xa8414d896e909b 0x1d641fe874a976b 0xa6414f896e976f))) (q (q (w 0x143c24a83e89773 0x2ef645b85109777 0xc5c5dfc157060d 0x2f0e07d81529783) (w 0x2f0a425c5871095 0x28225e2cb3b05ea 0x13d43a68bc78936 0x22e25e4c0710ea6)) (q (w 0x15e25e5c119023a 0x21344bf45798a42 0x217e305885e909b 0x25c24b9c60512e5) (w 0x13dc4be49718c0e 0x25fe08e8ae692fb 0x2d124dec9bd13bd 0x13dc56a4b4586ce)))) (q (q (q (w 0x236e27888da95ab 0x2a020eac1d50a31 0x12841cc45198c26 0x1286277871e8733) (w 0xf6a277c60515c9 0xc38643db890e 0x1c1630a87048e1b 0x2a32255c51f0955)) (q (w 0x79c5d8471f8b9e 0x2a360f88bc49503 0x179a521c6051485 0xd8c4404ae58c0e) (w 0x2b763098adc9103 0x1d025d8c60b0bd5 0xcb455f47418c12 0x2a7e1958a9e957f))) (q (q (w 0x14125e2c57b1575 0xcbc41d4bcd8c1e 0x15962e185649077 0x2ca195c32b16a1) (w 0x4b2058c0b10006 0x2b52059c129000a 0x13c428c41298676 0x14662c38722825b)) (q (w 0x2b7237bc60d0ded 0x182458d44f189e2 0x20ae2e2882a8e47 0xcaa30ac6151075) (w 0x185c4c1432b8c2e 0x1f5c0d786d48c2f 0x260e0108afe9077 0x1a5a56ac31d1761))))))) (q (q (q (q (q (q (w 0x17d428281cb137e 0x26c33888ed0c02 0xccc4ef83350e4e 0x2bfe2ec859895bb) (w 0x9cc4df80270255 0x6940d180eb10fe 0x26fc4b24b1b93be 0xa4c14a86710eb2)) (q (w 0x1c9c52f88ed0c02 0x692476c333066a 0x27544dc4965804e 0x2d4410a827296a3) (w 0x23b41ab83550586 0xccc19a872714be 0x23b6199874f15ba 0xc7c07c815d1555))) (q (q (w 0xbc0184aab8012 0x1be43a480bb0172 0x36c15b82770ea2 0x26e455586bb037a) (w 0x19c44ef8287051a 0xcd43938a5f0526 0x277c50e80790666 0x4ac46a85408063)) (q (w 0x277c0d2845d0173 0x1c9c34b8031137a 0x1d3215bc333066a 0x68c0d282b7138a) (w 0x1a5c01889bd13be 0x26fc19983350e4e 0xc0c4a285ac8063 0x3bc2688a3109c6)))) (q (q (q (w 0xd54161875301d6 0xf841d589bd137e 0x21f42ff860100f2 0xc41ab88ed1636) (w 0xcd439389df14be 0x2c6c4de88e50666 0x277c19a87270062 0x24ec1a840318666)) (q (w 0x9d402e8980856f 0xfe41f982730b5b 0xa4c14a8b7891db 0x23b43a58273137b) (w 0xccc19a872714be 0x26f458d48ed8062 0x297c19a87270062 0x14bc5ba49c58666))) (q (q (w 0x2df40d14add8056 0x1d2c1fa802b034a 0xccc4ef88ed138a 0x2e92015c03107f2) (w 0x22a42cd859d0446 0x10043ac835706aa 0x21f404d89bd0ce2 0x1d4c01883f90056)) (q (w 0xcd452f89df0e4e 0x17d453a402b8666 0x1640d140318c02 0xcd64a285108667) (w 0x1c0243ec31712e5 0x1662476ca1f122a 0x9b248ac51f0a42 0xff456249bd95d6))))) (q (q (q (q (w 0x2b160e086be938b 0x157a4edc05913b5 0x25e22afc5331296 0x14c0eb494b8142) (w 0x2bae47281a1034a 0x1d0258dc24f06a9 0x2ea3a0c3170b5e 0x151c2ee407f80fe)) (q (w 0x19f420087a48177 0x2de604d81a496a3 0x2c5bec00d1019 0x26b6143828d135a) (w 0x1c005800d0cbd 0x2844ab4ba58fd6 0x2f3e1b88ac092af 0x2f463e185af0f8d))) (q (q (w 0x1fb25e9c4bd08e5 0x2f563f587e70b5e 0x197c44785af1355 0x2f54003800b001a) (w 0x2c00681dc97af 0x75a5ecc51d000e 0x11342dd4bdb801a 0x20142d78800889b)) (q (w 0x2f762d7875c8b77 0xa341a84bdf8eb6 0xe7c56d4be185f2 0x1374096455b8ab6) (w 0x2f8e18e897095b7 0x11dc23e83971431 0xc60e0803088fb 0x19aa2bac5750b35)))) (q (q (q (w 0x12242774be584fa 0x177439d85e289df 0x23ea2eec2f90a9e 0x1cee1ab850d043a) (w 0xfd431480570d25 0x11ec23980ef07de 0x2fa6015869897cf 0x199c13e89af0d2d)) (q (w 0x1e404e86950d56 0x1a9c1fa8a8314aa 0x1a3c2fe86010d4a 0x1a8427a869f09ee) (w 0x1c435288988bfb 0x2fb626183ee97d7 0x1384271836f06f6 0x2fae03886a517d6))) (q (q (w 0x17f25f7c51100e1 0x2fac5f783970746 0x138c35284e106de 0x12f41f745fd80e2) (w 0x22dc5f344bd88e6 0x13841b785fd06f2 0x226403884e30d4a 0x11ca2fec0710d4a)) (q (w 0x12fc35086a5116e 0x138c270836f072a 0x1a7c27a80710d4a 0x138c45b8bef0bfa) (w 0x13d435080710d4a 0x1c2a2fec5fd0d3e 0x1a4a385c45d024a 0x1c352800b001a)))))) (q (q (q (q (q (w 0x1c3304be78d4a 0x2fae3ef800d0016 0x2fc6006800703b1 0x34005800702e1) (w 0x7f43a54bf38f52 0xac1844bf58f56 0x14542e685288613 0x161c3f745298b0e)) (q (w 0x14545584bf78b16 0xac4254ab18b8a 0x2fee2a38b3297f3 0x1d1242dc02b10b5) (w 0x26da5fec02b0672 0x2ffe19c85cd03fa 0x1fca600c0850f61 0x4243504c038b9a))) (q (q (w 0x17342954c05822e 0x172416d4c0783fa 0x8c43ab4c098562 0x1c4494c0b8e8a) (w 0x3a606c00b001a 0x199a607c659038a 0x1ca608c1c50382 0x304e0c48183009a)) (q (w 0x26de01585c9136d 0x9c25c8c0031721 0x305600180230476 0x301434b810b0e99) (w 0x6c40da867c982f 0x306e005800e9833 0x1f32606c7cb1819 0x1d3c3b487cf10a2)))) (q (q (q (w 0x26aa428cbf717fa 0x105c2ce49ab801a 0x307e27c83e4983b 0xb72610c02b1575) (w 0xac1834c23822e 0xb61b8802c984b 0xd1a613c0210341 0x12ca614c2e70366)) (q (w 0x23448d4c2b8a9e 0xac301491b8b1a 0x17242e787c2985b 0x177c25585e2985f) (w 0x31402044ab8962 0x147c2ed4c318742 0x203c3c445238a46 0x7f43f7480f93e6))) (q (q (w 0x27ce131884b0eae 0x30ce2c685870f59 0x294a154c21b0551 0xa4c1aa4c3589da) (w 0x30e60158764986f 0xd5261dc09b15ed 0x16241f14c3d8532 0x3d40994c3f86ea)) (q (w 0x135431840f58c4e 0x189e0e7885e8267 0x8ea18cc3190635 0x248c301431b848a) (w 0x31060388c209247 0x310e26c84d50c91 0x2a92099c4d90265 0x2ebc2af4aa58406))))) (q (q (w 0x5744684c458a66 0x312603c83f4988f 0x68a49ac0991269 0x15ec6104c4b8136) (w 0x313e0528270989b 0x20f2501c15f1405 0xee41f94c518772 0x186262ac09318a7)) (q (w 0x9dc42f461982b6 0x182c015834698af 0x91c5034c598626 0x182c6164c5b965a) (w 0x272c0c7830698bb 0xc4c305802b1246 0x63e3e182b1185e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,67959012582317134502898406325194252306),(21,516155),(22,6124994650490130194503),(24,4612122915973982560281),(30,954875282531164297),(35,7301984406539018407394448899768392),(45,113812742332555),(48,1040449725315334291),(49,4353954082181329248306),(51,7121222421509420777611),(56,1835103),(63,24181431194046605044023303),(87,62871780463815627174445190),(88,927837191354318991),(89,117658348617879),(92,7895994677055496274062),(93,1121530463808970936),(112,95663820357678),(114,121508115734677),(122,64469342855604394662855955021918552082),(148,391843406298734606),(150,508960090381475872),(153,122408351372412926619615298),(184,927821796849270862),(199,35559384460824897714751316541139509279),(234,29922832695026112912244742),(235,91819019944070),(236,94018043199622),(237,98416425255046),(238,124804368777350),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(249,227),(252,14429708435),(255,10847144907794660253702),(258,1040455772025503878),(259,126455112851590),(260,126455515504774),(262,148112384208338605252131698888333815527873684424752051409866317896),(264,15101198493),(282,2150183021712667094620374800023562),(284,11678351531),(285,11544125578),(294,132506722107596),(308,11879637135),(322,2271877479334687806636249575604240),(340,8855301948225745174700),(345,1474739),(346,1466514),(347,9150454358653925695640),(348,972895730300936330),(360,1044962121035858055),(388,32989308600346),(396,123617277192009961460531234),(397,11476770954),(402,12886450332),(403,75263602093181567148843068),(405,41377110001486067257503549450413891616),(408,4612122903329330626591),(409,94018915647627),(410,1121521666642018508),(411,516127),(432,14794739153262386675778),(443,14462706768234112671750),(452,8523413693231168536710),(453,8486443636193032790150),(456,7121258450306439741580),(460,1121514518809747640),(471,1486230763086635018),(472,1486246156249423882),(474,12885680192),(477,8117513261617339646090),(479,4058707085713667104838),(481,648580472641036335),(493,4353868498392762802201),(500,1026944424327389391),(520,118208171581587),(534,1080987069898670224),(535,8265100726655300206736),(540,1522263958689046546),(545,16644833409),(550,16443400372),(560,35063091947850996377903154),(574,8412710711340798935190),(592,436896997308817433),(597,136904298659993),(601,1121523865061171369),(605,14563532854),(606,8154433776310594166982),(613,4564057206447332929401241392496780),(631,4612231017210057261081),(632,531486884946894910),(643,75264487744119319828267208),(651,67707778714526292569571424),(652,486447590205251631),(653,972895731106177177),(657,16711983320),(659,8855446083207178027152),(660,4243233079294842822703),(662,125908511481958),(668,1040450275608486035),(671,1121523865866707160),(672,788212957448323207),(673,436879402505281550),(674,8117531279314249793682),(684,1117024664621465768),(685,8855486620551492485288),(686,1117020816129196200),(687,9150666051479267508390),(690,571996609764109536384279568406),(695,1035924131965681798),(696,15503769766),(698,1085481873164337325),(699,8412683685342639022215),(700,15906611372),(713,96218408771726),(726,914328042880680078),(732,16645005524),(733,131949516464240),(736,309521584070567438007828676663),(750,1121523313761747113),(754,1121521666038046921),(766,121506236194840),(778,508942495779250208),(779,41377110001477604666076760561070604320),(780,963137300016918435382201303046),(781,8486466158039661658246),(782,14499438098204019736582),(783,14315123789751604543522),(784,14942159955973048975366),(785,15089733908562725388294),(786,990879339733221515),(787,4612122903329330561041),(788,972895730972352647),(789,8523422700980246069390),(790,14794739135668052885538),(791,68915893012521213693763723),(792,14942313105852063088706),(793,96217939001483),(795,1040450275608092807),(796,5387070839946763231283),(797,11548112178695171801122),(799,711649014735487006),(800,2028448957264014187361744988487686),(801,1035908187906162790),(802,80273610948722),(803,1080944184179867760),(804,15052993570294320398402),(805,72846340947973834312122568),(806,1085495065357689003),(809,74962256293719262833090758),(812,702641815480746012),(813,4353949547791886106646),(815,1116972981198831736),(816,80273610948714),(817,35666521691354353029759001),(818,562985691509096496),(822,544971292731129894),(823,1121517817747218616),(841,684627416971264024),(859,391843406298734618),(860,10671497355),(875,4612167936026263920666),(876,1121528813870399686),(891,4612231017211802509404),(893,8412692696942356586638),(895,80273610948666),(896,932356186829086879),(898,4612194960923368357905),(900,963869287847886934),(901,7932816107608877383704),(902,968388282986913931),(903,125903880405126),(905,4169256927072885227558),(907,391845605254864921),(909,396364600662482975),(911,4722911482202070376473),(913,4612122919273658318877),(914,98967590600828),(917,9187505493132019638479),(919,128107534688406),(921,1040455773166624934),(922,316950433158321369037293199377),(924,11677712430),(925,8302007716804031750297),(926,1121523863249158325),(928,4612231017210728374301),(929,563013732343996476),(996,6161743979463571816470),(1030,788210208669253766),(1031,8855301942176215605295),(1032,126457662546031),(1033,125359158403281),(1034,113813011112078),(1035,131956831797359),(1036,33247747651866065744683025),(1037,35667370426252419142180911),(1038,932357836364963985),(1039,4169392038360845066257),(1040,1026940026482163865),(1041,4722911482203815600216),(1042,12886327359),(1043,3468280637427441385486),(1044,4722897969754994884670),(1045,4722884455657577889854),(1046,74962256293719262832951494),(1047,113810125013137),(1048,1026940026280878283),(1049,8412692695292820635790),(1050,1026937277300465809),(1051,33249260347934903160397866),(1052,1121523315305160857),(1053,1008892086759727135),(1054,116009685147786),(1055,4169401061505165893649),(1056,8412683683694915035271),(1057,532543),(1058,131956831281259),(1059,16644751479),(1060,16644882551),(1061,3947882487389555646478),(1062,1008911880251637793),(1063,13825335350),(1064,1035951066040369199),(1065,132506722082992),(1066,118211527385238),(1067,4464621029226829250616),(1068,4612231016111619637304),(1069,481918149437308975),(1070,1121523315976560841),(1071,562985691509030944),(1072,38690238206454625577926688),(1073,4353697344013394558998),(1074,1085497268139466959),(1075,1008893738108371040),(1076,1121523864993988761),(1077,4722659249833994616863),(1078,136353335009399),(1079,132506252411087),(1080,118208171548814),(1081,118208171557017),(1082,932356186829086859),(1083,716157013415608374),(1084,113811198828698),(1085,963850593868234838),(1086,4612231017210392829981),(1087,14429708351),(1088,1035945575999725773),(1089,132504104665257),(1090,132506252411081),(1091,10603716638),(1092,4058765635257266298927),(1093,15033958529),(1094,86322065752122),(1095,80273610948732),(1096,864771402066083904),(1097,1008886590141939808),(1098,103915929870492),(1099,106115221586076),(1100,1026944424931369167),(1101,1040449725382910154),(1102,8596714223584733085734),(1103,8523422700980582056135),(1104,127008760782983),(1105,4353823445353052389407),(1106,544999333096251417),(1107,1085491219147604166),(1108,12953493680),(1109,963884130382233686),(1110,117658348388447),(1111,117661569892447),(1112,1080970025589129360),(1113,7822338331537795268742),(1114,36574175471427834958241839),(1115,1026944424662982860),(1116,80273610948662),(1117,792729753295634571),(1118,106115489980589),(1119,1117010368217661497),(1120,1117015867252219958),(1121,1117015865775882297),(1122,8301953677456122576942),(1123,113810125045899),(1124,932341891634380959),(1125,14315123807345938333762),(1126,123709622001783),(1127,1080977170870689822),(1128,87421510426771),(1129,8523413693780991524998),(1130,117657945956491),(1131,1116998823077904536),(1132,788217356300238987),(1133,508960090113040416),(1134,932341340804694166),(1135,136352327721024),(1136,136354475204704),(1137,1085473625686343855),(1138,10671538323),(1139,136352327803005),(1140,1013424823445880910),(1141,9187528005075795230806),(1142,596756620066319953411897024646),(1143,1085494517078286505),(1144,132504104698029),(1145,131951596937240),(1146,121508719665298),(1147,132505044328590),(1148,125908443971679),(1149,8154433764214355206280),(1150,4722884457306241294398),(1151,10603716655),(1152,131951999442974),(1153,1035941174596984862),(1154,113260301770782),(1155,85766269542459),(1156,85769557909565),(1157,927847088032440384),(1158,1117005967889727583),(1159,1117010365936238687),(1160,1121528813870399654),(1161,711631969956159518),(1162,16175112368),(1163,8412728729037776216221),(1164,923324245609709708),(1165,355810761995763743),(1166,8412728729038245978269),(1167,16107036775),(1168,117655730970710),(1170,1035914786183626779),(1171,16711983288),(1172,132505715417264),(1173,16107552879),(1174,716158662817660982),(1175,123156980162656),(1176,1080987070167130256),(1177,4612231017210594394168),(1178,1040445877024596103),(1179,1013428126947156118),(1180,36574359866791184122036249),(1181,136351858401432),(1182,4243030393119402549274),(1183,1085469226834428073),(1184,972895731307823254),(1185,136352328261805),(1186,1121521666642092236),(1187,1040445877024710791),(1188,4169401061505165950993),(1189,96217939026059),(1190,9187505493132221030607),(1191,65289669010057027776749704),(1192,103916265373852),(1193,1013422628717961364),(1194,15906472108),(1195,11745353867),(1196,35667554709024130031992854),(1197,33249407921889691792883726),(1198,1121521666306465887),(1199,1085492869623087313),(1200,927828394320977935),(1201,1116979576859156510),(1202,91819892392071),(1203,977373487780929670),(1204,1116998267818156087),(1205,4280162597888548659282),(1206,1049465171377447046),(1207,98967590600758),(1208,563012083009683516),(1209,563016481593065532),(1210,936862532081139847),(1211,1035947225669755014),(1212,87421711663243),(1213,28412671625756449282711574),(1214,396364601467789343),(1215,87421443252359),(1216,11879669898),(1217,118211594018951),(1218,4612113896130075885600),(1219,6161743979463638966294),(1220,1116976274834137143),(1221,4243246591742992531498),(1222,1085473625417785500),(1223,1116988373153439787),(1224,927828395126538267),(1225,1080950782457413659),(1226,8264843959344266731547),(1227,1121515066820534441),(1228,38690090871222504912248857),(1229,1085492868750647503),(1230,1116928445541433369),(1231,4243179011357081419802),(1232,33249260347934903093248014),(1233,131950053392449),(1234,113810125013127),(1235,797233348962942992),(1236,72846488503903778604712080),(1237,1026919682631073906),(1238,8412584591307564245134),(1239,33249260347934903160397838),(1240,38690090632502035633012768),(1241,98967590600762),(1242,96216797241383),(1243,517946396499173414),(1244,98967590600767),(1245,7084261359569871495198),(1246,96768768704678),(1247,1253439),(1248,96217938993287),(1249,4169392028464300826638),(1250,4722875442959758254112),(1251,4353683833214512390169),(1252,4464643520833666670617),(1253,35667554709024130099240982),(1254,32342566131844918475612174),(1255,10671562899),(1256,5571448169104933314598),(1257,1425471),(1258,103915594293390),(1259,96218677321870),(1260,8412526042313250930856),(1261,792729752087707787),(1262,7121204400513036157064),(1263,1294399),(1264,810742502202261534),(1265,113257818792014),(1266,1026944424931426511),(1267,125359426830543),(1268,1085491220020134095),(1269,864790096045736000),(1270,87421577379898),(1271,8006823787225169404044),(1272,1121523865866666196),(1273,69517293190793009358561294),(1274,9150449786876590481433),(1275,932336942758183047),(1276,8892118868581959295122),(1277,8412728726839155613899),(1278,136904768684244),(1279,7084337941660231131200),(1280,1040449725315760270),(1281,87421711687819),(1282,15101264077),(1283,132506721845420),(1284,1026944424931434696),(1285,1117016417008984216),(1286,94018647244934),(1287,869290946491195534),(1288,7084252354570109820987),(1289,87421577486478),(1290,125359426871496),(1291,12885426239),(1292,1026942225639637192),(1293,815247750492995727),(1294,10671513742),(1295,936862535503962271),(1296,33248374904215516744073233),(1297,125908444364895),(1298,12953518253),(1299,15101296841),(1300,117661569466463),(1301,963883579619401744),(1302,963883581632667694),(1303,1080981572138434655),(1304,12416573609),(1305,963886328935800966),(1306,1117015863091470423),(1307,69823878608786598065922194),(1308,7969898747490334834823),(1309,136905573990569),(1310,3210012709046534217745),(1311,4611978784842115702810),(1312,123709823754385),(1313,4612231017211601076286),(1314,127007620407462),(1315,106114684657821),(1316,4464404833902378024992),(1317,563012083009732682),(1318,1080977166776803345),(1319,1121528813870252208),(1320,3468253615829677195286),(1321,1026944424662892697),(1322,1085495068847743184),(1323,4353683833214512390166),(1324,3468253615829677219862),(1325,5756068777307792465944),(1326,62871522110316104501043340),(1327,1572927),(1328,788217355763310608),(1329,10671595662),(1330,66498742214450520209424524),(1331,716157013214765195),(1332,28412671625748202878320657),(1333,123708816728209),(1334,8412683685340961161351),(1335,106115221495953),(1336,8596714223584733315142),(1337,8486335536606225973407),(1338,38690238350587407785787421),(1339,1085463728604979342),(1340,6789090952341408063623),(1341,9187564043226314367183),(1342,55919313100224310939861132),(1343,123615100291544634567647238),(1344,136905372336297),(1345,936862535235526815),(1346,118761685926023),(1347,114363102478471),(1348,1026942225639629000),(1349,8412692694193309008011),(1350,9187397382547679944840),(1351,79172958330896),(1352,12953452601),(1353,8486475169637500305608),(1354,1035891143395270710),(1355,8486466158589753508040),(1356,616567892894588977933727752392),(1357,1121520017039089872),(1358,616559428347311871236395253830),(1359,562985691509047338),(1360,1121523315976634537),(1361,8560329705974331457736),(1362,1040455772629491847),(1363,1121530463808970968),(1364,28412044404923949471973401),(1365,58337349292467098156687504),(1366,8486479672687237652682),(1367,1026944424931295389),(1368,4243233079294843084879),(1369,69521536631065378811396296),(1370,15101239504),(1371,1040450275608510671),(1372,1121528814205984976),(1373,4612217505313207337022),(1374,792729752825897095),(1375,4722659247085215547417),(1376,4353868498943659786262),(1377,3579091739248066830365),(1378,7084252339176946802713),(1379,3578947591070816616470),(1380,136902151110825),(1381,4722861930511541452855),(1382,8597155617034575487126),(1383,5866708683518101602350),(1384,4722911478904005312567),(1385,74961702841851407526166680),(1386,563013731270271005),(1387,123709823770769),(1388,7969961829221736317074),(1389,4612194978516896579613),(1390,15637995687),(1391,118761685827607),(1392,1040428282691043463),(1393,1026944424327389329),(1394,563013732679909468),(1395,87421241925767),(1396,96768768532615),(1397,91819892457606),(1398,136904298954965),(1399,10671472663),(1400,8855306451275415355536),(1401,7121271945160456831084),(1402,4722884457306845331518),(1403,1085463728873414798),(1404,75264524642109967228846280),(1405,136903694131257),(1406,66498926681891257304948876),(1407,9187564045974489211056),(1408,1085494518957662409),(1409,7379566925376637706374),(1410,132504104698001),(1411,1121523315976626377),(1412,132506990485680),(1413,1085495067505336465),(1414,1040450275608019079),(1415,1085463729074946190),(1416,1085492869623152852),(1417,7969898747490334834833),(1418,1085492869623152855),(1419,1085494519091962057),(1420,16107036726),(1421,106114684657805),(1422,698092031129903154),(1423,87421443268750),(1424,1121523865866666185),(1425,6825871803763126665248),(1426,125359158263965),(1427,132504104665233),(1428,9187473962985214648456),(1429,95668787273871),(1430,1121528814205984944),(1431,87421443227783),(1432,10671595670),(1433,1044962122310992040),(1434,1121521666105204940),(1435,1035924132972314758),(1436,8560329705974532849870),(1437,1121521666105114777),(1438,132506252443855),(1439,136902151110809),(1440,96768768688143),(1441,9187564043226448634072),(1442,136905372664009),(1443,1121523865061171353),(1444,106114684625049),(1445,16443408573),(1446,96218408665226),(1447,8892357587952868196564),(1448,8265069165717538734161),(1449,1121515068766748853),(1450,113810125045905),(1451,106114214731921),(1452,132506722107595),(1453,1044962122311327951),(1454,113810125070481),(1455,106115020071065),(1456,134704403062968),(1457,9187564043225576104141),(1458,9187564041576107335884),(1459,1085485721589465289),(1460,1040449725382910157),(1461,1117015867454570701),(1462,106114483200145),(1463,106115221594269),(1464,869298643206905910),(1465,8597119583838369095820),(1466,128108541042822),(1467,66498447057536491931697290),(1468,96217938968721),(1469,8892357580805304320145),(1470,564555066033151200969620537478),(1471,869296444452053046),(1472,8523422699330979070151),(1473,427877702755090464),(1474,96218677100583),(1475,5829873742162616893457),(1476,131957033476281),(1477,1013423729169260689),(1478,70124486651089690659840030),(1479,1117015867252736089),(1480,118761685573767),(1481,1117024664621293736),(1482,87421241901195),(1483,1080981022584717456),(1484,91819892498566),(1485,1013425378637856907),(1486,990907380635222155),(1487,8597218685024632193230),(1488,1008889886528970839),(1489,1008889887065841751),(1490,1116991675178483832),(1491,96768768655499),(1492,941344690761965702),(1493,7121294485151041167390),(1494,1085492869622997145),(1495,128104850071694),(1496,563013731270271036),(1497,136902151209113),(1498,1085473625149415478),(1499,1080977166776803382),(1500,869293696008462390),(1501,8412728728488557338831),(1502,1026944424528707788),(1503,2287666513556575346717),(1504,4611965274043233591325),(1505,7969822201690302128264),(1506,4612217505313006010430),(1507,1026944424931434711),(1508,995414821036482614),(1509,716156463526002742),(1510,4464548966684519170080),(1511,7342335619424651501590),(1512,117655865303126),(1513,995414279334748358),(1514,16644874357),(1515,1116991675178483829),(1516,124806650757288),(1517,68915413320611904489603206),(1518,1116961434917298230),(1519,136347831410742),(1520,1121502422705234089),(1521,4612194984015327404061),(1522,5829819707764255350814),(1523,810742502202212376),(1524,10201063448),(1525,98967590600810),(1526,121509995208902),(1527,14497218655),(1528,8412526040113959207050),(1529,927840490828922958),(1530,1035941169227751463),(1531,15435948079),(1532,481917598943272974),(1533,9187564043226314031272),(1534,516143),(1535,4243215040154167599151),(1536,927804198555361295),(1537,126451824082999),(1538,963853886832238615),(1539,4058752127206894788655),(1540,4243030392569445408790),(1541,3624263723),(1542,1008905284121591904),(1543,47153494062834282639663137),(1544,684626314707345437),(1545,66498447197157976588845200),(1546,792729753228730503),(1547,117657944973335),(1548,1008885483583037465),(1549,564555065922452710034360025104),(1550,1085495067438088337),(1551,4058639521273291726862),(1552,4612217505313207337019),(1553,35666521691354353029660703),(1554,32989308665882),(1555,87421510344839),(1556,38688024583653881769353241),(1557,1121523315305357481),(1558,576525630872207419),(1559,14362271799),(1560,941344690694856838),(1561,13825335343),(1562,8412728729038312677529),(1563,106115489980561),(1564,13825065023),(1565,1085463728873529489),(1566,106115489964177),(1567,3800452665383265624078),(1568,8264704359854070677563),(1569,123315045737123898500644930),(1570,74962256293718159898493070),(1571,87421711753363),(1572,114363102445583),(1573,96217939001489),(1574,4612217505313006010427),(1575,932341891634380939),(1576,950373334453117079),(1577,114363101986955),(1578,114363102011531),(1579,797205857883873312),(1580,562985691509096480),(1581,9187564043776405405867),(1582,4612217503662865915963)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394832,get4 s2394832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b8a491c4150a21 0x144462fc50d09d6 0x318e5358a5318c3 0x23aa632c67b0d8a) (w 0xc9e25885e3064e 0x18b42d886550871 0x8b40ac85a70b56 0x16c61898a9f184a)) (q (w 0x16c2316c4d312e1 0x14540c782e505c6 0x1c1c3dc87bd0b06 0xac461786e50efe) (w 0x65a0c7c74d0f86 0x75408982df0026 0x6ec119822d02b2 0x1edc54f8c250b62))) (q (q (w 0xac38387b900e2 0x1eda0eac2b10626 0x6ec0db81ad18ca 0x31640d986a10f76) (w 0xc9a119c77f0dca 0x1efc0c781d50a4a 0xb9417182e70d42 0x30bc11982e1117e)) (q (w 0xc4c3a686e50f86 0x1b120c7c7670efe 0x7240e186a1188e 0x29c050867b10f6) (w 0x5740ce41d58136 0x273c43d42338232 0x3162193c0a70142 0x41c3e445b185d2)))) (q (q (q (w 0x1e8c05688aa8e0f 0x1c430187bf0b0a 0x22fc17386a10956 0x182c0158c5905c2) (w 0x1ee63a68c2f0efe 0x1ee40ea8b1d0345 0xc4c0c787c30562 0x1d9c3a6802b0efe)) (q (w 0x7561908708831f 0xd5c19082f70e11 0x9b23dccb5f06aa 0x2efc36248ab83ea) (w 0x2a7e01587b911d7 0x2d7c14682870e11 0x15ec3df4b1d8f72 0x7525dfc2950f82))) (q (q (w 0x2a4452b41d5863e 0xac43728a9f182e 0x1f0c6178bbf0e9a 0x272a52bc7670e9a) (w 0x15ec3e088e305c2 0x1b1458e8c170f7e 0xac52b830d062e 0x1d343e18c2f0dca)) (q (w 0xb140c14a578ece 0x1b140ea84e506a6 0xc1c548c15502ae 0xa1c3e087091882) (w 0xac40158295051a 0x28c40ea43078e9a 0x22aa5dfc35506ae 0xb844a882d90486))))) (q (q (q (q (w 0x23aa632c35506ae 0x30bc0158307177e 0x1d9c3a687c30562 0xb142038c12860f) (w 0x64c1a9850f115e 0x1c246208a9109ca 0xa3414982870f82 0xc34372802b052a)) (q (w 0x305c5df83170d8a 0xc1c18b86c5163a 0x1d9c3a68c2f14ae 0x1b12183c6e5031e) (w 0x6c40d586a116be 0xa4c143867b0e12 0x305c4e548eb851a 0x295e11483089397))) (q (q (w 0xc343728a9f0ecd 0x30bc15889cb06aa 0x23ac1ab82e10f86 0x1d3401586e5060e) (w 0x1eda183c18f0ece 0x68a39ac0710e6a 0x2f32193c155064e 0x1edc03887c5171e)) (q (w 0x2aac50d8a6291d7 0x2a4618b89709397 0x218a39ac6070e69 0x2dba54fc1f5020e) (w 0x1b144758aab85e6 0x1cd63db8735080a 0x30924e5c9cb0e11 0x2d7c3628327062e)))) (q (q (q (w 0x13445cb8830864f 0x3bc269850f0a1a 0x286c0b381a112e2 0x2c763e087bb015a) (w 0x2c740d28a1d0171 0x272c36283170f7e 0x1f0c15883270e6a 0xa1c3e0867b0e12)) (q (w 0x1d3414a828d0526 0x2e6183818f0ece 0xc9e01587b918c9 0x1cd63db83ff11d5) (w 0x1cc07184e50301 0x1cd4039ca0b0342 0x19ec3d1887b02ba 0x9cc04d80ad014e))) (q (q (w 0xc8410a82f9174e 0x1cd61aa835703aa 0x1f0c158802b18c9 0x1e8e61787b90ece) (w 0x1e8c158873518c9 0xac05c87c3185e 0xc1c0c787670e9a 0x1cd64e78a1a8173)) (q (w 0x21ec43180591709 0x68c0d28a1d020e 0x1b1239ac9c10e6a 0x19ec35081bd1396) (w 0x57403987b68f47 0x29c33d887b0396 0xbe45d382730136 0xd5c0ea8321042a)))))) (q (q (q (q (q (w 0x19ea039c6a106aa 0xca40de89d50136 0x1ce35080730d8a 0x1ce03983270ecd) (w 0x30bc15887350f45 0xa4c14387090f86 0x63c3b3874d051a 0x1ca0eac0b9060e)) (q (w 0x22a43e18c2f0562 0xc1c05c81d506aa 0x1ce3a68767031e 0x294a05cc2d7068d) (w 0xac5e0418f880e 0xb5e125817e83ab 0x2dd2183ca530a19 0x8a445543278046))) (q (q (w 0x1cd65768b108e13 0x24f23d1c4550311 0x12a457147b98056 0xfca431c50d0a1e) (w 0x2aa2293c8150a4e 0x1f1a43dc1570056 0x9ec42f407380e6 0x23ae2c387be9157)) (q (w 0xc4c305802b1645 0x23ae4758730927b 0x23ac6178c5d0f8d 0x1cc3a6876700e2) (w 0xf4c1b749cb8efe 0x24a62cd89291553 0x167c06c82530af1 0x144450483a3074a)))) (q (q (q (w 0x19ec2128ab51622 0x1f04332827704f2 0x1f1c3dd81fd0e26 0x2c42129c7bf0462) (w 0x10942cd8ab51552 0x9e43e0867b162e 0x1ef4332827704f6 0x1d343dd88bf04a6)) (q (w 0x1f1c3bf89cb0e62 0x257a129c76700e6 0x12ac350457989c2 0x1c4e33282e105ce) (w 0xf4c1ea8b730b3d 0x144428789450962 0x9e43e0867b084a 0x1c4c3dd827704f6))) (q (q (w 0x1d343bf89cb04a6 0x1d9c3e380730e62 0x9e6015830484a7 0x1cc47543058562) (w 0x18660ac86188e27 0x18243898c2f1859 0x1f1c3a680710f6e 0x55c3dc47138ece)) (q (w 0x22fe42587be8f6f 0x272e4918a6b1289 0x2574554c4e31289 0x22fa591c923163b) (w 0x10543e0867b04fa 0x1b14272850f0826 0x22fe0158305062e 0x22bc45f8191133d))))) (q (q (q (q (w 0x1b943e38605185a 0x1cd20c8c7c3185e 0x1eec0ab86c509ca 0x1b9401587c10616) (w 0x270a45fc74d0562 0x22bc591867b0102 0x1f1445f8607185a 0x1b943e387bb0322)) (q (w 0x6463a687c3185e 0x1efa33dc3170f71 0x1c4c47581910462 0x64603987310ece) (w 0x298a389c2f306a5 0x1efa425c84b00f2 0x22fe3e182b110b6 0x13ac27683e90669))) (q (q (w 0x1444276894491d7 0x22fc3a6499f8a1e 0x22fe3b380730e62 0x1b1413b884b0f7d) (w 0x22fc186831706aa 0xac3e382530322 0x1ce03987310ece 0x1b920c8c4250a1d)) (q (w 0x11444944253982e 0x14de0f985368dcb 0x352398c41d16f5 0xac57a484b80d6) (w 0x1524211859c917f 0xbb617689848847 0x1432494c3130611 0x270e20d8985928a)))) (q (q (q (w 0x2bd62878aa90a21 0x143a591c41b1289 0x4f406949c39386 0x211448f87ee827b) (w 0x1fec2c287b0908b 0x2dee17486ba923f 0x30725c2c0810251 0xd742344b8f8a96)) (q (w 0x2ac5704b9786b2 0x2f061ba881a977f 0x2cb2451c5cf1145 0x1e92620c2510492) (w 0x1e40944c5d8b1a 0x16142bd87ae98cb 0xe9e1d3804098cf 0x293433c83fd0d09))) (q (q (w 0x16342c587aa949b 0x31ae30387d098d3 0x172e2e785cb0ea9 0x26764c4899d0d2d) (w 0x27d64c489f50d35 0x117460b810d0d1d 0x1a7c2c286a898db 0x2fc60058bf098df)) (q (w 0x26aa4d7c58b135d 0x16043d749ab8fce 0x21433a4c718b1a 0xc744024c738efa) (w 0x135c3244c758d9e 0x55c35b44d789b6 0x31de2a385e289b7 0x34214ec29d1095))))))) (q (q (q (q (q (q (w 0x3460d484b8072 0x1b40c04c1b800e 0x139c07e818098f3 0x263e4c787fc98f7) (w 0x2e3a16ac2d51235 0x4740b842a38546 0x71c0e786689237 0x2b962b68ae4971f)) (q (w 0x6025e0c5cf1781 0x2dec3694c7d9026 0x31fe07e815296f7 0x172e2e589210f79) (w 0x2c003800d0cb1 0x24860af8a668f7b 0x2c003800d0c8d 0x32060e386c294cf))) (q (q (w 0x281a641c15f0cc1 0x602642c59904a2 0x812643c323049e 0x18ec1774c8986e2) (w 0x322e46f86028c77 0x1afa646c4350c81 0x9442cc4c8f835e 0x9061208bf09923)) (q (w 0x2c00685c90c89 0x1b6a649c96f000e 0x1d5264ac6f10b92 0x1d6a64bc5c90b8a) (w 0x1af2601cc971806 0x6e43344c99835e 0x2f943774c9b835e 0x184c304880497cb)))) (q (q (q (w 0x20ee41d86f48c27 0x32763b982310ff1 0xaae0f481ed0555 0x2e1e64d8b870cd5) (w 0x29621e1c3c30ee5 0x6ac3634c9f835e 0x1aac0e687889943 0x6ec0da869a9947)) (q (w 0x6ec0e6868e994b 0x6d40d7868c994f 0x1a3c0e086b29953 0x1f8c5334ca99952) (w 0x32ae4c8819294cf 0x32b634f84930f65 0x19a2657c67f1835 0x3046608868d0396))) (q (q (w 0x32c614c82a514cd 0x1a3a659c29f1591 0x199a65ac1b90396 0x32d665a866b036a) (w 0x32de34f81c10d85 0x5fc0c284590205 0x32e614c834e8207 0x32aa65dc31f1355)) (q (w 0x2b1a655c8ff12f6 0xca41a94cbd82aa 0xb5e19082d6997f 0x11ea65cc3211971) (w 0xc843174cc18ca6 0x330e0b284d08c5f 0x33163d883ff0d0d 0x1672663c3e709a1))))) (q (q (q (q (w 0x14b46604cc98a5e 0x8c43ff4cc18702 0x314444d4ccb8ef2 0x2d6c3298b93156e) (w 0x157c29283810a5a 0x31462928cc09727 0x14c2660c12d1001 0xe0423d4ccd8a3e)) (q (w 0x33461188308999f 0x2f6e005800717b5 0x281a669c3811065 0x2d7c60d4cd58a96) (w 0x306e0dc8c9b0cfe 0x20043fc85bb00c5 0x1ef636487bc80c7 0x231a5d0cba10f7d))) (q (q (w 0x121c3b34c9b82be 0x32441aa4cd78d32 0xe840214c918536 0x23c2021c0d101aa) (w 0x30043434cd98642 0x30c600c8c309803 0x1c2a407c257101d 0xa7c658470b823e)) (q (w 0xc2e015830a9963 0x30fa58bc367162d 0x13cc64f4c3f89ea 0x308e2e78c2289e7) (w 0x1cea2eec1e90bb9 0xcb4614473b85ee 0x2f062c48bc09853 0x24e22f2c3670bc9)))) (q (q (q (w 0xce44d749398b86 0x327e30785d4935f 0x27ca66dc58d04c1 0xcbc1a249f38056) (w 0x26c619689b0865f 0x2aea4bdc4f912f5 0x16fc0314abb8b0a 0x262e2c1898a80c7)) (q (w 0x308a5d6c3671759 0xac6044c238676 0x33761ce85e49813 0x26c24f9cbf713e5) (w 0x245437249b18c22 0x337e19e897a8dcb 0x1fc2217c365085d 0x2fc2031c80300c6))) (q (q (w 0x9f45fc4ce1848e 0x33960428c3e99c7 0x8c464e827d0d05 0x339e5018892993b) (w 0x33a62888ab50971 0xc22675ca0b0856 0x11242684ced862e 0x1432678c50d19df)) (q (w 0x19a23d1c4eb0f46 0x296c3474cf38362 0x1bbc0d486ce94b7 0x33de529851099eb) (w 0x33ca67cc31f069d 0x2c42679ca5b0352 0x30fa67dc50d0952 0x297261fc0850802)))))) (q (q (q (q (q (w 0x1da24f7c51113de 0x1eba67ec767090a 0x204640887f10b12 0x33fe3fd85830fe5) (w 0x34063ff85830fed 0x340e3e685890f49 0x2e1c33e8ca10dcd 0x14445d481529943)) (q (w 0x22f619088bc9753 0x34163b885830edd 0x341e36585830d99 0x1aaa684c0810d05) (w 0x6a43634d0b99ea 0x343e0d886889a1b 0xd4256fc37115bd 0x2e4a688c321050e))) (q (q (w 0x2d6c3998c510432 0x206613e88189727 0x314635681a90da1 0x13842718b1706dd) (w 0x34562c287aa9a27 0x296c35981bd0cd5 0x33f43bb4a5b99e6 0x33f6146835699e7)) (q (w 0xf6a66dc08519b5 0xa7c1a743db86e2 0x9c412280429a2f 0x329465386de9a33) (w 0x34760e586749a37 0x27fe4ff81cf14c1 0x1a6a530c3130ee9 0x3dc0a44d1d9a3a)))) (q (q (q (w 0x323e64786de9a3f 0x323c0e381bb0d65 0x1df40dd86e2991f 0x1e140dd86ea8dc7) (w 0x5344b381489a43 0x22440dd863e92cf 0x1de20480769a47 0x34963c285830f0d)) (q (w 0x1fba57bc09115ed 0x266c1f74d159a2a 0x2ec626e8bb09a4f 0x34542c185890f59) (w 0x1bac2c186ec9a2b 0x73c0e686669a53 0x34b60e386589a57 0x19d2697c3b309a1))) (q (q (w 0x34c65c786bf038a 0x34ce37481bb0f05 0x315221bc4371919 0x279c0384c55882e) (w 0x32361d9894493cf 0x1ea2055c0ab1699 0x1eaa69ac6e909f2 0x1eba69bc6eb09f2)) (q (w 0x1a7a69cc6ef09f2 0x203269dc68f09f2 0x199436e4d3d815a 0x1bd427c87b49a7f) (w 0x26b445d800a9a83 0x1fb437b87ea9177 0x350e3f187e70fbe 0x15b42f98bd50bcd))))) (q (q (q (q (w 0x13e43d845e78fda 0x1bb427c87ac9a8b 0x35166a286f09a8f 0x2e9a4b5c43312d5) (w 0x2f544114d4983ea 0x12fc5cf48238be6 0x1f1427a87b29a97 0x353666e842a8f8b)) (q (w 0x147c1b74d4f8a22 0x1384261824d16ce 0x14842cb4d5189c6 0x143c0384d538a3e) (w 0x194e66686529aab 0x14e415c81dd0e65 0x7cc41645398702 0x12fc239482d88d6))) (q (q (w 0x2adc21d83e8999b 0x1d9c27b86dc9aaf 0x356628680708ecf 0x22cc22081691739) (w 0x1b6c27c874a9167 0x16bc4cc8d3a89f3 0x2407583ba973b 0x127c5ce890c8777)) (q (w 0x17cc286847f093a 0x13e445780710bf2 0x302227ccd411a8a 0x4246044b9d85c2) (w 0x1f6c41187e29a77 0x35761f480709ab7 0x1f6c3f188230fd5 0x127424a8b931aba)))) (q (q (q (w 0x1c4209847f03e6 0xac417584609047 0x1bc44b186f30d1e 0x13dc3958a530db6) (w 0x208c03988f90ece 0x13e40388d55080e 0x1d32230c0710a1a 0x1bc227cc6db09ee)) (q (w 0x22b45e885af09ee 0x170417483b489ef 0x94e63682528ecf 0x1c458b86f71a71) (w 0x35046a3846109a6 0x22dc5cf824c9047 0x1c423084e31a6a 0x134c37b8d3912d6))) (q (q (w 0x34dc2308d410b5e 0x13841b788231a8e 0x1c423084e31a6a 0x27c42a68d4a9047) (w 0xdbc6a28823121a 0x138c69a88b709c2 0x2f1a411c46100e2 0x354403848ad9aa6)) (q (w 0x179e2f387de921b 0x12f61b783790979 0x138c2698d43116d 0x22b4038849d08c2) (w 0x179a456c46100e2 0x12f42f3c7e30a46 0x138427184d3121a 0x1c42308823115a)))))))) (q (q (q (q (q (q (q (w 0xe542848ccc897b 0x208e27084e306de 0x12f469a807108c2 0x134c2f38898915b) (w 0x179e03884130a12 0x12f625e8461115a 0x11fc52989990bf9 0x13e42fec5f90be6)) (q (w 0x1c423084e311f2 0x23e44f244f9897a 0x1c425e88af08c2 0x13de25e84f709f2) (w 0x2d142ab84c30ab5 0x243c4a289f10a9a 0x1384271836f09ee 0x1c4457846111f2))) (q (q (w 0x17f40384461897a 0x19c43828744897b 0x21467144f78ebe 0x156e0e1866689f3) (w 0x11842fec12515cd 0x22b60ae8a648e0b 0x1c3a457cbc90e95 0x13040d0470f83f2)) (q (w 0x23e603c8bf88983 0x143a486c4f50f69 0x25ae511890f942a 0x19a2244c4890d3d) (w 0xfca4f2c1bf0392 0x27c623081a3098a 0x1aaa2adc55b0d19 0x143a573c6850392)))) (q (q (q (w 0x2e7e5f780711412 0x1f8c3ef86f70fcd 0x1fb426987eb1aa6 0x2e7e5cf80710a1e) (w 0x157a5e4c11d1349 0x7744a381d703c2 0x126c2884bd1928e 0x1f1a636cb9f00e2)) (q (w 0x13d4361490d921a 0x13d43d846c58d8a 0x12f44574ccd8f86 0x33342d7836706c6) (w 0x2e7c0388bef144e 0x12f6636890d0f8a 0x2e7c5f7839717d9 0x12f6038850f097a))) (q (q (w 0x1d2a457c4c507e1 0x1a823a6c74d09ea 0x249a5cfc69f09ea 0x2fb60f881eb05fe) (w 0x1d5c35d86d70e89 0x2fbe2a38b388daf 0x151c29982131501 0x12744b5421397f6)) (q (w 0x1c425e8511095a 0x2b45998a9692d7 0x7ac28f89f10986 0x143c2308a150a3a) (w 0x1c428884ad093a 0x143225ec96b097a 0x178a261c071093e 0x2a842a385b705fe))))) (q (q (q (q (w 0x2adc54c496b954e 0x1274291844b08ae 0x287409581a493e3 0x107c50a8b14952f) (w 0x1b3a54cc4bd00e2 0x1c426984e515aa 0x31d40b0818498db 0xf445738a49061a)) (q (w 0x127c24a88b715c6 0xba42dd8c6d1ab2 0x180454c87591006 0x2b9e25e846100e2) (w 0x134c2728ad50d91 0xbb43b64ad580e2 0x2b5426186a50392 0x1f8c2128bd50cfe))) (q (q (w 0x12f40388ae70fd6 0x1fb454c880485db 0xe5423942ed85da 0x12f4411807095ab) (w 0xe1c0b486469047 0x18c416865309a2 0x356451384951062 0x20043b982b11046)) (q (w 0x7e425e8a990eb2 0x18e038846103e6 0x2ccc3ed89cd0ed9 0x2143a9851f03d6) (w 0xdac48a8295118a 0x109433f83670be6 0x1f7c3f184bd00e2 0xed40f980630f52)))) (q (q (q (w 0x207c356406385da 0x207c35742ed8d0e 0x1ea64ce89330d12 0x125457182ed85da) (w 0x130c286899d08fe 0x18c25e80711046 0x23160b48644903f 0x194c416838709a2)) (q (w 0x1ab417588590fe6 0x7cc2c7875b100e 0x20c423f8a270986 0x208c6ac8495097a) (w 0x20b6038846103f2 0x15b42ea82e115e5 0x1aa242cc5f90be6 0x16bc42c87571332))) (q (q (w 0x6922f9c5f90be6 0x197c499c1251306 0x11840fc84d102d2 0x133423681a08cbf) (w 0x20b42f9865f1333 0x130c23f84951062 0x207c1da88231ab2 0x18c25e846100e2)) (q (w 0x5a4499888e8987 0x266423081f909a2 0x208c6ac84951062 0x12f423080710986) (w 0xd5449d89508987 0x1c1438745f386ae 0xdac21584610d72 0x18c2c784c306ce)))))) (q (q (q (q (q (w 0x22640384063897a 0x22dc4f3436b897a 0x18c25e8071080e 0x694092856e8987) (w 0x22d439b80ad0346 0x26ac5ad87db0a2a 0x1fac3a987df0fc6 0x14740f581ef0a3e)) (q (w 0x18c20984c303e2 0x18e25e846100e2 0x12f4261ccdd1429 0x1434038849d0a46) (w 0x18e0388063093a 0x257c51786f71999 0x28a43e28a23121a 0x138425e84d300c6))) (q (q (w 0x1f8c1b7451d80e2 0x225c17085c08cbf 0x2f8c1da87e70eda 0x1d4c3ef87ed0d92) (w 0x22640f887bb0fd6 0x197c27284d300c6 0x138428e8413081a 0x147625e83cd00e2)) (q (w 0x1cc27a85c10ec9 0x14345298b9f05d6 0x10643e2874d121a 0x12f45118071199a) (w 0x1d9232fc0630a3a 0x16bc27a88590ece 0x1434666807308fe 0x18c514874d00e2)))) (q (q (q (w 0x197c51787c50a3a 0x197e031890d00c6 0x294c2e082eb0d55 0x101c4f388010ee6) (w 0x1c420987590fc6 0x1f041ec88e9097a 0x197c209880300c6 0xbb237bc071097a)) (q (w 0x12f4038865f082a 0x3052176c2e90dee 0x22cc2af8b33055a 0x7ac0f7851f1ab6) (w 0x104c203806314a6 0x12f432f840d082a 0x1434254847f03e6 0x11844e7851d00e2))) (q (q (w 0x143423f833f05da 0x2a5a176c51d00e2 0x1fcc2b283eb070a 0x18043568857021a) (w 0x197c03184bd08c2 0x1dc21c2c1f30dee 0xe142d785c110b2 0xe1603180730dee)) (q (w 0x1aa435685af10b1 0xe1637b838505d6 0x294c3ef8bd510b1 0x101c17683b5070a) (w 0x11fc37b84bd0cbe 0xbb628e80710a1a 0x294c3d488590769 0x1d4c3ab875b17be))))) (q (q (q (q (w 0x197c20a840705da 0x143423f86f7097a 0x263a176c51d00e2 0x1ee413c815510f2) (w 0xb6c1708353061a 0xac435783b5021a 0x201c3bb8a530f52 0x1804176875d0fd6)) (q (w 0x105420384610bf2 0x1cc37b84bd0cbe 0x1c4286847f00c6 0x43460442ed8a3a) (w 0x294c35882eb070b 0x202c3af88090ef2 0x1cc28682ed0fda 0x197c203851d00c6))) (q (q (w 0x28aa176c4bd00e2 0x2e0c0e4850d1646 0x1d9450a82e70626 0x13d43a68b9f121a) (w 0xcfc5f6806300e6 0x12f403882ed19ba 0x14741b5895c8a3b 0xdae19f82ed17da)) (q (w 0x257c3628a91145d 0x12f426984e109ca 0x18c5118a2900e2 0x13440538a328a3b) (w 0x55411482750342 0x216c3dc8279145a 0xb840fa8353061a 0x33341588c0905be)))) (q (q (q (w 0x28a43a685f90c02 0x143425384bd1062 0x288c038846105da 0x1d94086851d00c6) (w 0x13d43a68b9f121a 0xdac1da806300e6 0x11862f384bc86d7 0x13d61768b1d00e1)) (q (w 0x4344938b9d0fcd 0x13d43a9876d0d4a 0x1cc1b584610a1a 0xdae03882ed00c6) (w 0x28bc5f18b290769 0x1b141b7895f0742 0x12f45148a23121a 0x13842698a0500c6))) (q (q (w 0xbb4258850d09ca 0x1434230807106d6 0x1c41b582ed0962 0x106450a830680c7) (w 0xb140824071883e 0x156a176c14b02a2 0x6fc35e436b93ca 0x170c3ab43b58d32)) (q (w 0x12f6031860288c3 0x201227ac9f50e8d 0x1fe228ec60d0c0a 0x1dba2adcc670afe) (w 0x11ea2afc745135e 0x200a2e0c0250042 0x19a22f3c6050c0e 0x322a2fcc1b7035a))))))) (q (q (q (q (q (q (w 0x2b443ea460180c6 0x306437346038e9e 0x303232fccb50d46 0x1b8c3d246c59836) (w 0x1f3c0dd87868dc7 0x1c160e786828def 0x1bb2387c02b10c1 0x6a436f46f78dee)) (q (w 0x1a3239bc6bf0d36 0x18c610474d8366 0x1e1c0e686a88ecf 0x140603185008f53) (w 0x1592230c4610ff9 0x221455747c585d6 0x1c1638287ce903f 0x34ac35181c90cf9))) (q (q (w 0x20b662b859a9047 0x1e1a418c2a11591 0x1e1242bc77d0b0a 0x19c242cc77d0b12) (w 0x3032430cb71160a 0x156c3d648859152 0x1084288489798ce 0x22d60318c2c9167)) (q (w 0x1982474c27d135d 0x17343ab490d811e 0x182c3c449338fde 0x265c564495d8c0e) (w 0x1474405499785f2 0x140e03185028a3b 0x2b223a6c1ad0e99 0xbdc67e4999851a)))) (q (q (q (w 0x21061bf8840939b 0x1b9a3d4c7a90f9d 0x323c3c086c7035a 0x1e942c287ce93cb) (w 0x64e031819293cf 0x29424fac2970845 0x2446914a2380c6 0x208c68e87809453)) (q (w 0x28b6640877c9457 0x239c40586110f1d 0x1a3c0df86b28c23 0x2aca39bc7370e9a) (w 0x179c28e474d8896 0x1a040fe86708a3b 0x239e0f38cd48bcf 0x2af2301c0630c05))) (q (q (w 0x18c0ca4a2f8406 0xe1c101853a832b 0x25744d1878e870f 0x112c2288a928a77) (w 0x1fc40fe87588897 0x184c63587d692bb 0x28ce09b817e9347 0x19aa528c08d0329)) (q (w 0x1e9254cc6b30386 0x71c3e84a2d945a 0x6ec3794ab38d9e 0x6ec36d4abd8faa) (w 0x22c446b4ad18e9e 0x17e62fc8a989163 0x201a4f1c9e30f65 0x1d7254cc5c30b92))))) (q (q (q (q (w 0x2b9e54c875b0b7a 0x2bce3d985850ff9 0x2c763da85850ffd 0x118a0cbc063032d) (w 0x18c282446380c6 0x66603181988a0b 0x13fa41fc063107d 0x18c23344ff80c6)) (q (w 0x11a6031846888cf 0xf82232c06308c9 0x18c1f143e180c6 0xf7e03183de87c7) (w 0x209a1f2c06307c9 0x18c4a4482780c6 0x290e0318a429293 0x2b2a52cc06314b1))) (q (q (w 0x18c0084acb80c6 0xefe03183be8023 0x1c8a195c0630655 0x18c30b472380c6) (w 0x22fe03188be8c2f 0x2f12070c06301c1 0x18c4154b2380c6 0x2ca60318bcc9057)) (q (w 0x2b0a47ec06311f9 0x18c39c4ac380c6 0x21ee031887a8e73 0x313255dc0631575) (w 0x18c5cb4b8380c6 0x29a60318a68972f 0x29d2414c0631051 0x18c6554a7580c6)))) (q (q (q (w 0x2e7e2c184bc80c7 0x28525e2c6091011 0x104c5e6c50f0fce 0x2f542568b4497ab) (w 0x2f7e5a28a1497ab 0x26aa5f1c7e715e9 0x30564188cd91556 0x1f9c5578aed12bd)) (q (w 0x8c1034aed883e 0x90c4ea802384da 0x30860f38c411833 0x30b64d5895116a5) (w 0x30b2259c5550965 0x1e2c2598aed1842 0x257c25388090c16 0x2d4a2aac7e717c6))) (q (q (w 0xdd46034aed85e6 0x1d6c286874d0f86 0x155439f85990a7a 0x107c5ea87b10be2) (w 0x26ac62087f304a2 0x257c25384b315da 0x182c3c587e717c6 0x2bb44d5829b1012)) (q (w 0x2f8c4af84a70966 0x2024305878b0fce 0x16660ab81948aab 0x12cc57688f11355) (w 0x15543f3895f094e 0x2f8c404860b0f16 0x12c4337850c894f 0x94c36d44b385f6)))))) (q (q (q (q (q (w 0x182c3bf4253982e 0x354c64645558f8e 0x19be24e8413155a 0x1eec35286630ea5) (w 0x1d362fa85ef12be 0x1dfe3fb860b0f09 0x1eee3f6860b0f05 0x1a2a3f6c37108cd)) (q (w 0x31cc30587b5010a 0x1ed4305877c810b 0x94c219846891e3 0x2f5630587fe96a7) (w 0x127417082b10e99 0x354c493876d12de 0x7c40f7836d0a46 0xdb625384b31062))) (q (q (w 0x107c20c8a151309 0xdb61b684b395ea 0x14323a6ca150a15 0xbcc4ec4af5942a) (w 0xc9c1384be385f2 0x181c392432784da 0xbe41798c0794ce 0x30b659a85389843)) (q (w 0x2cd40f982b90e65 0x31361c087e70766 0x3132413c109104d 0x300c6178a990772) (w 0x315e2e08538989b 0x102c400883f0d0d 0x2cd43e98d270d5a 0x11fc24e8497094a)))) (q (q (q (w 0x226c1c08a990fce 0x20fe6178c03189a 0x21d4633c1f311a5 0x280441f85c118ae) (w 0x300c6178381189a 0x31361658c92907f 0x185262bcc630da1 0x313216ac27b05aa)) (q (w 0x30ac59f83530532 0x129417d85df1806 0x2bc43f38a99185e 0xbec63b8c2b04ae) (w 0x300c54c8c2f094a 0xd4c1438c4c8c2b 0x177c6018c2b167e 0x2a6461784a505f6))) (q (q (w 0x17ec3f3861501c2 0x313626e88088c2b 0x1b4448480b914b1 0x2e63ba85fb0bde) (w 0xf8a635c6150f16 0x17ec5344adf95be 0x31ce42f877498db 0x31d630a878b0506)) (q (w 0x31ce30a8c730f15 0x31cc13d8b7901c1 0x1e2c2fd8c750d0e 0x31ce617811f0c2a) (w 0x2a9c63b82c70899 0x146c639880118eb 0x2a6461784a51806 0x1914029826e98e7))))) (q (q (q (q (w 0x6040c480f10486 0x191404880d084df 0x140a640c0e90282 0x1ac640826f09a6) (w 0xd2c13b82830d0e 0x17bc63585db15ba 0x3841fe8c2f094a 0x1ec430a878b05aa)) (q (w 0x324c17085fb107e 0x20043f38a9905fa 0x300c61784a518ea 0x11346398c951532) (w 0x19141448ba684df 0x3a456e8c930082 0x5440a685e1044a 0x2c343f3844d04de))) (q (q (w 0xb54070847b06fa 0x129423b8c751002 0x1e2c54c8c03185e 0x1ec46398c950c2a) (w 0x177a074c5fb107e 0x3a417a814d059a 0x3a654c8c2f094a 0x29842fd85ef068d)) (q (w 0x9be30a878b05c2 0x5fc0328c6d0d0d 0x1ec46398c95020e 0x48408d8645107e) (w 0x602166cc2f01d2 0x10459282fd80ca 0xb3416585e10a9a 0x48408d86450fce)))) (q (q (q (w 0x3ec0f48c0301d2 0x30bc252826f1786 0x32542fd8cbd1532 0xb36074810718e6) (w 0x113641f8adb0f61 0x1ec46018c771981 0x30bc252826f107e 0xa3c64945e19532)) (q (w 0x60409a80d10512 0x21aa048c0650122 0x59404886870506 0x1b4416685e109a6) (w 0xb540708a61089a 0x19141378c771002 0x1f9c074811b0242 0x1ec460185fb0bde))) (q (q (w 0x2a6461784a5107e 0x31cc64a86150f16 0x337455780b88123 0x2443e9850d0a22) (w 0x12943f38c73192a 0x18543c58a99185e 0x14c32240919012 0x146c0d281a101e2)) (q (w 0x12946018637023e 0x1a1a074ca99185e 0x6dc0d687d318ae 0x2440748c950376) (w 0x2463f386150f16 0x1432074ca690d0d 0xa0e24e826f89ca 0x6cc05c8c2f1532))))))))) (q (q (q (q (q (q (q (q (w 0x25ea05cc0910d5a 0x42441f87b10bf6 0xb3604886ad0366 0x2cd41b781f312d5) (w 0xa5c596859d079e 0x2a643f3854713ea 0x384048833f185e 0x300c2fd8c95059a)) (q (w 0x17ec2f7834a859b 0x1c3c3ba42d58366 0xc646218502889b 0x17bc61488090bde) (w 0x1c740d9828107fa 0x2e43e9880105aa 0x1ec404886ad05ce 0x12443f2879d107e))) (q (q (w 0x24435680b90fa6 0xb3440083fd0a0a 0x6cc41f87b10bde 0x2e43e980910d5a) (w 0xb1c17f40b9992a 0x6cc05c80e88503 0x42441f87b10bf6 0x2e604886ad192a)) (q (w 0x20c074c1b1032d 0x20fc3d885fb059b 0xb5604886ad0212 0x31040f98c3717f5) (w 0xdbc59a8aed1926 0xa945858423083a 0x151c41882d50d0e 0x300c6178a990fce)))) (q (q (q (w 0x1f9c57a842685ab 0x2e43c582d5107e 0x28bc02142ff992a 0x1e404680e1134e) (w 0x17ec0cb43198d0e 0xf443e98319036a 0x17ec66e82ff0836 0x1ab4084883f0f62)) (q (w 0x30ac3438c950122 0x2e43c58c031532 0x29745b98b2085ff 0x177c5a5834e8633) (w 0x2c6c64982f315da 0x30ac04887e70632 0x177a18ccc031532 0xbcc20dcaed16c2))) (q (q (w 0x1f9c18c82991926 0x1a1c6018a991856 0xbfe05c82ff0f16 0x12743e981b51389) (w 0x2a642f782ff08fe 0x1ab441f87b1185e 0x1e2c16a88010122 0x17ec1668c950172)) (q (w 0x3254084883f0f62 0x113205cc0910d5a 0x24435685ef05ce 0x494091864485ab) (w 0x231217fc979034a 0x6940d181250246 0x10765028d4e8633 0x1344626846d0fa6))))) (q (q (q (q (w 0x19140b480570342 0x109e18c81f909a6 0x11fc24e89490fa5 0x20fc05a84270b82) (w 0x2e418c8a990b1e 0x2543224427985e 0x109c343846d8d72 0x2e461781f90632)) (q (w 0x20fc09687b08633 0x130c286412d8632 0x1f4c18cc49d0a22 0x2a6461787e7025a) (w 0x5840fc8102825b 0x324c19083550496 0x24460187e70bba 0x4b43688aab185e))) (q (q (w 0x2022096ca990172 0x4b6096878b05aa 0x6fc3e982830da1 0x1f9c18c4283839a) (w 0x324a16aca99185e 0x1b445558cb316da 0x1f4c0e581c10d0e 0x4b4141878b05aa)) (q (w 0x2443568a990fce 0x310461e412d985e 0x16744298a070852 0x7cc5fd8b01052a) (w 0x300c61788310a8e 0x2a640968801107e 0x1134404428389f6 0x1e2c0e682e70bde)))) (q (q (q (w 0x24604886ad0506 0x1f4c24e8b431629 0x300c09688010122 0x2463f38a99185e) (w 0x4b620689f107d1 0x1b42141c079032d 0x217c40442d589ca 0x109e04983f48633)) (q (w 0xf8a226c6e50a21 0xccc13a44c3811a 0x178606682ac8667 0x190230ac3f90a09) (w 0x1d6a06fc44501be 0x57432240918122 0x24844bf84458342 0xb8c18783448c83))) (q (q (w 0x8ac117862103be 0x98c13081f703f6 0x160425e41df865a 0x73c320868683ef) (w 0x73435681c70da2 0x12f20fdc1bb0de2 0x280c322422b8122 0x1a1c0fd8119023a)) (q (w 0x73c37886ad0da2 0x7ee0dd81cd038e 0x8be307848509fd 0x26ac4d785dd0fe5) (w 0x2aac1a982770492 0x8bc40382fb167e 0x3f42208cc284c3 0x1f0c13084d30c4a)))))) (q (q (q (q (q (w 0x3314356811f0eb6 0x28c02b81cb0e7e 0x25e434380790142 0x7ec3c580091406) (w 0x47408c864484c3 0x5cc4ee89aa861f 0x298a320c321063e 0x1ab40e5868708da)) (q (w 0x12f2387c261061e 0x24441fc8090c12 0x26c39f858d0672 0x1d6c0d18b550f62) (w 0x72c343870f01d6 0x986130830f0d5a 0x1c3e1528a7d164d 0x1ab434386b9061d))) (q (q (w 0x98436881c1038a 0x214e14f89aa84c3 0x4dc07d80d11972 0xbc44d5486b826a) (w 0xa6414f8153118b 0x34c06881891026 0x1ec2490c7e710d6 0x114c2dc494989e2)) (q (w 0x2a340a982b5059e 0x190414f89ab05e2 0x1b440b6806d00d6 0x231617b88c488a7) (w 0x24840358453069e 0x1914010801b0c82 0x1ab43c580eb02ca 0xd5a00dc6d10d0e)))) (q (q (q (w 0x24860358453918a 0x16e416780ed0569 0x2a345e1818308a2 0x3244d580fb063e) (w 0x1b44628921053e 0x212a076c6d100d6 0xc8418f89ab053e 0x1b44076886b02fe)) (q (w 0x604409815281db 0x26ac07d83908b73 0xe4622980bf053e 0x1ac1908a331971) (w 0x1b4400d80ed0722 0x6e40d786ad0d0e 0x1e2c13086f1036a 0x102c4a4401b83f6))) (q (q (w 0xe74398836f1002 0x1dd40a880d90056 0x3ec4d5829f0072 0x231404887e701fa) (w 0xe465d40ed96da 0x2314076814902fe 0x345c4d540ed96da 0x231407d817704c3)) (q (w 0x32467c89aa8723 0x3b41c881490072 0x1a1c3688b6d118a 0x68437881b9035e) (w 0x3b600d81fb0f16 0x52401c8b5f1355 0x3ec1304391918a 0x5be462839102de))))) (q (q (q (q (w 0x9860a5881301b1 0x1a1c3688b6d02dd 0x7ec3c581b9035e 0x11b20b7c0ed0036) (w 0x1b440e2868702ce 0x5bc37881a502c2 0x692076c01b01da 0x5be0d0815d08da)) (q (w 0x70437886870da2 0x3b435681b50396 0x214c1ab401b8036 0x5fa076cb6d16de) (w 0x3620fdc0bf069a 0xd36212819102fa 0xd3440087670ee9 0x22a44d588090442))) (q (q (w 0x38c2c681fb06aa 0x274236873f0f62 0x2db4048819b0136 0x1bc40b78a6301da) (w 0x34a076c01b0fa6 0x6220b7c50902ea 0xe940b74175819a 0x2340cc416f955e)) (q (w 0x1ec461b873f067a 0x66e00d87d315ae 0xc7c32082211355 0x31840aa816f0336) (w 0x5be3f3801b0fa6 0x3cc38d802d0c89 0xc7c4d582b3042a 0x6040c180650196)))) (q (q (q (w 0x143c57184550892 0x1d6c45b87c308fe 0x1f4c3f38a6b18c2 0x24ec0b784e50036) (w 0x1f0c085818b0166 0x251435680ed116e 0x6c3e98a6b18c2 0x1b94287402d8fce)) (q (w 0x5be15284250197 0x66e06c817d06a9 0x7ec110c1550331 0x66c14f89ab058a) (w 0x42c674850f074a 0x3b419b86ad0f86 0x22dc49d802d00f2 0x1f4c5358c61128a))) (q (q (w 0x6020fdc7e70036 0x30440984550442 0xb403c81fb15c6 0xcdc35687c30216) (w 0x1f9c5358c61116e 0xb6076801b0fa6 0x201c400860d0455 0x10543d8857f066e)) (q (w 0x1f4c5358c61128a 0x7ee40087e70036 0x66c14f8b6f1355 0x7ec674850f074a) (w 0x25140b7802d1972 0x29ac0768c61116e 0xb600d87d30fce 0x3b600d82110fa5))))))) (q (q (q (q (q (q (w 0x304c574831f1359 0x28740d284550256 0x204c056840707d2 0x26644d5412b917a) (w 0x33aa0b7c8bd1556 0x1912095c39d0256 0x28405383d1115a 0x4ac17f88b7092a)) (q (w 0x1bc400d87d302de 0x1ab401686870362 0x1f9c07688130b1e 0xf440b08a648257) (w 0x6c3e988b7092a 0x204c35681b10de2 0xb434387e701da 0x18940b08b7682df))) (q (q (w 0x282c25c819b88aa 0x6c4378801b0fa6 0xe743f388130d5a 0x5bc016868701da) (w 0x1dd45fc87fa82df 0x6c3e9872b1802 0x1cfc13e87e701da 0x5bc01686870256)) (q (w 0x2c44505819a81db 0x200460a87e7162a 0x1bc400d87d301da 0x1ab401686870362) (w 0x3b615086e4805b 0x6c3e984e50059 0x6c27287d2805b 0x6c3e9802d0a1a)))) (q (q (q (w 0x4ae0158774805b 0x1ec42bf816f8456 0x7ee30388088337 0x1fcc66988d517a1) (w 0x2443f3812b1052 0xf5426542218b1e 0x2ad41108945078e 0x248c56b8a1d034a)) (q (w 0x7ec0cd809d082a 0x1bc400d87d30fce 0x1b440de868718a2 0x27ba0cdc6ad005a) (w 0x144407689ab049e 0x10940c88b051152 0x1a1c0cd8801054a 0x1ab401686d1037a))) (q (q (w 0x2f32016c01b0fa6 0xb400d87d3175a 0x66e0508b0e81db 0x1f4c3f3807101d9) (w 0x52a016c02d0036 0x1fea038c50d01ca 0x3b640480e59646 0x7ee400812b0122)) (q (w 0x108450a402d805a 0x8ae25788b28443 0x6c3e981c305a9 0x9f6343802d0f16) (w 0x77c3ad42ff8d72 0x1e439f877504f6 0x19140d28b7901b6 0x1f942bf82ff061e))))) (q (q (q (q (w 0x25fc305871d0f3a 0xb43c5880904fa 0x13409e892281b7 0x10540d181a5061e) (w 0x1f4c06d87b1013a 0x315a06dc27d0036 0x1e2c06d86f1035a 0x1f4c3f3827d005a)) (q (w 0x15fc25e40db8036 0x201c174875a83bf 0x200421285110962 0x1e2c00d87d301b6) (w 0x1cfa17fc27d005a 0x166c13b8297065e 0x294c18e83d305fe 0x109463185110da2))) (q (q (w 0x182c13e80db1002 0x6c3e987e71012 0x276a06dc02d0f16 0x50c06c427d8012) (w 0x218a0a1c06d0302 0x36c00d87d30fce 0x1bc41e88afc85ff 0x1a1c0e186d1036e)) (q (w 0x14343f38a5305fe 0x1e2c00d87d301b6 0x6c3e9850f005a 0x70c368816101b6) (w 0xbfc34381b70de2 0x9aa06dc02d0f16 0x554322802714ae 0x2de462580eb0eea)))) (q (q (q (w 0x1a1c0d986f10136 0x9dc06d86ad0392 0x9ae016878b0686 0x10940c886e5103d) (w 0x9ac39f827b1002 0x6c3e987e704ee 0x6fc36881c90d0e 0xb43c580db0d5a)) (q (w 0xb9c332880884d7 0x1ab413587750eb6 0x9ae016878b01b6 0x36c35681bf05a9) (w 0x6c3e9802d0f16 0x1940af818084f7 0x2b8c22a826b05ab 0x1b44630827b0a1e))) (q (q (w 0x7240df86f10d0e 0x1e2c06d86ad0366 0x1f9c00d87d3005a 0xb60468c1e8037) (w 0x206206dc5430de1 0x9ae0c588ff0b02 0x17a13dc1b10d35 0x11a203bc3f300ee)) (q (w 0xcbe1fb82ff86e2 0x224219ec3f91651 0x3621a1c1250246 0x18421a6c249049e) (w 0x143c44587bb1552 0x1eec30889450832 0x27a21c8c88b0a76 0xe4420987bb14aa)))))) (q (q (q (q (q (w 0x28521eac88b0a76 0x1eec4f483d50aa6 0xe4444586110a76 0x101e5ea878687ab) (w 0x155452a853d1562 0x2d0c3bf83d511e2 0x222c25387bb0a16 0x102e308853b0722)) (q (w 0x114e005800716f9 0xdc41ba86d90efd 0x23c42aa86110a76 0x7cc1f1846d87aa) (w 0x109404288f10be2 0xfe41ea888b0a76 0x193458740858816 0xf8c03c84530516))) (q (q (w 0xfe447885f11462 0x7cc04280e108da 0x176c2db85f507aa 0x102c4af86110722) (w 0x29c444587bb0a76 0x145423685f10bde 0x107c0f98af90efe 0x129c20383d50816)) (q (w 0x2a7444586110a76 0x11b457c877f0a2a 0xf541c885f10bde 0x129c0f9840b083e) (w 0x101c44586110a76 0x2c545a1844a810b 0x2d143dd841312be 0x18441c8888b010a)))) (q (q (q (w 0xe445a2874d0a76 0x222c29d86110f76 0x28ec1218bf0810b 0x228a1c8c5df0586) (w 0x267427a43d58562 0xc4618887b8880f 0x3022205cae30a1d 0x27cc2af444b880e)) (q (w 0x12be04284bc88db 0x1f3a25cc0a318a5 0x209407044cb8b06 0x14ee0d98abe89eb) (w 0x150e55183950a61 0x166a2aac6070f69 0x211c25e455f882e 0x25c01980d68c17))) (q (q (w 0x19062768c788c23 0x19365d68aaf19f5 0x35c0b680210295 0x31f2332c03301b2) (w 0x116408240c18182 0x1efc2e78756820b 0x1b66161873c8d0f 0xa062ed82810bc5)) (q (w 0x2e02011c02304e1 0x20d41f983f50766 0x1c762bd84bc8bb7 0x9cc2ce83eb0a69) (w 0x1dfe1748a488e7b 0x12f23cec26907e9 0x162c41b47bb8b0e 0x1fce01587448fcb))))) (q (q (q (q (w 0x98c1328c9d0785 0x1204241864884cb 0xd4c10d82408787 0x182453a481986aa) (w 0x1d7241bc75f104b 0xe5c544484b92e6 0x214e1f983f5072f 0xfd428783970a21)) (q (w 0x12b428e439787e6 0x14443f1886b942a 0x2894042488b8a1e 0x1f441fc888a915b) (w 0x231625685109117 0x23c63bb82e90ec1 0x248c431822b1411 0x1bc400d812891ff))) (q (q (w 0x32943c049218eb6 0x165402e82709293 0x2843868b5b1402 0x25ae2e488b48e1b) (w 0xd6c1af85630f31 0x23a604088e88ac7 0x1f0a4bdc4850a01 0x161c45a499d8c56)) (q (w 0x41c08b899c934f 0x129c403499d8fce 0x26be30386051002 0x1d219dc33b110d) (w 0x1d606b80d90096 0xac048871d0ff5 0x15441d4471d8eea 0x271617389c68aa3)))) (q (q (q (w 0x5240a683a51431 0x276e2428504938f 0x2522372c8130dc9 0x277635186e70366) (w 0x171c04849f19a36 0x2abc535898493e7 0x27ce4f98466930b 0x1f42504cd330f95)) (q (w 0x1b9a505ca4d16a2 0xa5448a4a198326 0x20a62df8828943b 0x662519c29306ad) (w 0x1bfa0ccc18b0676 0x6940b481670052 0x1c04056802b10f2 0x133c4fb4a3b910e))) (q (q (w 0xac1dc84cf8dfe 0x21e22d6c0ad0b5a 0x16b44fbc0ad1426 0x9cc01584ce8b5b) (w 0x2b42d6827100ba 0x30e44438a3b13ee 0x1fcc01583390e52 0x16b65e78700899f)) (q (w 0x1ca6149827d10f1 0xfd219bc337099d 0x1eba267c3f7078a 0x181439245558aaa) (w 0x26bc4044887974a 0x284e30287b2935f 0x2ba51dc52119c1 0xbdc1a740af884e)))))))) (q (q (q (q (q (q (q (w 0x6ac33a4427853e 0x17e62fc86bf0dbe 0x25fc526c6b90cc1 0xf642ad4a57939e) (w 0x2e62e480b88ab7 0x23121b6c36d0109 0x163426148c5881a 0x297661080848987)) (q (w 0x1f920cdc2370335 0x163401647e58672 0x16660158598805b 0x209a420c3631081) (w 0x245437248278366 0x29566a98a548dcb 0x18a29fc5230a7d 0x3bc1dd40638316))) (q (q (w 0x26862c589a08777 0x119a0e9c1d30469 0xc05742358b8e 0x37e1ae80de815f) (w 0x10da307c60f14e9 0x148c283443786ba 0x29860f38d188a0f 0xd22300c0850c01)) (q (w 0x14721a4c33f010a 0xd9c4204a5d94ba 0x20a6306882886cf 0xe4219cc3391341) (w 0xa2453043918a46 0x180650b86008513 0x210617b82f1000d 0x1b6a4d0c547140d)))) (q (q (q (w 0x334c15c49bb9376 0x1ccc45083810006 0x181434442b991a6 0x27541aa48a18d16) (w 0x18143bc4a61850e 0x12c0814a718eee 0x1b5430386ce8207 0x1f1c61f87f694eb)) (q (w 0x1fc23e3c6070d16 0x1a1444587c119ca 0x2c8c37647c78f8e 0x268662089a09117) (w 0x1a8a53ec29506ad 0x60a546cca91a1a 0x170c25e4a99990e 0x2ac65648d1a953b))) (q (q (w 0x27765588ac913b9 0x1e32558c18513c9 0x26ec3794ab5957a 0x23c647887449377) (w 0x1d643c482e91005 0x1d142e6876e957b 0x2bb608d8d1e9593 0x1de257ec11b01e5)) (q (w 0xc7648386bd063a 0x197c483cb5f1941 0x5a40b38890961f 0x15ec50b84ae9623) (w 0x5a42a044af8f12 0x2b40d181a51622 0x1e242be87848a83 0x1144409864a9637))))) (q (q (q (q (w 0x1e040e1867c8c97 0x74a590cd310d8e 0x309413c8049047e 0x218c1158a148093) (w 0x267c210898483a7 0x218c1158a88847f 0x243a491cb8b1246 0x22dc62f490f8456)) (q (w 0x1d32535ca6b177a 0x192c5a1474d8cde 0x15ec3b84b438a8e 0xb140a54b4b8ee6) (w 0x6ac3664b5182a2 0xf403a4b618d06 0x16145f5403d853e 0x1bbc0d686ce80eb))) (q (q (w 0xfd402b853896e7 0x1a2229cc6291136 0x293a314c7d5039e 0x1a6a1e7cb2d079e) (w 0x2df634686a3038e 0x30325c0c1bf0d8d 0x1dba5e1c2c304a2 0x1d5a5e6c7710a2a)) (q (w 0x4844484a95952a 0x2abc2874bd18236 0x270408c8a0c97ab 0x28365bc8c4b1876) (w 0xf9419c85611781 0x213219cc3750b0e 0xe9a1bacb2114c6 0x6dc3774225844a)))) (q (q (q (w 0x9ea1d3c7890d0a 0x9ee3c186750c9a 0x6dc333867f0c99 0x1e3213dc27b0366) (w 0xcf22b0c08513b6 0x29c57049db890a 0x25408e819e95c3 0x5846138a629783)) (q (w 0x2fee2bd878697f3 0x21ba594c4851651 0x15762ac855d0746 0xc8a231c48508c5) (w 0x844ba434d869a 0x9541e9818492eb 0x18243ff425580de 0xc5ba8ba687a7))) (q (q (w 0x8c121823b140e 0x300647182951502 0x1e0c37481ad0d91 0x1ba61158af4835b) (w 0x85e00e8217040d 0x290a60ac57b0d99 0x305425e4c1f8b02 0x308636985bd0c1a)) (q (w 0x63e287818f0a19 0x164630485910bd9 0x2442613c5c90121 0x1e725eccbdb17b2) (w 0xe045ad87330b2a 0x2cac0138a6c8f3b 0xdba536c73311a6 0x2b545494c2f899e)))))) (q (q (q (q (q (w 0x2b5629682b89527 0x14b61c0852d185d 0x30be18f83210019 0x68c31980a70dfd) (w 0x30fe45e89b29873 0xc9e1218c41064d 0x1ff2017c02f00fd 0x186203fc7771706)) (q (w 0xac0cb819300fa 0x2c542bc8bbc80fb 0x310e0ef88009707 0xd5a41fc83f0fa5) (w 0xe945814c4d843a 0x20621d2c149029a 0x12c439d47138e26 0x24409587ba9607))) (q (q (w 0x2eb450a8cfa98a3 0x20fc4d78c50975b 0x1fec2c3812b0122 0x26bc3e9473f8e7e) (w 0x32c437483f978a 0x1136226850e8197 0x11120bcc17902a5 0x2f140b74445861e)) (q (w 0x27044a5844482df 0xa4439e44458e7e 0x281a2a5c54b0402 0x1654400473d84ce) (w 0x33fc2bd89750a6a 0xa43fd81f3123e 0x14d639f8ae9004e 0x25d61f9852f16b1)))) (q (q (q (w 0x12f24d7c1970de1 0x2ba60958091107e 0x4ac083830f135d 0x152c14589aa861f) (w 0x1fec48f857b1002 0xfd22a5c73f03e6 0x1f4c2098cff12ea 0x2b4368880909ba)) (q (w 0x33241fa49758e7e 0x2b40ca86f0935f 0x314639f812b00f2 0xe5a629c8530a21) (w 0x24a43c543978826 0xd5414a8c4298af 0x24a43c58309061a 0x1cfc09580910f62))) (q (q (w 0x26740c94309907e 0x20023d8cc510256 0x4ac048829501ca 0x314418440e58e7e) (w 0x22f445489aa907f 0x1cfc41f82730402 0x33b4368483f81ca 0x79c60c483f907e)) (q (w 0x1cfc1aa88a90652 0x26ac10a83569253 0x31441398355063e 0x1cfc1848929148e) (w 0x202462b883f01ca 0xc2608b875a81cb 0x121440382f518ed 0x20fe27d847f1746))))) (q (q (q (q (w 0x316a494c0791241 0x2b741fa49ab8a8e 0x1843224c1984e6 0x2b0a621c73f177e) (w 0x1e2c3e1883f12ea 0x200413a82950f3a 0x33fc2bd80ad0a96 0x5ac0f987fb123e)) (q (w 0x1e2a0b5c16f0e7e 0x200414a875b157e 0x6c39f87fb0af6 0x1ab413b816f178a) (w 0x5ac368844512eb 0x5ae00d80e50452 0x1f0c41f83b90b59 0x7cc04886450e1a))) (q (q (w 0x15ec4008cff0a96 0x237429a81070ff6 0x1dd40b58155123e 0x25d229ac16f0e7e) (w 0x247c46e85350232 0x5ac0aa816f0e7e 0x55443c416b8eea 0x2324114801b01ca)) (q (w 0x30642ce45358e7e 0x5ac29a87748a97 0x4ba0b5c16f123e 0x24052805d1402) (w 0x9140bf4535977e 0x191411d80f70486 0x3940ab86d10a6a 0x5ac378801b0eea)))) (q (q (q (w 0x1cfc48f8cff177e 0x167a2d6c22902de 0x61c5928549081e 0x8ec1218247048a) (w 0x15ec40080f70fce 0x33fc5df86450ff6 0x91639f816f123e 0x1b443ba815701c9)) (q (w 0x5ac378801b048a 0x20fc56040e58452 0x1d6c3e18371133a 0x17451b862b07ee) (w 0x3940048ba7014a 0x1cfc04887e70b5a 0x33fc48f816b0de2 0x5bc3fd857b1002))) (q (q (w 0xfdc1ed87c281cb 0x29402e85350c56 0x1bc439f80910fce 0x5bc67f891f02d6) (w 0x2f1400d8614848b 0xdc4250875a87b7 0x5bc356891f07ea 0x2e8c08583db0506)) (q (w 0x1bc427d801b0256 0x1f12085c6ad02d6 0x201c621875b020e 0x42c3e1838114f6) (w 0x4ac07286ad048a 0x200448f8cff03e6 0x3960b787fb0af6 0x14c206dc16b01b5))))))) (q (q (q (q (q (w 0x42e527854707d6 0x24841878c430f85 0x36c356816b0036 0x313c13880790eb6) (w 0x5bc48f8cff0e7e 0x33fc0b740db81ca 0x6c3d8875a81cb 0x36c0aa816b0de2)) (q (w 0x36e0b7891f01ca 0x1e2c13b801b0631 0x20043ba873f052a 0x5bc06d87fb0af6) (w 0x1f9c58a87c281b7 0x1f9c68980db0fa6 0x2002072c0db0fa6 0x24409580e501da))) (q (q (w 0x3b6372881e81cb 0x1d6c19f80851851 0x200432686d082d7 0x6c3f3871d14b2) (w 0x5be35680db0fa6 0x3943ad811702d6 0x2024189833f010a 0x12ac356416b8eea)) (q (w 0xb8417482e7100e 0x2422122c0db0fa6 0xd1c08686ad088a 0x4ac04881f505ba) (w 0xcfc04280e50036 0x6e0b586f1048a 0x9cc05380ad0711 0x39422e873f0036)))) (q (q (q (w 0x1d6c0b586f103e6 0x2e9c121823a8037 0x6c3c5835504da 0x41c575416b8e7e) (w 0x5ac0fa820305ba 0x4ac048835705c2 0x6c3c5875b0e7e 0xd5c1708c2282d7)) (q (w 0x3940b586f103ea 0x6e00d878b0eb6 0x39400d892904e5 0x7ea00dc73f02d6) (w 0x5ae39f801b052a 0x247c40080ad072d 0x2443f384bd0af6 0x1cfc06d87d30256))) (q (q (w 0x2460b580850ff6 0x9dc3ba853b02dd 0xc240b5878b010a 0x24437880e50036) (w 0x33fc574401b8eb6 0x40c0d1401b8036 0x160c52186b08123 0x127400d86a70d5e)) (q (w 0x22dc5b486a9066e 0x1254352869f07d2 0x16145f484bc81b7 0x6a06dc0db0d52) (w 0x1abc06d80e58b7a 0x181435840db893a 0x36e24e86af01b6 0x281a081c5bd1645))))) (q (q (q (q (w 0x4ae14a8c85056e 0x1ac43028b9f0d51 0xac35386af0b7e 0x10ec549416b8d32) (w 0x36c3528a9b169e 0x36c3528bdf02d6 0x2d143a6416f82d6 0x1a940b5816f0826)) (q (w 0xe0429c416b81b6 0x344c285416f8826 0x7ee06d816b0d4a 0x2ccc5ec819b15b1) (w 0x31dc5538aa1058e 0x161425e42458a8e 0x1abc2de869f0d52 0xeec5428693048a))) (q (q (w 0x285423b816f0832 0x257c21d81f3083e 0x1a9406d816b03f6 0x91435786050036) (w 0x1ac40f983bb0d26 0x107c50a841902de 0x257c21d8a8508ee 0x5ac06d86a503f6)) (q (w 0x15ec354416b97d2 0x7ee38581a082df 0x9160418adf14d1 0x3532141c0db0a19) (w 0x22cc50a42b7879a 0x36c3528283056e 0xa0e06d851102d6 0x1432184c0db0a21)))) (w 0x5ac1418309025a 0x355a096c0db0d4a 0x2bd2141c0db0d4a 0xc2606d86a506ca))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,8295777898883607280199393268129810),(13,114),(17,1035924683063902376),(21,516155),(22,355825057190502431),(23,24181431194046605580967943),(24,4612122915973982560281),(30,524949448326762068645235622033),(33,53198934853679317580349574),(35,7301984406539018407394448899768392),(36,2150183024130998385228195511517224),(45,113812742332555),(48,1040449725315334291),(49,7600761145750876053526),(51,7121222421509420777611),(56,68010047157495888950247560),(57,1753174),(58,810742502201876559),(59,40047192331988312521137636160897663115),(62,963137300016918435932225585169),(63,1116961435118649457),(66,1572993),(72,465519862299957406928664150155),(85,932341341274325127),(87,7674777888649368551563),(88,927837191354318991),(89,117658348617879),(92,10604175415),(93,1121530463808970936),(96,564566249851293671611146838159),(101,1085491219214753968),(109,1013429227599626264),(111,2028471242300489109506482273075206),(112,11677450286),(114,991351),(116,2287535890473804767246),(118,8892357587952934977693),(122,64469342855604394662855955021918552082),(129,4612231017211802509374),(130,995394484165582994),(133,75264524642109966758838415),(148,391843406298734606),(149,9150670555626436157592),(150,1121520016703029272),(153,122408351372412926619615298),(158,65591900248762061748813964),(161,4462667441652123926058495919726737),(181,1085491219684065304),(183,83570467921944),(184,927821796849270862),(186,66498631664601462463430801),(188,66801121355896757796577416),(199,1026944424864243865),(200,132506252443793),(201,279240771163602966),(202,279240771163602958),(203,279240771163570190),(204,247715023680618510),(205,1085463729074856075),(214,1031429878388588577),(233,125359426314385),(234,562982392370028573),(235,91819019944070),(236,94018043199622),(237,98416425255046),(238,124804368777350),(239,576525631073411134),(240,92918531571846),(241,95117554827398),(242,99515601338502),(249,227),(251,576525631073271855),(252,14429708435),(253,968361341394960408),(255,10847144907794660253702),(258,1040455772025503878),(259,126455112851590),(260,126455515504774),(262,148112384208338605252131698888333815527873684424752051409866317896),(264,15101198493),(265,1121528813870399662),(267,15436406921),(272,1026944424931369105),(274,128102769434758),(277,123708548259985),(279,544988887400505424),(281,716158662683549838),(282,517962341498273814),(284,11678351531),(285,11544125578),(287,1121521666641600657),(288,1026919682966642856),(290,4381532821854065399363366304342033),(294,132506722107596),(297,117658348617751),(298,61964385023750113577902234),(304,4624936612328326437093035213947016),(306,72540862334601025858879502),(308,11879637135),(309,508932599234945041),(311,15101264029),(316,32989308665898),(317,72846082531392026856136735),(318,96768768565387),(320,9187523502581048737944),(321,69823768085966836880048152),(322,2271877479334687806636249575604240),(324,6457139632106493821062),(334,8892267487368790024334),(337,1085494517682217105),(340,8855301948225745174700),(341,1080963428250927248),(345,1474739),(346,1466514),(347,9187559534127987933328),(348,69823878815974173909311662),(358,2914864803867114258449),(360,1044962121035858055),(362,8117283551094550700171),(363,7121240444704224657556),(374,65289816381322892860866696),(382,8117274542246028517515),(383,896281202871910422),(386,517946946456313898),(387,1026944424864219289),(388,1013428127953780760),(389,32438948806682),(392,4243043903368260198426),(397,11476770954),(398,10469515325),(402,12886450332),(403,75264524651096822968082605),(405,5050916748228279694518374927654944),(407,62569364289238862561689622),(408,4612122903329330626591),(409,788221204926414987),(410,1121521666642018508),(411,639039),(412,32342566095827116572925966),(413,10603716663),(414,941318849084194848),(417,7932964730244871307328),(420,292768064666468384),(422,7674710329707558215816),(432,14794739153262386675778),(435,118210990121095),(437,702645114417717281),(438,136905372737665),(442,1008911879312097313),(443,14462706768234112671750),(450,4243142982560129671193),(451,1040455773166362759),(452,8523413693231168536710),(453,8486443636193032790150),(456,1121530462130905259),(460,1121514518809747640),(466,58337459887358199087628422),(467,8855301933380123099169),(471,1486230763086635018),(472,1486246156249423882),(474,702645109116059681),(477,990905181410615443),(479,495447091603677254),(481,123314123386405015691821122),(487,1121528813870227632),(489,8657911905),(490,4243142982560129671199),(495,495439944778072134),(496,495439944778072078),(497,495439944778039310),(498,495439394686681102),(500,1026944424327389391),(515,136352327991353),(517,1026944424864284817),(520,118208171581587),(525,1121515067424571573),(526,9187559536327480950928),(529,1085494517279621265),(531,869298093518168209),(534,1080987069898670224),(535,1008923428546789520),(539,2332724718724998253256490438705158),(540,1522263958689046546),(545,16644833409),(549,74960485050441682538389526),(550,132506252345520),(553,8412526041763293757582),(560,16643973226),(561,4464643543925894299718),(562,531473140380483606),(563,531473140380385302),(564,531472590289027094),(566,126447058804750),(574,8412710711340798935190),(580,7600743172038122463310),(595,1121528813466951794),(597,136904298659993),(599,1080969471604908096),(601,136905372762337),(604,114363102126219),(605,14563532854),(606,70376663924798),(608,121510196142230),(609,360331405596942367),(613,123152752238688),(615,113813212414094),(619,123314123386407213708361757),(621,3209999211442194341917),(631,4612231017210057261081),(632,531486884946894910),(633,436881601528569878),(634,12886327342),(635,648580473110839328),(636,4169446089253156413457),(639,576514084792107088),(640,576514084792107040),(641,576514084792041504),(642,576514084523606048),(643,9187559539076260069576),(651,67707778714526292569571424),(652,486447590205251631),(653,972895731106177177),(654,16644964481),(657,16711983320),(659,72543814313632103021019278),(660,4243233079294842822703),(662,69823399137573463825432678),(667,127558852591782),(669,4722659247085215539225),(671,136904768725208),(672,932350687727312960),(673,8560329705974331482318),(674,8117531279314249793682),(677,8892267506061763010702),(680,69823436013043914066174088),(682,131955220815950),(684,1117024664621465768),(685,16107036751),(686,9150634525732053311656),(687,1085497266461343889),(688,74960484802728311279583264),(689,7382859843),(690,571996609764109536384279568406),(695,1035924131965681798),(696,15503769766),(698,1085481873164337325),(699,8412683685342639022215),(700,1085492869623161041),(712,37783101327070711194812465),(713,96218408771726),(716,265729972281516046),(728,4612230989720387510304),(732,4624906904185382819165433150668936),(733,131949516464240),(736,118761685377159),(741,15436791927),(749,8523422699330978586766),(750,136904701386921),(752,72543260780689007853240461),(754,136903694885065),(755,1035907082286850064),(761,1116998822272401560),(764,864778000343892001),(766,118208171483271),(768,136352327647296),(769,9150593937252595531838),(773,1117010363922890814),(775,4612231007314519523357),(776,7674638264415126954119),(777,16107184225),(779,5050916748227246654317405447618592),(780,117570471193471488694116358),(781,8486466158039661658246),(782,14499438098204019736582),(783,14315123789751604543522),(784,14942159955973048975366),(785,15089733908562725388294),(786,990879339733221515),(787,4612122903329330561041),(788,9150593946049359388705),(789,8523422700980246069390),(790,995364244709793852),(791,8412584596254762442891),(792,14942313105852063088706),(793,96217939001483),(795,1040450275608092807),(796,5387070839946763231283),(797,2434136759790973803798492227059736),(799,711649014735487006),(800,8301958157414907936913),(801,1035908187906162790),(803,1080944184179867760),(804,15052993570294320398402),(805,8892375604000712237256),(806,1085492869622636697),(809,9150666051479267909830),(812,702641815480746012),(813,4353949547791886106646),(815,1008893188151312417),(816,80273610948714),(817,35666521691354353029759001),(818,534852967607865303783185719431),(822,544971292731129894),(823,9187564042676491460815),(829,4612203964823819755546),(835,14362271850),(841,684627416971264024),(859,391843406298734618),(860,10671497355),(866,4543737650481146651058823999266847),(875,702630264970797082),(876,136904768463029),(881,8265069192108837552161),(882,132505983983792),(884,1026944424595366033),(891,1008911880251326497),(893,8412692696942356586638),(895,80273610948666),(896,932356186829086879),(898,1008885488482263073),(899,6161892629038070423602),(900,96768767647783),(901,968361341193633816),(903,72844901764127625510502540),(905,1121521664494370987),(907,391845605254864921),(909,396364600662482975),(911,4722911482202070376473),(913,563003285104230429),(914,98967590600828),(916,7637821337461775802507),(917,9187505493132019638479),(919,128107534688406),(920,1085492868750647441),(921,1040455773166624934),(922,1121528813669064924),(923,864778000343957537),(924,1425454),(925,1013428676367556761),(926,8892375574860365389991),(928,4612231017210728374301),(929,563013732343996476),(934,616566985831280376637992591560),(947,563014832191553595),(959,4464404833902378016800),(974,8892371099301170503857),(977,1013427026764472460),(980,1008911879848673313),(987,4243021385370123362333),(988,517946946456313882),(989,576525630670618671),(990,810742502202245148),(994,571996609764109536384212213782),(995,594280739987465425948097765423),(996,6161743979463571816470),(1010,463901001410535466),(1014,896281202939060246),(1017,516150),(1030,788210208669253766),(1031,1080969473349263407),(1032,131956832059503),(1033,125359158403281),(1034,113813011112078),(1035,131956831797359),(1036,1026926830530494635),(1037,35667370426252419142180911),(1038,932357836364963985),(1040,1026940026482163865),(1041,1008889889078911009),(1042,563003285641101341),(1043,292764214429425678),(1044,66528037625918),(1045,576523981403512894),(1046,72846488431801645016768544),(1047,113810125013137),(1048,136905372475561),(1049,8412692695292820635790),(1050,1026937277300465809),(1051,436897545990701085),(1052,1121523315305160857),(1053,1008893188419584033),(1054,116009685147786),(1056,8412584594056007590023),(1057,532543),(1058,16108011631),(1059,16644751479),(1060,16644882551),(1061,9150148073741452017718),(1062,1008911880251637793),(1063,13825335350),(1064,1035951066040369199),(1065,8412710712440176369806),(1066,118211527385238),(1067,113262583472192),(1068,1035941176878686272),(1069,481918149437308975),(1070,1121523315976560841),(1071,562985691509030944),(1072,8892199930625599651856),(1073,1026944424863801489),(1074,1085497268139466959),(1075,1008893738108371040),(1076,1121523864993988761),(1077,8855464099805516210305),(1078,136353335009399),(1079,132506252411087),(1080,118208171548814),(1081,118208171557017),(1082,932356186829086859),(1083,716157013415608374),(1084,113811198828698),(1085,265742616665235481),(1086,4612231017210392829981),(1087,14429708351),(1088,1035945575999725773),(1089,132504104665257),(1090,8265010636518528974944),(1091,1116991675178483841),(1092,4058765635257266298927),(1093,5829734142124409471006),(1094,86322065752122),(1095,80273610948732),(1096,864771402066083904),(1097,1008886590141939808),(1098,103915929870492),(1099,16107815023),(1100,1026944424931369167),(1101,1040449725382910154),(1102,8596714223584733085734),(1103,8523422700980582056135),(1104,136349106577424),(1105,391843957598208031),(1106,544999333096251417),(1107,1085491219147604166),(1108,12953493680),(1109,4612194960923368480800),(1110,12349448321),(1111,8154397743114857177230),(1112,74962256122560483270262928),(1113,123709555286161),(1114,70376663924795),(1115,1026944424662982860),(1116,80273610948662),(1117,68915892971990466314748043),(1118,106114617548957),(1119,576523981604839483),(1120,1117015867252219958),(1121,1117015865775882297),(1122,136904298848457),(1123,113810125045899),(1124,932341891634380959),(1125,14315123807345938333762),(1126,123709622001783),(1127,1080977170870689822),(1128,87421510426771),(1129,8523413693780991524998),(1130,117657945956491),(1131,1116998823077904536),(1132,788217356300238987),(1133,508960090113040416),(1134,932341340804694166),(1135,136352327721024),(1136,136354475204704),(1137,1085473625686343855),(1138,10671538323),(1139,132506654736553),(1140,4169428061659701960721),(1141,9187505493132288057501),(1142,596756620066319953411897024646),(1143,1085494517078286505),(1144,136352327221305),(1145,131951596937240),(1146,121508719665298),(1147,132505044328590),(1148,644073574545883183),(1149,8154433764214355206280),(1150,576523981604708414),(1151,1026944423991386257),(1152,131951999442974),(1153,1035941174596984862),(1154,113260301770782),(1155,67706967156870089911959585),(1157,927847088032440384),(1158,5866722220709424185450),(1159,1026944424058495121),(1160,1121528813870399654),(1161,711631969956159518),(1162,16175112368),(1163,8412728729037776216221),(1164,923324245609709708),(1165,62265546463902608049389646),(1166,8412728729038245978269),(1169,8412728721338912678033),(1170,1035914786183626779),(1171,16711983288),(1173,16107552879),(1174,716158662817660982),(1175,123156980162656),(1176,1080987070167130256),(1177,15436013674),(1178,1040445877024596103),(1179,1013428126947156118),(1180,4464503913093844484121),(1181,136351858401432),(1182,833234654902837280),(1183,1085469226834428073),(1184,972895731307823254),(1185,136352328261805),(1186,1121521666642092236),(1187,1040445877024710791),(1188,8265006119717513207839),(1189,96217939026059),(1190,9187505493132221030607),(1191,65289669010057027776749704),(1192,103916265373852),(1193,1013422628717961364),(1194,15906472108),(1195,11745353867),(1196,35667554709024130031992854),(1197,33249407921889691792883726),(1198,1080990361922691111),(1200,927828394320977935),(1201,1116979576859156510),(1202,91819892392071),(1203,55616786497414924738887814),(1204,1116998267818156087),(1205,576523981604479031),(1206,1049465171377447046),(1207,98967590600758),(1208,563012083009683516),(1209,563016481593065532),(1211,1035947225669755014),(1212,87421711663243),(1213,4722911471757045719072),(1214,396364601467789343),(1215,87421443252359),(1216,11879669898),(1217,118211594018951),(1218,9187505493130878361745),(1219,6161743979463638966294),(1220,1116976274834137143),(1221,517972787932512298),(1222,1085473625417785500),(1223,136351119769643),(1224,927828395126538267),(1225,1080950782457413659),(1226,8264843959344266731547),(1227,136903694753961),(1228,136902151102633),(1229,1085492868750647503),(1231,1121521666642018461),(1232,1121528813870096560),(1233,16107962497),(1234,113810125013127),(1235,576525630670594095),(1236,72846488503903778604712080),(1237,1121528813869990059),(1238,8412584591307564245134),(1239,72846303964405995347959950),(1240,544971292731113504),(1241,98967590600762),(1242,96216797241383),(1243,517946396499173414),(1244,98967590600767),(1245,1116998271307816990),(1246,96768768704678),(1247,1253439),(1248,96217938993287),(1249,1121521666642116753),(1250,4353724365611158724633),(1251,68916926097749931902288020),(1252,4464643520833666670617),(1253,9187505493131348123793),(1254,106114617516185),(1255,10671562899),(1256,5571448169104933314598),(1257,1425471),(1258,103915594293390),(1259,96218677321870),(1260,8412526042313250930856),(1261,941318849084186656),(1262,75263897205082141758783521),(1263,1294399),(1264,810742502202261534),(1265,136353267228750),(1266,1008911880251736097),(1267,123159127646304),(1268,1085491220020134095),(1269,864790096045736000),(1270,87421577379898),(1271,68009751991583457846370444),(1272,1008911880251703329),(1273,48384350666774),(1274,1085494517279613073),(1275,113811198828691),(1276,8892118868581959295122),(1277,8412728726839155613899),(1278,136904768684244),(1279,58034896418080613427060769),(1280,1040449725315760270),(1281,87421711687819),(1282,15101264077),(1283,132506721845420),(1284,1031447472856350753),(1285,1080987069696835665),(1286,1085463728135282833),(1287,869290946491195534),(1288,7084252354570109820987),(1289,1117005965943611470),(1290,125359426871496),(1291,12885426239),(1292,67705675501926177237581846),(1293,815247750492995727),(1294,132506520658095),(1295,936862535503962271),(1296,33248374904215516744073233),(1297,265729972281491478),(1298,12953518253),(1299,15101296841),(1300,3894655970672827581642032573849633),(1301,1008911879848984609),(1302,8265069192108703334433),(1303,1040428282691068039),(1304,12416573609),(1305,106115221545105),(1306,1117015863091470423),(1307,69823878608786598065922194),(1308,7969898747490334834823),(1309,130304208887976),(1310,3210012709046534217745),(1311,4611978784842115702810),(1312,123709823754385),(1313,563016481593212990),(1314,127007620407462),(1315,106114684657821),(1316,4464404833902378024992),(1317,563012083009732682),(1318,716152614832619626),(1319,1121528813870252208),(1320,2914864812663677116442),(1321,1026944424662892697),(1322,132506722214096),(1323,87421443252330),(1324,265729972281516054),(1325,711654513233231905),(1326,131953811882113),(1327,1572927),(1328,106114617548942),(1329,10671595662),(1330,66498742214450520209424524),(1331,1080962878159519856),(1332,2914864804417272725521),(1333,1026944424528289937),(1334,69823878815974173573497000),(1335,106115221495953),(1336,16644055098),(1337,8486335536606225973407),(1338,131951865372700),(1339,1085463728604979342),(1340,6789090952341408063623),(1342,132504104665263),(1343,123615100291544634567647238),(1344,136905372336297),(1345,936862535235526815),(1346,118761685926023),(1347,114363102478471),(1348,1026942225639629000),(1349,8412692694193309008011),(1350,8264852999535111446559),(1351,79172958330896),(1352,4612194984015327354909),(1354,126451555524662),(1355,963857741633405062),(1356,8117432182527241699476),(1358,576527280139386935),(1359,6161892629037869097010),(1361,8560329705974331457736),(1362,1040455772629491847),(1363,1121530463808970968),(1364,1121521666642125017),(1365,136902151151773),(1366,8486479672687237652682),(1367,1026944424931295389),(1368,554663635604325655665584472097),(1369,8855446047466539458593),(1370,9150593972440189042721),(1371,1040450275608510671),(1372,1121528814205984976),(1373,4612217505313005887550),(1374,1117024661869035577),(1375,4722659247085215547417),(1376,4353868498943659786262),(1378,7084252339176946802713),(1379,3578947591070816616470),(1380,15436013626),(1381,576521231281930295),(1382,8597155617034575487126),(1383,5866708683518101602350),(1384,1008893182312103969),(1385,74961702841851407526166680),(1386,69823804979456633566773350),(1387,123709823770769),(1388,7969961829221736317074),(1389,4612194978516896579613),(1390,15637995687),(1392,1040428282691182727),(1393,1026944424327389329),(1394,563013732679901276),(1395,2031735),(1398,7932928700348475007112),(1399,10671472663),(1400,8855306451275415355536),(1401,136353267253359),(1403,1085463728873414795),(1404,75264524642109967228846280),(1405,136903694131257),(1406,64987511238522682488291475),(1407,9187564045974489211056),(1408,1085494518957662409),(1409,1121520015226773657),(1410,132504104698001),(1411,1121523315976626377),(1412,132506990485680),(1413,1085495067505336465),(1414,1040450275608019079),(1415,8265010639266368323617),(1416,864778550032515136),(1417,7969898747490334834833),(1418,1085492869623152855),(1419,132506655137993),(1420,16107036726),(1421,1080990367291924544),(1422,13825441903),(1423,87421443268750),(1424,1008911880117420065),(1425,563014832191529022),(1426,125359158263965),(1427,132504104665233),(1428,544988887064903712),(1429,95668787273871),(1430,1121528814205984944),(1431,87421443227783),(1432,10671595670),(1434,1121521666105204940),(1435,1035924132972314758),(1436,8560329705974532849870),(1437,1121521666105114777),(1438,132506252443855),(1439,136902151110809),(1440,96768768688143),(1441,9187564043226448634056),(1442,136905372664009),(1443,1121523865061171353),(1444,106114684625049),(1445,16107036730),(1446,96218408665226),(1448,972877035583225992),(1449,64685316587034078205370438),(1450,113810125045905),(1451,106114214731921),(1452,132506722107595),(1453,1044962122311327951),(1454,113810125070481),(1455,106115020071065),(1456,702640713820807199),(1457,9187564043225576104141),(1458,9187564041576107335884),(1459,1085485721589465289),(1460,1040449725382910157),(1461,1117015867454570701),(1462,106114483200145),(1463,106115221594269),(1464,869298643206905910),(1465,8855148809891133005857),(1466,128108541042822),(1467,66498447057536491931697290),(1468,96217938968721),(1469,1116978473857392668),(1470,8265006121922442043416),(1471,869296444452053046),(1472,8264843959344669401113),(1473,1085492869623111884),(1474,3209981192645638348817),(1475,711654512695975969),(1476,131957033476281),(1477,1013423729169260689),(1478,70124486651089690659840030),(1479,702640713217089569),(1480,118761685573767),(1481,9150666051479267893455),(1482,87421241901195),(1483,64877025058838),(1484,91819892498566),(1485,1013425378637856907),(1486,833229156942012438),(1488,1008923974476578905),(1490,1116991675178483832),(1491,96768768655499),(1492,557138306461838821665126088838),(1493,7121294485151041167390),(1494,132506453811353),(1495,128104850071694),(1496,4612208489314839396381),(1497,136902151209113),(1498,1085473625149415478),(1499,1080977166776803382),(1500,869293696008462390),(1501,8412728728488557338831),(1502,1026944424528707788),(1503,1040445325188653191),(1504,716157013416091783),(1505,8744765601171123798112),(1507,1026944424931434711),(1508,113810125037703),(1509,716156463526002742),(1510,126451555524666),(1511,7342335619424651501590),(1512,7932964726946336424000),(1513,995414279334748358),(1514,1026944424058880157),(1515,1116991675178483829),(1516,75264524642111064458494120),(1517,1026919682631073959),(1518,1116961434917298230),(1520,1121502422705234089),(1521,75264044855604722401665196),(1522,8855148803289835233310),(1523,810742502202212376),(1524,10201063448),(1525,98967590600810),(1526,136904567160984),(1527,75264524642109967430238414),(1528,1026919682631098536),(1529,927840490828922958),(1530,1035941169227751463),(1531,15435948079),(1532,10671595655),(1533,105560700477504),(1534,516143),(1535,4243215040154167599151),(1536,9187564042674343706799),(1537,1884279),(1538,963853886832238615),(1539,1080962878159519873),(1540,517946396499173398),(1541,3624263723),(1542,1008905284121591904),(1543,47153494062834282639663137),(1544,702645114417979425),(1545,66498447197157976588845200),(1546,85769491177500),(1547,117657944973335),(1549,477896845173195353846318374943),(1550,1085495067438088337),(1551,4612231017211802140719),(1552,9150287685331309805596),(1553,391843957598109727),(1554,32989308665882),(1555,974903),(1557,1121523315305357481),(1558,616563963442885807079188152454),(1559,8412584596254762442899),(1560,114910240563337),(1561,13825335343),(1562,8412728729038312677529),(1563,106115489980561),(1564,788217356300206138),(1565,1085463728873529489),(1566,106115489964177),(1567,7121253956603356618810),(1568,1121528813870096557),(1570,74962256293718159898493070),(1571,87421711753363),(1572,114363102445583),(1573,96217939001489),(1574,106115221495945),(1575,932341891634380939),(1577,8412728729037709107342),(1578,132505043869835),(1580,562985691509096480),(1582,1008919573678522415),(1584,1026944424595398801),(1585,1026944420635943057),(1586,644062579161038879),(1587,1040449725315530886),(1588,126457662529583),(1591,113259899117592),(1592,131955220668463),(1594,1121528813870317779),(1595,1121528813870317752),(1597,959353042628714636),(1599,7969952807728763314312),(1601,5866771765803084726378),(1604,1040455770414563399),(1607,864778000343506977),(1608,132506721984685),(1611,15436013683),(1612,702614872076328991),(1613,113810125070475),(1615,4464643554371925901368),(1616,1008893188419747873),(1617,8855301930079440609313),(1619,711652310518341665),(1620,711654513232846881),(1622,9150512885652569923662),(1623,810742502202146832),(1624,869293696008462448),(1625,136902151053457),(1627,7600761203479598972961),(1628,869295894763380881),(1631,869295895233265820),(1633,990907380299702411),(1635,8117513263266808783002),(1637,8321884203),(1639,1040450275608486038),(1640,481918149437284378),(1643,963853889651286074),(1644,132504104575133),(1645,2914864813214439653393),(1646,16711819465),(1647,355810211233259542),(1651,67705712670180088998838368),(1652,9150598488137800417432),(1655,990911229328965786),(1656,1013430876733259930),(1657,1117015867252219962),(1658,8855148809891132743705),(1659,1026944424058912921),(1664,15436054639),(1665,1035951073422860384),(1666,15435948090),(1667,126454307086364),(1668,648576623611994127),(1669,8855148809893817745441),(1671,9150233644879191466009),(1672,869295894897729693),(1673,1085494519091962077),(1674,15436726383),(1677,864778000075071521),(1680,8486367051903113371681),(1681,58034269170230913495998497),(1682,126456723005504),(1683,8892357580805170086086),(1684,126454441304094),(1686,47153494035810483368894497),(1687,990907380635639962),(1693,4243016880121228550169),(1694,7637740263871517638790),(1695,5829734112983526015006),(1700,96768768434215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7c42a87070a6d 0x2814215430f872a 0xac41848ae3061e 0x2fa406d86a50036) (w 0x4b435785c30d32 0xa0e0b582830d2e 0x1a9c2be88bf0035 0x1aac30686990506)) (q (w 0x144409686af02d6 0x1c2413c40db81b6 0x762096c2b1136e 0x1a4a0b5c15f02ba) (w 0xa0e50185fd0822 0x329c19f8b5d16f9 0x1aa2184c8230d46 0x1a842e78be91646))) (q (q (w 0x2be2187c6b10d2e 0xce43538b4503e6 0x1a7c350847f0d52 0x1a9c0f98c888633) (w 0x1a54354833913e6 0xce6083869f0d2e 0x1a8434a86970632 0xc6451a83388633)) (q (w 0x1a84625830f0d56 0x2fe453180790612 0x329c0b081a11046 0xa0c19f8b7d0d46) (w 0xcfc4118ca716fa 0x28c44ec43098d46 0x1a5414983571152 0x2e434c86a9134e)))) (q (q (q (w 0xa0c358860916da 0x1a6c34b86a30d4a 0x15c435340b98612 0xf8c0fa81fd06e2) (w 0x172434c82b105be 0x1a541ff858d0036 0x684319869f020e 0x58434980790146)) (q (w 0x199c5fc81f914c6 0x1a5c35180b90cbe 0x7e434940b997d2 0x32a460886b90bfa) (w 0x1ac205cc6a30172 0x20c3a542838c12 0xa0c351430f8ce2 0x1a240dc87d48507))) (q (q (w 0xc1c443198de6 0xf4c1b687ce8673 0x181466543898ff2 0xe2612b8389131e) (w 0xe261c486070ffd 0x8c43b486091995 0x7ac44343978712 0x25342aa439f83e2)) (q (w 0xf6e50987b487a7 0x1a12207c5231429 0x1d62215c68b0c0e 0x1dca222c75f0c0e) (w 0x332c53886070966 0xe261c482310eda 0x128660686090e49 0x1bba1c4c389072d))))) (q (q (q (q (w 0x1fda1cbc6f50c0e 0x1d7a29ac7cd0c12 0x1d7229bc74f0c12 0x36a29cc75f0c0a) (w 0x336c1e9457d8212 0x16b60f982128b3f 0x1de22dfc1d51009 0x6a304c7690c12)) (q (w 0x14dc1c4860d860a 0x14d230ac609061a 0x9dc12b85ad0fca 0x185422182f306a2) (w 0x191629b8389010a 0xd441708bff0c11 0x84c25085350536 0x14dc12b81f31062))) (q (q (w 0x191430a80850886 0x183429c45358036 0x1d4c25945398712 0x14e425383050c1b) (w 0x129e18685350712 0x129c538876d0965 0x104c06544a78a6a 0x129c1aa80848197)) (q (w 0x14e620983f2894f 0x7cc10987db0965 0x183230ac2570a6a 0x97c29a861503fa) (w 0x129c13b85f50be2 0x18143fe460d8712 0x17c451046058ffe 0x22841c482770bea)))) (q (q (q (w 0x183404284a7054a 0x143c47c88528be3 0x17c41ed841310de 0x18341cf860514e2) (w 0x14d425382770536 0x127420e43db810a 0x270c55485de883b 0x249c1a98af10596)) (q (w 0x129e0428a5d180e 0x167a29ac9970109 0x9dc4cf85350a12 0x17d4578835703d6) (w 0x2d44d1838904ae 0x142604283db0a3a 0x1e8c1f48cdb0aa9 0x267c1aa82770496))) (q (q (w 0x142452e81ef0642 0x14741c480850bea 0x1f1a1c4c3db1346 0x1cac1e981f31546) (w 0x1434287849d0bb2 0x2d44d18613144e 0xf6c52e81ef0a3a 0xf6c43589a287a7)) (q (w 0x14442f28a148a13 0x7bc28e89a30a12 0xf4e1e983db14ba 0x7a44568389197d) (w 0x2d412b83d315e2 0x301a05ac3db010a 0xe260f881eb03de 0x268c28e8257094d)))))) (q (q (q (q (q (w 0x8844f743d387b6 0x30f414c82fb049e 0x2144e183d3115a 0x147405a842b0712) (w 0x10ac65983db1346 0xf6c28e8085016a 0x1dcc3038778816b 0x221c18188ac849f)) (q (w 0xf6e5ce835687a7 0x12821cfc1ef073d 0x128604282f905e6 0x1472253c57d1809) (w 0x17d405a80e114fa 0x2d240954509810a 0x38414a85090446 0x147404285f5016a))) (q (q (w 0xa5445483d28257 0x17d405a80e10a3a 0x110c5d6812b010a 0x2cfc095c51d073e) (w 0x27045d44223810a 0x301c2588bb30592 0xa1c14989a3072e 0xbec1118295051a)) (q (w 0x2142fa80b501c2 0x177c09542238256 0xe7e04283530596 0x6841e280ef09a1) (w 0x286c50a81670a1e 0xe7c2568389128a 0xa341438c0714ba 0x2d407082951346)))) (q (q (q (w 0xf1609580850bea 0x69454b802704e9 0x29741cf849d078a 0xa1c4d18397180e) (w 0x2d40708295051a 0x88c09580850bea 0x2d413880e0878b 0x17bc4c343d38bea)) (q (w 0x41c13685f5088a 0x2d4070835705c2 0x78c47280850bea 0x29741e980a70142) (w 0x2d4070839706ae 0xf4e1e280850bea 0x2f8c221cc410045 0x2141ab83551062))) (q (q (w 0xf4c1e289150256 0xf162fa80b501c2 0xd5441884430941 0x21414a812b06ae) (w 0xdb42fa80b501c2 0x21ec12743d38256 0x297447988bd14ea 0x2d40708357167e)) (q (w 0xf1409580850bea 0x93a221c3d3088a 0x305c22285ef0cb6 0xf4c4d184b1093a) (w 0x7d400d83c50256 0xa1c6038a5d0836 0x214221828d07a6 0x4ac2fa80b501c2))))) (q (q (q (q (w 0x301c52e8b6e8837 0x110c14683d3050e 0x17d405a80e1010a 0x6ac2cc824e888b) (w 0xa4c215844514ea 0x1e41e283d30886 0x384042841b04ea 0x9021e2c5f5016a)) (q (w 0x29741ab828d073e 0x17d405a80e10486 0x9061c483c5010a 0x9041e283890e25) (w 0x1822120c0850256 0xa0c08482e11812 0xf1412188e305f6 0x2142fa80b501c2))) (q (q (w 0x6c095836d0a6e 0x8a4182439f8482 0x4ac1b68537078a 0xd44186801b0c12) (w 0x21414a839f0942 0xdb42fa80b501c2 0x18221cfc12b0482 0xc3400d8305860a)) (q (w 0xdb429b83c50452 0x198a1e9c12b0482 0xe7c11182830bde 0x14dc30482b105c2) (w 0x38404283d311c6 0x9041b685f5016a 0x941c542238256 0x41c0fa847b04e6)))) (q (q (q (w 0x88c0398c0905b2 0xb8429b85ef0562 0x18245968b090b36 0x2f841798a3b06da) (w 0xf4c4718295078a 0x17d405a80e10482 0x88e00d812b010a 0x90c1238aff11c5)) (q (w 0x17d405a80e1010a 0x90611183c50256 0xc12123c3570109 0x128429b8351061a) (w 0x4ac042824106da 0x90600d83c50452 0x297417982431031 0x2141208389048e))) (q (q (w 0xe5a120c3c50256 0x29d438b898112ae 0x2fc41278353063e 0xa1c52e83c5051a) (w 0x23cc24e80730712 0x4ac11189a30962 0x2d40708241052a 0x182c042c0850bea)) (q (w 0x4ae04284bc816b 0x1e3c3c381030f11 0x1cdc37489e48447 0x243a120c1ad0bf2) (w 0x12a42fc81ad15c6 0x1cdc4f281ad8482 0x1bd444586ee8483 0x252445e8a8c848f))))))) (q (q (q (q (q (q (w 0xc2434d424f8316 0xb6660d89e08507 0x1bd2182c293167d 0x77a1a8c6df1a7e) (w 0x6cc33341df810a 0x6dc347436d8cd6 0x1220dbc36d0392 0x12610782b105c6)) (q (w 0x330a107c1af0e45 0x25aa1b6c3b9164a 0x21445a4389810a 0xe5e44e85e28717) (w 0xd2a1cfc0851539 0x2141a2434b810a 0xf160428504868b 0x17521e9c0850a01))) (q (q (w 0x2142eb441b810a 0x110e04285d28857 0x17a2222c0850bd9 0x21428144a1810a) (w 0x12f604284fe8953 0xd1a27fc0850bd5 0x2145654347810a 0x11e04280468a03)) (q (w 0x2afa281c0850e3d 0x2144154505810a 0x147604288fc8a13 0x1eea29ac0850a75) (w 0x2144bd4537810a 0x155604289a68a77 0x7da2bec0850c05 0x25841324085810a)))) (q (q (q (w 0x132e26587cc83ef 0x30b22cfc5c50255 0x2c822e9c009000a 0x6940d0809d02ba) (w 0x175e056862a8bab 0x176614a89a111c5 0x24fa196c32d142d 0x12a43eb41e783ce)) (q (w 0x17962e4812a8bc7 0x17a644b85471a29 0x16a2f5ca5f0255 0x309c2f588570702) (w 0x175c42b812a8bdb 0x1e0c52f85ed0686 0x1744644343984e 0x17b60568a011a7a))) (q (q (w 0x17be3b285850ee1 0x9dc13e89d111b1 0x7d42e4832d0696 0x47c4db83b48be3) (w 0x2842f881a51296 0xcce050833303ea 0x17aa1dacae70255 0x1aac2bf85eb867e)) (q (w 0x1a7c46c811f05ce 0x47c19f833305ce 0x256434c45f191b2 0x17241968107023e) (w 0x14cc17381f5172a 0x17d619f80a10666 0x9d439980590be1 0xac42a382df03ea))))) (q (q (q (q (w 0x1a4c34c80a10bea 0x41c1c382e7080e 0x210c19f811f0246 0x302437f45f18b92) (w 0x41c1c385f10666 0x4aa199c33f0246 0x2dd450345f1866e 0x17d60018295174e)) (q (w 0x180e48882671355 0x382302c73d0a65 0x14622ffc5ff0b0e 0x146637586ed1226) (w 0x181e13b8355101d 0x1d12304c2b11529 0x182e3b8876f0a52 0x339a306c87f13bd))) (q (q (w 0x236c3a546138bfa 0x1b340d786ec8c2b 0x198e495812a8c8b 0xf4a333c4bb0769) (w 0x704412466b88fe 0x1a4e2b584a08d1f 0x4aa34ac4bb1485 0x290433846a1992e)) (q (w 0x2b9c1c546a5837a 0x1d1425d849d0d5b 0x11fc0e088368d5f 0x1abe357874f0d76) (w 0x1abc34b84a50d59 0x22e2356c4bb0e8a 0x1abe4bf89cf0d72 0x71436d86970ce2)))) (q (q (q (w 0x1ca368c1af0382 0x12ec3f986ad0a3a 0x1a564ef86948d5b 0xb340aa8d2f0e95) (w 0x10cc4c28671147a 0x13b434b85c708ca 0x12b42588073182e 0x1a543ae849d128a)) (q (w 0x1ab423f875313be 0x4aa166c75f0db6 0x233425d86958fe6 0xdbc1e88a648dd7) (w 0x23540608b768e0f 0x1c1c1b4849508aa 0x289c28781a30342 0x1bac384c16109ca))) (q (q (w 0xb3616686ad0ea6 0x1bae25d8a430eb9 0x1d3a333c7f30ccd 0x19ae26982cd0cd6) (w 0x6ec34b8bb30e8d 0xe406c470d836a 0x5f418f8b711772 0x1c3434b87470ce2)) (q (w 0x19ac0da81bb0372 0x1b6c166874f0d5a 0x12ec1da87531026 0x2dc41aa417d8fe6) (w 0x19ae0e687471966 0x804147809b04e5 0x1c365b68b7e851f 0x17f42088a031171)))))) (q (q (q (q (q (w 0x1c5e5018bca8e27 0x67c06980651795 0x1c7e4bf892c8e3b 0x1cf63af87f31645) (w 0x12ec34b88cd0255 0x1aec3f98a050d4a 0x1b46368874e8d4b 0x17ca352c6bb0d4a)) (q (w 0x7043a787531386 0x1cfe35d86af0d2e 0xa4c042c0850e4d 0x12543ac88470e7e) (w 0x102c0c8850d1386 0x1abc34b81c10e9e 0x1cfe35d87f30ea6 0x71434b83070e9d))) (q (q (w 0x1d4c39f8671037a 0x19c2183c6a50d76 0x6ac34b874f10c6 0xc1c36d81a9035e) (w 0x1aea183c6bb0ea6 0x1d4c0e946a58da2 0x138c18346d18d4a 0x88419a473f8d4a)) (q (w 0x1a9418387530443 0x108401e43358e7e 0x24ec1818a1509c2 0x1d4c1ab88a9066a) (w 0x1cfc36886a5060e 0x211c3b38744807b 0x126c3af87590b02 0xc1c3a98a151166)))) (q (q (q (w 0xa4c39382a50d4a 0x1d4c39f8221007a 0x2cba01ec6a5060e 0x23ec1d080411862) (w 0x2c0c25882fb0a22 0x68c0b48bca8443 0x19c40de8697034a 0x33da19ac6bb007a)) (q (w 0x6f434b875309c6 0xc1c352803d0ce2 0x1cf43ab44218d76 0x211c5d686d18eb2) (w 0x1d4c18386a50442 0xf433881bd0d2e 0x1c443b42218d76 0xbc4110845d023e))) (q (q (w 0x204c39d8c3111f6 0x6f434b83350842 0xc1c3a9803d0ce2 0x1ba201ec6a50d76) (w 0x6ac33887531026 0xc1c48781a90d2e 0x1a5c0d586710ea6 0x1aec01e86db0352)) (q (w 0x74c34b403d8d4a 0x1d3c0e18671037e 0x1aec01e8747038e 0x5e4289403d8ea6) (w 0x2d7c5dc417994a6 0x5245e58ad10e8e 0x2b443a34221807a 0x3ec0b68bb90e3a))))) (q (q (q (q (w 0x1b403281790442 0xf43a980d301ae 0x1d1c5e08ad08443 0x5b407b834f1172) (w 0xc1e01e806502ee 0x2f2c56883570e8d 0xf403283070292 0x31fc57140cd819a)) (q (w 0x1d4c1e880cd14a6 0xc7c5dc40cd807a 0x2b4416a8bca866b 0x204c0ba83350e8e) (w 0xf43a981530292 0x2b4438f81a285ab 0xb5407d8bb90e8e 0x88406680d118c6))) (q (q (w 0x22e2110c03d0ea6 0x2dc216ac08f012a 0x2b443a3834f16ae 0x88406380f705aa) (w 0x10863a9803d18c6 0x14c07580211171 0x10842dc81490d4b 0x88401e8753019a)) (q (w 0x10863208a52819b 0xf406c833502fd 0xd3c5ab8c2e866b 0x2b443a38335017e) (w 0x2f2c45c80eb0842 0x54c066803d0ea6 0x2fe11081490042 0x14c0c0817d0035)))) (q (q (q (w 0x54c05f808f00ca 0x2b4205fc221007a 0x2ee43a3817d98c6 0xc1a19ac03d0ea6) (w 0x1d4c06c806d02f2 0x33605f80cd007a 0x33401e80fb0669 0x88405f80f705aa)) (q (w 0x9840c440bf807a 0xbc417b8bb916e2 0x51409f803d0ea6 0x34c39882a8819b) (w 0x104416a417981a2 0x250c5688b7902f2 0x208403680cd0e8e 0x1d4c24f8499094a))) (q (q (w 0x88605f813f007a 0x5fc06082c30699 0x51409f815d033e 0x2fc01e875302fa) (w 0xb0c4b740c18e8e 0x3640c482618436 0x8fc57184ed1286 0xaa61b4803d0ea6)) (q (w 0x5e4409824902e9 0x2de416a80d101a6 0xda406082a915a2 0x51409f803d0ea6) (w 0x2d2060c747017e 0x1d4c06080b59676 0x30611084bb0fe6 0x1d4c060806d0169)))))))) (q (q (q (q (q (q (q (w 0x88425d803d0fe6 0x2dfc03580cc816b 0x2d605f803d016a 0x3dc0b68bc11171) (w 0x19405a8bcb0296 0x2dfc3a3817d007a 0x2fc01e875300d6 0x62416183228183)) (q (w 0x1d4c11f84eb1286 0x92419140cd807a 0x33438b8ad0827f 0x4dc060803d067e) (w 0x1a940bf40cd817e 0xbdc5dc8b7101a2 0x51609b803d05e2 0x5fc4a1826101b1))) (q (q (w 0x2b44075823f15c6 0xf43a98bcb1172 0x5143a380cd026e 0x212a075c0bf0182) (w 0x8fc00d830d09a6 0x14c568817f0302 0x1d4c01080eb011e 0x1d1c09b803d0ebe)) (q (w 0x3ae05f80c1028a 0x252c0bf824902f1 0x2b445e5811d125a 0x3ac06880d315c6) (w 0x4dc0a28747019a 0x30405f803d0ea6 0x1d141898344819b 0x1d7c3f980d104ee)))) (q (q (q (w 0x3ae06080bf05c2 0x2b8c180821b01b1 0x3ac16a8ad1047e 0x30405f8753067e) (w 0x52c07b80fd16a2 0x2d601e80b5019a 0x2d43a3870d017d 0xedc1eb40b5807a)) (q (w 0x3dc128836f1172 0x134c0c0818501fa 0x6a05fc03d0ea6 0x3063af830d12e6) (w 0xdbc45c805504a9 0x1d4c0bf80fd01ee 0x1d7405f80c1007a 0x60426980c080ab))) (q (q (w 0x1544b780fb02fe 0xd3a02ac75d007a 0x2b443a38b710e1a 0xec01e8055125a) (w 0x30c06280390066 0x234202ac0b5017a 0x1d1c56882d5125a 0xcc01e8055167e)) (q (w 0x1d4c63180b50186 0x318c01e4055807a 0x24b40d140bd8ea6 0xf45b8874715a2) (w 0x15405a80390066 0x2c9401e4039817a 0x15605a803b0ea6 0x3ec0a08bb9069d))))) (q (q (q (q (w 0x2dfc1a740bf807a 0x1540c4806b0192 0x1abc5688747017e 0xf405a80bd0072) (w 0x8745e581488073 0x1d2a02acb490c4a 0x63c3ac88cd03be 0x2d63a7864d0a1a)) (q (w 0x2dc402a86db0372 0xf43f9875306a6 0xd5202ac0390ce2 0x2dfc19081890496) (w 0x2d202ac03d00aa 0x1d4c02a8747039e 0xe4338803d0fe6 0x73c272874e80ab))) (q (q (w 0xe4338803d0e8e 0x139421640b580aa 0x2f602a8039007a 0xe840a98cd916fd) (w 0xf405e864d0852 0x1d4c40980b50072 0x2d2205ec055079a 0x2d7c66c896f176a)) (q (w 0x28c5e540bf807a 0xe8436d814b14c6 0xf43a784310372 0x1d4c40980bf079a) (w 0x1d4c05e89170ce2 0x2d402a8039007a 0x2fe2768cf6817b 0x2f2449688c71171)))) (q (q (q (w 0x6e436d8c470183 0x15405e80bf0e9e 0xf401c86710ea6 0x1d6427c8756818b) (w 0x2d24064c7450542 0x1c9c025817f16e2 0x1b6c4a5815f12f2 0x1d3c062874b0372)) (q (w 0x15405a80bd017e 0xe43388753007a 0x3165e58b30816b 0x1d3c0dc86db016a) (w 0x1d4c02a80bd017e 0x15601c8671007a 0x1d3a05ac0c50079 0x19c40e780bd84de))) (q (q (w 0x1540d081390072 0x2dc2062c03d02be 0x1d1c1a983570192 0x1c9c0d08137018a) (w 0xf405a894b02be 0x1d2c02a80390ce2 0x1b6c0dc80bc816b 0xe4338803d016a)) (q (w 0x233455d8756817b 0x1d643af87f3017a 0x1b6c0dc874f0c9a 0xf401c8671016a) (w 0x143a05ac74b0ea6 0x15407e875307d2 0xfa405f80b5007a 0xf402a80fd0ea6)))))) (q (q (q (q (q (w 0x30436d40bd816a 0x2d405e874f0372 0xe4338805501ee 0x1c2436d4039807a) (w 0x8fc423869480ab 0x12ec01e875314d6 0x19c40d88054816b 0x1d4c01e80390d2e)) (q (w 0x15601e826f016a 0x20a43aa828f0109 0x1d7438988470fe6 0x2ee433588d716e2) (w 0x6d436d81cb0ce2 0x1543a781cd0e8e 0x21601e80390d2e 0xd5c04281e70eb1))) (q (q (w 0x2ee433588d716e2 0x1d1c01e81cb0ce2 0x1a5c02a874f039a 0xc7c1aa40558072) (w 0x1a5c01e81cd0e8e 0x19c2042c0550072 0x22a43a381c918c2 0x1d4c042874f059a)) (q (w 0x15401c8697007a 0x1d3c1668c60810b 0x1d4c0e481cd0ce2 0x2d601c8697007a) (w 0x1d2c3ac857f1485 0x1444557840d083e 0x1d7c3f987530a1a 0xc7c1a982f30eba)))) (q (q (q (w 0x15405a8747007a 0x307c39340bd859a 0x19c443082930eb2 0x1d7405e874f0396) (w 0x1d1c18f835305e6 0x1d7c3f98085016a 0x7a401c8697007a 0x143201cc01b00aa)) (q (w 0x10345de403d9776 0xf601e8aaf09da 0x15613782cd0035 0x1d5a042c91d0a19) (w 0x1fcc35080b58b06 0xb3413740bd8eaa 0x267c3958084817f 0x63c61a80848183))) (q (q (w 0x25541e483f0810b 0x105c60e855f15ba 0x4aa062c09f04e6 0x5543dc40c9925e) (w 0x3ae314878c819b 0x313a0a2c53d0855 0xd2c3c6416d846e 0x5e62b9844482eb)) (q (w 0x54a0becb0f1099 0x2a0efc8410066 0x3a10ec2f105ee 0x2782110c8930372) (w 0x227c102423f939a 0x16041c442558006 0x280c2fe889084c3 0x48c28b42a98822))))) (q (q (q (q (w 0xc060e68b8085ab 0xa0c1808ac50f01 0xc1e65486e68603 0x17f435c81f91125) (w 0x32bc0e287bc866b 0xf262cf8754869b 0x17741ab8bb915e1 0x12dc25a82fb16be)) (q (w 0x167c3a387551136 0xd8c25d80391156 0x1d7c2c7872706d2 0xecc3568745059a) (w 0x84c44d8b6a87af 0x58c45c440d8812 0x2204235836d09a2 0x349c54381f3081a))) (q (q (w 0xda427483b30812 0xb34356875306c6 0x1d4c59a86ea881b 0xeac605898a883f) (w 0x1d5c3aa841f155a 0x11a1d5c257081a 0x110c1c986310cba 0xf4c1e283c109aa)) (q (w 0x84c3ae8ae717ba 0xe43a487510a4a 0x1d64166874f08fe 0xfe41e2404783e6) (w 0x1d6402383ab0727 0xb343a7847f0072 0x2cd403943ab84ae 0xf063a985c715ce)))) (q (q (q (w 0x4aa1e4c3370791 0xf063f984bb0782 0x10362e28ad5192d 0x1d7c3938bfd0dd5) (w 0xf041eb8614883f 0xe41ebc3c507f2 0x1086166874f08fe 0x10843af80471529)) (q (w 0x11c10687548853 0x10a420f85d10eae 0xd8432a81330cba 0x10841d5874b07f6) (w 0x13543a883c50e4e 0x12ec01c847f07a6 0xef43af82cd0e9e 0x1d7a099c7490782))) (q (q (w 0xf5c0998c97008e 0xb343a7803908fe 0xa5c1e7404793a6 0xff41ff87590ce2) (w 0x59445c41338e96 0x50c308820d82c6 0xffc3ac8671052e 0xfe41e984d311b6)) (q (w 0x50e23f8039078a 0x654324811514fd 0x1e426a840308ce 0xfcc3af867106e2) (w 0x1d2c1d9881d07de 0x1d2437c87510286 0x1b6c02383bd0d5a 0xda41b184b70e8a))))))) (q (q (q (q (q (q (w 0xf141fc83d30782 0x1fcc01c80730b8e 0x456166874f08fe 0xf141fc8b690265) (w 0xe41e08047022a 0x325c166874f08fe 0x199c3f984bb0256 0x29c09281a4822b)) (q (w 0x22e2099c047022a 0x1ab4099894b0822 0x69a099c047022a 0x27045678bcb125a) (w 0x4cc25b83c51296 0x1d3c356803908fe 0xf041b48363059a 0x11e023811504ae))) (q (q (w 0x224a08acbaf08a5 0x4ce05080a713fe 0x1dca0a1c2c10565 0x16bc28141a78afe) (w 0xeae2d7841a86c7 0x22421e0c57f0eb1 0xd40a443cf9a5a 0x2a9c1638bd8806b)) (q (w 0xb1e148828b18ee 0x225c148807517e5 0xf5e2bd812a80eb 0x1e321fec16f0d55) (w 0x2fbc5a242238446 0xd8c34c440395f2 0x30e21b1c02b0eee 0x27044f6441f939e)))) (q (q (q (w 0xc74508878e8843 0x10ae50e87e28853 0x1db2218c57b0fbd 0x111609584438056) (w 0x4aa1a2c2e10689 0x147c43244538b06 0x1094153446b8a42 0x7bc0f58597122a)) (q (w 0x148a25ac5210a3e 0x1112258cbed0962 0x1d4c25887eb0b86 0x12d42c087e2888b) (w 0x1f8a258c44301c2 0x11ac03a44318862 0x7c42588431122a 0x19fa03ac44503de))) (q (q (w 0x245413b82970c4e 0x1c9403a87cb13d6 0x1db40f881ef03d6 0x1b245318a088863) (w 0x1f2c3f5874110be 0x7ac39289eb00ea 0x249a03ac1f103de 0xc4c2218075068a)) (q (w 0x7bc0f5872513d6 0xa9c063801b03e2 0x147c2cb891504ee 0x7bc0f5876d0a42) (w 0x17243a940758862 0x110c59187de818f 0x7ac39280750fc6 0x6a03ac1f103de))))) (q (q (q (q (w 0x1d603a80c7818e 0x7ac4dc80c70255 0x17fa063c1f103de 0x1f7c063857b0856) (w 0x1ee400d407580ea 0x7ae6918892818f 0x1bb20f7c84d0126 0x12145e741f18bfe)) (q (w 0x21603a8084854f 0xd1607085ff1a11 0x1e22215c5c708d1 0x14a434144318376) (w 0x1e02221c6710d02 0xc743b044458ac2 0x13241fb431d8852 0x3bc09780210052))) (q (q (w 0x886110863e8053 0x10a636e81b50d31 0x190c28a86390b55 0x84235c6611172) (w 0xfdc64b80ef0866 0x6c0f9883d0e66 0x4aa258c02908e2 0x12c443a892b081a)) (q (w 0x11c41ec83371a4e 0xa400d81f30876 0xd4a014c4c900ea 0x1102258c17f026e) (w 0x1c8c3c744b58892 0x1ac226ac6bf0f02 0x8410244eb8a0a 0x10cc08382ff07ee)))) (q (q (q (w 0xcba102c07303e6 0x41c0398205015a 0x81626480290866 0x494238870111a5) (w 0x1324014820505ff 0x11a4039420583e6 0x10cc083837108e2 0x84051846a865f)) (q (w 0x10cc102832f07ee 0x6c264802901de 0x325c17f8072840b 0x6c0f982050b8e) (w 0x20ca014c4c90052 0x81603a846f0932 0xdb41bc84a308e5 0x49c097802900ea))) (q (q (w 0x1a448c42ff8006 0x4e40b280751042 0x4e60018127025e 0xc093813b1899) (w 0xde603a862e865f 0x4ec197846986a6 0x87209dc003024e 0x49c09d815300ce)) (q (w 0x19e03a81390006 0x3840f9825508d9 0x144258413b80ea 0x1a6034813a80a3) (w 0x1a409dc23900bd 0x274c13b80fd00a2 0xd3c07d800b051a 0x98a028c075026e)))))) (q (q (q (q (q (w 0x142034c3e317ea 0x274c07080b112c2 0x28940058427051a 0x4dc17f812f069e) (w 0xc093806701f6 0xdc4034405180ea 0x1a613b821f0752 0x54e4ae825904d5)) (q (w 0x7dc23682470886 0x277c63889610036 0x89c29e85571092 0xde4001820900d2) (w 0x277c070896118e2 0x1a62868a0b085a 0xde4034837d0aa1 0x4ea034c50d085a))) (q (q (w 0x2c4034836f076e 0x4bc4e680750642 0x4d409b813905fe 0xde4001812701fa) (w 0x19c028817702f6 0x4dc028837914de 0x594001812700ce 0x19e03a8a6a80a3)) (q (w 0x872034c2f71105 0x144034846919b2 0x14603a8003024e 0x2c603a88bd13b1) (w 0x15d209ac12103c5 0x1d41b741378536 0x4ee03a88208273 0x22da0bbc07507d1)))) (q (q (q (w 0x1d451b417b80ea 0x82603a883283ef 0x2a006c0750019 0x1d4003400b80ea) (w 0x87e03a8b64800f 0x2c52113c0751669 0x1d4409423980ea 0x98e03a8b2484ab)) (q (w 0x1caa17fc0751675 0x1d42bb432f80ea 0xf8e03a8a8a86df 0x1bea1f4c0750c55) (w 0x1d4571442d80ea 0x11a603a88988887 0x2a22235c0751335 0x1d44ec446f80ea))) (q (q (w 0x12c603a89ac88e3 0x23aa23ec07508f9 0x1d463144c980ea 0x140e03a8bf089db) (w 0x349a28bc0751a25 0x1d44fd451f80ea 0x148e03a88ba8a43 0x2aba294c0751429)) (q (w 0x1d4398455180ea 0x157e03a8be28aaf 0x1932205c0750815 0x1d45de456180ea) (w 0x15d603a88fe8ae7 0x20d22bbc075138d 0x1d42bc459780ea 0x167e03a89ca8af3))))) (q (q (q (q (w 0x2f6a2dcc0751309 0x1d415c45c580ea 0x174603a88408573 0x192a30ac0750e99) (w 0x1d42ed462580ea 0x189e03a89228bb7 0x2d0a314c07518a5 0x1d4536462b80ea)) (q (w 0x18c603a8bd88c5f 0x2f5231cc075185d 0x1d40c7464180ea 0x192e03a8bac831f) (w 0x2e0a259c0750965 0x1d44e1464d80ea 0x197603a87348cab 0x3b20e9c07503a5))) (q (q (w 0x1d41b640ed80ea 0x199e03a8cf686db 0x175a2e9c0750ba5 0x1d438345d780ea) (w 0x19fe03a87088cd7 0x30201ec0750079 0x1d40ef40c180ea 0x87603a821c83bf)) (q (w 0x452350c075178d 0x1d4163411580ea 0x11ac4f3812a80eb 0x22a45a48c0d026e) (w 0xda43a78c270056 0x216c158801a826f 0x1f3c09b829501c2 0x1d3c36383170056)))) (q (q (q (w 0xac14a80c8826f 0xb1e3b4874f184e 0x1a96186815519a1 0x1d3c613802b0191) (w 0xd5c51884708193 0x1b2666c86af9152 0xc9c4d481370605 0x2f0c64880ad0136)) (q (w 0xd543eb8c0d13aa 0xe2a09bc0c91152 0x28c409b46e9984e 0xb1c3b480c90d92) (w 0x2a044d582068193 0xb1c0648356826f 0x81e613812a8193 0x3243e8857b0e9e))) (q (q (w 0xb1e3b4802b0f9e 0x1bae1388a610475 0x1d3c163833b040d 0x81e3e787d10af6) (w 0x2c43638157018d 0xc3416386e70e9e 0x22a41ab8a310ed2 0x31e103829506aa)) (q (w 0x81e45e8b5f047d 0xd6c39c85ff1111 0x1e5211fc76306be 0x4dc209879f08c6) (w 0x2b446482730a96 0x4de14a835d06b2 0x2e5a163c8bd0d5d 0x4dc19dc6e1022e))))))))) (q (q (q (q (q (q (q (q (w 0xa46674137984e 0x48c2f6435d956e 0x183c3cf45ed8bae 0x11c43608c410f42) (w 0x31c1aa88a9058e 0x11fc1c088ef0196 0x2efc09b879306ba 0x6bc360460f852a)) (q (w 0x183c06580c7058e 0x4dc3c985ed0dc2 0xf9209bc295177e 0x183e2b482291682) (w 0xa5409b87910b0a 0xd7c1ad8359047e 0xd6c1ac860e826f 0x1e7a307c58506be))) (q (q (w 0x2dc2b589b11572 0xf941ef856307f2 0x4dc3bd835b06b2 0x9dc14b86770b0a) (w 0x2bbc16e40b78c1e 0x15ac55c879f05d2 0x1b8403c825b07f2 0xb41f283df0ac6)) (q (w 0xd7c1ad83590ad2 0x13d42c2832d0ef6 0x1e446138137016e 0x2d8c113835c805b) (w 0x173c3cf8793016f 0x80c5cc425b8b86 0x2b408388dd0b26 0x96c5cb802d047e)))) (q (q (q (w 0xb412d833b005a 0x4ec2048b6884b7 0x1e4413433b86ba 0x96c3c9833b0d3a) (w 0xd6e09b877b005a 0x5540ab8b770d81 0x114422a8417158e 0x82426783f507c6)) (q (w 0xcb43ca835b085a 0x6cc084835d0702 0x96c3c9833b0d3a 0x4dc3bd802d0ec6) (w 0xcec29088a68677 0x96c3c9835d0702 0x141434e433b805a 0xa5c08f84131046))) (q (q (w 0x17b42eb8a8304ee 0xe0419d86e106de 0x1dec11f825b0f26 0x2c2016c02d026e) (w 0x2c614a89cd16be 0x4de13181630305 0x1cb2016c02d0f31 0xa54307423f9036)) (q (w 0xcb4229425b8f32 0xb43cb85cd04b6 0x160c2e685f10f32 0x8fc01687970f32) (w 0x1e5c2e687990b06 0xb61af8359005a 0x1e6211fc02b0ec5 0x8fc016879b07ae))))) (q (q (q (q (w 0xa44139402d984e 0xd7412a889a847f 0xd7424a820884b7 0xb43a442098702) (w 0x8fe100823e805b 0x144a196c5570b35 0x10ec09c433b89ca 0x90c281435988fa)) (q (w 0x19d40d886de86b7 0x1ca1afc1b70d36 0xf5e1b883810e36 0x14b21efca4102f5) (w 0xf8e292835d092e 0xd5c2598a310605 0x32421fac2951152 0x79c4dc8303064e))) (q (q (w 0xa541aa88a906ae 0x26e2193c9d3137e 0x14a42864451851a 0x274c143845088a7) (w 0x292c1d6843688a3 0x119423385a106e6 0x1da4017850d08fe 0x1d0c26984df09ba)) (q (w 0x1bf42fd856d12e2 0x1cc08687790ed6 0xcdc20087450c1a 0x6f4193802b0ee6) (w 0x19cc5b786bd0ee2 0xc3413b829308a2 0x1a644e9835306ae 0xd8c3bc402f8056)))) (q (q (q (w 0xac3a2860d00e6 0x15345c4845286c7 0x2ce429f851286e7 0xc21b9c3730a86) (w 0xc6015869919ae 0xc43b483730045 0xd5419082430d7a 0xbcc17c84511372)) (q (w 0xcdc1ec81f306c6 0xac3bc832713a6 0x107a017c02f0c1a 0xac4e9802f0842) (w 0xae52f801b13be 0xc668a802f8256 0xc9e527842f13f9 0xf9430e83fb06ed))) (q (q (w 0xb40cb811307c2 0xac16d43378056 0x51623f814485b7 0x2e4a1b1c3810ca5) (w 0x1e221b9c35d094a 0xfe425e43778526 0x225c0308844875b 0x33d40848a2287c3)) (q (w 0x1f021f2c7730dde 0x16fc37743fb8d6e 0x58c3b982b10d9e 0xba200c75902ce) (w 0x2114017441f8b16 0x1f440e986848843 0x1bbc68581af0356 0x100400d442f8d9e)))))) (q (q (q (q (q (w 0x10de61387588803 0x4dc367842f14b1 0x76c07381490076 0x39e37780050012) (w 0x10dc095855b0f5d 0xf8409544518056 0x1400481db086e 0xe9c094412b8056)) (q (w 0xf863778079013e 0xab429a80e70d55 0x8ec1f0827104ee 0x45c0f481ed057e) (w 0x1bbc3ac81430566 0xc4c42d80e111ba 0x240ed82af0f12 0x11443fc8773000a))) (q (q (w 0x201409587c10802 0xafc1a940e18056 0x38607081430566 0x1422073c02b0cc5) (w 0x10dc331412b8056 0x63c3e841438056 0x10fc3e081290372 0x3bc20088dd0dde)) (q (w 0x3a435541db8d0a 0x45c34281db0056 0x3bc20088dd0dde 0x2112074c43f0f82) (w 0x3a20edc09f0bb6 0x3a621e81db097e 0xac0edc7c91699 0x3a40f6c07903d3)))) (q (q (q (w 0x1bbc08b84370012 0x1f04077840111ba 0x45c0f440e9887e 0x3a401740ef8562) (w 0x6c21b87730562 0x76a074c1430eb2 0x2446e80ad020e 0xac40a18401086e)) (q (w 0x76e015801b0ee6 0xe9c0dd859f0fa1 0x186416f8013032e 0x2af417282e30c3e) (w 0x1e2437787e10e32 0x3024016802b0ee6 0x1dcc3fc822d0562 0x10dc0838c2504f2))) (q (q (w 0xc4c0ed801b0562 0x4e3b988050f12 0x1aac0f4c2e71a75 0x1e2400980f301ee) (w 0x76c37787730036 0x4e20080e901c2 0x1dcc116cc090035 0x3cc07b86ab0212)) (q (w 0x1bbc20080e901c2 0x2664533427983b6 0xb8417588031a22 0x3e407b86ab04f2) (w 0x384074840101e6 0x2cda070c1430026 0x89c2e9847307da 0x98c11d84d10766))))) (q (q (q (q (w 0xbac40183991a22 0x2400286ab0166 0x4c0ed840101d2 0x2ce17080e10286) (w 0x2cc1a989cd0c71 0x3024009814305c2 0x1dcc00d80e1020e 0x2ce4c983e48027)) (q (w 0xfea070c8450715 0x1dcc0f980e106e6 0x10bc4c980b30d56 0x10dc0ed86ef0026) (w 0xac28040138eb2 0x38600984508167 0x2112074c02b0efd 0x64a079c89706c6))) (q (q (w 0x46c23b40f98056 0x64e015825e8287 0xd220edc02b0695 0xac0cb423b8056) (w 0x6560158194832f 0xd1a12fc02b05b9 0xac16f42798056 0xace0158a48855f)) (q (w 0x2b1a15fc02b1485 0xac27842dd8056 0x6016800085bf 0x188a1a3c02d0c41) (w 0xb41b04349805a 0xd8601688ca8697 0x421b1c02d0c91 0xac30b4011805a)))) (q (q (q (w 0xf860168a7e8733 0x2c8a1f2c02b0ac9 0xac28e43ed8056 0x1006015893887f7) (w 0x135a21bc02d0c31 0xac5344451805a 0x11f6015882888ab 0x99225ec02b0f89)) (q (w 0xb41e142658056 0x12fe01585368787 0xe7a267c02b1431 0xac2be439f8056) (w 0x137e0158c2089af 0x2942016c02d00f9 0xac122407d8056 0x40e0158102848b))) (q (q (w 0x91a1dac02b0769 0xac0ba42478056 0x13c6015895a82eb 0xd12111c02b0445) (w 0xac2f243458056 0x13d666f87388057 0x2a32280c0e10c8d 0x2402845058316)) (q (w 0xc1e282830680a3 0x1552282c5cf055d 0x2404845098b92 0x144e1bd80ae8123) (w 0x9ee426827b0bf1 0x1da228ecbf7005d 0x148637384cf132a 0x99603c809304c9))))))) (q (q (q (q (q (q (w 0x1cda296c849005d 0x14d64f285f90c4e 0x28040018059166d 0x178a29bc0a50772) (w 0xb3c170817512e6 0x95422b84590a7e 0x134418e832509a6 0xdd421d850306da)) (q (w 0x11ac14885950bea 0xfcc1fc881518aa 0x8dc00d8009056a 0xee45008537166e) (w 0x108413b80a50006 0xee4500801b192e 0x10ec2684175814a 0xfcc40a852902ee))) (q (q (w 0x1082148c3b9014a 0x2e9c56e8a07192e 0x2cdc11b829102ea 0x21d400185370036) (w 0x5d605283b91402 0xa463ac84f70e8d 0x1acc4b18bb10dcd 0x133a15ac6df0dea)) (q (w 0x83c3a742cf9582 0x196a107c6bb0ebe 0x2d2c58c8325822e 0x12ec5a844578b8e) (w 0x2c07c86b704a6 0x115c62a89f90082 0x4bc1dc8815056a 0x7d44eb80030012)))) (q (q (q (w 0xbc02c80a504ea 0x5d403985c7063a 0x5a429a801b02aa 0x115c48042b582ca) (w 0xbfc12982ce88af 0xdc415a807508fe 0x1024001861b10ea 0x171c13e802f08ae)) (q (w 0x9d40fa81650a6a 0x5540b4801b00b2 0x2941f9817500e6 0xbc22b85390772) (w 0x6c2e381690772 0x9d40fa817500e6 0x240215ac059014a 0x2c62167c02f01f2))) (q (q (w 0x83a22bc901022e 0x31c1e28b8d0d6e 0xb3c129821d031e 0x296a107c0730b8e) (w 0x12c4107817d031e 0xad414a8293050e 0x6c13e827515ba 0x1640b28169098e)) (q (w 0xfcc1fc887502aa 0x1660ba83b9014a 0x20542948cf102ed 0x2941dc805907e6) (w 0x22a41638328841f 0x151213ac293186e 0xfcc00489310a4e 0x1640ba83b9014a))))) (q (q (q (q (w 0xa4c0b6827484fb 0x2d4c26842b584fa 0xad4294818f0346 0x171c43a8371102a) (w 0x2941dc80590036 0x281a15ac17500e6 0x2e9c0b682cf95ba 0xee443a82b5052a)) (q (w 0xb3e1678ba6856b 0x76c1a88c230e8d 0xb840a7840683b7 0x112446e8c7503b6) (w 0x7d41b681010052 0x1654302853300ee 0x21d400582cf04ee 0xfcc23581f300e6))) (q (q (w 0x5d430d823f0082 0x14e41ba8003102a 0xee402c8c55056a 0xa2c0b64041814a) (w 0x92c02f40418082 0x275c2f04077846e 0x53e052807700be 0x13520b6c25519dd)) (q (w 0x5fc39b831d0476 0xe442ef8b51058a 0x16dc0d1812f02da 0xab45c58597019e) (w 0x14cc622854f022a 0x1dc0a7804f04ce 0xfcc1fc800904ee 0x7cc0ba80030c36)))) (q (q (q (w 0xad405280590772 0x31ec4f240778082 0xbf2067c1a30086 0x532080c2630202) (w 0x18cc097804301fe 0xc7426a827905c2 0x165c0b680cf0202 0xfcc1fc88151716)) (q (w 0x2e9c0fb8201056a 0xc0ba861b0012 0x16403b8271009e 0x9f2021c0a50772) (w 0x1060208043041e 0x10e08384a90a41 0x1e1c3b885b10ff9 0x16ea027c7ff0eae))) (q (q (w 0x200a02cc96304d6 0x1664b1805904d6 0x16602c8a8f0d11 0x1de4bb825507e1) (w 0x1ca052c8e90f99 0x10ec21982530856 0x14a40bb84d1031e 0xdc41f988150036)) (q (w 0x1ca067c3b907ee 0x171c4368c9707c6 0x16a43048bcc81ff 0x17c11480590b4a) (w 0x11ac09c850707a2 0x1ce4500843b085a 0xfdc07f83f30082 0x10cc00d83b9102a)))))) (q (q (q (q (q (w 0x6e41a2812880b3 0x24bc3ab86ed0d06 0x164039802f0bfe 0x20541fb80ff0082) (w 0x166067801b0772 0x1d3c33e8b850dcd 0x10c1ac80730952 0xdb426983cd1942)) (q (w 0x1ce4067805909a2 0x20541f983f90082 0xba021c1a30772 0x24ac1dc83f701fe) (w 0x2054020804318aa 0x1b9a021c01b0772 0x118c3e8867d014a 0x16618c85cf0e72))) (q (q (w 0x87402c829b0b39 0x7bc32f815105f6 0x4bc03980390082 0xfac4bb896d06e2) (w 0xe3400484330736 0x10c04980a30006 0x17e1768a5a80b3 0x23d452a860708d9)) (q (w 0x197c02c814b09a2 0xd941cd805f0676 0xfac1c6896d12ee 0x1e402087390772) (w 0xc004812f0126 0x214202cc0430146 0xea41fc8607045e 0x15640c284d304c6)))) (q (q (q (w 0x87417b83190642 0x4bc39c815105f6 0x2400181ef00e6 0x197c6508c7b0a3e) (w 0x10c02580a30126 0x17e02080590772 0xde40bf814106a5 0x11041b6403f807e)) (q (w 0xe7405740a58012 0x31ec052803f00be 0xc0f7865f1942 0x12c04980410012) (w 0x16602c80430146 0x1434060844f15a5 0x21427284d10302 0x164021804b0772))) (q (q (w 0x11a4271866680bf 0x16402f8a5b031e 0x16602180a30126 0x10429484690a25) (w 0x134425a850c80bf 0x28c1dc800900be 0x2cac522405f8086 0xfc1ce815105ee)) (q (w 0x31ec052837b07de 0x17c0f7865f1942 0x24001812f00b2 0x12c04980410772) (w 0x319a01fc0430146 0x1ce428e80410006 0xfc00d85c90082 0x159c3f7403f8072))))) (q (q (q (q (w 0x19441e483af03fa 0x74412c80170692 0x14ac3f7401797ee 0x65406e801709e2) (w 0x11b43058519032e 0x54c2f3401797ee 0x28c049826517ca 0xef400b404b97ee)) (q (w 0xdc409c856b0a7a 0x147c5b3859b0b3a 0x11b413b804b08d6 0x10ec0f988d3081a) (w 0x1ce4022800307b2 0x10c05180790082 0x5e1dc801b007e 0x65c2b585190db9))) (q (q (w 0x11dc1f581070b36 0x9dc02586e508e6 0x5c268825b08da 0x10439c83b90036) (w 0xfc02180a300f2 0x12e0f3898c802f 0x17fc3ab81290dd9 0x1e4020801b07f6)) (q (w 0x1cc01f80430146 0x1cf43ac4017802e 0x10e36b875e807f 0x1ce400b816502aa) (w 0x4ac3b740598082 0xe243b8405f8a12 0x2fdc00d805900be 0x1da202cc0410e72)))) (q (q (q (w 0x1af433981af082a 0x17e0cc83890102 0xee462a85391941 0x5c0b4805302ca) (w 0xfcc0aa805e8103 0x5a4040842f0b02 0x45c020873902ca 0x16450080730072)) (q (w 0x17e00b80530772 0x1b74040c5090dd9 0x1ce401c801b00be 0x17e00b81690082) (w 0x1b6c02080810e71 0x1bc400b81690dba 0x1ce2040c01702d2 0x55402086b70086))) (q (q (w 0x1cc040805f02ca 0x14c1dc80591402 0xf742334017802e 0x16340174043832e) (w 0x1434234851080b3 0x106c2d182da80bf 0x3404017408185d2 0x151c03a83268127)) (q (w 0x28e619802e80eb 0x6cc3e884ed0d55 0x1bbc5b983a70376 0x72c35340a58f12) (w 0xbac34f40af8d02 0x22a423840cf8f66 0x26c056867881bb 0x326c4b28d3c81ff)))))))) (q (q (q (q (q (q (w 0x40607f867913ee 0xa5466c88a9195d 0x15fc05786850402 0x28ac60881010b12) (w 0x2be0e5813109f6 0x2164517816b0345 0x26c13883d91152 0xf640e688568203)) (q (w 0x80459387f0822b 0x33642ad414f842a 0x40408a814f08e2 0x15fc2c480af039a) (w 0x45614b83768203 0x15fc08a81010d99 0x2bc0e681c10b0a 0x20bc0138d3c8203))) (q (q (w 0x32dc4fb8729029f 0x7340e081310d7e 0x27dc64d814e82a7 0x6740b98b04829f) (w 0x74013881101a2 0x53c149809b0406 0x8542af8302803b 0x7414483571152)) (q (w 0x1df200ec09b0526 0x54c00e814f8a82 0x73409880af0202 0x4542bf814e803b) (w 0x2be04d82730526 0x3fc33c859310f1 0x73400e80af0396 0x4042c286828203)))) (q (q (q (w 0x7340e5801d015e 0x9cc04f8904803b 0x8045d540af8526 0x4064678903160a) (w 0x80c100828901b9 0xa4c080809f0262 0x197c18380af1a52 0x4c427d801d13e2)) (q (w 0xbe4318401d836a 0x2bc4738302815f 0xa9466c8b271152 0x2d743d740af8262) (w 0x1ce42c0858d015e 0x105c0b980d4815f 0xa94582809d16aa 0x163405788170f56))) (q (q (w 0x1b34057c7390b16 0x740f885ff0382 0x17fc09887a9036a 0x17fc34184fb003a) (w 0x198200ec1cb003a 0x326c00e86a9188e 0x2aa06ecbf90bfe 0x27dc0d28d3d004e)) (q (w 0x326c06e8027815a 0x3764548be68157 0x1aac11f829519b2 0x16242bf87390d4e) (w 0x692080c69f0b1a 0x1ce42c689791236 0x2c444b41158466 0x191a080c101022a))))) (q (q (q (q (w 0x273c08ac1710afe 0x28605880a1014e 0x33645af806917e5 0x28439c858d18e2) (w 0x74055810118de 0x2d7c03482d88143 0x2ae27d865f19b2 0x40634281b90ddd)) (q (w 0x2d7c45e89cd195d 0x1ce427d865f0372 0x28405581010b02 0x4042c08739040e) (w 0x13ec050865f0156 0xc8418f8cae8143 0x161407f8a608203 0x1b0a07fc6830bfe))) (q (q (w 0x1b342ff85851192 0xd5412180ff038a 0x1a4178834d0536 0x3fe0508b871822) (w 0x303c03982a700b5 0x1b4c0838119023e 0x1b2c5e480bb12ce 0x16e6088b870d86)) (q (w 0xb2402d81c50d05 0x16342c5834d0596 0xd4c39c85ff0536 0x1a407f8a7d06ae) (w 0x16e0508c110bee 0x16c342857b0d05 0x2ee60a86ce80d3 0x28402d8069038a)))) (q (q (q (w 0x2f244fb8d3c80b7 0x273c00740699936 0x2c84426894b17f2 0x3c08c85d48143) (w 0x2c844268c9b1792 0x28439c858d0cf2 0x13ec02d801d0506 0x2c84598884c801f)) (q (w 0x326c4a5890a8143 0x28408e81191122 0x2134590800f039e 0x7427d805b0506) (w 0x28621886ee801f 0x1b7207fc0971451 0x1e3a0a7c7610376 0x348a0a9c6f50376))) (q (q (w 0x346c06a861100ca 0x13ec42680ff191e 0x3fe27d884d0aae 0x12f20b5c5c907d9) (w 0x172408681f30fda 0x30242f7802e821b 0x12f41c085c902e7 0x7cc086807305d6)) (q (w 0x16bc64f80c682eb 0x4c444b8b1d07ea 0x1ccc03081d68303 0x41c01581810082) (w 0x17240f9838702ea 0x106086807305d6 0xc2a0bac5bd005d 0x27220c0c66d136a)))))) (q (q (q (q (q (w 0xc4c15941998562 0x4840198b50833b 0x3fe14b80fe8367 0xba0e5cc990db9) (w 0x73e01c8c27003a 0x6a0edca330e71 0x7be01c81e78056 0x197c14989dd01b9)) (q (w 0x13ec0e780b881bb 0x73e06d86a28173 0x224a0f8c4110c25 0x104464d82d5134a) (w 0x32427c87d08403 0x7c433e87690f9e 0x68416a894b0e72 0x2e410087a502c2))) (q (q (w 0x6f419a867c8193 0x2e40e780c90d8e 0x1ddc15f87788193 0x6c284866083e3) (w 0x17f401c81f913da 0x5c42c686e88403 0x68c091809d0dfe 0x17f401c82010342)) (q (w 0x6f435e42018d72 0x226c2ae42078ce6 0x1274312846f0542 0x21bc11c844d0936) (w 0x6f4367420f8826 0x11f434042298d0a 0xf1c24e889b0d12 0x8be2b9850f0a22)))) (q (q (q (w 0x5de0bb849500bd 0x11f4365422f845e 0xf1c24e889b0da6 0x5dc2b9850f0a22) (w 0x83c114822f037a 0x80406480b9039e 0x19a427c86cc82ef 0x73c10082070d86)) (q (w 0x1a22117c1770172 0x6c15b868b10fa 0x8ce286851109a6 0x22c42f982ab1129) (w 0x8bc0de8233093a 0x81c06482570b1e 0x5dc05c81cf0402 0x1a84502864c82ef))) (q (q (w 0x73c0bb82290472 0x5de10080c90172 0x5dc100c67f04dd 0x6f436a41778192) (w 0x6f4344422f8d16 0x337420742338da6 0x8a443e84de846f 0x8dc11985f3052a)) (q (w 0x804103801b045e 0x2e40e781770e72 0x32428684d30a22 0x81c350850e840f) (w 0x6f4366424b8192 0x8a411783ed0d06 0x5ec613824b0832 0x73c01c8201040e))))) (q (q (q (w 0x9c2103c0c90172 0x26c03389510486 0x81c5198c370526 0x32606481770e72) (w 0x19540bbc8b30a51 0x19c14985f3093a 0x85445e89bc840f 0x406080828d06ae)) (q (w 0xb144a984e51825 0xd4c1468caf042b 0x22f40d8810106aa 0x81c52d80b9039e) (w 0x8544f041018192 0x22f41aa8353051a 0x233c0768238842b 0x2eac1468c27005e))) (w 0x296c01e8101042a 0x31c0648039040e 0xed8172 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787947744971800582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,79172287078433),(8,1012668200547315341819067424786),(9,131955288072304),(11,1695883),(13,114),(14,61029405171737),(17,1035924683063902376),(19,113811198828682),(20,14161666199),(21,7718420535),(22,117570212826463366564462609),(23,966766),(24,15436726390),(26,6789163011584847675527),(28,442401),(30,123709488226461),(31,131949315055670),(32,571986635277547517442154487833),(33,292180448849479570546172878870),(35,14563565622),(36,19109802622433807865576990167013924910),(37,1085473624880914588),(39,136352327614496),(40,869281600038428811),(42,15100780598),(44,7919493167),(45,869273900369584161),(47,15101264079),(48,1040449725315334291),(49,7600761145750876053526),(51,123709487816849),(52,932341340804718745),(56,68010047157495888950247560),(57,1753174),(58,616566985868155845438965407888),(59,569519219229659446838712975494),(62,355810211233259546),(63,1116961435118649457),(64,299617157061888157440742449174),(66,123708950945945),(72,56826155065912769400471691),(73,15436054646),(80,8855301933377975492641),(81,13825392687),(82,1080969474289303585),(85,72844901786648922114760737),(87,58337090979502170749919257),(88,1085473624813707417),(89,7382687799),(90,7449927734),(91,1121528813870309583),(92,118207701327905),(93,131951865225244),(94,15435980854),(95,123705595158582),(96,136904298848413),(98,8892262985419638276241),(99,123158255755360),(100,968380033428291617),(101,132506252337328),(102,698121168188039223),(103,9150512885651294593079),(109,123709487775768),(110,5050874646783993717463683927646232),(111,2028471242300489109506482273075206),(112,16107331696),(114,991351),(115,16107552886),(116,544971293066715168),(117,9150593972439249518625),(118,968380034502033441),(119,3549773297322494098456732171165727),(121,9150666048729884844143),(122,64469342855604394662855955021918552082),(124,17594266632214),(127,4888585659091605986984858722508833),(129,563016481593237611),(130,995394484165582994),(133,75264524642109966758838415),(134,69819930712773014048923673),(138,8855364977177434046575),(148,391843406298734606),(149,7718396007),(150,53199192941416428486459447),(153,67706930236360894014677025),(154,7932879158553416450186),(155,900823290104414355),(156,14228750536),(157,119311441690777),(158,65591900248762061748813964),(159,105565801316529),(161,972895731106128019),(162,1049458018310078520),(167,864777996383764513),(169,864777998196023329),(181,563013182924087351),(182,977398231155163290),(183,83570467921944),(184,927821796849270862),(185,7600590046350042128406),(186,8121114734),(187,123709890953361),(188,563000536124063789),(189,123709622509772),(190,1008905832937685025),(192,433321935080884247803170537498),(199,123709823770777),(200,132506252443793),(201,495422350444281894),(202,17594266632206),(203,17594266599438),(204,36574359992890324420911129),(205,1085463729074856075),(206,4612230989720387518496),(211,131948845064250),(214,8301899611169642192929),(217,7969961813278482112647),(219,711652313672458273),(229,711654509541539873),(231,118207701319704),(233,15100747921),(234,562982392370028573),(235,91819019944070),(236,94018043199622),(237,106115221299246),(238,124804368777350),(239,65289115477105685801607303),(240,92918531571846),(241,95117554827398),(242,99515601338502),(243,901175),(244,4243043903368260214809),(245,67706930159792552986853409),(246,52895596440959366184747023),(247,901153),(248,136347160264762),(249,227),(251,8523206506205483950226),(252,14429708435),(253,968361341394960408),(255,10847144907794660253702),(256,123705729720472),(258,8006855315719552426126),(259,8302003213203800260753),(260,1040455223410811022),(262,86322065752118),(263,1085491219684516033),(264,15101198493),(265,1121528813870399662),(267,15436406921),(270,869296444452053131),(271,1121528812595175628),(272,67705675727151245697269793),(273,1117024661869060160),(274,128102769434758),(275,136903762043084),(277,123708548259985),(278,32439351566358),(279,702640715028766745),(281,9150287701274697932825),(282,517962341498273814),(283,1121520017106206929),(284,132506252443863),(285,35738154827808),(287,1085494515534733454),(288,105563720744993),(290,534855080792732592693710151697),(291,131951999500318),(294,132506722107596),(295,67706303038051334840655903),(297,117658348617751),(298,14832836817),(303,531455546046595094),(304,517976083514449967),(305,14832697501),(308,11879637135),(311,15101264029),(314,106114617540753),(316,35738154893344),(317,8892195421527541555231),(320,9187523502581048737944),(321,1008911879848075288),(322,2271877479334687806636249575604240),(327,1040427732532715665),(328,1080969473349304352),(334,8892267487368790024334),(337,1085494517682217105),(340,7932964730245274017856),(343,531454995955236886),(345,544971293066723360),(347,9187559534127987933328),(348,8523413693781327339694),(351,68727597850734),(355,106114684674205),(358,123709621690422),(360,1044962121035858055),(363,7121240444704224657556),(365,531455546046693398),(366,436866758121570326),(367,64878770135119),(382,8117274542246028517515),(383,136903761952921),(384,1008911880117485601),(386,1121502421832638609),(387,1008893188419813409),(388,1008889883777048600),(391,927820691699654671),(392,4243043903368260198426),(396,9150593953747551846433),(397,11476770954),(398,12886179901),(402,35667554821614120716255263),(405,5050916748228279694518374927654944),(406,1085497266796888209),(407,1121520016837714127),(408,4612122903329330626591),(409,4685796232327512740683547532599351),(411,10048961226698931793202953654260156638908458844170),(412,8523413693231168536715),(414,941318849084194848),(417,69823399047483876339875895),(419,1823976541990764550),(420,1841990940500246534),(421,1805998431794724936),(429,103915929821352),(430,127008090284239),(431,864778000075456545),(432,1747451636638908488),(433,1837523629186318408),(435,118210990121095),(437,702645114417717281),(439,968387731083485319),(441,8855477611153751400601),(444,869298643206905995),(450,4243142982560129671193),(451,1040455773166362759),(452,63229301055543),(453,7919747131),(457,114905475383328),(459,616559428347311871236395024422),(460,616566985867583820107105140768),(463,8121073719),(466,58337459887358199087628422),(469,4612231018861204013112),(470,114905475416152),(472,1486246156249423882),(474,2031726),(477,990905181410615443),(479,495447091603677254),(480,131948845064246),(481,15052993577442018517068),(482,53332220182560),(487,58034195383254618657792033),(489,53332488683552),(490,4243142982560129671199),(491,8523328116583991533599),(493,7121235909212182601750),(495,1013430877001801873),(496,15089702383366206349318),(497,9187518998432672448654),(498,69823804902845401987997718),(500,1040449725315334286),(502,68727396507755),(509,7718420567),(510,131951596789784),(512,544983387358937113),(513,9187564043226314358990),(515,136352327991353),(517,123709823811729),(520,118208171581587),(525,545000433883217976),(526,9187559536327413842064),(527,7919689775),(528,16108011638),(529,1085494517279621265),(531,869298093518168209),(532,711652310518284321),(535,1080950782457413665),(539,14351832620417824284678),(540,1522263958689046546),(545,123709286916241),(546,74961665822190993291083808),(549,74960485050441682538389526),(550,132506252345520),(552,15052993577442286829597),(553,15101264072),(554,355801964828868625),(555,1080950779437309975),(560,16643973226),(562,531473140380483606),(563,531473140380385302),(564,123709890896079),(565,132505379938511),(568,810744701695393960),(574,8121098343),(580,7600743172038122463310),(592,68727262249020),(595,1013393482733314071),(596,53332488618016),(597,136904298659993),(599,1080969471604908096),(601,16712081633),(604,114363102126219),(605,14563532854),(607,7919722543),(608,121510196142230),(609,360331405596942367),(612,1121520017106133149),(613,126458870489184),(619,136354475130976),(621,3209999211442194341917),(623,1116978477213294620),(629,5608368680499316916256),(631,4612231017210057261081),(632,4058765613814977445902),(633,436881601528569878),(634,783669768019501078),(639,68727262117948),(640,131950657454192),(642,391843407506751510),(644,517972784979566639),(651,132506655138013),(653,972895731106177177),(657,7121253956603356496011),(660,15101305032),(662,16644882542),(666,7637816833862081413153),(669,544988887400505376),(672,932350687727312960),(677,8892267506061763010702),(680,123709890822301),(682,64878367170607),(683,132505379938449),(687,9187347845152077373612),(688,132506251927705),(695,1035924131965681798),(696,15503769766),(698,123708950913169),(699,8154379716068944035988),(700,132506252452049),(712,37783101327070711194812465),(713,96218408771726),(715,116562259992721),(716,265729972281516046),(726,136905372786862),(728,4612230989720387510304),(732,1121520015696437393),(736,118761685377159),(738,98967590600871),(741,15436791927),(744,869296444452053127),(748,9187564043224099520687),(749,1040448076047851662),(750,136904701386921),(756,136904835711087),(757,7919747137),(758,69823399115038421580767366),(759,13825335354),(761,1116998822272401560),(764,864778000343892001),(766,118208171483271),(767,11677851755),(768,136352327647296),(769,9187564043226314039467),(778,75264524637605817443016904),(783,14315123789751604543522),(788,1013431426153570446),(789,1121528813870358728),(790,995364244709793852),(791,8523413693780991525032),(792,9187564043223227007144),(795,1040450275608092807),(796,869298643206906003),(797,2434136759790973803798492227059736),(799,711649014735487006),(800,123709018407069),(801,1035908187906162790),(802,711654510145839137),(803,1080944184179867760),(805,16175079577),(806,132506252402892),(810,136904298954897),(812,702641815480746012),(814,136905372737756),(815,1008893188151312417),(816,80273610948714),(818,534852967607865303783185719431),(821,544757698065646726459652522136),(823,9187564042676491460815),(829,4612203964823819755546),(835,14362271850),(839,563003285641076761),(841,130300517449788),(842,7919747126),(848,123709890961623),(850,851265548905308207),(854,119307481538614),(855,106114684674220),(859,391843406298734618),(860,10671497355),(866,4543737650481146651058823999266847),(868,1085473624880963741),(872,16107094070),(876,136904768463029),(881,8265069192108837552161),(885,869291496850964618),(891,1008911880251326497),(895,80273610948666),(898,1008885488482263073),(901,968361341193633816),(903,72844901764127625510502540),(914,98967590600828),(916,7637821337461775802507),(919,128107534688406),(921,1040455773166624934),(923,864778000343957537),(924,1425454),(928,4612231017210728374301),(974,8892371099301170503857),(980,1008911879848673313),(987,4243021385370123362333),(990,810742502202245148),(1030,788210208669253766),(1042,563003285641101341),(1046,72846488431801645016768544),(1047,113810125013137),(1048,136905372475561),(1052,1121523315305160857),(1053,1008893188419584033),(1058,16108011631),(1059,16644751479),(1060,16644882551),(1062,1008911880251637793),(1063,13825335350),(1067,113262583472192),(1068,1035941176878686272),(1070,1121523315976560841),(1071,562985691509030944),(1075,1008893738108371040),(1076,1121523864993988761),(1080,118208171548814),(1081,118208171557017),(1084,113811198828698),(1086,4612231017210392829981),(1090,8265010636518528974944),(1094,86322065752122),(1095,80273610948732),(1096,864771402066083904),(1097,1008886590141939808),(1099,16107815023),(1105,391843957598208031),(1106,544999333096251417),(1108,12953493680),(1111,8154397743114857177230),(1113,123709555286161),(1116,80273610948662),(1118,106114617548957),(1120,1117015867252219958),(1121,1117015865775882297),(1122,136904298848457),(1129,8523413693780991524998),(1130,117657945956491),(1133,508960090113040416),(1134,932341340804694166),(1135,136352327721024),(1136,136354475204704),(1142,596756620066319953411897024646),(1144,136352327221305),(1147,132505044328590),(1152,131951999442974),(1154,113260301770782),(1155,67706967156870089911959585),(1158,5866722220709424185450),(1160,1121528813870399654),(1170,1035914786183626779),(1173,16107552879),(1175,123156980162656),(1177,15436013674),(1178,1040445877024596103),(1179,1013428126947156118),(1182,833234654902837280),(1184,972895731307823254),(1187,1040445877024710791),(1189,96217939026059),(1191,65289669010057027776749704),(1195,11745353867),(1200,927828394320977935),(1204,1116998267818156087),(1207,98967590600758),(1209,563016481593065532),(1214,396364601467789343),(1215,87421443252359),(1217,118211594018951),(1220,1116976274834137143),(1224,927828395126538267),(1227,136903694753961),(1239,72846303964405995347959950),(1241,98967590600762),(1245,1116998271307816990),(1248,96217938993287),(1250,4353724365611158724633),(1254,106114617516185),(1255,10671562899),(1261,941318849084186656),(1262,75263897205082141758783521),(1264,810742502202261534),(1265,136353267228750),(1266,1008911880251736097),(1267,123159127646304),(1268,1085491220020134095),(1270,87421577379898),(1272,1008911880251703329),(1274,1085494517279613073),(1278,136904768684244),(1281,87421711687819),(1282,15101264077),(1286,1085463728135282833),(1287,869290946491195534),(1295,936862535503962271),(1297,265729972281491478),(1299,15101296841),(1301,1008911879848984609),(1302,8265069192108703334433),(1304,12416573609),(1308,7969898747490334834823),(1311,4611978784842115702810),(1315,106114684657821),(1318,716152614832619626),(1319,1121528813870252208),(1322,132506722214096),(1323,87421443252330),(1324,265729972281516054),(1325,711654513233231905),(1328,106114617548942),(1337,8486335536606225973407),(1339,1085463728604979342),(1340,6789090952341408063623),(1345,936862535235526815),(1346,118761685926023),(1347,114363102478471),(1351,79172958330896),(1352,4612194984015327354909),(1356,8117432182527241699476),(1359,6161892629037869097010),(1362,1040455772629491847),(1363,1121530463808970968),(1365,136902151151773),(1368,554663635604325655665584472097),(1369,8855446047466539458593),(1370,9150593972440189042721),(1374,1117024661869035577),(1380,15436013626),(1382,8597155617034575487126),(1387,123709823770769),(1388,7969961829221736317074),(1389,4612194978516896579613),(1390,15637995687),(1392,1040428282691182727),(1394,563013732679901276),(1395,2031735),(1398,7932928700348475007112),(1401,136353267253359),(1403,1085463728873414795),(1404,75264524642109967228846280),(1405,136903694131257),(1406,64987511238522682488291475),(1408,1085494518957662409),(1411,1121523315976626377),(1413,1085495067505336465),(1414,1040450275608019079),(1416,864778550032515136),(1417,7969898747490334834833),(1419,132506655137993),(1420,16107036726),(1421,1080990367291924544),(1422,13825441903),(1423,87421443268750),(1424,1008911880117420065),(1427,132504104665233),(1428,544988887064903712),(1432,10671595670),(1435,1035924132972314758),(1438,132506252443855),(1439,136902151110809),(1443,1121523865061171353),(1444,106114684625049),(1445,16107036730),(1446,96218408665226),(1448,972877035583225992),(1451,106114214731921),(1452,132506722107595),(1453,1044962122311327951),(1455,106115020071065),(1456,702640713820807199),(1460,1040449725382910157),(1462,106114483200145),(1464,869298643206905910),(1468,96217938968721),(1469,1116978473857392668),(1479,702640713217089569),(1480,118761685573767),(1481,9150666051479267893455),(1484,91819892498566),(1485,1013425378637856907),(1486,833229156942012438),(1488,1008923974476578905),(1490,1116991675178483832),(1491,96768768655499),(1493,7121294485151041167390),(1499,1080977166776803382),(1508,113810125037703),(1512,7932964726946336424000),(1513,995414279334748358),(1515,1116991675178483829),(1525,98967590600810),(1531,15435948079),(1532,10671595655),(1533,105560700477504),(1536,9187564042674343706799),(1537,1884279),(1540,517946396499173398),(1542,1008905284121591904),(1554,32989308665882),(1555,974903),(1557,1121523315305357481),(1561,13825335343),(1563,106115489980561),(1565,1085463728873529489),(1566,106115489964177),(1567,7121253956603356618810),(1568,1121528813870096557),(1571,87421711753363),(1572,114363102445583),(1580,562985691509096480),(1582,1008919573678522415),(1586,644062579161038879),(1588,126457662529583),(1591,113259899117592),(1592,131955220668463),(1595,1121528813870317752),(1597,959353042628714636),(1601,5866771765803084726378),(1608,132506721984685),(1611,15436013683),(1615,4464643554371925901368),(1616,1008893188419747873),(1617,8855301930079440609313),(1622,9150512885652569923662),(1624,869293696008462448),(1628,869295894763380881),(1635,8117513263266808783002),(1647,355810211233259542),(1652,9150598488137800417432),(1657,1117015867252219962),(1664,15436054639),(1665,1035951073422860384),(1666,15435948090),(1667,126454307086364),(1671,9150233644879191466009),(1674,15436726383),(1680,8486367051903113371681),(1682,126456723005504),(1684,126454441304094),(1694,7637740263871517638790),(1700,96768768434215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40605c8b6d1109 0x2e449789dd09ad 0x19c08080ed0192 0x238425f87ce8203) (w 0xa640338c0d1556 0x1ce405c8101053e 0x14a4183410181da 0x22ca10ac1010192)) (q (w 0xf7c28642298936 0x4041838229042a 0x139452d41018192 0x85606481010cbe) (w 0xba114cd0f0de5 0x8a42e1824b98e2 0x8542868239093a 0x40452d865f007a))) (q (q (w 0x73c06480ed0e72 0x9ba01ec0390172 0x137c36740b9893e 0x2a3c5728b608193) (w 0x3b60d586890d16 0x1bcc37a887d0db9 0x10bc11b80c901da 0x127c28684d30a22)) (q (w 0x1442064c03d0172 0x127c28680c90af2 0x114a064c01b007a 0xf4064822b093e) (w 0x48402881e08193 0x4065ab803c81db 0x85618f83210e49 0xbec5d28bd70835)))) (q (q (q (w 0x13f42e4835705c2 0xc7c1908c0d0036 0x32401e803906aa 0x25cc5d242298202) (w 0xc8410a801b167e 0x40401e830d063e 0x29e210ac3550452 0xec09b42298242)) (q (w 0x5fa115c0fb15da 0x8ac0f2806502ca 0x8a617880fb0452 0x26cc01c82610035) (w 0xf4114822b9962 0xa4c39c82990202 0xc7c1154229842a 0xa4c14c87390452))) (q (q (w 0x303210ac101042a 0x8a63de89e1035e 0x85401e8427187a 0x1d0400d422b8192) (w 0xbec379883b0396 0x1acc06486e7007a 0xa641ab4237842a 0x2d5c4f04237846e)) (q (w 0x8a211bc03d046e 0x40606482150202 0xaba114c6450f9d 0x634136825983ea) (w 0xac42aa8c250e72 0x63601c85c90396 0x63436387b70ed1 0x8dc18680390452))))) (q (q (q (q (w 0x85406482430532 0x40600d822b0202 0xf408082f1164d 0x1bbc0d786ce831b) (w 0x4064548100835f 0x79a0d7c1af0fa1 0xa4c39c80390b02 0x8540c681af0202)) (q (w 0x32448381018192 0x8141ae418d807a 0xd400341af87d2 0x88201ac1210ba2) (w 0x328401e811b00a2 0x2eaa102c0c90202 0x328419082f70d8a 0x5940b18220842b))) (q (q (w 0x8541d242299942 0xf41908035040a 0x63406481011942 0x7c4a081388457) (w 0x1bc09d814b006e 0x6241148121006a 0x328401e822b0306 0xd60c680c90202)) (q (w 0xde25181211471 0xd5411082d70439 0x8541cd8475087e 0x81411485770296) (w 0x98c27484a3006e 0x3240808ca1007a 0x303201ac035031a 0xa84650829b0156)))) (q (q (q (w 0x1c0058220806f 0x170c02d802e8017 0x8161cf803880df 0x3dc01b8b490015) (w 0x404650803d006a 0xdc523818d0192 0x3240808ca1031a 0x8561be8138806f)) (q (w 0x1f5c34581b90de9 0xbec0768acc843b 0x892076c4a5168e 0x7e0a8847b003e) (w 0x2c00f80510269 0x129417d8b4701da 0xf401a80f7031a 0x7e06481011942))) (q (q (w 0x7c18c806f0071 0x1f3a01ac0c90202 0x7c18c85c307da 0xdc01a87d10072) (w 0x40410e80c90202 0xd60fc801f8192 0x55432c867b13d9 0xe400d888f1662)) (q (w 0x21cc4388053006a 0xd601e801f023e 0x1c201bc4cd1305 0xdc439406f893e) (w 0xf400f803510e2 0x2c840928b30803f 0x2c8201ac01f012a 0x25400f806f1662)))))) (q (q (q (q (q (w 0xde09281a10032 0xdc5a8849f0069 0x34200cc019024a 0x69201ac0d707a2) (w 0x92a00cc1250032 0x28ac39c86a10472 0x69404a80a70152 0x6400f80390b92)) (q (w 0xde00d81250c6e 0x49423c84c10a19 0xf424e852c807b 0x2a4515873918d2) (w 0x7c04a80a7004a 0xba00cc0370032 0x640d24025992e 0x2d3439c4019824a))) (q (q (w 0x27941b38262806f 0xf600c801f13e2 0x143c01e86a10a21 0x26402c86e2807b) (w 0x6c2528ab50b7a 0x1b406980970e72 0x27c401989e50276 0x7c00c803d109a)) (q (w 0x61407d813e80b3 0x1c1bf894e80df 0x1b6036806b0272 0x3f403685c101a5) (w 0x1640d9814b02a2 0x279442681210066 0x6400f803d13e2 0x1660a78768807b)))) (q (q (q (w 0x1cdc036c06706bd 0x127c2a8850c80e3 0x7c1af884d0bf2 0x25601e83a10032) (w 0xcc4f880670e6d 0x25600c801f012a 0x1c204bc897005d 0x2e4038c019003e)) (q (w 0x264082850c8133 0x48424f8b510296 0x1604a800500e2 0xf4454284cd1561) (w 0x54410d80070492 0xd9c09c80350366 0x4840a580fd0b82 0xf44f289f1012a))) (q (q (w 0x64002801f109a 0x3f41b3813909d2 0x27c404a81210296 0x7c00c800513ca) (w 0x15fc0ba801a800f 0x155c2cb86e3014a 0x1c2528499156a 0xf400289f1109a)) (q (w 0x1342002c01f0032 0xe2003c43f02c6 0x94419680a502d6 0x61407d813f0646) (w 0x59437b82fd18f6 0x6c00381eb00ca 0x21344f289f1000a 0x155c1d44019803e))))) (q (q (q (q (w 0x340c3e8854906fa 0xec02c838b0afe 0x7c371884d13e2 0x28407f8738806b) (w 0xd41c5857f0b1a 0x7c371884d00b2 0x98c274813b09ce 0x7ac00c801713e2)) (q (w 0xd600f89e5000a 0x6c01a85c90071 0x98c09d8b12806b 0xd401ec11b01ee) (w 0x27944f8801909d2 0x1f5a00cc01f109a 0x6600f801902a6 0x2f4c032806f05f9))) (q (q (w 0xec06980d1072a 0xedc63d813b0272 0x27944f8806500ae 0xf201ac01f109a) (w 0xb0454c403b89d2 0x10fc57e803b0306 0x1401a81eb01ee 0x7c42689e513e2)) (q (w 0x5940b181ea806b 0x7c4f28019006a 0x1b405c8019800a 0x1cda01ac019003e) (w 0x6401a801f035a 0x8bc4b982328033 0x11a400d8443056e 0x144426984e10c9a)))) (q (q (q (w 0xd606d850d140a 0x102c5cd836b1121 0xd424a817b0d42 0x47c10081f9000a) (w 0x80418e801f0342 0xd600f81a1023e 0x196401c83110035 0x5a40b08b1113da)) (q (w 0x1400f803502aa 0xc4401c403583f2 0x58458889ed0cb2 0x1400f815502d2) (w 0x7ea01dc01b03f2 0x7e40028659037e 0x21cc35c836a807b 0x1ae433a403d807a))) (q (q (w 0x224443980db037a 0x1400f803d0d7e 0x19ac320403d83f2 0x15e43984e5144e) (w 0xf202cc11f1661 0xd421d803b00ae 0x7343858b30806b 0x1400f88931122)) (q (w 0xee00c803503f2 0xa0c015801d18b9 0x6c00b894b0e72 0x7c01d80590072) (w 0x224a01dc019006a 0x47c0cf808f079e 0x7c01d83011642 0x6401a81f9000a))))))) (q (q (q (q (q (q (w 0x5841e788668077 0x7e401a803b02d2 0x16002801f0032 0x163408a8c3b0e71) (w 0x202a00cc17103b2 0x82c157401f80fe 0xee57b8738806b 0x6201ec2970e71)) (q (w 0x1c2c01780af1a7a 0x15e50185fd0822 0x104402ccc271171 0x2cc402b8a030bfa) (w 0x7f4173825e80af 0x309c32181070e16 0x2744698739034a 0x17f40ee88b91a7a))) (q (q (w 0x6402c802e80cb 0x280c02b82a900ca 0x293200cc5fd0822 0x15e0d0811917f2) (w 0x15c0af815d0cc1 0x1c140e386cd17f2 0x13ec3c386f70f52 0x84486812e80af)) (q (w 0x1eb416f87f88043 0x2faa02cc5970aae 0x15c18f832116ae 0x1ac5af8bea80cb) (w 0x1b602b8065084e 0x22ba010c0210279 0x30c376807707ae 0x840a4882f0066)))) (q (q (q (w 0x4ba010c4c50eae 0x32e40ef814d1906 0x8416f87ac8067 0x624019847f04aa) (w 0xa9407d87f902fe 0x1a1c65c834f17d6 0x15c0328427000a 0x51c06c402180da)) (q (w 0x14c330403384aa 0xcc1d680d50cca 0x1b40bf818909a6 0x1cc17d87fd090a) (w 0xbc45f58299000a 0x15c03284270042 0x50402c80d88067 0x2fac14c803301fa))) (q (q (w 0x14343802105e2 0x1b402b8065084e 0x3dc0b1817e8043 0x86032806d0042) (w 0x74019c687005d 0x8601086a9000a 0x8402cc00f005d 0x39a010c0050d0e)) (q (w 0x1fe416f87ad0e52 0x71434180050d0e 0x8436680570c8a 0x68c0d2804d0e1e) (w 0x1a0c02b8645011e 0x1b340e086a9038a 0x30cc059404d8042 0x4644178b790e72))))) (q (q (q (q (w 0x1cc4bf804d0cc2 0x70435480050eae 0x1b3432281c50d06 0x5c33040218042) (w 0xffc3d68bc9139e 0x295c3418021078a 0x265c1658bea809b 0x15ba02bc3530bbe)) (q (w 0x1ce45e48879015a 0x1982032cbf71a2a 0x21cc586805301e2 0x14e438811f0a36) (w 0x2cfc1a9824900ad 0x1efc24287fd05f6 0x134032847f00a6 0x1294029404d805e))) (q (q (w 0x134499868708c2 0x14e6138756809b 0x2fdc4228c010e71 0x2d1c17d85e906ba) (w 0x14c0174057894a 0x1ffa036c05700cb 0x1dc4037c2b103aa 0x1c639c80b10d9a)) (q (w 0x1bb43ab8bf7108a 0x225a03bc065009a 0x1dc1ae8c3300e2 0x134376875700ca) (w 0x2c403786cc80cb 0x1be02686ed0eae 0x44c000864f0761 0x337c0ac815b066e)))) (q (q (q (w 0x1eb4619807d011a 0x1c5403787390572 0x13437687570042 0xef424c81f308ba) (w 0x629280650276 0x1fe41b988db0f59 0x1dc2038c1f30042 0x19423f80710002)) (q (w 0x1bc20f87388003 0x1dc400087ef00a6 0x19423e87f880cb 0x1b43fe80010fde) (w 0x5e41a540018036 0xbbc31d863d062a 0xaec15e84fe80cb 0x1204232406580ca))) (q (q (w 0x120c1e9406d886a 0x1be00087bf0042 0x4c4037803500c9 0xac43ff806d067e) (w 0x43df81170ee2 0x1d5c02686ed00a6 0x1efc29d87150fba 0xac445180210002)) (q (w 0x13437687570ee2 0x1ce201ac0010f7e 0xb40448683060a 0x120c1e1836107c2) (w 0x45c01087dd0e2a 0x1bb43ab80010f7e 0x5406f4065809a 0x1ada00ac3c5071e)))))) (q (q (q (q (q (w 0x1bb43ab802100ca 0x1efc24287fd009a 0x45c3b8806d0002 0x1efc02686ed0eae) (w 0xd426c80530002 0x5423340658ffe 0x19435b815b12fa 0x1efc08b80530042)) (q (w 0x1c5402686ed0002 0x13643ab87710fba 0x8409487ff006a 0x1bb43ab80010f7e) (w 0x11da000c01b009a 0x2d3200ac43f0246 0xe0018b910b82 0x3e41b1808b07c1))) (q (q (w 0x4e43d683bd032e 0x49c330872f002e 0x1c5456c843b13fa 0x1bb408487710fba) (w 0x65a01ac6a90eae 0xd4004804d83da 0x123401086ed0212 0x1dc415885c90922)) (q (w 0x1ff400187570036 0x45d086a90926 0x1982004c47f09f6 0xc004801512ae) (w 0x427d847f1742 0x180c08582708013 0xa4c1634015852a 0x209420286cd0d06)))) (q (q (q (w 0x1ffc3fc8021078a 0xb1c36640358012 0x1ffc01a8295104a 0xae2004c0090042) (w 0x241ae849703e6 0xb841b88396806b 0x41c014825f08e6 0x10fc1c186608053)) (q (w 0xa400b847708f6 0x2a1c00386608053 0xf4c1fc86cd09a6 0x89c1d983c50d1e) (w 0x1aa4010802908fe 0x7f45fb89330002 0x2439c80350fde 0xcc3ff80170eae))) (q (q (w 0x24ac2d68bf68053 0x28c00487390052 0x1d5c61380090e72 0xde40af80908053) (w 0xd608482dc8067 0x1d5c01488a50ff9 0x3d2029c0010d52 0x8438a8089086e)) (q (w 0x124c17580090e72 0x1d5c08480290ffa 0x16cc0ac80010d52 0x65c3ff80530b6a) (w 0x42401487fd006a 0x435487570dda 0x1dc2004c7710042 0x5840d08107045a))))) (q (q (q (q (w 0x1ff43ab82eb0012 0x1b3400086a90052 0xd62d78c9e8013 0xf4c00484dd0ffd) (w 0x1aa401487fd0926 0x42000c0210002 0x31da004c11108be 0x211c0174011927a)) (q (w 0x10e02183c480a7 0x97a032c08108c9 0xa43e7406d83ea 0x7fc1a386348053) (w 0x1340fa833880df 0x1261a0804880e3 0x19203bc85f1812 0x160c3fe4065822e))) (q (q (w 0x34005407d8fea 0x3612184708017 0x1fe402857b0ffd 0x1d2c35d8adb0eb1) (w 0x2261f687588103 0x1cca046c37107c9 0x1a4c416408f83ae 0x2d6a048c5af0626)) (q (w 0x31204ac35d028a 0x105c04f8297053a 0x11fc1ae8cf28133 0x28e1ae8072813b) (w 0x29620384a705b5 0x1142053c5550e71 0xc7407440a9891e 0x1aec5bd83d4815f)))) (q (q (q (w 0x30e1e0874a8173 0x3262728a590d7d 0x3460c5819104f5 0x213c17483311639) (w 0xed457989e70bde 0x14e002805281a7 0x34c06ac8570c01 0x3661fd807281a7)) (q (w 0x25206dcae70bd5 0x16f41ae804705d2 0x41c08d844a81bf 0x1ccc1c381d700c2) (w 0x1a22073c75d002e 0x9dc11e827f018a 0x187c0168284818b 0x1c843f4858f018a))) (q (q (w 0x1d7417182e5022e 0x302440583130476 0x17fc0738073022e 0x1ddc3fe875d0b0e) (w 0x31606980db03e6 0x39e47883ab0ef1 0x34c06d85f7013a 0xf543ab40ed818a)) (q (w 0x3d61ea874e81e3 0xba43af89db0121 0x3b406f80731186 0x3ee0f980d3018a) (w 0x12140ce80650ebd 0x37c03980fb01ea 0x17dc0f980c501da 0x200a032c0d301b6)))))))) (q (q (q (q (q (q (q (w 0x191a062c7fd0af6 0x3c406fc57b0026 0x1cc55280c505d2 0x2c645c98b4b1256) (w 0x5c0f980db00ca 0xa5c2a5406581a6 0x105c02985ff013e 0x62c37b884d01a6)) (q (w 0x15ec02940db80ca 0x1bdc0dd80db0fa2 0x2da2029c18b00ca 0x101c1e2813b07f2) (w 0x1961ae809508fe 0x4a41fc83d71891 0x1940398445090a 0x1e043c680d303e6))) (q (q (w 0x196029874711be 0x2540308bd1080d 0x25646f878d002e 0xecc2048c6507e5) (w 0x213404c80a681b7 0x34c0c5806513ca 0x14c46f87870ec2 0x14c3c388df095e)) (q (w 0x1960ab82dc80a7 0x6a069c11709e5 0x44c0cb405380a6 0x2c04294823881db) (w 0x19c4b040f183e6 0x19e0c5819700c6 0x34207ac26f00c5 0x84436640fb8a2e)))) (q (q (q (w 0x2c5c2948b3c81fb 0x2bcc074884e81ff 0x5ca074c31d076a 0x2fc2b08407094e) (w 0x25c573805301d2 0x35606a801b15ce 0x176a074cb1907f5 0x39c3bb4101813e)) (q (w 0x14a44f4847f15ce 0x39e02980d5162e 0x127c03984db0171 0x39c1588ae7014a) (w 0x2c5c29489e9059a 0x29205cc05301aa 0x39c15880b90ac2 0x2c5c29489e9059a))) (q (q (w 0x29657380d500a6 0x2e60528ae70da1 0x1dc43b981030ef1 0x40e05280e78eee) (w 0x7e55e82e9003d 0x2e408b81031812 0x2b9c0528b9300e6 0x29600d80d503e6)) (q (w 0x2e63c4857b0c01 0x11fc203808d0469 0x45c0f989e90ac2 0x32452c86bf0172) (w 0x224404a8073022e 0x7cc2aa8739154a 0x1d8406a801700a6 0x237c3a387870f1a))))) (q (q (q (q (w 0x39a046c01b014a 0x45c423801f1812 0x3ec01c800500e6 0x3ec1118053011a) (w 0xd7a029c08d00a6 0x6a046c08515ae 0x3414017405380a6 0x212403e838a812b)) (q (w 0x2e6029852c814b 0x25205ac0b50ea9 0x212404940c99092 0x294064409380a6) (w 0x16c405a40a580a6 0x212404980a5005e 0x242049c0530192 0x4a403940918826))) (q (q (w 0x24c69280b8814b 0x344422409380a6 0x2e4265824109ca 0x24c029818b0376) (w 0x29dc10b80d68193 0x105c39c809f052e 0x2c6c42c858b04f6 0x24c06487850172)) (q (w 0x3b2029c18b00a6 0xac3a2408b8116 0x11c008875e8127 0x24c029802b0023) (w 0x2e6601802e8127 0x2bec25040938126 0x1d5c2b6831318b2 0x1d14023875f0eb2)))) (q (q (q (w 0x24e01580530126 0x24dc286837d0a51 0x1ba064c107094e 0x21c0ac820b03a2) (w 0x65c07c8c09055e 0xac429280c900ce 0x9bc4c8406f8116 0x21e0c580c901f2)) (q (w 0x20c33981d3040d 0x1d9403381970e72 0xe2c1cf877680cf 0x5dc286408395ce) (w 0x1aec2cc830f0117 0x2fe05f82cd0e8a 0x19a041c01b0106 0x1274064808700de))) (q (q (w 0x19e00d85c90106 0x18c4b084ad0b71 0xc92031c18b01ea 0x45c2e482b100e2) (w 0x9d2037c1f300e6 0x1d9422a867314c2 0x1e4031873900de 0x19c03981170252)) (q (w 0x6c05f801b0106 0x19e063873880c7 0x19c2037c3050d2d 0x2edc1ff85471616) (w 0x1a42038c74b07f2 0x20e38c86b50162 0x11dc23d843b0429 0xa4c1228670810f)))))) (q (q (q (q (q (w 0x2fe4fe852f174e 0x22e405f84c30e71 0x11dc1b48371087e 0x1d2c586808708f6) (w 0xefc1b140bf80e2 0x1204241845f0012 0x2fc03984a9078a 0x1be43a8874b020e)) (q (w 0x1d3c1da8071008e 0x61a004c1e700c6 0x38c00383bb0796 0x2dc413180511172) (w 0x2c1c03286bb041a 0x1d140c581f30006 0x2fc27a80471856 0x1d3c1da80470e96))) (q (q (w 0xe00481e700c6 0x121c338806f0e71 0x171c021845519be 0xed4004800300e6) (w 0x79c3a580630e9e 0x77404740038036 0x261c980c6800f 0xd7403985c70d29)) (q (w 0xe0158003008e 0x10e17d8b7106a5 0x1aea001c0030035 0x65c2cc82530162) (w 0x1d5c58c85ff0316 0x276c2a540518006 0x1d5c58c85ff052a 0xc3ae805100f2)))) (q (q (q (w 0x18e052805180e6 0x17fa032c1f50649 0x5c2fb800101de 0x14403180790006) (w 0x17c3a7405180e6 0x31c49740638976 0x1cc094806280df 0x3f2038c00300a2)) (q (w 0x3bc49585ff0826 0x45c00b85f714b2 0x1e4001806f00c6 0x146038805100e6) (w 0x43e7847f00bd 0x146028801a80c7 0x1e45a6833d135d 0x1d1400b84850252))) (q (q (w 0x1dc42ff8b4b052a 0x32c3b4406f8006 0x2d2c2ff829500de 0x1ddc03980030ee2) (w 0x184003405180a2 0x244d74007802e 0x11fc0cb80790412 0xe1c003810706ba)) (q (w 0x2d6c3ce82190c5e 0xd740f980f30e66 0x9ca003c00300a2 0x17dc094807904b2) (w 0x1ce408b82950562 0x17bc44b884f1866 0xaba004c0070006 0x12243d9405184ba))))) (q (q (q (q (w 0x26004807280c3 0x1be0018007112d 0x21a038c1a70ec9 0x2c439c40878276) (w 0x1ed43a086c31866 0x1d2c3d981090d3e 0x17dc0288196811f 0x1bc047874b0562)) (q (w 0xc00387390036 0x1a7c058899080a3 0x23c02880411446 0x1bc0c580030036) (w 0x10600387b30e96 0xd8c0b880450691 0x2c3423b83bd087e 0x41c0878113010e))) (q (q (w 0x288a022c7030f4e 0x11402880b11322 0x11fc656848f0916 0x243a587b30082) (w 0x1bc0c580070036 0x1162c280008083 0x1c02280410ec9 0x6640e740418006)) (q (w 0x1d2c3d987a50c96 0x2402088970bee 0x11600180070036 0x163439c80f1018d) (w 0x240208897008a 0x17bc00180070036 0x37a003c003000e 0x24ac0f98029154a)))) (q (q (q (w 0x2600b80070006 0x2ec0c784a714b1 0x2d2c58c80c10a52 0x1c0018009118a) (w 0x84a004c003112e 0x2400ac1f3002a 0x30cc39c4029800e 0x157a001c0290006)) (q (w 0xc2ec82951922 0xe00380090a8e 0x26495800783de 0x1403985cf0715) (w 0x10600180298072 0x17c294832f0a1d 0xa1c0be800a808b 0x1461ab828d0526))) (q (q (w 0x27c63d831b04e1 0x19cc44681010526 0x72c0dc81f3154a 0x62c02087690852) (w 0x1be00b80090006 0x27c2bd80131019 0x31c552805b0042 0x93c06e4013802e)) (q (w 0x14406382fb036a 0x7cc009806e80b7 0x1aa2009c0090006 0x1aa2037c085021a) (w 0x2ec5b081a903a6 0x14042bd806300de 0x1403980c5154a 0x7cc00b80090072))))))) (q (q (q (q (q (q (w 0x2600380030026 0x7cc004885d0089 0xa4c23840098026 0x22f45af89cd0016) (w 0x2463880408017 0x1da42e782de8027 0xe400987650ee6 0x24001800500e6)) (q (w 0xc01481f08027 0x1ce402d8009112e 0xc0c5833f0026 0x2463880068027) (w 0x19542568528800f 0x225c01440418116 0x30fa02dc0090006 0x1a6435e89cd16be))) (q (q (w 0x1dda031c1b10356 0x18c33982050082 0x1c39c805b00e2 0x1e00180090026) (w 0x262ff8021125d 0x142009c0030052 0x45c0c58013173a 0xc00280730072)) (q (w 0x3dc31c81368027 0x105c15189350dfe 0x1061528423002e 0x108c0f98af903e1) (w 0x6e43398041054a 0x1da40e58429000a 0x62c00180070026 0x72c214800b0012)))) (q (q (q (w 0xc0c580130ed2 0x33c030841a8017 0x12cc32587b313c6 0xa541ed40138b9e) (w 0x4a020c58d0e72 0xe4002807301fe 0xe408b80290082 0x1c001800500e6)) (q (w 0x109410840138016 0x6c40d486730d7a 0x1c005864b0d32 0x1f3a001c0030026) (w 0x173c25f80078042 0x6a005c00500e6 0x43e740038006 0x4e09587548003))) (q (q (w 0xc010c8450171 0x169c22384388053 0x2c435340418b56 0x195c0208515124a) (w 0x44c084808307c2 0x325c2c7818b022e 0x5640ab82b10006 0x1346a482ae8083)) (q (w 0xc64b82950082 0xa400080418562 0xf1405484a8809b 0xfe41a487f51a0e) (w 0x152c03d80570162 0x1f6438886810d4e 0x1e41c585831a2a 0x44c0848073032a))))) (q (q (q (q (w 0x1345118117021e 0x325c01482950002 0x400180130006 0x105c2a5404d8036) (w 0x65403c838b1a2a 0xc64b82950082 0x152a020c0030026 0x6a02bc417013e)) (q (w 0x4014804d0082 0x1ce460185548083 0x10600180010082 0x406385090e71) (w 0x10600d80410e9e 0x22a4518800d0045 0x62c14a805106aa 0xa400080a70006))) (q (q (w 0x10400280030b96 0xc5648094801b 0xe8c52a400d801a 0x17c259850f19d2) (w 0x8e209864b041e 0x2e2006c00d0052 0xe001800d1a2a 0x1baa006c2950be5)) (q (w 0x148a014c09f0526 0xa461b8a310586 0xa639c81db013e 0x9dc0d186a506a9) (w 0x8c4278819300f2 0x9c2ff80008083 0xb84186812c809b 0xa5400d835706aa)))) (q (q (q (w 0xbc00089010bfe 0x13400186dd184e 0x146613802f002e 0x28a01fc03f0001) (w 0x300c00d80470b8e 0x4e009801a80b7 0x41c11a83710ae1 0x251c45c81670342)) (q (w 0x1cc4608b2907f2 0x54023875d06ba 0xfc0fa80130036 0x13439c805b0082) (w 0x1d1400b80270002 0x14400186db0e9e 0x5605a802e8027 0x11c201fc09b141d))) (q (q (w 0x5c42c68739052a 0x1060f081e303ca 0xd4a026c29515c1 0x324431882f30db2) (w 0x50a028c8310a8e 0x4c04b405b887e 0x29cc1ab40618b92 0x34540154063852a)) (q (w 0x22a41ad835480df 0x1aba031c29500c6 0x24141c44071852a 0x10203cc0030dba) (w 0x1b240cd800d139e 0x17fc14a804d00e2 0x1bc02880790056 0x6c03080010026)))))) (q (q (q (q (q (w 0x10c01981e28083 0x2aac31b841112de 0x171c57380730bba 0x1d3c0408089192e) (w 0x4c00080030db6 0xce020875f008e 0x29a021c2bf0eb9 0x10c418805100c6)) (q (w 0x325c0288ae68087 0x1d143af80330086 0x213c00080030db6 0x4e00d80130082) (w 0x191a019ca1f0e71 0x34a40174041954a 0x13614987388087 0x11602f84ad0089))) (q (q (w 0x2952018c0230061 0x19bc30a850b0aa6 0x309c018405f8826 0xc61382468063) (w 0x1be101873880c3 0x1ce2038c2950e71 0x2b439c40798136 0x20e12b892a80f7)) (q (w 0x1ce2042c1f70e71 0x203439c408786de 0x23e4e087388113 0x1ce204ac8dd0e71) (w 0x23b439c409b9506 0x28e12b8212813f 0x1ce2052c9f50e71 0x298439c40a790f2)))) (q (q (q (w 0x2b62a087388153 0x1ce2058ca0d0e71 0x252c39c40b5966e 0x2fe55287388173) (w 0x1ce2060c3330e71 0xd0c39c40c5851e 0x32669e8738818f 0x1ce2065c1330e71)) (q (w 0x164c39c40cf8d92 0x3562f6873881a3 0x1ce206bc23f0e71 0x1d439c40dd8a6a) (w 0x1a6034873880eb 0x22006c00d0e71 0x15c39c400984ae 0xfe01f873880af))) (q (q (w 0x1ce2013c0270e71 0x26439c40418082 0x18e03187388133 0x1ca06fc1810e71) (w 0x2ac65040e3800a 0xa600186e70052 0x4c07185cf0085 0x5c01340438006)) (q (w 0x18c067804a8157 0x38c2e7809700e2 0x10e00980430156 0x38c2e784bf0001) (w 0x1712000c0430026 0x1e401f88a90152 0x241201fc0c5009a 0x2cc00189010052))))) (q (q (q (q (w 0x162001c01301c6 0x173c0338003007e 0x2c000801301c6 0xe400940018026) (w 0xe32580018002 0x1412005cb4b03cd 0x1cc083801383ea 0x29c5c981a501a2)) (q (w 0x20c44b81f300f6 0x184422800b0562 0x11444b400b83ce 0x79c000801b0016) (w 0x8e00080230017 0x1c406780030019 0x2c0f380231866 0x2c5c315865c8007))) (q (q (w 0x2c0018031001b 0x21f43af40038002 0x1aec356850d09a6 0x212400a400b80aa) (w 0x18b428640158006 0xc5c00d80550d5a 0x1d7c02a86bb0e8a 0x400187570eb2)) (q (w 0x5600080150966 0x1d143ae800b0035 0x1d7a005c0030002 0x1ab428684d31522) (w 0x1443ac80550d76 0x54005801b0eae 0x600080030e8a 0x37c08381550129)))) (q (q (q (w 0x32c04440039812 0x2c40478b8f188e 0x2c82005c1cd0612 0x18a42874015988e) (w 0x19e2011c41300f6 0xe12014c6c30386 0x164442f403185ce 0x10e264808c807f)) (q (w 0x217a022c03d00ad 0x2b436f40498092 0x10940528ce88097 0x223a026c005036e) (w 0x14605c808f188e 0x1a6a02ac31d0565 0x1cc325840709de 0x18c202bc78f018e))) (q (q (w 0xbfc63b883905ea 0x12941b489fc80b3 0x37202cc54700b2 0x172421040438086) (w 0x16e252805a80c3 0x10607080170081 0x1ec48089c507f9 0x21742e4837307c6)) (q (w 0x28aa031c1f3112e 0x5603c80cb002a 0x1da033cbfb0f11 0x115c020857b0fba) (w 0x2404029806300e6 0x1fc44b806103e6 0xac0338b4b0562 0x137401f40638002))))))))) (q (q (q (q (q (q (w 0x1f3c35480690176 0x316417383130af6 0x18c0f98041112e 0x4033889700fe) (w 0xfe030802b1696 0xfc255816f0081 0x3164170801f05ce 0x225c03f8b4b00ce)) (q (w 0x7cc2e480010056 0x1a4050401f80c2 0x15ec3e88ab31946 0xfe0338897000e) (w 0x225c480804300a5 0x34201fc001007e 0x1ec05381a5153e 0x225c5a582b1007e))) (q (q (w 0x7e2e4801f0056 0x172400f8083005d 0x1b4068401f8036 0x540d281a3020e) (w 0x2e401340158002 0x1a0c0e186cc804f 0x1ec06880948057 0xfe0258856805f)) (q (w 0x5c58f80bf0191 0x10e0f9804180f6 0x1ec17482b10005 0x34042d8807c8007) (w 0x18668280011a4a 0x46928c591a01 0x1f7402440639a0a 0xb430f404997ee)))) (q (q (q (w 0x19e13f885e805b 0x28fa016c2d30059 0xb41578113086e 0x1f6434080670c3e) (w 0xac402485830e22 0xda016c2e505c6 0x26c5ac8add0972 0x137425483f90066)) (q (w 0xb9c35480691a0e 0x18c0168d2900f6 0x3494682801f008a 0x2fdc6138d010002) (w 0x33404a40339a2a 0x2d402e86428093 0x47c08e8119013e 0xcc2c186a70092))) (q (q (w 0xb9c0168d2900f6 0x3454189804500c6 0x132c6928bf71a0a 0x7c00081e71a02) (w 0x2c4353402d984e 0x160c0e6800f1a42 0x79c00484cb1a4a 0x7c000802d000e)) (q (w 0x345402f8060805b 0xce00f802d03ce 0xcc011827b1a51 0x79c5fb8d15008a) (w 0xb600f8001005a 0xba44c480b101d5 0xf42264015802a 0xb400d4033884a))))) (q (q (q (q (w 0x309c0008014805b 0x161c0254015803e 0x14c0f3878710ae 0x27401a403d8002) (w 0x1de43bb88f10ed2 0x79c2fb802d0bde 0xc37a40358002 0x2bca001cb1d1016)) (q (w 0x26ec17489890086 0x79c016800318b2 0xd401e800100a6 0x1ff44b4819c8007) (w 0xd400185870ffe 0xe0f38001007a 0x7400780b10d35 0x2412007c6df0f02))) (q (q (w 0x2442689e50132 0xc004800f002a 0x402981e7003e 0x14c01f81e68007) (w 0xc00d40098002 0x6bc13b84ea8007 0x3e03d808701aa 0x560008051015d)) (q (w 0x7d401788d5006d 0x1cc00a86b10802 0x202c37a807b001e 0x14c0f3802d163a) (w 0x13a004c0090002 0x9c02a400f8b0e 0x17bc3bb88f10dba 0x402981e70ec2)))) (q (q (q (w 0x1b7c0488904802b 0x15c3c6401d8de6 0xc00a8009003a 0x7c01681e700a6) (w 0x8c57940278002 0x740138c5905d2 0x14c0f380150012 0x2600f80030002)) (q (w 0x5600f80230005 0x400780090035 0x158406e400983ce 0x3e36f804d120a) (w 0x7601585850051 0x8e34181c90d51 0x161433c81c90d3d 0x215c00e85610046))) (q (q (w 0x7c019800f002a 0xc0008053005a 0xaa007c00903ce 0x104c3208ce90aea) (w 0x3c2c38c330f0e 0xc58b8009000a 0x79c00f802d0002 0xac400989108007)) (q (w 0x1cc36f811703e6 0x1bc1684005816e 0x1d84002801a8013 0xb400f80030002) (w 0x3e21e8cc6800b 0x1bfc06d821f049a 0x2dc0398017111a 0x217431585470a62)))))) (q (q (q (q (q (w 0xb400f800303e6 0x19448840138dba 0x3c235401583e6 0x2d6413483f2801f) (w 0x3a00ec547149e 0x5400b863f02c6 0x1cc0f385f70026 0x151c2988009016e)) (q (w 0x244400e885d0c56 0x7c016800303e6 0x1af426e8398801f 0xb400f87790ed2) (w 0x4e000831d0006 0x1f5c37a80d30da9 0xb8417f8c76802b 0x5e26d82790d1a))) (q (q (w 0x1b9c35984dd0655 0x4c00a8031002e 0x74204800f063a 0x1cc00081f31222) (w 0xb400f8003016e 0x622002c01b000a 0x27f4620806b08b6 0x129402c8aa700ea)) (q (w 0x21401d400f8a8e 0x3c17a80750cb2 0x31bc43484a500b6 0x7a4488840300de) (w 0xb4001854703e6 0x442b8905003e 0x137400d81e70bde 0x279c2f7832b09a6)))) (q (q (q (w 0x40028b1d10ae 0xc0f3802d003e 0x12dc1f3816c800b 0x1045cc801d0502) (w 0x40f989110a62 0x35c2a38009016e 0xc03d88f7005a 0x3040d04009803e)) (q (w 0x2444201806f1732 0x2442b801b03e6 0xc0f38001000a 0x2132002c01f005a) (w 0x7c00080450012 0x2e40054009800a 0x215c4f386e3145a 0x1400385850012))) (q (q (w 0x160f3801f0002 0x14003c1f30145 0x34016801f0006 0xe00f802d0006) (w 0x11c1ae80e900e5 0xa42002c0030042 0x6a004c0030002 0xc05e4005800a)) (q (w 0x101c0ce400b8036 0x1b6c3ae80410ebe 0x1d1c3a2801100a6 0x2c0018001000a) (w 0xc01c801b03e6 0x1d142aa8756801b 0x1d74072800d0006 0x1c005400f8006))))) (q (q (q (w 0x16002800f001a 0x1d1c36d80c30125 0x6c00280030002 0xc06183b4800f) (w 0x64040400b800a 0x14001875f0012 0xc06180d9000e 0xc3a74007800a)) (q (w 0x25a003c01b000e 0x22c20e4009800a 0x171c039849d000a 0x6c003800b0012) (w 0x260018038800f 0x1e0018039000d 0x600180010e8d 0x1c00180110e89))) (q (w 0xc42740018002 0x92001c3b5000a 0x345400180090002 0xc00480050002) (w 0x36 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h80 h91 h95 h97 h109 h125 h128 h184
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2394832 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4162 u121 121),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z950,Z2021,(R u63 Z3246 63)⟩,⟨Z308,Z1200,Z2224,Z3912⟩,⟨Z504,(R Z1442 u91 91),(R Z2458 u176 176),Z3988⟩,⟨(R Z719 u80 80),Z1789,(R u63 Z2815 63),Z4070⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1010 82),Z2055,Z3325⟩,⟨Z340,Z1226,Z2257,Z3929⟩,⟨Z547,Z1540,(R u98 (R u82 Z2586 82) 98),Z4013⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1838 98),Z2920,(R Z4101 u126 126)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1103 82),(R (R Z2114 u97 97) u121 121),Z3632⟩,⟨Z383,(R u82 Z1319 82),(R u109 Z2309 109),Z3947⟩,⟨Z605,Z1617,Z2655,Z4032⟩,⟨Z790,(R u34 Z1916 34),(R u63 Z3024 63),Z4120⟩⟩,⟨⟨Z249,(R Z1153 u151 151),Z2183,Z3854⟩,⟨(R u1 Z426 1),Z1394,(R u109 Z2356 109),Z3967⟩,⟨(R u109 Z648 109),(R u34 (R Z1729 u2 2) 34),Z2719,(R Z4050 u93 93)⟩,⟨(R u82 Z901 82),(R Z1982 u167 167),(R Z3121 u123 123),Z4145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4166 u121 121) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z969 u91 91),Z2040,(R u63 Z3267 63)⟩,⟨Z317,Z1211,Z2233,Z3916⟩,⟨Z518,(R (R Z1471 u61 61) u157 157),Z2472,Z3996⟩,⟨(R Z723 u80 80),(R Z1794 u97 97),(R u63 Z2823 63),Z4075⟩⟩,⟨⟨(R u65 Z129 65),Z1023,Z2059,Z3488⟩,⟨Z344,Z1230,Z2262,(R Z3935 u117 117)⟩,⟨(R Z561 u91 91),(R (R Z1551 u93 93) u126 126),(R Z2616 u179 179),(R Z4018 u93 93)⟩,⟨Z778,Z1850,(R (R Z2935 u61 61) u185 185),Z4107⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1113 82),(R u98 Z2145 98),Z3641⟩,⟨Z391,(R u82 Z1331 82),(R u125 (R u109 Z2319 109) 125),Z3954⟩,⟨(R Z612 u80 80),(R Z1630 u160 160),Z2679,(R Z4036 u91 91)⟩,⟨Z794,(R u98 Z1937 98),(R u63 Z3031 63),Z4133⟩⟩,⟨⟨Z282,Z1161,(R Z2196 u171 171),Z3896⟩,⟨(R u65 Z441 65),Z1401,(R u109 Z2364 109),Z3974⟩,⟨(R u109 Z659 109),(R u98 Z1739 98),(R (R Z2726 u61 61) u181 181),(R Z4056 u93 93)⟩,⟨(R u82 Z907 82),Z1988,(R (R Z3199 u61 61) u190 190),Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z985 18),Z2044,(R u63 Z3271 63)⟩,⟨Z329,Z1215,Z2241,Z3920⟩,⟨Z525,Z1503,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4005⟩,⟨Z739,(R u34 Z1802 34),Z2863,Z4079⟩⟩,⟨⟨Z158,Z1038,Z2063,Z3495⟩,⟨Z350,Z1248,Z2268,(R Z3939 u126 126)⟩,⟨Z565,(R u63 Z1563 63),(R (R Z2641 u119 119) u123 123),Z4023⟩,⟨Z782,(R Z1877 u45 45),Z2971,(R Z4111 u121 121)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1120 82),(R u98 Z2154 98),Z3670⟩,⟨(R Z400 u80 80),Z1344,(R (R u109 Z2324 109) u111 111),(R Z3958 u121 121)⟩,⟨(R Z616 u80 80),(R (R Z1654 u95 95) u128 128),Z2683,(R Z4042 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1944 98),Z3071,Z4137⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1179 u95 95) u119 119),Z2211,(R Z3901 u91 91)⟩,⟨(R u65 Z450 65),Z1432,(R u63 Z2390 63),(R Z3978 u121 121)⟩,⟨Z704,Z1746,Z2757,(R (R Z4060 u93 93) u117 117)⟩,⟨(R u82 Z914 82),(R Z2006 u111 111),(R u63 Z3234 63),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1000 82),Z2051,Z3317⟩,⟨Z333,Z1222,Z2253,(R Z3924 u93 93)⟩,⟨Z539,Z1513,(R u34 (R u18 Z2551 18) 34),Z4009⟩,⟨(R Z750 u143 143),(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128),(R Z4093 u117 117)⟩⟩,⟨⟨Z184,(R (R Z1071 u93 93) u117 117),(R Z2086 u45 45),Z3546⟩,⟨(R Z377 u136 136),(R u18 Z1297 18),Z2273,Z3943⟩,⟨Z595,(R u63 Z1571 63),(R (R Z2645 u119 119) u123 123),Z4028⟩,⟨Z786,(R u109 Z1893 109),(R (R Z3012 u121 121) u126 126),Z4116⟩⟩,⟨⟨(R u65 Z237 65),Z1130,(R u98 Z2161 98),Z3756⟩,⟨(R Z405 u80 80),(R Z1363 u155 155),Z2343,Z3963⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),Z2695,(R Z4046 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1958,Z3117,Z4141⟩⟩,⟨⟨Z300,Z1190,(R Z2220 u123 123),Z3906⟩,⟨Z491,Z1438,(R u63 Z2402 63),(R Z3983 u91 91)⟩,⟨Z715,Z1777,(R (R Z2804 u117 117) u126 126),(R (R Z4064 u93 93) u126 126)⟩,⟨Z924,Z2011,(R u63 Z3242 63),(R Z4158 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4163,(R u65 Z24 65),(R u65 Z24 65)⟩,Z962,Z2029,(R (R u63 (R Z3247 u61 61) 63) u191 191)⟩,⟨Z309,Z1202,Z2228,(R Z3913 u117 117)⟩,⟨(R Z509 u66 66),(R Z1444 u91 91),(R Z2459 u176 176),Z3993⟩,⟨(R Z720 u80 80),Z1790,(R u63 Z2817 63),Z4072⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1011 82),Z2056,Z3327⟩,⟨Z341,Z1227,Z2258,Z3931⟩,⟨Z551,(R (R Z1548 u93 93) u126 126),(R u98 (R u82 Z2587 82) 98),Z4014⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1839 98),Z2922,Z4103⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1107 82),Z2117,Z3633⟩,⟨Z385,(R u82 Z1325 82),(R u125 (R u109 Z2310 109) 125),Z3949⟩,⟨Z606,Z1620,Z2670,(R Z4033 u126 126)⟩,⟨Z791,(R u34 Z1922 34),(R u63 Z3025 63),(R Z4121 u121 121)⟩⟩,⟨⟨Z261,(R Z1154 u151 151),(R Z2191 u171 171),Z3866⟩,⟨(R u65 Z434 65),Z1395,(R u109 Z2357 109),Z3969⟩,⟨(R u109 Z651 109),(R u98 Z1735 98),(R (R Z2721 u61 61) u181 181),(R Z4051 u93 93)⟩,⟨(R u82 Z902 82),(R Z1983 u167 167),(R (R Z3122 u123 123) u128 128),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4167 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z972 18),Z2041,(R u63 Z3268 63)⟩,⟨Z318,Z1212,Z2235,(R Z3917 u126 126)⟩,⟨Z519,(R (R Z1473 u61 61) u157 157),(R (R Z2482 u111 111) u128 128),Z3999⟩,⟨Z724,(R Z1795 u97 97),(R u63 Z2824 63),(R Z4076 u121 121)⟩⟩,⟨⟨(R u65 Z130 65),Z1025,Z2060,Z3489⟩,⟨Z345,Z1231,Z2265,Z3936⟩,⟨(R Z562 u91 91),(R u63 Z1557 63),(R Z2619 u179 179),Z4019⟩,⟨Z779,Z1852,(R (R Z2938 u61 61) u185 185),Z4108⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1114 82),(R u98 Z2148 98),Z3644⟩,⟨Z392,(R u82 Z1332 82),(R u109 Z2320 109),Z3955⟩,⟨(R Z613 u80 80),(R Z1631 u160 160),Z2680,(R Z4038 u91 91)⟩,⟨Z795,(R u98 Z1938 98),(R u63 Z3035 63),Z4134⟩⟩,⟨⟨Z287,(R Z1176 u95 95),Z2198,Z3897⟩,⟨(R u65 Z443 65),Z1404,Z2368,Z3975⟩,⟨Z671,(R u98 Z1740 98),Z2753,(R Z4057 u93 93)⟩,⟨(R u82 Z909 82),Z1991,(R (R Z3200 u61 61) u190 190),Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z997 82),Z2045,(R u63 Z3272 63)⟩,⟨Z330,Z1216,Z2242,Z3921⟩,⟨Z529,Z1504,(R (R Z2487 u80 80) u128 128),Z4006⟩,⟨(R Z747 u143 143),(R u34 Z1811 34),Z2901,Z4081⟩⟩,⟨⟨Z172,Z1043,Z2064,Z3496⟩,⟨Z351,(R (R (R Z1283 u91 91) u93 93) u121 121),Z2269,Z3940⟩,⟨(R Z588 u140 140),(R u63 Z1566 63),(R (R Z2642 u119 119) u123 123),Z4025⟩,⟨Z783,(R u109 Z1880 109),Z2977,Z4112⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1121 82),(R u98 Z2157 98),Z3697⟩,⟨(R Z401 u80 80),Z1349,Z2329,Z3959⟩,⟨(R Z617 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2690,(R Z4043 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),(R Z3092 u188 188),(R Z4138 u121 121)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1180 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),(R Z3902 u93 93)⟩,⟨Z455,Z1433,(R u63 Z2392 63),Z3979⟩,⟨Z705,Z1751,Z2773,(R Z4061 u93 93)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3235 63),(R Z4155 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1007 82),Z2052,Z3318⟩,⟨Z334,Z1223,Z2254,Z3925⟩,⟨Z542,Z1515,(R u34 (R u18 Z2557 18) 34),Z4010⟩,⟨Z761,(R u98 Z1829 98),(R (R Z2909 u119 119) u128 128),Z4095⟩⟩,⟨⟨Z185,(R (R Z1074 u93 93) u117 117),(R u109 Z2091 109),Z3582⟩,⟨(R Z378 u136 136),(R u18 Z1299 18),Z2274,(R Z3944 u91 91)⟩,⟨Z599,(R u63 Z1572 63),(R (R Z2646 u119 119) u123 123),(R Z4029 u117 117)⟩,⟨Z787,(R (R Z1901 u97 97) u117 117),(R (R Z3016 u121 121) u126 126),Z4117⟩⟩,⟨⟨(R u65 Z238 65),Z1141,(R u98 Z2163 98),Z3794⟩,⟨Z406,(R Z1364 u155 155),Z2344,(R Z3964 u91 91)⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),Z2696,(R (R Z4047 u91 91) u121 121)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1959,(R (R Z3118 u123 123) u128 128),Z4142⟩⟩,⟨⟨Z302,Z1191,(R (R Z2221 u111 111) u123 123),Z3907⟩,⟨Z497,Z1439,Z2435,(R Z3984 u91 91)⟩,⟨Z716,Z1778,(R u63 Z2808 63),Z4065⟩,⟨Z934,Z2016,(R u63 Z3243 63),(R (R Z4159 u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4164 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z964 u91 91),Z2031,(R u63 Z3265 63)⟩,⟨Z310,Z1205,Z2229,Z3914⟩,⟨(R Z510 u66 66),(R (R Z1469 u61 61) u157 157),(R Z2460 u176 176),Z3994⟩,⟨(R Z721 u80 80),Z1791,(R u63 Z2820 63),Z4073⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1012 82),Z2057,Z3328⟩,⟨Z342,Z1228,Z2259,Z3933⟩,⟨Z556,(R (R Z1549 u93 93) u126 126),Z2594,(R Z4016 u126 126)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1840 98),(R (R Z2933 u61 61) u185 185),Z4105⟩⟩,⟨⟨Z194,(R u82 Z1108 82),(R u34 Z2122 34),Z3637⟩,⟨Z386,(R u82 Z1328 82),(R u109 Z2311 109),Z3950⟩,⟨Z607,(R Z1628 u160 160),Z2673,(R (R Z4034 u91 91) u93 93)⟩,⟨Z792,(R u98 Z1932 98),(R u63 Z3029 63),Z4122⟩⟩,⟨⟨Z275,(R Z1155 u151 151),(R Z2193 u171 171),Z3868⟩,⟨(R u65 Z437 65),Z1399,(R u109 Z2359 109),Z3970⟩,⟨(R u109 Z653 109),(R u98 Z1736 98),(R (R Z2722 u61 61) u181 181),(R Z4053 u93 93)⟩,⟨(R u82 Z903 82),(R Z1984 u167 167),Z3194,(R Z4147 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z974 18),Z2042,(R u63 Z3269 63)⟩,⟨Z320,Z1213,Z2236,Z3918⟩,⟨Z522,Z1500,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4000⟩,⟨Z725,(R Z1796 u97 97),(R u63 Z2826 63),Z4077⟩⟩,⟨⟨Z139,Z1032,Z2061,Z3491⟩,⟨Z346,Z1234,Z2266,(R Z3937 u121 121)⟩,⟨(R Z563 u91 91),(R u63 Z1560 63),(R Z2620 u179 179),Z4020⟩,⟨Z780,Z1868,Z2965,(R Z4109 u117 117)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1115 82),(R u98 Z2151 98),Z3661⟩,⟨Z395,(R u82 Z1334 82),(R u125 (R u109 Z2321 109) 125),(R Z3956 u117 117)⟩,⟨(R Z614 u80 80),Z1643,Z2681,(R Z4039 u91 91)⟩,⟨Z796,(R u98 Z1942 98),(R u63 Z3036 63),Z4135⟩⟩,⟨⟨Z288,(R (R Z1177 u95 95) u119 119),Z2200,Z3899⟩,⟨(R u65 Z446 65),Z1413,Z2370,(R Z3976 u117 117)⟩,⟨Z702,(R u98 Z1742 98),Z2755,(R Z4058 u93 93)⟩,⟨(R u82 Z910 82),Z1997,(R (R Z3201 u61 61) u190 190),(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z998 82),Z2046,(R u63 Z3273 63)⟩,⟨Z331,Z1217,Z2250,Z3922⟩,⟨Z530,Z1509,Z2499,(R Z4007 u117 117)⟩,⟨(R Z748 u143 143),(R u98 Z1826 98),Z2904,Z4085⟩⟩,⟨⟨Z175,Z1046,Z2067,Z3505⟩,⟨Z353,(R (R (R Z1287 u91 91) u93 93) u121 121),Z2270,Z3941⟩,⟨Z593,(R u63 Z1568 63),(R Z2643 u119 119),Z4026⟩,⟨Z784,Z1882,Z2978,(R Z4113 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z1126,(R u98 Z2158 98),Z3703⟩,⟨(R Z403 u80 80),Z1350,Z2341,(R Z3960 u126 126)⟩,⟨Z618,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2691,(R Z4044 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1949 98),(R Z3094 u188 188),Z4139⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1181 u95 95) u119 119),(R Z2218 u111 111),Z3903⟩,⟨(R Z484 u2 2),Z1436,(R u63 Z2399 63),(R Z3980 u126 126)⟩,⟨Z706,Z1763,Z2795,(R (R Z4062 u93 93) u121 121)⟩,⟨Z917,(R (R Z2009 u111 111) u119 119),(R u63 Z3236 63),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1008 82),Z2053,Z3319⟩,⟨Z335,Z1224,Z2255,Z3926⟩,⟨Z543,Z1516,(R u98 (R u82 Z2577 82) 98),(R Z4011 u121 121)⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1836 98),(R (R Z2910 u119 119) u128 128),(R Z4097 u121 121)⟩⟩,⟨⟨Z186,Z1076,(R u109 Z2097 109),Z3585⟩,⟨Z380,(R u18 Z1303 18),(R u109 Z2307 109),(R Z3945 u93 93)⟩,⟨Z600,(R u63 Z1573 63),Z2647,Z4030⟩,⟨Z788,Z1905,(R u63 Z3019 63),Z4118⟩⟩,⟨⟨(R u65 Z239 65),Z1148,Z2170,Z3799⟩,⟨(R u1 Z417 1),(R Z1366 u155 155),Z2345,(R Z3965 u93 93)⟩,⟨Z645,(R u34 (R u1 Z1668 1) 34),Z2697,(R Z4048 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1965,(R (R Z3119 u123 123) u128 128),(R Z4143 u117 117)⟩⟩,⟨⟨Z305,Z1192,(R (R Z2222 u111 111) u123 123),Z3909⟩,⟨Z498,Z1440,Z2448,(R Z3985 u93 93)⟩,⟨Z717,Z1780,(R u63 Z2811 63),Z4067⟩,⟨Z935,Z2019,(R u63 Z3244 63),(R Z4160 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4165 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z967 u91 91),Z2039,(R u63 Z3266 63)⟩,⟨Z315,Z1210,Z2230,(R Z3915 u121 121)⟩,⟨Z512,(R (R Z1470 u61 61) u157 157),(R Z2461 u176 176),Z3995⟩,⟨Z722,Z1792,(R u63 Z2821 63),(R Z4074 u117 117)⟩⟩,⟨⟨(R u65 Z128 65),Z1021,Z2058,Z3412⟩,⟨Z343,Z1229,Z2261,Z3934⟩,⟨(R Z559 u91 91),(R (R Z1550 u93 93) u126 126),(R Z2615 u179 179),(R Z4017 u91 91)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1841 98),(R (R Z2934 u61 61) u185 185),Z4106⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1109 82),(R u34 Z2125 34),Z3639⟩,⟨Z389,(R u82 Z1329 82),(R u125 (R u109 Z2312 109) 125),Z3952⟩,⟨Z611,(R Z1629 u160 160),Z2678,(R Z4035 u91 91)⟩,⟨Z793,(R u98 Z1936 98),(R u63 Z3030 63),(R Z4123 u126 126)⟩⟩,⟨⟨Z281,Z1156,(R Z2195 u171 171),Z3895⟩,⟨(R u65 Z440 65),Z1400,(R u109 Z2362 109),Z3972⟩,⟨(R u109 Z657 109),(R u98 Z1737 98),(R (R Z2724 u61 61) u181 181),(R Z4054 u93 93)⟩,⟨(R u82 Z906 82),Z1985,(R (R Z3198 u61 61) u190 190),(R Z4148 u121 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z981 18),Z2043,(R u63 Z3270 63)⟩,⟨Z328,Z1214,Z2240,Z3919⟩,⟨Z524,Z1501,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4004⟩,⟨Z737,(R u34 Z1800 34),Z2859,(R Z4078 u126 126)⟩⟩,⟨⟨Z146,Z1037,Z2062,Z3493⟩,⟨Z347,Z1235,Z2267,Z3938⟩,⟨(R Z564 u91 91),(R u63 Z1562 63),Z2630,Z4022⟩,⟨Z781,(R Z1874 u45 45),Z2966,Z4110⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1119 82),(R u98 Z2152 98),Z3665⟩,⟨Z398,Z1337,(R u125 (R u109 Z2322 109) 125),Z3957⟩,⟨Z615,(R (R Z1653 u80 80) u95 95),Z2682,(R Z4041 u91 91)⟩,⟨Z797,(R u98 Z1943 98),(R u63 Z3037 63),(R Z4136 u117 117)⟩⟩,⟨⟨Z293,(R Z1178 u119 119),Z2205,Z3900⟩,⟨(R u65 Z447 65),Z1420,(R u63 Z2388 63),Z3977⟩,⟨Z703,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2756,(R Z4059 u93 93)⟩,⟨(R u82 Z912 82),(R (R Z2005 u111 111) u119 119),(R u63 Z3233 63),(R Z4153 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z999 82),Z2047,(R u63 Z3274 63)⟩,⟨Z332,Z1218,Z2252,(R Z3923 u91 91)⟩,⟨Z531,Z1510,(R (R (R Z2539 u97 97) u117 117) u121 121),(R Z4008 u117 117)⟩,⟨(R Z749 u143 143),(R u98 Z1827 98),(R (R Z2906 u119 119) u128 128),Z4091⟩⟩,⟨⟨Z176,Z1052,Z2080,Z3521⟩,⟨Z362,Z1288,Z2271,Z3942⟩,⟨Z594,(R u63 Z1569 63),(R Z2644 u123 123),Z4027⟩,⟨Z785,(R u109 Z1887 109),Z3007,Z4115⟩⟩,⟨⟨(R u65 Z233 65),Z1129,(R u98 Z2160 98),Z3706⟩,⟨(R Z404 u80 80),Z1351,Z2342,Z3962⟩,⟨Z621,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2693,(R (R Z4045 u91 91) u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1955,(R Z3096 u188 188),(R Z4140 u126 126)⟩⟩,⟨⟨(R Z299 u66 66),Z1182,(R (R Z2219 u111 111) u123 123),Z3904⟩,⟨Z486,Z1437,(R u63 Z2401 63),Z3982⟩,⟨Z714,Z1770,(R (R Z2801 u117 117) u126 126),(R Z4063 u93 93)⟩,⟨Z922,(R (R Z2010 u111 111) u119 119),(R u63 Z3241 63),(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1009 82),Z2054,Z3321⟩,⟨Z336,Z1225,Z2256,Z3928⟩,⟨Z545,Z1538,(R u98 (R u82 Z2583 82) 98),(R Z4012 u121 121)⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1837 98),(R Z2911 u128 128),Z4099⟩⟩,⟨⟨Z187,(R u18 Z1077 18),(R u109 Z2103 109),Z3613⟩,⟨Z382,(R u82 Z1316 82),(R u125 (R u109 Z2308 109) 125),Z3946⟩,⟨Z601,Z1606,Z2652,(R Z4031 u121 121)⟩,⟨Z789,(R u34 Z1910 34),(R u63 Z3023 63),(R Z4119 u117 117)⟩⟩,⟨⟨Z244,(R Z1151 u151 151),Z2179,Z3823⟩,⟨(R u1 Z424 1),(R Z1367 u155 155),Z2349,Z3966⟩,⟨Z646,(R u34 (R u1 Z1669 1) 34),Z2699,(R (R Z4049 u91 91) u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1979 u167 167),(R (R Z3120 u123 123) u128 128),(R Z4144 u117 117)⟩⟩,⟨⟨Z307,Z1196,Z2223,Z3911⟩,⟨Z501,(R Z1441 u91 91),(R Z2456 u176 176),(R Z3986 u93 93)⟩,⟨(R Z718 u80 80),Z1781,(R u63 Z2814 63),Z4068⟩,⟨Z940,Z2020,(R u63 Z3245 63),(R (R Z4161 u117 117) u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
