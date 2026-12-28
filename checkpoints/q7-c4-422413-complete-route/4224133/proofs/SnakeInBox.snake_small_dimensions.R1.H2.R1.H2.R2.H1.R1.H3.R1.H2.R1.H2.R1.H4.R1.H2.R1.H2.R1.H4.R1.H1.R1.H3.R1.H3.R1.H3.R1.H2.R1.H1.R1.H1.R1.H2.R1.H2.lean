import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2400370 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1745101) (lf 1121530463204868280) (lf 138552827412566)) (node (lf 100615582834823) (lf 8855446076609772716176) (lf 3342675) (lf 100615582834823)) (node (lf 3825606697) (lf 1859683) (lf 13087473688) (lf 3825606697)) (node (lf 12416622771) (lf 16175194287) (lf 136351119769646) (lf 12416622771))) (node (node (lf 7305658333200028598407) (lf 5436416009) (lf 3187075) (lf 16912449637)) (node (lf 1319063) (lf 119311441649815) (lf 3359079) (lf 1319063)) (node (lf 128654538793122) (lf 1612345848116297798) (lf 13825064988) (lf 128654538793122)) (node (lf 1107986675685179542) (lf 1085498367919390896) (lf 1597498) (lf 1107986675685179542))) (node (node (lf 11745239183) (lf 1504246261309063238) (lf 3162407) (lf 138555109113976)) (node (lf 15100813457) (lf 136903762043093) (lf 3424633) (lf 15100813457)) (node (lf 97318524510351) (lf 136904835915977) (lf 1335363) (lf 97318524510351)) (node (lf 1116994424494424216) (lf 139104933028083) (lf 15033172035) (lf 1116994424494424216))) (node (node (lf 5570207763) (lf 132505178595533) (lf 3440961) (lf 5570207763)) (node (lf 1876141) (lf 9150562459341049888920) (lf 113259361976336) (lf 1876141)) (node (lf 132503030849681) (lf 129758144512170) (lf 16644333688) (lf 132503030849681)) (node (lf 175925618933792) (lf 16577781943) (lf 123159127523406) (lf 175925618933792)))) (node (node (node (lf 1105927) (lf 118211393167559) (lf 942187) (lf 128657893703776)) (node (lf 14429905047) (lf 12470512450370236071954) (lf 3490135) (lf 14429905047)) (node (lf 12416524455) (lf 8929260084949279064226) (lf 126454038577176) (lf 12416524455)) (node (lf 12416622741) (lf 16040911055) (lf 13087719478) (lf 12416622741))) (node (node (lf 2885804043) (lf 14564335817) (lf 3482023) (lf 133056342933606)) (node (lf 18143888220177) (lf 1108004270018969750) (lf 3539303) (lf 18143888220177)) (node (lf 11611234445) (lf 135805324288167) (lf 15435874332) (lf 11611234445)) (node (lf 8120639543) (lf 7852679251) (lf 827450) (lf 8120639543))) (node (node (lf 13892706439) (lf 130855844044942) (lf 3506479) (lf 13892706439)) (node (lf 811043) (lf 136903762043081) (lf 3539321) (lf 811043)) (node (lf 1071952929991475342) (lf 136904835670185) (lf 14362632278) (lf 1071952929991475342)) (node (lf 1414163272303001642) (lf 139104933028053) (lf 15436636262) (lf 1414163272303001642))) (node (node (lf 29139004497941) (lf 114912858284177) (lf 3547567) (lf 29139004497941)) (node (lf 56628540203047) (lf 2072801) (lf 126453501706256) (lf 56628540203047)) (node (lf 32439284441139) (lf 139104396091627) (lf 11677417518) (lf 32439284441139)) (node (lf 680003) (lf 66527500640313) (lf 131955220676686) (lf 680003)))) (node (node (node (lf 9597689991) (lf 127008023109831) (lf 8389566525) (lf 138553498501216)) (node (lf 84628054252200188107210772) (lf 16443449557) (lf 3440993) (lf 84628054252200188107210772)) (node (lf 15637815465) (lf 893029) (lf 136349643374616) (lf 15637815465)) (node (lf 1396146674501828646) (lf 1657386792527921200) (lf 15369420854) (lf 1396146674501828646))) (node (node (lf 42333143965709) (lf 15638012041) (lf 3522833) (lf 133056611369066)) (node (lf 53328528777233) (lf 66526426882133) (lf 3457393) (lf 53328528777233)) (node (lf 12684992653) (lf 9076843046387410583718) (lf 16643981340) (lf 12684992653)) (node (lf 136901614297269) (lf 135806129692899) (lf 16107044922) (lf 136901614297269))) (node (node (lf 44532435656719) (lf 53331750412365) (lf 3424567) (lf 44532435656719)) (node (lf 1859747) (lf 123709622493337) (lf 83572547584016) (lf 1859747)) (node (lf 3288719377) (lf 9150666052578913616040) (lf 15435874339) (lf 3288719377)) (node (lf 8389107771) (lf 16712130803) (lf 16107724912) (lf 8389107771))) (node (node (lf 47830433718279) (lf 132506252353741) (lf 3293515) (lf 47830433718279)) (node (lf 127005875314855) (lf 16980385997) (lf 136349106503696) (lf 127005875314855)) (node (lf 133602945179827) (lf 139104127639725) (lf 117659421818926) (lf 133602945179827)) (node (lf 696397) (lf 1693419987324829752) (lf 123159664394326) (lf 696397)))) (node (node (node (lf 13355835527) (lf 7896134315035445444742) (lf 139104597409980) (lf 16108003440)) (node (lf 7969822186296669536392) (lf 1540279456911474758) (lf 3539297) (lf 7969822186296669536392)) (node (lf 58827831894059) (lf 1941733) (lf 12214255644) (lf 58827831894059)) (node (lf 101717107957927) (lf 132507057660081) (lf 133053121708086) (lf 101717107957927))) (node (node (lf 43433863536651) (lf 1712333) (lf 3178789) (lf 136355548954736)) (node (lf 6509830169) (lf 66526426882121) (lf 3309941) (lf 6509830169)) (node (lf 1360113478899417126) (lf 66528037642343) (lf 12214255651) (lf 1360113478899417126)) (node (lf 136901614280857) (lf 134156727894194) (lf 13825065027) (lf 136901614280857))) (node (node (lf 114910844690577) (lf 62128917192783) (lf 3522875) (lf 114910844690577)) (node (lf 1417385) (lf 136904298930329) (lf 100065222246416) (lf 1417385)) (node (lf 7583703081) (lf 130307900334251) (lf 16107462768) (lf 7583703081)) (node (lf 12685050028) (lf 16577880295) (lf 16644595832) (lf 12685050028))) (node (node (lf 10256777027746147745798) (lf 123709085524113) (lf 3457359) (lf 10256777027746147745798)) (node (lf 127005875298439) (lf 193520556769312) (lf 95667712540696) (lf 127005875298439)) (node (lf 7852171315) (lf 9298240007367613317292) (lf 126455514972206) (lf 7852171315)) (node (lf 1745091) (lf 1121531563521933496) (lf 128657222615126) (lf 1745091))))) (node (node (node (node (lf 1335431) (lf 1026937276964864194) (lf 1024115) (lf 15033213024)) (node (lf 118209782161559) (lf 63227757764691) (lf 3359063) (lf 118209782161559)) (node (lf 3288670217) (lf 106994141370980030466244642) (lf 113259898847256) (lf 3288670217)) (node (lf 12148170901) (lf 16040943847) (lf 138550143057966) (lf 12148170901))) (node (node (lf 9740205152083120300038) (lf 14027399367) (lf 3326211) (lf 16913309820)) (node (lf 1319055) (lf 135804116066455) (lf 3424615) (lf 1319055)) (node (lf 7315267629) (lf 1612345848116297766) (lf 14362001436) (lf 7315267629)) (node (lf 1107986125593821334) (lf 1085498367650955440) (lf 13825065018) (lf 1107986125593821334))) (node (node (lf 13892722831) (lf 1504246261309030414) (lf 3359023) (lf 13892722831)) (node (lf 319523) (lf 119311441764505) (lf 3449251) (lf 319523)) (node (lf 1071953480082866342) (lf 136904835915945) (lf 1597603) (lf 1071953480082866342)) (node (lf 4094124083) (lf 136905641320629) (lf 15033983072) (lf 4094124083))) (node (node (lf 3422740499) (lf 114912858316945) (lf 3473729) (lf 3422740499)) (node (lf 1876149) (lf 9150593986187708924056) (lf 117657408552976) (lf 1876149)) (node (lf 132503030833297) (lf 130857656139946) (lf 16912449571) (lf 132503030833297)) (node (lf 1597507) (lf 16577650871) (lf 15369617486) (lf 1597507)))) (node (node (node (lf 1543626759) (lf 127007486189767) (lf 942139) (lf 131956428636256)) (node (lf 118209782145159) (lf 7852433491) (lf 3539287) (lf 118209782145159)) (node (lf 11342766217) (lf 8929278099347788546210) (lf 128653061865496) (lf 11342766217)) (node (lf 16443187381) (lf 16040911023) (lf 113261912113206) (lf 16443187381))) (node (node (lf 5033287691) (lf 15638077641) (lf 3514795) (lf 136354877866086)) (node (lf 2214830105) (lf 135254360244374) (lf 3244397) (lf 2214830105)) (node (lf 15906218155) (lf 131407143526567) (lf 15704342556) (lf 15906218155)) (node (lf 66524279136281) (lf 7852679219) (lf 1876026) (lf 66524279136281))) (node (node (lf 113811198697607) (lf 1071971074416623758) (lf 3522863) (lf 113811198697607)) (node (lf 1368227) (lf 119311441666201) (lf 3187075) (lf 1368227)) (node (lf 1450033) (lf 9150666052579048063144) (lf 15033172003) (lf 1450033)) (node (lf 1548349) (lf 139104933028021) (lf 15704342595) (lf 1548349))) (node (node (lf 14228553877) (lf 132506252353743) (lf 3178821) (lf 14228553877)) (node (lf 88859811120682653817520134) (lf 2072789) (lf 128652524994576) (lf 88859811120682653817520134)) (node (lf 32439284424723) (lf 132507057873101) (lf 11677491246) (lf 32439284424723)) (node (lf 811075) (lf 1693419988130267224) (lf 133054732320846) (lf 811075)))) (node (node (node (lf 11208302727) (lf 118211393151111) (lf 16980549869) (lf 15704342629)) (node (lf 84628054252200188107194376) (lf 2007253) (lf 3473761) (lf 84628054252200188107194376)) (node (lf 15637881001) (lf 958565) (lf 138548666662936) (lf 15637881001)) (node (lf 1396146674501828630) (lf 1657386792527724592) (lf 126456051843126) (lf 1396146674501828630))) (node (node (lf 13691617421) (lf 8560262142083443769480) (lf 3162391) (lf 136355146301546)) (node (lf 6509830173) (lf 48934106603545) (lf 3482023) (lf 6509830173)) (node (lf 15906349229) (lf 9076870068535266164902) (lf 16912449564) (lf 15906349229)) (node (lf 101717107875993) (lf 135256306770146) (lf 16241279034) (lf 101717107875993))) (node (node (lf 44533509398537) (lf 62127843434573) (lf 3473719) (lf 44533509398537)) (node (lf 10773348927599370633250) (lf 136903762026649) (lf 9663905808) (lf 10773348927599370633250)) (node (lf 7583703087) (lf 1925227) (lf 15436374118) (lf 7583703087)) (node (lf 4094074909) (lf 16712130791) (lf 16241279043) (lf 4094074909))) (node (node (lf 47832447000599) (lf 123709085556881) (lf 3342667) (lf 47832447000599)) (node (lf 100617059360903) (lf 138553499222220) (lf 138548129792016) (lf 100617059360903)) (node (lf 100067639189666) (lf 139104396091597) (lf 123156980039726) (lf 100067639189666)) (node (lf 11953940565911115726914) (lf 136905775554793) (lf 14362124374) (lf 11953940565911115726914)))) (node (node (node (lf 11208417415) (lf 8486430125394151096454) (lf 2023663) (lf 16241279077)) (node (lf 7969822190145161576584) (lf 1540279456911474710) (lf 3162467) (lf 7969822190145161576584)) (node (lf 129204361732267) (lf 2007269) (lf 475164) (lf 129204361732267)) (node (lf 135801968320663) (lf 1085498367919587536) (lf 136351656640566) (lf 135801968320663))) (node (node (lf 43433863536647) (lf 1941709) (lf 3227941) (lf 138554572243056)) (node (lf 6509830161) (lf 66526426882073) (lf 3342709) (lf 6509830161)) (node (lf 1360113478899417102) (lf 62129454243913) (lf 12215148598) (lf 1360113478899417102)) (node (lf 136901614182553) (lf 135256239521970) (lf 13826023502) (lf 136901614182553))) (node (node (lf 7674638247921714299016) (lf 53331750412305) (lf 3350935) (lf 7674638247921714299016)) (node (lf 1482921) (lf 136903761928345) (lf 9664151568) (lf 1482921)) (node (lf 7583703057) (lf 130857723322594) (lf 16241279011) (lf 7583703057)) (node (lf 175925887434800) (lf 16577880279) (lf 16912449603) (lf 175925887434800))) (node (node (lf 10268893319) (lf 132505178546321) (lf 3490127) (lf 10268893319)) (node (lf 6715398561535624495238) (lf 193520556703776) (lf 100065759117336) (lf 6715398561535624495238)) (node (lf 4094107701) (lf 16175194347) (lf 128654538260526) (lf 4094107701)) (node (lf 1679561) (lf 1121531563521802424) (lf 131955757547606) (lf 1679561))))) (node (node (node (node (lf 1597575) (lf 1630279) (lf 1024107) (lf 15369764960)) (node (lf 12282159239) (lf 47834460741651) (lf 3424599) (lf 12282159239)) (node (lf 7046832169) (lf 133606435250403) (lf 117657945423896) (lf 7046832169)) (node (lf 16443154611) (lf 16040943823) (lf 12214288438) (lf 16443154611))) (node (node (lf 92919001325703) (lf 14564270279) (lf 3350935) (lf 128658296356966)) (node (lf 10738647182) (lf 135254427492550) (lf 3457383) (lf 10738647182)) (node (lf 11879686315) (lf 1612345848116068390) (lf 15033171996) (lf 11879686315)) (node (lf 1515577) (lf 1085497268139327664) (lf 14362001466) (lf 1515577))) (node (node (lf 113811198713999) (lf 130855844044998) (lf 3440943) (lf 113811198713999)) (node (lf 352291) (lf 123709622509769) (lf 3473785) (lf 352291)) (node (lf 1071953480082866318) (lf 136905372803273) (lf 13825761358) (lf 1071953480082866318)) (node (lf 4094124075) (lf 139104664576213) (lf 1876163) (lf 4094124075))) (node (node (lf 5570224147) (lf 123709085573321) (lf 3506497) (lf 5570224147)) (node (lf 1026919682631073954) (lf 1843413) (lf 123154966773776) (lf 1026919682631073954)) (node (lf 797232803100295312) (lf 1941613) (lf 16912769148) (lf 797232803100295312)) (node (lf 581699) (lf 9150697582724241866934) (lf 126457662455886) (lf 581699)))) (node (node (node (lf 2617368583) (lf 113812943986823) (lf 876603) (lf 133055940280416)) (node (lf 963870386017198214) (lf 7852433429) (lf 3318163) (lf 963870386017198214)) (node (lf 15637749927) (lf 827491) (lf 131951596797976) (lf 15637749927)) (node (lf 12685058197) (lf 16040714415) (lf 117659958689846) (lf 12685058197))) (node (node (lf 15944059559947) (lf 15638143177) (lf 3547567) (lf 138553901154406)) (node (lf 53328528777241) (lf 1777753) (lf 3342701) (lf 53328528777241)) (node (lf 12685025453) (lf 9076870068535266394310) (lf 16107044892) (lf 12685025453)) (node (lf 8120639513) (lf 7718330451) (lf 15435874362) (lf 8120639513))) (node (node (lf 13892968591) (lf 130855776862350) (lf 3309875) (lf 13892968591)) (node (lf 1400995) (lf 136903762043033) (lf 3416479) (lf 1400995)) (node (lf 3288719405) (lf 8855486620552901755048) (lf 15033720928) (lf 3288719405)) (node (lf 4094124077) (lf 9150688575524852891828) (lf 15705071722) (lf 4094124077))) (node (node (lf 1237015) (lf 123709085573265) (lf 3293509) (lf 1237015)) (node (lf 96218610196615) (lf 2072781) (lf 131951059927056) (lf 96218610196615)) (node (lf 63225878470707) (lf 132507057873069) (lf 13087653934) (lf 63225878470707)) (node (lf 1630403) (lf 1693419988130267192) (lf 136353267253326) (lf 1630403)))) (node (node (node (lf 10134610055) (lf 127007486173319) (lf 16980549821) (lf 15705350250)) (node (lf 119309428072601) (lf 1745045) (lf 3490145) (lf 119309428072601)) (node (lf 8560118009301034123400) (lf 1876195) (lf 1335324) (lf 8560118009301034123400)) (node (lf 1396146674501730326) (lf 1657386792259289136) (lf 128655075131446) (lf 1396146674501730326))) (node (node (lf 1171471) (lf 12175328511995280900106) (lf 3522841) (lf 138554169589866)) (node (lf 2214797329) (lf 66526963769431) (lf 3506545) (lf 2214797329)) (node (lf 15906218125) (lf 9076870067985174806694) (lf 11677319203) (lf 15906218125)) (node (lf 136901614297257) (lf 1108019665061036210) (lf 16643981370) (lf 136901614297257))) (node (node (lf 44533509529617) (lf 44535523155985) (lf 3506487) (lf 44533509529617)) (node (lf 1384611) (lf 136904298930377) (lf 10939924496) (lf 1384611)) (node (lf 62125695688721) (lf 7181459531) (lf 15704809578) (lf 62125695688721)) (node (lf 4094009373) (lf 16712130775) (lf 16241942642) (lf 4094009373))) (node (node (lf 47832446984211) (lf 132505178579089) (lf 3359055) (lf 47832446984211)) (node (lf 127005875364007) (lf 1843297) (lf 10200776728) (lf 127005875364007)) (node (lf 133052988022946) (lf 139104396091565) (lf 11677769774) (lf 133052988022946)) (node (lf 1646787) (lf 136905641238713) (lf 15369683030) (lf 1646787)))) (node (node (node (lf 13355901063) (lf 8486466154191170060422) (lf 2015470) (lf 16242221170)) (node (lf 1279055281669775380) (lf 1540279456911376406) (lf 3309923) (lf 1279055281669775380)) (node (lf 95669055742114) (lf 1892455) (lf 548892) (lf 95669055742114)) (node (lf 828762948696850582) (lf 1085498367919587504) (lf 138550679928886) (lf 828762948696850582))) (node (node (lf 9731956871) (lf 15906480269) (lf 3309861) (lf 136355683172466)) (node (lf 10805780625) (lf 66526963769369) (lf 3252619) (lf 10805780625)) (node (lf 1360113478899384334) (lf 62129454243881) (lf 475171) (lf 1360113478899384334)) (node (lf 833265998702641304) (lf 2007157) (lf 14362001475) (lf 833265998702641304))) (node (node (lf 7674638256168252850316) (lf 62127843434513) (lf 3375425) (lf 7674638256168252850316)) (node (lf 1876137) (lf 9150593986187843240136) (lf 9664225296) (lf 1876137)) (node (lf 132503030849709) (lf 1071986469458690218) (lf 16241680498) (lf 132503030849709)) (node (lf 175925887434784) (lf 16577880247) (lf 16913031292) (lf 175925887434784))) (node (node (lf 12282175639) (lf 132506252353681) (lf 3539279) (lf 12282175639)) (node (lf 8486322021408760414342) (lf 1585320401054597152) (lf 10201022488) (lf 8486322021408760414342)) (node (lf 7852204085) (lf 16175194343) (lf 131953073193006) (lf 7852204085)) (node (lf 1745097) (lf 9187586568371679461560) (lf 133055269191766) (lf 1745097))))) (node (node (node (node (lf 13020446854) (lf 56630687948871) (lf 1024059) (lf 126458870415456)) (node (lf 14429642887) (lf 63227757748243) (lf 3473751) (lf 14429642887)) (node (lf 11879653543) (lf 8634112179769926238370) (lf 123155503644696) (lf 11879653543)) (node (lf 12685090997) (lf 16040943791) (lf 12214362166) (lf 12685090997))) (node (node (lf 110511187370119) (lf 15638012103) (lf 3449251) (lf 131956831289446)) (node (lf 1318945) (lf 135254427492502) (lf 3506535) (lf 1318945)) (node (lf 12684992683) (lf 1612345298024710182) (lf 1875996) (lf 12684992683)) (node (lf 3825655833) (lf 1990771) (lf 15033172026) (lf 3825655833))) (node (node (lf 11745222791) (lf 114363102445710) (lf 3457327) (lf 11745222791)) (node (lf 417827) (lf 123709622509721) (lf 3506553) (lf 417827)) (node (lf 1071953480082833550) (lf 136905372803241) (lf 14362001443) (lf 1071953480082833550)) (node (lf 3959840811) (lf 139104664576181) (lf 15435874371) (lf 3959840811))) (node (node (lf 15944596496403) (lf 132505178595529) (lf 3522881) (lf 15944596496403)) (node (lf 1368103) (lf 1843405) (lf 15369109520) (lf 1368103)) (node (lf 1466419) (lf 110016824868412175078228012) (lf 100067235512366) (lf 1466419)) (node (lf 614467) (lf 2039929) (lf 128656685744206) (lf 614467)))) (node (node (node (lf 4764917767) (lf 127008023060679) (lf 2072701) (lf 136354475212896)) (node (lf 1253401) (lf 1777877) (lf 3375457) (lf 1253401)) (node (lf 12416589993) (lf 860261) (lf 133051108442136) (lf 12416589993)) (node (lf 1499191) (lf 1657386792527921232) (lf 123157516910646) (lf 1499191))) (node (node (lf 24740957921293) (lf 14564270217) (lf 3293449) (lf 131957099724906)) (node (lf 2214830097) (lf 53332287348821) (lf 3375473) (lf 2214830097)) (node (lf 15906250925) (lf 9076870068535266394278) (lf 16241279004) (lf 15906250925)) (node (lf 101717107974297) (lf 7718199347) (lf 15704342586) (lf 101717107974297))) (node (node (lf 927837190414786694) (lf 1712209) (lf 3359031) (lf 927837190414786694)) (node (lf 1466531) (lf 136904298930389) (lf 3383707) (lf 1466531)) (node (lf 3288719401) (lf 9150634525732254580904) (lf 1876131) (lf 3288719401)) (node (lf 4094124061) (lf 9298276040562678857908) (lf 16107044931) (lf 4094124061))) (node (node (lf 47830433718291) (lf 132505178595473) (lf 3162443) (lf 47830433718291)) (node (lf 100616656707719) (lf 16980386005) (lf 133050571571216) (lf 100616656707719)) (node (lf 92487031319405306755432466) (lf 139104127639757) (lf 113261375242286) (lf 92487031319405306755432466)) (node (lf 1859779) (lf 1693419988130136120) (lf 138552290541646) (lf 1859779)))) (node (node (node (lf 11208351879) (lf 127008023044231) (lf 16980484285) (lf 16107044965)) (node (lf 7969714099905612644488) (lf 1761367) (lf 3514795) (lf 7969714099905612644488)) (node (lf 1400875) (lf 1908965) (lf 11677319196) (lf 1400875)) (node (lf 1396146124410372118) (lf 132507057856721) (lf 131953610063926) (lf 1396146124410372118))) (node (node (lf 43433863553039) (lf 7315497035) (lf 3391773) (lf 133057014022256)) (node (lf 53328528744465) (lf 53332287348761) (lf 3539313) (lf 53328528744465)) (node (lf 1433647) (lf 1908841) (lf 11678277678) (lf 1433647)) (node (lf 136901614297241) (lf 135256306770098) (lf 16912449594) (lf 136901614297241))) (node (node (lf 82209907429036952849072140) (lf 53331750412361) (lf 3522871) (lf 82209907429036952849072140)) (node (lf 1482915) (lf 123709622395033) (lf 95667175669776) (lf 1482915)) (node (lf 7583703085) (lf 131407546245347) (lf 16107044899) (lf 7583703085)) (node (lf 8389107741) (lf 16712130743) (lf 16643981379) (lf 8389107741))) (node (node (lf 47832446984199) (lf 132506252353737) (lf 3440975) (lf 47832446984199)) (node (lf 127005338427527) (lf 193520556769360) (lf 10939990040) (lf 127005338427527)) (node (lf 1482805) (lf 132507057627309) (lf 15369355310) (lf 1482805)) (node (lf 1679555) (lf 1121531563521933528) (lf 126458199326806) (lf 1679555)))) (node (node (node (lf 13356032135) (lf 1646665) (lf 3162371) (lf 16644874360)) (node (lf 1279055281669775372) (lf 1540278906820018198) (lf 3342691) (lf 1279055281669775372)) (node (lf 128654404575394) (lf 57731273252903) (lf 1597468) (lf 128654404575394)) (node (lf 1107986675685277862) (lf 8892402629997261095088) (lf 548922) (lf 1107986675685277862))) (node (node (lf 96216999387271) (lf 1695823) (lf 3326245) (lf 138554706460786)) (node (lf 15100813465) (lf 123709622509781) (lf 3375481) (lf 15100813465)) (node (lf 1360112928808026126) (lf 136905372803303) (lf 1335354) (lf 1360112928808026126)) (node (lf 1116994424628740264) (lf 112434676543674628493180980) (lf 14362894422) (lf 1116994424628740264))) (node (node (lf 7674638256168252833928) (lf 62128917192721) (lf 3408193) (lf 7674638256168252833928)) (node (lf 1482925) (lf 8265118743802991411352) (lf 13087408144) (lf 1482925)) (node (lf 132503030849705) (lf 130857723322538) (lf 16643981347) (lf 132503030849705)) (node (lf 175925887369248) (lf 16577781975) (lf 117661569302606) (lf 175925887369248))) (node (node (lf 14429659287) (lf 8265082710607389065360) (lf 3293523) (lf 14429659287)) (node (lf 3825541159) (lf 123709555343520) (lf 10201096216) (lf 3825541159)) (node (lf 7852236853) (lf 16175194319) (lf 133052584837166) (lf 7852236853)) (node (lf 1876169) (lf 1121531562716496056) (lf 136353804124246) (lf 1876169))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x902188c31106cd 0x8a4101464384b2 0x93411182488c8b 0x128626784a08c8f) (w 0x111625184c30889 0x192630383390c1d 0x784233c42d08cd 0x193626184c08c97)) (q (w 0xc14196464f88c2 0xb2e16582028ca3 0x1242221c4cf0885 0xbf4260c4c10986) (w 0xfaa32ac3ef0ca7 0x128425f46578672 0x196e21484a48cb3 0xd4232ec1ef06b5))) (q (q (w 0x133c257465f821a 0x98c13482028cc3 0x10ec25e84aa84c7 0x3a409c436786ce) (w 0x12ae0a981e08877 0x29225ec1cf0a59 0x1fc153466380f6 0xfa61f483948ccb)) (q (w 0x123c25781e105fa 0x304052466788ba 0x19ae0d481908cd3 0x1062148c2910765) (w 0xe6a336c1270256 0xf041db466f86d2 0x19ce1b4835a8ce3 0x107233ac2d705fd)))) (q (q (q (w 0x1524003467787be 0x1342c546798b7e 0x14ec003467b8ace 0x125c24a453b8b12) (w 0xbec33fc4650cfb 0x11e625984788d03 0x11ea259c27705fd 0x1126224847b892e)) (q (w 0x77a228c42708a1 0x177400346838d02 0x170c00346858aca 0x14fc003454d8a9a) (w 0x994101453f8b42 0x912132c2f105de 0xbbc10146878422 0xb0c16542ef85e2))) (q (q (w 0xb2e1ed82a48587 0x118c09e8429088d 0xc6c0ec841885e3 0x111e07080e30632) (w 0x153e101854f000d 0x1174227c4cf089d 0x10ae21584548d13 0x120a242c4c30909)) (q (w 0x1a2e25f8483899e 0x4f4225c42d0895 0x121624284768d1b 0x1a3e2c681a90bfd) (w 0x80a348c0f50345 0xad42cd469385da 0x123a34ac58f0b1a 0x6a430746978906))))) (q (q (q (q (w 0x152407246998b1e 0x11ac0f945498bea 0xc6418d84188d37 0x188c2b280e48d3b) (w 0x34c212843e8acb 0x10fe1ee841c884b 0xed234fc3c107f5 0x77a350c3150636)) (q (w 0x33c0d146a38cfe 0x7b415546a58196 0xd9e1b380d28d4f 0x77a354c3c10769) (w 0x133c23a46ab85e2 0xc92356c48f099f 0xf041fb46af8946 0x109c35746b187a2))) (q (q (w 0x1abe32d8486884f 0x63414ac29500d5 0x1ad60f6821c8d67 0x1ade07a838b0665) (w 0x14ca35cc38d0491 0x14a235dc1d1039e 0x16ca35ec5ad039e 0xcd235fc52f039e)) (q (w 0x1a360c1ed03de 0x1a29bc5370ada 0x1a961f186a70d4a 0x15162dd8545000d) (w 0xeca035c18300d5 0xd3a0c1c3150636 0x1b0e1d0839d0456 0x1b16114822d0745)))) (q (q (q (w 0x1602363c4290961 0xd7a364c571056a 0x92a099c1270266 0x7c12646cb842a) (w 0x1b3e0a881e08d9b 0x18a2368c2130499 0x17f2369c3df07b6 0x1b4e36985f707b2)) (q (w 0x10e436ac4cb083d 0x136a36bc0d30002 0xfba36cc5a30086 0x93c12246db857a) (w 0xf441ea85fc8dbb 0x16341ee85fc8dbf 0xf8c1ed85988dc3 0x107c00046e18dc2))) (q (q (w 0x88c35a441f8842 0x1b8e00e824a8843 0x108612684210491 0x47a366c6cd028d) (w 0x5240a386e5824a 0x32c06681488dcf 0x106c37346e98836 0x6a428846e78dd2)) (q (w 0x6a42b346eb834e 0x1bbe13382028ddb 0x1b6a216c42d08b1 0x13436844598356) (w 0x1b6e07483268da3 0x1bc606883150611 0x782379c42908a5 0xda41ae46f58352)))))) (q (q (q (q (q (w 0x11d633084748def 0x10a6258842908c5 0x12c61e983d10611 0x19861ee83e10611) (w 0x64a37cc2eb0d25 0x1be237dc1dd0d12 0x41c0a246fd8412 0x41c00d80fc8dff)) (q (w 0x41e20d81450292 0x11ba252c6f30949 0x1764003446f8996 0x12402685368de7) (w 0x15bc02385448e03 0x198a381c0a50e02 0x54427646638092 0x1c1609b81530afa))) (q (q (w 0x1c1e16282090551 0x1a1a251c4c30945 0xb9c10144c38712 0x1c2614782028d0f) (w 0x91a385c04d0d71 0xd3a386c017003e 0xd3e1cd83a10222 0xafe15f82c50405)) (q (w 0x80a387c2130555 0x3640e0471185aa 0x1a1e17286868e27 0xa9238ac225054d) (w 0x12940ca42098412 0x44c1a644a5864a 0x93238bc3f707f6 0x1a38cc38d009a)))) (q (q (q (w 0x11aa27bc50109ee 0x14060f980010daa 0x1b561c58387060d 0x80a06ac0d5000d) (w 0xc041da427784ee 0x1c7600c82aa8e37 0xb8438fc23905fd 0xc1a100c1fb0402)) (q (w 0x89410c42e1862a 0xc1e35182f88433 0x12d2351c25f05f9 0xf6c15344b5892e) (w 0x1a7e1e8869e8e43 0xbe2391c3850489 0x44c1fd4725856e 0x1c54155472787ee))) (q (q (w 0x1a2634481e08e2b 0xc261ed83df0611 0x1ca611582230665 0xe8a395c1d703b9) (w 0x1a5c17e472d867e 0xb44101472f853a 0xcdc1d142d185ae 0x6b40f083f10296)) (q (w 0xb3e16787108e63 0xfc2138c27104ed 0x9de19c82bd0ca6 0x194e1c686ff0291) (w 0x2921b7c36f06b5 0x1c4602186ff817a 0xeda24ac4b50929 0x1ab412044b582ce))))) (q (q (q (q (w 0x10ac24446ad85fa 0x1cce12c838e8857 0x1cd603980b90e5d 0x1caa244c4970911) (w 0x115a24bc49908ce 0x74153445788d2 0x641224737854a 0x5412647398492)) (q (w 0x107239dc70f0426 0x125417b435786ae 0x9ac39c473d871e 0x160c20385688e7f) (w 0xa923a1c2eb0e83 0x135a3a2c7370436 0x1ce410e47478086 0x9641c9421d848a))) (q (q (w 0x1d2e11d82028e93 0x7cc24d84cb08d5 0x1d3619c832088d7 0xd0c197810907fd) (w 0xf0c0b883b48e9f 0x1d4e10a83348ea3 0x197e196865f0669 0x1d023aac33f07ed)) (q (w 0x1d5e2bb856d0df2 0xd323acc3850839 0xc04190475b821a 0xa7434b82f68ebb) (w 0x7ce23681f28ebf 0xecc1dd8185079d 0x11b626083ea879f 0xd3a3b0c37b0839)))) (q (q (q (w 0x1d342be434f86f6 0x81c32147638af2 0x1d9e10882a48ecb 0xd6a3b4c33f0735) (w 0x1bc23b5c3050706 0x34417046f183de 0x5d6067817485c3 0xf3207dc0cb01f5)) (q (w 0x34418543cd8636 0x476066811c8617 0x3f208fc0cd023d 0x7b410d40fd8196) (w 0x5ce06781728437 0xd2a090c0cd0241 0xc5c1a6434b862e 0xd4618b8350869b))) (q (q (w 0x1ada1bcc31906f1 0x34425846b787c2 0x1b9606686e48963 0x1b52330c0d10cc1) (w 0x7b410c46d581a2 0xc2606883088433 0xefa3aac3d30ea9 0x79c11a43138626)) (q (w 0x31e063816e846b 0x3aa0b7c1e90511 0x32418140eb8186 0x41e37481068513) (w 0x1d3a181c5610de5 0xadc39a43bf87a6 0x621180008ac3 0x34a211c43901a5))))))) (q (q (q (q (q (q (w 0x133421b40d3887a 0x10c62348430886f 0x126a21ac4690869 0x132c21944398996) (w 0x10f626584408867 0x11c2217c48d085d 0x123423f4441891a 0x7ce24681f288d3)) (q (w 0x1a000c45b0001 0x35c00340cb8196 0x346068800681af 0x1a066c0cd000d) (w 0x150400340cf819e 0x11c62a9800688b7 0x1a23fc55d000d 0x1454003448d8ab2))) (q (q (w 0x132e2aa80068937 0x392003c4d5000d 0x150c07240038006 0xc340f5828881cb) (w 0xc360f782e08513 0x12c2185c3150615 0x7bc33044b183de 0x135618a86d4899b)) (q (w 0x342184c1ef0611 0x78c22d40d183de 0x3962e280e488b7 0x11c228ac37f0e7d) (w 0x175423f44718b92 0x12362e8848c88ff 0x132a24dc51f0935 0x137c00344cb8b9a)))) (q (q (q (w 0xae415881f2800f 0x147e00180ce89bf 0xe4a2a0c1cf03b9 0xdf420e45438852) (w 0x150e2a181de8aa7 0xfc2082c1050849 0x15660f085558c9e 0xe841cd814b066e)) (q (w 0x17160b3871a8abb 0xde22e4c2170555 0x193e1b183798256 0x1072330c0170195) (w 0x29236ac37d07c2 0x21405246e9807a 0x1c6e03680a48de7 0x1cd60f084290729))) (q (q (w 0xc1a39fc2070641 0xb841d9474f8166 0x1dbe05c81dc8edb 0x1dc611382230735) (w 0x1dce1d0822b0739 0xf3a328c3830ca1 0xd6a3bac3d9060a 0x5f41894777860a)) (q (w 0xf141d9477987e2 0xfae3bc83ea878b 0x23bcc3c70769 0x90c120802b0016) (w 0xa74032816e8ef7 0x1dec240477d8532 0xa6414e806502de 0x1dfe1b5835a80cb))))) (q (q (q (q (w 0x90c120802b0469 0x8d61bd866e8057 0x19ca337c08b0b91 0x2cc28b478186f6) (w 0x1e1633f82f88f07 0x1d0c3ba478783ba 0xab433247438aee 0x11ca3bac2bd09f2)) (q (w 0x102c2b447898ef6 0x89c197478b8afe 0x104c3bb478d866a 0xf6418283830766) (w 0x1d0e3c587430f1f 0x1e462bd840d0ad1 0xa2c32b47438e86 0x120c32680650532))) (q (q (w 0xbdc2478491099e 0x1d3a3c9c20704b2 0xda43b9814b039e 0x1e56206857b06f6) (w 0x1d0437c85170ad2 0x1e4c2be85770ada 0x1e2c1d387430af2 0x14d42c085710d92)) (q (w 0x85c15447438ad6 0x1dc4152479387be 0x1e541b482ad0f2f 0x15ec203858306f6) (w 0x102c2bf83db081a 0xc440f883ea8f2b 0x5f421284ad0976 0x195c1f881230202)))) (q (q (q (w 0x1244363864d072a 0xce417b873d0926 0x15f412c87750203 0x1be42bc85170f2a) (w 0x160c2bd83db0f1e 0x102c203840d0afe 0x14d42ba85770ada 0x8a411682348247)) (q (w 0xdec1b4879702fb 0x160409185688623 0xf6420e41238e86 0x12b61c1841c87d7) (w 0xf642a944bb87b2 0x15a61ec86508aa7 0xf6c17f82230549 0xba43a042c5858a))) (q (q (w 0x48e09185730e87 0xde23bac3d30959 0xde61ad83630476 0x1a6a3c7c0870f25) (w 0x8d2237c02b08de 0x93c12c857d068a 0x6840c081748f2b 0x21407c81758346)) (q (w 0x1e661a282028f2f 0xb0616482c10405 0x80a3cdc3410659 0x1912169c2db05a6) (w 0x1bc2322c28f0472 0x43c1ff479d8706 0xda41bd8347073a 0x1e8613882348f3f)))))) (q (q (q (q (q (w 0x194632882250ead 0x1be23d1c3d10839 0xbea3d2c5770ada 0x1b415547a7892a) (w 0x15ee202857a8f53 0x1eae09182c90ead 0x19423981f10055 0x1bc26784830ef6)) (q (w 0x81c17b875f091e 0x1e5427c86510af2 0x15c43d282db045a 0x14d42b583530f56) (w 0xab42b983d1074e 0x1be3c587410246 0x1e42239c2ed0581 0x11ac144406f80de))) (q (q (w 0x1e0c34081dc88d7 0x1e9a27cc1a50396 0xd9428b838f0166 0x15cc12c84f90832) (w 0xf041fb833707f6 0x1d043c583d100de 0xdd420c44f98246 0xfdc1a287a48a2f)) (q (w 0x1e2c1e8806f0782 0x13e42be81230e82 0x1d642b7406f8e86 0x89410e412380de) (w 0xb6c37c44f9848a 0x14de39c85368ca3 0x10723afc12b0239 0x1bc2b7877b8712)))) (q (q (q (w 0x5660ac84248f07 0xb723cac22b07ed 0x92216ec17d051e 0x1d1e127825f0e8e) (w 0x562260c4c105f1 0x1d1c17b415782ae 0x130e12784c282b3 0x48e2c181230af5)) (q (w 0x15b429b86450f29 0xf043d283850aee 0x1db229bc06f0ade 0x1bc2b7856d0ef6) (w 0x160409185370782 0x7f417945378f16 0x8ac122457b83f6 0x81436e81008b07))) (q (q (w 0xc04170876306a6 0x193432b83bd0766 0x15b424784910942 0x15f41d385350aea) (w 0x564037856f0af2 0x103c2be806f0ade 0x566053871a8203 0x1e0c08083850f21)) (q (w 0x1bc2b785370e82 0x160a080c78b0ae6 0x1bf4152440f844e 0x1b2409185770ada) (w 0x404156853707ce 0x4062b9806f0ade 0x1bc2b7837f0839 0x98437741018202))))) (q (q (q (q (w 0x5f60be87088247 0x91229ac64b0931 0x15b61bf853784ce 0xa722bac6ed07e1) (w 0x10c1258159040a 0x131c241867d05f2 0x135c37683f1097e 0x1bc2b7824f04be)) (q (w 0x1b242b883dd0836 0x15e42be833907b6 0x5661e8858107b2 0xbdc248864d0ae9) (w 0xf742be833902b2 0xf6c36483d90af2 0x14da0acc3d10b02 0x106c1b487570ee2))) (q (q (w 0x1bc2b781590f22 0x15cc3c581010e82 0x40624a82fc80df 0x1d4a0acc2150499) (w 0x85419944d781f2 0xf7c3b3433381f2 0xcb4116865e8a6f 0x11b623682fc8ae7)) (q (w 0x15d61c4820b0f35 0x97c35184950729 0x15e617382be8aef 0xfea037c74300dd) (w 0xa4c101457d8796 0x192e32283f68b07 0x2921e3c3c70831 0xa24190465780fa)))) (q (q (q (w 0x1b261eb83fe8cbf 0x1612109c2130551 0x6b42cd42a9880e 0x1bb600a871c8dbb) (w 0x1e1a377c30506c5 0x108a37ec2bd035a 0x34a38dc14d029e 0x1362069c14d029e)) (q (w 0xc29d414d84b6 0xfe01f81468e3b 0x512148c3050521 0x3f40a4474182ba) (w 0xf6414846538ca6 0x1d0e00f81488523 0x1b960a386e50291 0xf923a3c161028d))) (q (q (w 0x1c72170c2e10772 0x1140a343e58b22 0x54c19c85588e3b 0xfc432c83248ab3) (w 0x74151808c8cb3 0xa8e08680fc811b 0x193e3bb83050c9d 0x5323abc12d0741)) (q (w 0x5362b3867b0082 0x12e406384070625 0xe3a063c179089a 0x11ec1298241046e) (w 0x5e625084af094e 0x94e06c815d0d85 0xeec1d9818502e5 0x86e112821a830b)))))))) (q (q (q (q (q (q (q (w 0x682189c2ab054e 0x32c0a4438f81ea 0x7b438c444d819a 0x159e043870e8973) (w 0xcb419a810d01f5 0x73c05781de81f7 0x19ee02486f2821b 0xd6a361c3890d95)) (q (w 0x3ea365c3630ebe 0x8e414040fb8422 0x5b60b681908423 0x1bce22e844f0321) (w 0x86a3afc37b0d95 0x86e15582a70032 0x19e23b1c3c10765 0x2140674767810a))) (q (q (w 0x181a3b6c1a1033e 0x99c35a477781d2 0x1b0e02486c28f07 0x1b5a35ac2250d69) (w 0xe6a016c02d005e 0x1b5e1bf802f868a 0xe523b1c3d10ec5 0x1ddc2c7478b84ba)) (q (w 0x109e21384768eef 0xa641d6c3ad0641 0x1e4610384830942 0x1e5630e800308fd) (w 0x1e6e2d580030a7d 0x1ec3d2c0470149 0x51433081428f4f 0x199404a80a48cc3)))) (q (q (q (w 0x130626083ee812b 0xcba332c3050669 0x4bc1af47ab860a 0x1ebe05e86e88f5b) (w 0xf323d8c4a10645 0xe0412943cd8526 0x46c1b8835c84a7 0x97c2f447b3870e)) (q (w 0x2fc05247b584b6 0x1f41f180948f6f 0x1a9604486a4812b 0x19ba3dcc3e3054d) (w 0xda41ce466f87c6 0x11c08480fc8f77 0x10723dec1450286 0x10400347bf87b6))) (q (q (w 0xc341d947c1808e 0xdec1be830c8f87 0x1f1e1e084188f8b 0x76a170c3d905c1) (w 0x9e410147c98de6 0x6c0a3427384e6 0x43c1ce401b802a 0x1f3612c82fa8f97)) (q (w 0x121614c84850481 0x1f3e19f837d0739 0x1062364c1b50d91 0x9ec10147d186d2) (w 0x8b411285688fa7 0x1126224813c8fab 0x1f5e13680450491 0x1f662da82bb09f9))))) (q (q (q (q (w 0x1db23edc22b06a1 0xaec28347dd8196 0xadc30747df856a 0x14123efc7df0a22) (w 0x160a3f0c5f1057a 0x160e17f871f0456 0x17fa38fc3870839 0x177a3f0c7df0fc2)) (q (w 0x1d123f1c503056e 0x12ca3f2c2a5044e 0xeea168c1fb05a2 0xe2c1f544b387b6) (w 0x165c12c858a87d7 0x73c05986828fcf 0xc2e0f7830a8fd3 0x1332258c3150961))) (q (q (w 0x7bc26a44cd862a 0xc2618a830889ab 0x1dfa3adc3170eb5 0xf4c2ba477f86f6) (w 0x1da61be87688aeb 0x1aa23b3c0890ecd 0xe343eb46a987a2 0x31e1d580c68faf)) (q (w 0x1eba1d5c2670dad 0xdec3dd46d780f6 0x8261ed82088f5f 0xf3a3ddc3db0309) (w 0xe3432943cf8306 0x3ee1c480fa8ca7 0x9222c1c3170b05 0x39428f47eb86fe)))) (q (q (q (w 0x1e5e1f087968a3f 0x94a327c3830c9d 0xf7c07d425381c2 0x1bf605c86fc81f7) (w 0x19da0bac0f302e9 0x4ac08f46778716 0x1fbe25083248fdb 0xc920a1c7ed0285)) (q (w 0x1e0c38c47ed840e 0xcdc3f747838e16 0xc5c18c839c8fdf 0x17bc103862c873b) (w 0xcbc3c683508fe3 0x1fce044831286a3 0x1fd63b680f30195 0x17823fbc0850899))) (q (q (w 0x19a23fcc4e504ba 0xf841c747fb8082 0x189419c8632871f 0x187c00183028ffb) (w 0x19e43b386a68fff 0x8f40194767800a 0xf361e68516847b 0x145e18a800301a1)) (q (w 0xd32366c04b0d99 0x7b4122440f881e 0x1b3227cc4f91003 0x12c0ac46cd8836) (w 0x19c034802c82b3 0xeca016c09f013a 0xf6c39b406787b6 0x2760b0814480d3)))))) (q (q (q (q (q (w 0x27e1af879d06c1 0x1c221b0c01d0341 0xa9c15586a7044a 0x1e7619c83228e6f) (w 0x145a032c20700c9 0x13da401c1b1036a 0xc2654805810a 0xc06648078c2a)) (q (w 0x178c00185449013 0x1794074858a9017 0x1116222813c901b 0x203e1e883c107f1) (w 0x16ba37bc37b0ded 0x1292408c40b0812 0xc2a644a581d2 0x2c405684d09027))) (q (q (w 0x5c08f8144902b 0x5163028812802f 0x204e2cd80e90c55 0x205e113822d0595) (w 0x88e11182290595 0x171240cc15103bd 0xfb43358323077a 0x171632684510946)) (q (w 0xffa40dc15303bd 0xb6616c83fb0b06 0x160e18d831707ed 0xf3e0f781f9079d) (w 0x90a04ec0410139 0x2fc33a481d840e 0x1c4e06f87128ceb 0x51a40fc3850491)))) (q (q (q (w 0x6b43b740ed81da 0x1d4e07b87529043 0x4e409d800d01d5 0x3ae01a881e801b) (w 0x36211843d0019 0x4ee02580f3028d 0xbfa211c36b06bd 0xc341dd443d84da)) (q (w 0x20960ad878a9047 0x1692413c01b0cf1 0x9cc17f4829880e 0x20ae3b986f884e7) (w 0x17f2413c8270149 0x10342fc482d8816 0x17d41c0882a905f 0x2f4413482b8b7e))) (q (q (w 0x177c271838d009a 0x19f417d87cd04be 0x1bf40ee850508ca 0x1b7a413c5ff0d1e) (w 0x20ba418c41d0816 0x2cc4138831070e 0x13412448338be2 0x584271825b0bbe)) (q (w 0x17c43f4824f0702 0x20d60a585a50a46 0x138c2ef80410d71 0x20d42fd825f04b2) (w 0x148c2f887e9049e 0x1804174814b0b4a 0xca415144e39052 0xdd40a183a3002e))))) (q (q (q (q (w 0x20ac20e824f06d2 0x11941c0867d05f6 0x2cc41381dd0bf6 0x73c41486010be2) (w 0x1a3c27185a50a46 0x5e414860105d2 0x5e00b88310b49 0x20cc00b83810bf5)) (q (w 0x138c2d28523039e 0x5e414860105d2 0x9220a1c41307ed 0xa22108c6470422) (w 0x3c09f83270232 0x10e421980790016 0x5b40b4816b0e36 0x3e0748191032a))) (q (q (w 0x4662d284070c01 0x5b61d086c50e95 0x128409c86fd001d 0x3a422e8443089e) (w 0x3e2f985470be2 0x774151c0b30a45 0x113c0e3866a8653 0x1a3c194845d001e)) (q (w 0x163407485f10bfe 0xf0436f84b4801f 0x464007840b0bfa 0x10e62d280170ae2) (w 0x1ebc25ac3450df1 0x17d40a581530bf6 0x194428244e38b7e 0x1f240d281a70d3e)))) (q (q (q (w 0x17e42fe843909c6 0x3a4007840d0816 0x16342d285bf0bea 0x3e08c80170ae2) (w 0x1c6c005843300f1 0x4e409f819508b2 0x1184221844f0c9a 0xed41de832908ba)) (q (w 0x59c0b4816b038e 0x15c42c685470be6 0xc1436985f1002e 0x17f42fb840d0bf2) (w 0x3c2ff868f0816 0x113c2c6866b0b4a 0x1a3c2ff832908ba 0xf1410140178be2))) (q (q (w 0xdbc00b80e70f1a 0x17f43698383060a 0x17d4206840b0bf2 0x17dc08c85a50b7e) (w 0xc143b14017801e 0x102c2fc85fd00f3 0x3c2fb8017081a 0x148a007c1190b4a)) (q (w 0x16940078017839e 0x4fe1c286ca801f 0x5a61b4837b0741 0x5b20b5c3830ddd) (w 0xba4007416d851e 0xf5c3a8400f8232 0xf1609287ac8653 0xe841d183770f31))))))) (q (q (q (q (q (q (w 0x9d613a87d286ef 0x6c067437786ee 0x6e07a838f033e 0x62e0c581870831) (w 0x1692219c40b0dc1 0x10cc20e4439905e 0x10ce007818f0b4a 0x1f32271c06d0131)) (q (w 0x77c282c4650cfa 0x17ec2ef8153002e 0xe1c1bd83850ae2 0x17c42d2882f0b4a) (w 0xba42f882a30866 0x9e433a40178232 0x7940f4829e8233 0x10ce10386da8547))) (q (q (w 0x1ed4270825909d9 0x69c03986fa8a47 0xa3c11682de834f 0x13ea16fc3fb07f2) (w 0x20221fcc6eb0dba 0x6e41fd454781ca 0x60c30e45718796 0x179c20485ea8307)) (q (w 0x16fe0a987488b1b 0x177e2df84950f99 0x12563e684950e65 0x17ce29681d70c75) (w 0x17d63e6867f0955 0x2072222c4450649 0x682224c0e90892 0x4f40f080e7034a)))) (q (q (q (w 0x17fe19f83fe8bf7 0x19460f781ed0659 0x1a3e0ee84ab0be5 0x1ae631d84070b61) (w 0x134a362c40b0bd5 0xfea369c0b30176 0x1921e1c1b90786 0x1fb2032c4cf0906)) (q (w 0xad41f843fb81d2 0x81c19346dd8352 0xf940d487fe8dbf 0x1bee059852087cb) (w 0x140238dc1ef0ebd 0x4942a342838506 0x1e6c2068806824b 0x16cc20686308a03))) (q (q (w 0x10342f346319022 0x103431945e78b46 0x101c2d747338b6a 0x1d2e20285b68e93) (w 0x10342ca4751881a 0xc641ad478d8b0a 0x102c203863e8f33 0x16dc20185b28f5b)) (q (w 0x81c31347ad8f5a 0x140c15e85ec8f6b 0x6c60d8857c8f93 0x205427a80b709a5) (w 0x1bbc095876a816f 0x1d263a887488ddf 0x16c228fc51f0d51 0x18d2354c62f081a))))) (q (q (q (q (w 0x189231ac7510e92 0xc4a312c5ad081a 0xc4e0d082ab003e 0x13ba3a4c32b0775) (w 0xcb23b5c5eb04b6 0x894171432d862e 0x862171c2a70556 0xe5210cc01d0542)) (q (w 0x1f4e19c825f02aa 0x16922bbc1550aed 0x3341b147ed905a 0x20262018564900f) (w 0x205627e82b70b49 0x209e3ee80f90ed9 0x17b2414c0850dd1 0x8f2415c4f1006e))) (q (q (w 0x1f44024135826a 0x1bbe1c186ee847b 0x108a04ec3810139 0x7d41684423870a) (w 0x6e1c5801a85a3 0xdda1e6c0df0799 0xf8c189437781c2 0xb6054802c8627)) (q (w 0x2a618283d90765 0xb42402c3850499 0xf8400d42d183fe 0x5b61ce816c8037) (w 0xde21bbc16306ed 0x4ac2a3477f8efe 0x16b410385a28257 0x20be10288048a8f)))) (q (q (q (w 0x13bc418c40b09b5 0x20d620584fc9067 0x103427e48378a1e 0xf8441348398a16) (w 0x1f663ec85a4904f 0x16f241dc25d1039 0x11a40b742a38546 0x17e415d850a82df)) (q (w 0x13c4415883a88d3 0x206040819c8bf3 0x6762d282b50b4d 0x3d41c586c10035) (w 0x169638f86348037 0x1802360c387087d 0x92241dc611056a 0x5061c3835f0282))) (q (q (w 0xafe17382bf0e89 0x15243ff82b50289 0x1e6c2058794828b 0x1e5620585ac8e8b) (w 0x102c30646298c52 0xd4402479b8b4e 0x20f620585b08fff 0x102c2da483f8c6e)) (q (w 0x672421c63d1083 0x1e6c42182b5105a 0x21160ce85b4905b 0x1f64399840d08d1) (w 0x1f66206860888d3 0x6b42ac48478b4e 0x212e05d87c09093 0x1bfa426c0b909f9)))))) (q (q (q (q (q (w 0x12e422646ff8082 0x21460418678909f 0x168a080c1010729 0x106c0d046c58d8a) (w 0xad43dc801690a7 0x1c442a247b9855a 0x96411e800709ee 0x15642bb8101035a)) (q (w 0x1bc23881530672 0x1ee442884f6800f 0x1e00382b5057a 0x1c11ec0b30935) (w 0xe341264007891a 0x126e20585a2849b 0x102c26586c108fd 0xc0c003853f081a))) (q (q (w 0x34406783ba800f 0x94e1b6825289ef 0x9122a2c3810839 0x101c2a347118246) (w 0x1e0431845478fe2 0x1ee600386f10f5a 0x2146265840d0a7d 0x13da42ac4070bdd)) (q (w 0x214400383dd0e36 0x1ee442886c10f72 0xa0e143828289ef 0x201436582150de1) (w 0xe343724215870a 0x5d2025c0f30096 0x1e620bac08b07c6 0x1344274287862a)))) (q (q (q (w 0x7b415246e5871a 0x68c03e81c0854b 0x35406580cf0fba 0xc641cd40d781ae) (w 0x54c1784317862e 0xcb42b942f18956 0xe6e05784d0865b 0x1bfa268c0870dd1)) (q (w 0xaec281407f80fe 0x2ac05a84d28ae7 0xe6e1cd84f489a7 0x1ba618686c301a1) (w 0x1b0c06580d506a1 0x1502065c6c301a2 0x34440340d588ce 0x876400821c86a3))) (q (q (w 0x612170c2e1076d 0x12e4365471b83de 0xe6e269839a8f33 0x134e27e80ab0a35) (w 0x1ee62f080bb09c1 0x142a403c0bb09d5 0x21c067450b8172 0x201e4038608909f)) (q (w 0x2dc28380b509c9 0x2de2c18716816b 0x182238bc3391049 0xdec3b9450b8a16) (w 0x54c0ed485786d2 0xfe07b803e90b3 0x171242dc3010d95 0x3a42cb45c58352))))) (q (q (q (q (w 0xa4c05b485d8c4e 0x9e406082fe90bf 0x1bee37d85e084f3 0x218629680b30c15) (w 0xeca28fc5170a3d 0x7c1b0486383de 0xdb41e283a0803f 0xf1606084f286c3)) (q (w 0x1d02109c08b0425 0x3fc09c47418702 0x1cb61be872c90cb 0x1d523abc3750ead) (w 0x4bc39643c98792 0x2194006412f8ed2 0x119c22585fa801b 0xa5614a80968bf7))) (q (q (w 0x1cb627780af0a5d 0x1cb4432c6d708fd 0x143c055852e8e5b 0x187437c472d8e5a) (w 0x75c40d48678baa 0x175430e870890d3 0x18740fd86f88e13 0x894391486b8baa)) (q (w 0x21ac384886d8452 0x3d41f083348e13 0x4b4098805e866b 0x21ae001844c80bf) (w 0x1d06435811b0e81 0x50a437c3d107ed 0x160c37c83ab068a 0x1c461bf87108287)))) (q (q (q (w 0xee41db84cd05c1 0x17341bd865c85c3 0x1da418d8270899b 0xefc3cf830a84e3) (w 0xd1c35883d306fa 0x1d541e482708617 0x15bc34086ce84e3 0x13842f087b902ba)) (q (w 0xddc13887cf049e 0xf244058375025e 0xc2c19f837d0ca2 0x17fc0d287550796) (w 0x15d42a7415d87a6 0x1da428b800306e6 0xf2c0ae8123025e 0xdf4328830b0636))) (q (q (w 0x1d541e483d3067e 0x11fc20484ca8007 0xf443f580490247 0x1be2097c3690286) (w 0xdfc18b812f0756 0x1f1a097c37f1002 0x1a0a0a1c6b1072e 0xe740e580bb0296)) (q (w 0x576302869d09ce 0x9c61a387cb0801 0x1752185c0e50df1 0x1be418dc5a10816) (w 0x9bc135815d04ce 0x61c34f837f049e 0x9ac0ae82670616 0x1054138824f04de))))))))) (q (q (q (q (q (q (q (q (w 0x1be2138c37f082e 0x57420a83d110c6 0x9ac133837f049e 0x1bdc318430b84de) (w 0x9c4093830b0de2 0x1be4002812284e3 0xda432e86f88247 0x9c40a181230617)) (q (w 0x9bc135815d04ce 0xc097837f049e 0x4be25a83f68247 0x4ba0a1c3d70361) (w 0x4be25886f10782 0x4bc0aec7630d89 0xc09185e30b76 0xc343b1858c8007))) (q (q (w 0x12bc40687b08247 0xd941b883911006 0x1f8a097c3010bca 0xc8c17c880d036e) (w 0x128433e88170bc2 0x117423282e90df6 0x4bc3e381cb03b6 0x1bc418085e502a6)) (q (w 0x145a097c337034a 0x4ce3e3818b0266 0x7820d8c4d50226 0x12dc23382e90df6) (w 0x6940d883650722 0x200c3de41b1866e 0x4cc26a837106b2 0x15bc26a81b10296)))) (q (q (q (w 0xf0408980b7025e 0x12c4378869f0d62 0xc2f4812302ba 0x179c03c86c48247) (w 0xc41b341238246 0xe4c0bd81d501fe 0x12ac0ef813d00ae 0x112c21884af10d2)) (q (w 0x2bc23e84cf08ce 0x15e12f82fa8063 0xbf207fc11905dd 0xe3438e412f84b2) (w 0x117425f87308267 0xa2c1d4877c82bb 0x16720d8c4810532 0x16242c884070df2))) (q (q (w 0x13420d85850c8e 0x101c174859c84e3 0x57c076433f8b0a 0xaa42ce40ed8836) (w 0xd663d3853a8553 0x13ea1b3c40b0b09 0x29c1ac8519015a 0xf4434a858f0e5e)) (q (w 0x164c103833f07b6 0x9c42c5859907b2 0x5a21acc3670dc2 0x96426c859702c2) (w 0x16741ac824f04b6 0x9c42c5878d080e 0xd662c2833f0b1e 0xe8c0ae80e70fdd))))) (q (q (q (q (w 0x2f40b084fb028e 0x29426c8597014e 0x93c0a6825b04b2 0x166c2c781370836) (w 0xcfc1ed83d10d2a 0x16641ec8593040e 0xd9c37082710b16 0x12620a6c35900da)) (q (w 0xfe428c837381aa 0x1bfc05280a705fa 0xf4434a858f0082 0xcfc1b3859907b6) (w 0x5341ac806d0b0a 0xa143c4802a86ef 0x120c032829903e2 0xbf4247840d099e))) (q (q (w 0x2c428c4065840e 0x5341bb84d900ca 0x164c34a858506b2 0x1b841ed83d907a2) (w 0xcfc2c783670b32 0x14e42c382710b16 0x7c61f08690829b 0x4e2138c1a90b69)) (q (w 0x40c011428582a6 0x40e1ec87aa8047 0x1eb21acc81f0c61 0x1f34306437785d2) (w 0x206c23283770cfa 0x77c0e2843a8723 0x1be21c9c4670896 0xf7c256426784ce)))) (q (q (q (w 0xeae0138098872f 0x4460b481110469 0x19aa1dfc3850c8d 0x1a021e4c1a90d12) (w 0x96413b43df84b6 0x102619c84a487f3 0x95c128846b0641 0x105623c865b0486)) (q (w 0x77a0b6c64502d9 0x21a42f744318be6 0x18ea235c5e90a42 0x1fe4305448182a6) (w 0x10d404944d58a46 0x1386203862c8127 0x160c13944e78b5a 0x145e12e824284e7))) (q (q (w 0xa7200dc3e10035 0x148e15b852180e6 0xe3402684b90fed 0xa8615086b48a9f) (w 0x1c3a2b7c4671031 0x1bcc255408b8116 0x160e1c083a28aeb 0xbf22c6c2b505f1)) (q (w 0xd1c2c145f3856a 0x4ae18c812a868f 0xf740cf87490839 0x18c41ee88230c62) (w 0xc34195841c833f 0x4240e087790633 0x67c318863507ba 0x342047c08f07ce)))))) (q (q (q (q (q (w 0xf7404781a3010a 0x18c41ee83bb0c62 0xad43ec8844811f 0xeea084c3e7002e) (w 0x68c31883dd0632 0xf74047883900fa 0x19c4399408f8c62 0x18d431883dd011e)) (q (w 0x136c20684ea811f 0x7061748634833f 0x14aa18cc6d710a1 0x20e2195c51b081a) (w 0x2c40cf80ad0632 0xc66423832b015b 0x1b5c26543bb8382 0x84e1f182128b07))) (q (q (w 0xfa081c3830205 0xdec1b0403f8716 0x5b61ce816c86c3 0x1dfa1cec2a50fc9) (w 0x39443545ff86de 0x18b61bd874081cb 0x32a141c1e90505 0xf4433840cb8712)) (q (w 0x74150843c8ca3 0x30412480a50712 0x9b61368043048e 0x214c19882190d91) (w 0x3c41978389036a 0x13da078c34307ae 0xf6c15f41b587ce 0x2c605883de8433)))) (q (q (q (w 0x16a2150c2cd00d1 0x167a15fc613081a 0xcbe2e582cd881a 0xb8617081ef0771) (w 0xad417083bd0981 0x6a414b83bb0c62 0xb86047878d0e66 0x194417081c1108d)) (q (w 0x1302170c6350c62 0x9408a4331856a 0xc3410786f8804b 0x18d425982cb054a) (w 0xb8400783db0d42 0xcb208ac631011e 0x1302107c78f042e 0xb0c42388390356))) (q (q (w 0xef43c682ed05d2 0x4541db81ef055a 0x1a8431a83bb0966 0x23c170800f07b6) (w 0x1944399408f8c62 0x23e04786310c6a 0x169a08ac03709d9 0x2072152c611080e)) (q (w 0x169a161c207084e 0x6b42da432d909a 0x9c42c2434389fa 0x9de0d6827684e3) (w 0x140c2f687c91091 0xfe21dcc5e50bd2 0x75c2db43bb8356 0xa620ebc6bb0a36))))) (q (q (q (q (w 0x4ac1b143df840e 0x1ed42f4412b86b6 0xa74039883687cf 0x1662213c2ad05a6) (w 0x1d1221ec5850816 0x12ce07180dd01c2 0x964039884d0e5d 0xb3c169879b106e)) (q (w 0x17fc15685a10b62 0x12cc1ad8369087a 0x18c43d684b10836 0xf5c1ea800f040e) (w 0x4ba308c3d30c52 0x109c3cd8483091e 0x175431b872d059e 0x109e10386110816))) (q (q (w 0x1c2420585a10c89 0x106c3d6863109f2 0x13e625983d507a6 0xda427c84270d89) (w 0x18a421e800f06b6 0xf5c25883d50bfe 0x1eb4318841b07a6 0x219a213c2ad0966)) (q (w 0x109c3b044f98592 0x19439745ff8c62 0x2e43ba8629040e 0xb4c3cd883704b2) (w 0x1fb431b82ed059e 0x156c2d984f90bfe 0x1eb431885d50ba6 0xa0a27cc2ad0966)))) (q (q (q (w 0xec01c82370676 0x1d941ef87910b7e 0x1c7c314806f103a 0x109c15686310eea) (w 0x13e420585a90a7a 0x123c24184cf04b2 0x1eb201dc4930d8e 0xcb4097428385da)) (q (w 0x1fb415682f50076 0x168414182d30582 0x16c425984f90816 0xa0c167879b02fa) (w 0x168425987ad0c62 0x1ba01dc4f90816 0x21b434942838e3e 0xa3c384840b0b42))) (q (q (w 0x1eb4318803b0d8a 0x102c426403b8966 0x1b1441f84950e5a 0x1e6c11582270e46) (w 0xcdc37c87d106ca 0xfdc0c3818b05d2 0x12cc31885710afa 0x1eb41e5831b0076)) (q (w 0xb4e059851a8583 0x1b1219dc72d0816 0x8ac11384950e46 0xa6a1fbc631066e) (w 0x1fb42d98815075e 0x109c0e1876e884f 0x119c22b84830326 0x1cc3928499091e))))))) (q (q (q (q (q (q (w 0x10040d281b9106e 0x1f441b2883f07ee 0x12cc31886f90832 0x50c21e83cb0636) (w 0xcec1ea87ed0076 0x103a0dcc7ad0582 0xec3d686c50006 0xb041e9841b01b6)) (q (w 0xac11b85428007 0x127c220876502ae 0x12841908289093a 0xae12c8207099e) (w 0xac0abc48f0f99 0x18c41a9855b0c36 0x12841d6829e8057 0x26403681570906))) (q (q (w 0x8c40158561106e 0x12d441f834d04b2 0x100419b8003040e 0x6e40e5818d030e) (w 0x36c18d84b30676 0x50c21e83cb02ee 0xf4c314803b0f5a 0xe16083d50fda)) (q (w 0xe00183770f35 0xc6c25986f90f59 0xfcc336835c8057 0x27a04cc3710836) (w 0x1eb431883710cda 0x1d141b8809e8287 0x20ca0abc7ad0c62 0x5de01a803700b6)))) (q (q (q (w 0x39c074876d0879 0xe743f681770586 0xfd40ab81250252 0x96403780990286) (w 0x1c8c3a286c50f66 0x8c41a486f10c52 0xac1a0822b044e 0x18c419b83770f36)) (q (w 0xc6c01d84b30f5a 0x17d2015c83f0006 0x106c09540998166 0x26604c851a8253) (w 0x50e39686bf0721 0x1e6c0a1840b0131 0x69404cc7ad05d2 0xac41f803b07fe))) (q (q (w 0x50c25881288287 0x1d1408d806f0d8a 0x12b2094c6310006 0x4a409f86f10962) (w 0x18c400187450236 0xc3a28371013e 0x1ba001c6310f5a 0x1d6438f86c50132)) (q (w 0x102c26940998c62 0x20fa08dc72d013f 0x1afa04cc1a50132 0x1dbc0c9829b075e) (w 0x123c23384570906 0x1cc15b87250932 0x1e6c04c83d50fda 0x6ec41b811b05d2))))) (q (q (q (q (w 0xc364843d034a 0xe015803b0f5a 0x1eb4318841306b5 0xffc200841b0962) (w 0xe01d802b0006 0x6941ff84b10f01 0xbec24c846703c2 0x9d40a5879b0da6)) (q (w 0xbc3b987a1049e 0xda437c81fd068a 0xec18d800306f6 0xe31887ad0966) (w 0x52c0b687c50765 0x1c9424c846703c2 0x211c41c84390172 0x6940be82db0592))) (q (q (w 0x203c1e082e90d62 0x7ec0fa800307a2 0xa0a015c34503fe 0x18d2017c635006e) (w 0xf44015803b8ec2 0xf4401d402b8006 0x111c37c403b8006 0x46e1e088630133)) (q (w 0xc1e8802b0076 0xc1e8811a8057 0x164c03985088077 0x1d8a08dc3df0536) (w 0x4a600183d106ae 0xf44407881705bd 0x1ba0a1c2e90782 0x1dec1f585e70bea)))) (q (q (q (w 0x1d8c186800307a2 0xac3548143034a 0x211c19580ad0076 0xc3e3812905d2) (w 0xd041868762815b 0x4a405682db0d62 0x2b600187c70076 0x4a620b818b03b1)) (q (w 0xb4010803d09c9 0x664190833d0a9a 0x1c43b186510602 0x1784103829d00da) (w 0x182c03c886d0c0e 0x149430185c10a96 0x10dc33e82f9108e 0x117c23284830942))) (q (q (w 0x894156800308ba 0xb2400b822f05aa 0x2d2010c1a503ba 0x141a016c0a700be) (w 0x6f401680210f0e 0xb54117812901b2 0xac15682db0452 0x62c0d281cb0076)) (q (w 0x1052010c0ad082e 0x173c31383e7006a 0x135412c805b0c2e 0xb61a987230246) (w 0x1c600183d10f85 0xbe417d82af0059 0xb439f8606805b 0x118c23284a10cfa)))))) (q (q (q (q (q (w 0xcdc1d381dd08ba 0xc0400b82e90d62 0x1c8c09180030ec6 0x149405784e4805b) (w 0x29c02f80798da6 0xba440b8071005a 0xd040d281cb0056 0x1ac411882270456)) (q (w 0x1c9c28f8131025a 0x62c1e883c10042 0xc01d81ff082e 0x8b434f4021815a) (w 0xc01d8021101e 0x144c20384fc8043 0x7ec17a82f2805b 0x61201dc02103fa))) (q (q (w 0x1d7202fc00307a2 0x17e0f9805f02f2 0x11bc12e827909b5 0xc84253817908f6) (w 0x168c02f849d0512 0xc1d385a90b62 0xf12038c21f0ea2 0x5e423d846f04ba)) (q (w 0x12741448321094e 0x188431d85ef00be 0xa741598071080e 0x1d4400183a70546) (w 0x5c1548073043e 0x1bc1c3837880bf 0xc84192830101d2 0xaa402f84870cb6)))) (q (q (q (w 0x17e01086350056 0xf4419280e70ed9 0x136a038c1f50006 0x1e2c056c4f3080e) (w 0x11ac06087050862 0x12a42508467095e 0x151c273833700e2 0x205c00b82270e46)) (q (w 0x8b417f80a70682 0x18d4360806f0456 0xa9417f805f0006 0xcdc015802d0076) (w 0x1c8c2a384e7045a 0x5c11386350456 0x840018341102e 0x7ec33a82f28077))) (q (q (w 0x101c2d4405f83fa 0x17c01d40718c42 0xb2a01dc0210456 0x15a42a380170592) (w 0x17e31a8003040a 0x15ea091c8550b45 0xb3c1ff41298042 0x7ec0ff803b0252)) (q (w 0xee00183d103ea 0x1d6c06d876d02e5 0xa4c1fe83b7069a 0xc5418283d10406) (w 0x36e1c2837903de 0x8e41af87390199 0xde40f780db0476 0x1ce41a840db870a))))) (q (q (q (q (w 0xc5406d86450253 0xc1c2837903de 0x8401d86350056 0x4c6147885e81b7) (w 0xe1c03784810fd1 0x14cc35c82590c6a 0x1e8c0014143880e 0x48c152802b0286)) (q (w 0x1ba0a1c02101b6 0xc1e8871f10d2 0x119c28d85b70c6a 0xa9435c87cd0932) (w 0x50c28d80b30246 0x8401582a501b6 0x177420385a081b7 0xa4c05480b68287))) (q (q (w 0xc1e882f3051e 0x50c343802b0c6a 0x4a2054c0210c46 0xdcc3e640b7870a) (w 0x2dc09180b3034a 0xa9406d80a90472 0x1ae431a86870a66 0x101c31181430056)) (q (w 0x842bd80a98042 0xac3278002816f 0x8405481fb0c6a 0x1cdc05082c48253) (w 0xbc12e8449002e 0x1c7c279806f02aa 0x18d400183d104f2 0x101c311802b0d72)))) (q (q (q (w 0x2dc16a812303f6 0x8409484e70152 0x151c16580168143 0xbc28b4157840a) (w 0x117413c84cf09e6 0xb403780ab0d1e 0x28415481b70d82 0xb54299812902ae)) (q (w 0xc1e88123016e 0xac01086b90c6a 0x2a401d81a5080e 0xc1e887588143) (w 0x28601086350142 0x16dc09184970f99 0xe1402483508153 0x50c35c86350152))) (q (q (w 0x98c1828130816f 0x207c108864706f2 0xac00183d1070a 0x2842d581430c6a) (w 0x146c05b80a90042 0xa94050802b0d72 0xb4c06d81a50042 0x2a601082a50142)) (q (w 0x145c3c5833700bd 0xc423186c70246 0x14f403887510e56 0x1bc0aa851b0b6e) (w 0xc1e886350e3e 0x9e426d812304ba 0x136c3ac8123005e 0x18d400183d104f2)))))))) (q (q (q (q (q (q (q (w 0xb9c167802b0d72 0x2a4343803b034a 0x2842d580210286 0x9cc05784da8057) (w 0xb3c28d802b014e 0x16ac05482e705ca 0xf4401081430142 0x9642d840038006)) (q (w 0xae0af83468043 0xbe28d84070a65 0xc6097869707bd 0xab415a8069002d) (w 0x207423a83948077 0x554224405f8672 0x1bd43194071806e 0x62404b40a18b2a))) (q (q (w 0xaec0ae40978136 0x13c407f860e8137 0x2ac05780b30a22 0x13c2054c61f0bb2) (w 0x141a05bc60f0176 0x149206dc4f50166 0xbb40be40ff8156 0x2743d380cc8253)) (q (w 0x5a40888164813b 0xe0c1ec86648223 0x5561ed86ec8263 0xd8a08cc1190d0d) (w 0x1f5410141578836 0x8e413f415d8522 0xe24199415f8446 0x5a6053867a82cb)))) (q (q (q (w 0x5b61c483e109ad 0x5ce39c870d10a5 0xa6200ec247003a 0x540b94177856a) (w 0x17cc303401d803a 0x141a0b9c5f70c56 0xf840b2417d9092 0x5600a86e28313)) (q (w 0x18c209dc38d0275 0x7a0ccc37f087e 0x119c40281dd034a 0xbec0eb84990092) (w 0x99c15287ad07ba 0x1ce41278169050e 0x6641bf80050a2a 0xab41098468803f))) (q (q (w 0x14089876c8333 0x5c428080ef07ba 0x662089c631011e 0x5a42ac41998006) (w 0x20e40d681990373 0x7c35480030e66 0x6640d980248333 0x1bc08981890c4a)) (q (w 0x5c428080ef0276 0x1db2012c631011e 0x14040778025021e 0x23c0b883dd000a) (w 0x209c31240258c62 0xc00287130332 0x3be025806f004a 0x5940b687db0dd1))))) (q (q (q (q (w 0x9406c800307ba 0x1cd2089c01f0c62 0x8ca0b2c24f02d2 0x1437c820d004e) (w 0xd2c07780e10c6a 0x7c01280d90226 0xab40dc40278006 0x59401340ef834a)) (q (w 0x1bc0a981a501de 0x44c31283390096 0x7c35480030e66 0x211c0848100804f) (w 0x54c31a824f04ca 0x14109801d0d52 0x189419c804b00de 0x1aa400187330226))) (q (q (w 0x3840b48027003e 0x9c00e40ef804a 0x9940808846803b 0x3bc156801d049e) (w 0x44c312833902d2 0x384025806f02a6 0x18d439986a9004a 0x7600f8003000a)) (q (w 0x1be200fc1530201 0x1241df4025800a 0x1eb2012c01d004a 0x740128385087e) (w 0x7600e8385050e 0x12640ad868d00dd 0xbdc41986b701ce 0x93c131822b0e52)))) (q (q (q (w 0x20b43888723107e 0xd429b83e10416 0x1e6c1df886d036a 0xe1417583770df2) (w 0x1eb425988430636 0x96001801d0c62 0x104c2e683850cb9 0x14fc1e78863081a)) (q (w 0x7401283dd019a 0xe141b140258006 0x34429f840d0996 0x3f200ec01d004a) (w 0x4e009810b036a 0x96255867f025d 0x472013c15b09d5 0xdac1b083a10282))) (q (q (w 0x3be130837f0846 0x1e2a07ec38b0669 0x5bc063410188ea 0x42e1688686818f) (w 0x12aa089c66308fd 0x6b405c857f0f0a 0x1f4431f4141857a 0x1bf41de81cb0822)) (q (w 0x50431b86310982 0x143c05c81ad057a 0x504001863c8283 0x5961bb860c8283) (w 0x1d5c1e641418282 0x21940a041118222 0x544058810c82d3 0xddc30685eb0b66)))))) (q (q (q (q (q (w 0x14bc2bf816909de 0x1afc340881a8163 0x187405882670c6e 0xddc396860d0baa) (w 0x2c62bf863f049e 0x5a424c856f09dd 0x1cb4306857f05f6 0x16ca0b6c24f06ee)) (q (w 0x2c40b6816f83a2 0x44c051881e8163 0x19f431882fb0ed6 0x13bc0a881df08ca) (w 0x504396857f02d2 0xddc306816f0162 0x1be41a281108147 0x18da088c37b046a))) (q (q (w 0x19f4318811100ae 0x13bc0a881df08ca 0x15fc2ea861d02d2 0x2c41bb872d0c1a) (w 0x28e35f80a30c7e 0x28a058c3810e8d 0x6ac0ca4111809a 0x50615d85208227)) (q (w 0x18740b4c8570615 0x5b631880a30702 0x1fa412787230ed5 0x1be4306852f0ee2) (w 0x5b40a5816105d2 0x18741c0863106d2 0x101c31f80a30baa 0x17ac088835882df)))) (q (q (q (w 0x14bc3f4824f04b2 0x101c31f82e90c1a 0x4460a5816f0c6e 0x6d20b7c18103e1) (w 0x6e00d81a101e6 0x60607980f50369 0x62605186cd08fd 0x166437080830035)) (q (w 0x20840d281a90a1e 0xa5c39680a30a82 0x28c38f86308037 0x6c28285eb0312) (w 0x1afc001852f0c7a 0x1eb200dc72d0b66 0x6e00d863702da 0x16640c0808108fd))) (q (q (w 0x150441081a90a1e 0x1632040c72d0146 0x45c33040838e5a 0x10b404081670392) (w 0x1754041849908ce 0x1afc0518631070e 0xc31e852f0b66 0x119433e80828103)) (q (w 0x1cb404081a503ba 0x17f4001863d0d7e 0xe1c368401b8036 0x16cc088801a8103) (w 0x40428b401b82ca 0x19e033801a8107 0x6a051c7bf0035 0x1d8c00d41018262))))) (q (q (q (q (w 0x45e23e82428223 0x4c6103825b0e5d 0x6a0b2c4bb0035 0x974038416d8762) (w 0x6061e883c280e3 0x17a20c4c7fd0c5d 0xef43e84115822a 0x6861ee801a8333)) (q (w 0x6a0d9c3db0035 0x5c400d41b987a2 0x6ee1da801a82e3 0x6a0dec3050035) (w 0xf6400d41c98782 0x7661d386f083a3 0x6a0efc3a70f2d 0x82400d41f58aa6))) (q (q (w 0x80e3dd801a83fb 0x6a034c0690035 0xe9c1e6420987d6 0x8363e3801a8417) (w 0x6a108c3cf0035 0x61400d4213887e 0x87e194801a830b 0x6a0b5c16b0035)) (q (w 0x1b0400d42238dde 0x89e1d387ac844b 0x1e6a10cc2190035 0xe9c10a4229874e) (w 0x5d61d38174842b 0x6a115c3a71059 0x1c6c00d422f8b8a 0x8de431801a8467)))) (q (q (q (w 0x6a11cc3a706ed 0xa8400d41038206 0xee01d801a8477 0xc6a121c3a70965) (w 0x57400d4247874e 0x986390801a82bb 0x6a0afc15f0035 0x21bc00d415582aa)) (q (w 0x9961e3801a84c7 0x5a200dc1810035 0x1a9429d416986f6 0x6660e581988303) (w 0x462139c2590d59 0x136405584fb0b12 0x1464059858f015e 0x61c0df41198b22))) (q (q (w 0x169c1388330830f 0x5b420e427f8b6a 0x1f143b9812d0832 0xa1e07086f906ea) (w 0x1ccc42381a90661 0x1e437b8419077a 0x37c0b18125025a 0xba41ba80e101b2)) (q (w 0x96c0a8844882c7 0xa462f684f11056 0x59c03584e3032d 0x122429182e10a22) (w 0xfec25484a708ae 0xe9419b822d0462 0x63c0df829104f6 0x18ac40985ed040e))))))) (q (q (q (q (q (q (w 0x36406f860f0b02 0xdfc42b818f001e 0xdd43b9837d0702 0x90412783a480d7) (w 0x10cc1928355066e 0x64422984790cb6 0x181c10382e102ce 0x1a6430485e10eee)) (q (w 0x93c17b40d9831e 0x115419b867d074a 0x59c0d4866b0cb2 0x3a415a885705c2) (w 0xdd43b9838100de 0x189410380e10df2 0x1ac03780d90bce 0x215c1bf838106fa))) (q (q (w 0x63c00781630ee6 0x1be4174837505d6 0xa1c101828701c2 0x10342d0406b831e) (w 0x1ae1ba806b099a 0x1be41a2864b0749 0x7241068237025a 0xdd4070806b0372)) (q (w 0x7643c0881080d7 0xef41f640d980d6 0xd7c408806a81bf 0x82c09380d906fa) (w 0x1ae1ba806b0006 0x169a054c0a90a61 0xbea06cc51b0166 0x2e407f4127891e)))) (q (q (q (w 0x2cc29440ff81b6 0x1be4154412d8c0e 0x6020b1c5890b22 0x58c0fd8737010e) (w 0x15320b1c5910366 0x7720c0c0471096 0xe2c3a941978352 0x7ee40481b8837f)) (q (w 0xc54202812b0c29 0x38406e85650836 0x1632105c2e901c6 0x8c60cb822d8cfe) (w 0x374070844703f5 0x6cc10e41fb81c6 0x9642f181ff0486 0x106c12783170c32))) (q (q (w 0x8c20ffc20b0c0a 0xf9432a82378822 0x6842a481450b22 0x159410586050366) (w 0x3740fd861f088e 0x111c40480e101c6 0x37607080e301ba 0x37412181d103fd)) (q (w 0x1814059852681bb 0x60a06ec0dd0416 0xfc206ec0dd0486 0x20ec32040e18d16) (w 0x51606e82ee81c7 0x1cda0c1c0dd08e5 0x37410c41fb81ba 0x82e06e868683ff))))) (q (q (q (q (w 0x18b210cc0dd069d 0x37413a424381ba 0x39606e80e484eb 0x99a092c0dd0249) (w 0x3740ae426781ba 0x42e06e810a82bb 0x5a2094c0dd0251 0x3742bc416981ba)) (q (w 0x44e039811281bb 0x78413dc14b02d1 0xdf41ad42878352 0xa4616685cb037a) (w 0xa441b6811d02d5 0xb342e581d10a8a 0x42e05f810a82d7 0x5ae2cf840b02d5))) (q (q (w 0x54137826b0169 0x29c052845b0cc6 0x1cbc2e0426f809a 0x13fc127826b0576) (w 0x116c0368663002a 0x9bc02681e5014a 0xe8c0a581e0802b 0xbf41f8824f066e)) (q (w 0x120c233848f097e 0x79415a82990916 0x120c04d429183d2 0x2fc13584ff0282) (w 0x9bc00a82910b82 0x79420e81b90bae 0x176a00ac5bd06f6 0x8d404dc59f080e)))) (q (q (q (w 0x904190824f066e 0x6e624384790cb6 0x7ac0f381e50546 0x6e2135c16b0b8e) (w 0x6e60f581e703ca 0x175c00d802b0485 0x78c3db85c1056a 0x11c22d401b855a)) (q (w 0x7a40dc82990036 0x1ebc04d401b83ca 0x784057851c8057 0xac0a5816109ba) (w 0x119c2518321066e 0x93c120847d08ee 0x1b403984ff0036 0x16f400a85b904d6))) (q (q (w 0x171c0f581e703ca 0xc2eb401582d6 0x540d985448037 0xae205859e802b) (w 0xcdc06f4015802a 0x176c13d81388137 0x6442cf8407038e 0xc9c254844b08ae)) (q (w 0x15ac07481e503d6 0x560b585c7002a 0xc00a81a90bad 0x79436d4015865e) (w 0xba42e040df83d6 0x101c32185db0273 0x171c06f84a708f6 0x79c0f28203037a)))))) (q (q (q (q (q (w 0x542e7856b031e 0x102c16685cb0b3e 0xad409c416b8b3e 0x16f40f481e50532) (w 0x4e632181388323 0x176c0c8848708f2 0x5ac00184070bae 0x542e781e703ca)) (q (w 0x6f409f416b8b3e 0x37c2e585c70373 0x16e42b582cd0056 0x906243865b02d6) (w 0x101c121c2e90bb5 0x7940bb426b8b3e 0x83c07d417783d2 0x3ee1c281d1037a))) (q (q (w 0x10c107c3bf0131 0x101c3e985db09ba 0x171c06f84a1095e 0x175c0bb85bd01f6) (w 0xac12085cb0006 0x15ac0c781e3059a 0x16e42cf80150b9e 0x37e13585c102d6)) (q (w 0x3ee04c886d03f9 0x5ae0d9856708b5 0x176c3a686af0321 0x79400184070bae) (w 0x167c00a85cf03d6 0x5ae015816b0b8e 0x1d34253847b0271 0xc20385d70bb6)))) (q (q (q (w 0x7ac0f381e50b3e 0x16e400a85cf0b8e 0x133c093416b82d6 0x147432182590166) (w 0x79c0f282e90b82 0x79c0f28138824f 0x16e40df845a8273 0x64424384790272)) (q (w 0x101c2eb85db0406 0x63c0de859f0006 0x74406f80150b9e 0x560b5802b065e) (w 0x37e0de83830d95 0x90a09cc209065e 0x161c11285cb080a 0x20a422d416b802a))) (q (q (w 0x16e412e84dd0182 0x1284257801d072a 0x7ac0f2874d0672 0x542c381530b8e) (w 0x4e40b5801b0ad6 0x4e43b085ce8273 0xcbc00a85870342 0x121415a801a8273)) (q (w 0x7a40f381e504b2 0x16e43ac832e8037 0x542c381a10036 0x6e2de81390b82) (w 0x6f4078821f0255 0x6c2e740f18706 0x5407885868037 0x161c0d087f281e3))))) (q (q (q (q (w 0x2e4139412b802a 0x1a411d82ad09fe 0x4e42e081e703ca 0x6a034c5cf0036) (w 0x1a6034823f0256 0x172c20281270bb5 0x1a62e7806901e2 0x1d342e3866f08b5)) (q (w 0x11dc25180690bae 0x7ac0f381e50c86 0x4e42e080150b0e 0x1a92034c01b0b9e) (w 0x6c03485b90116 0x6e00a85870342 0x161c0d08761065d 0x56015801b002a))) (q (q (w 0xce401883a908d9 0x9d41d0401b84b2 0xc604386848057 0x1e04094879303b1) (w 0x1a612382271022 0x102c11480d90be9 0x136c36b80c10686 0x1a424d883d006e)) (q (w 0xc408806f042a 0xd4052840b0a7e 0x1e541dd883480d3 0x51c26d80f700fe) (w 0x9c40f0814b02b6 0x14140ba8367070e 0x126c00188410816 0x169a03fc8110102)))) (q (q (q (w 0x89c205807f05d2 0x19ca03fc0a5014e 0x1fc2d887610612 0x204429f8069070e) (w 0x1a601a82270816 0x21c03fc40b0a7d 0xa3c171406980d2 0x14d402b408b854e)) (q (w 0x26c0dd40578176 0x39c04781bd0206 0x19340c9819502ce 0x85c067409b88a2) (w 0x6cc353808f0556 0x9841b7815c81e3 0xe0c0de81b30d4e 0x6cc2e440f781e2))) (q (q (w 0x6cc35380cc824f 0x6f41c1812706c6 0x4a617485b6824f 0xfc2041c3390105) (w 0x1b7c2a8412b8672 0xd9a09cc0c30192 0x1c5404c415d8daa 0xf8c2e886b902d7)) (q (w 0x3a408941778112 0x6ee00a84de8323 0x7ca000c0150001 0x5434d41bf802a) (w 0x79600a841e83c7 0x14b200ac01500c9 0x74404d4065815e 0x2be383820a8137)))))))))) (q (w 0x78a098c0150261 0xc07141e383ca 0x16dc205813105ea 0x4c6300825b0ac6) (w 0x8920f2c56d0439 0x1e78472 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1841990940500246534),(1,249),(3,9150666050926625734753),(6,411078048925822023393198867443441444667426),(7,14362787926),(9,1035919732711039073),(10,155185875094005305429377127042839549837335),(11,1753174),(13,2454456322406842629050850762940448),(14,1695927),(15,34155991763778153507840032),(16,1080917242319331386),(17,9740205157030922625030),(18,34155733468823775514845216),(19,1053921485226065969),(21,72846562344926566835159185),(22,16912678936),(23,2064412),(24,138552894742652),(29,608052477799702617),(31,1040428282691068039),(37,1053956124540526727),(43,508960087965302801),(47,299615645461887276137289482254),(50,131948911796241),(51,134155586953330),(52,14429347855),(53,139104395567159),(55,1425454),(56,34155954825249060334985233),(60,15033565217),(63,1097843),(64,1058464123825021063),(65,299615645461851241840631750670),(69,9150693069228002705558),(70,1112498521582534807),(71,1917106),(73,130869466852459754039705608),(74,968375636992401550),(75,7969808679346279465096),(76,16980181186),(77,127247965455200005283831830),(78,8892204438073719857297),(79,10201489441),(80,96723216208173269390852128),(81,15973671026),(84,139104864895009),(86,16912613392),(87,9076811512392650866838),(88,1085463728604979342),(90,123155504037921),(91,1117015862554853409),(99,4317051569790614134802),(101,74962477695182192053444802),(102,13020520582),(103,13020586118),(104,1859718),(105,14905419600110645796898),(106,1950091078002802717),(107,1117027960538718342),(108,15032860705),(109,123155503128600),(110,123709622509762),(111,129208119836786),(112,1544801199621603384),(113,9298276029016866521177),(114,8781460923237484789902),(117,129206576603151),(118,9113777036141324779655),(119,132506923425997),(120,1053969320827338866),(123,1139537713747378290),(125,9335110965420858294386),(126,1040455772025577647),(127,15033630753),(128,1058472919313989746),(129,1058473471284396146),(130,123616539322239865447612450),(131,74659655683228608790454414),(132,1053965472469295193),(133,132506252230809),(134,1441184319573041169),(136,139104932872306),(137,11437526309087280939033),(138,8855364976076176875535),(139,1945599024791339022),(140,12214255649),(141,846820506821127387566534443087),(142,11678351531),(143,15704883371),(144,15704899755),(145,16913121358),(146,98967926169768),(147,1058472920454709362),(148,15100510266),(149,13872496541113814548536),(150,126458870415393),(151,12987016787981637378080),(152,623986461906437495583209160721),(153,932341891634348177),(154,1941645),(156,1612415116274950179),(157,932345739992227975),(159,129207784562862),(160,12618117929805699014681),(161,2064579),(162,139103322046658),(166,135801901277238),(170,118207097659506),(171,135805458464938),(172,1071983718800154759),(174,132506654236726),(175,8265109733854554488946),(177,118209714733110),(178,15772475506),(180,139104396075184),(181,1139545960084947094),(182,135806129561714),(183,8523229028602338467990),(184,100617462112370),(185,871584749544235018415329902624),(186,968374536943755379),(187,131955825238128),(188,13245271208861257801798),(190,4543636121564092401994488598618144),(192,123157047533601),(193,1139547609486778562),(194,135255098310770),(195,1116996623853338792),(196,9150666053128802877545),(197,139104060121269),(200,93696215596118192817561625),(203,1441218405239021600),(204,1139543212647424061),(206,1008923972396064826),(207,15704653840),(208,16577388658),(211,3210003715043029680153),(216,15054083459546891345990),(217,16577650802),(218,1035928528602734689),(220,1058472919918035058),(221,14942407690241203429452),(222,129208120270962),(223,1824012830304206920),(224,1917153),(228,139104933027954),(232,16577781874),(235,2064445),(236,15436898419),(239,127005875036275),(241,247613398103517339262421909510),(242,72846562317906069522342086),(243,129207717257391),(248,1040432131183337622),(250,16175128690),(253,135254360293526),(255,69521536631061529849512050),(256,9150598488137598763160),(257,124259243835506),(260,15503581298),(261,15101132994),(262,1139547610761625714),(263,1139539912234123406),(264,1135043462049587314),(265,15973408882),(268,74962293209729256948105416),(269,9076834030390720249999),(273,129208119828594),(274,129204898619506),(275,2064499),(276,15033327712),(277,1117015867252432985),(278,1445722007349682208),(279,1042419866480822024536056061990),(280,4464548962834349219872),(281,135253017935986),(282,1139543212648366288),(283,37783396501997487976276000),(284,1843315),(286,8993382433),(291,1597555),(294,113812742463630),(297,9150670557278186627245),(304,118761685434482),(305,1121530463204868210),(306,1139540460714762354),(307,1139543210903331010),(310,15101190289),(312,136351656132665),(314,1085484072456175761),(315,36574175471427284195606553),(316,123709555286161),(319,74961665777170940405694496),(321,16510705710),(322,1360149213027319846),(323,96723400707168341942788128),(324,194621209395299),(330,7969804175746652094600),(338,16913268832),(340,16912924726),(351,1917029),(364,75264709082511512360452249),(366,76473708761182573084483798),(376,4169216388078565064718),(385,16644096120),(387,436897546393485344),(390,15705358563),(392,9335160519312289751241),(393,8486470661088325591190),(396,15705309217),(405,1916956),(406,123155503333409),(408,4464634536726639345696),(415,15100985398),(417,136349642866745),(424,130857655877766),(435,12214755382),(439,1139541563380875469),(444,1135039063466533090),(455,1040432681274695830),(457,130870020268305410135810080),(459,15772475607),(461,10201727009),(462,9076847549436611190990),(469,65289410679054060817121415),(476,5030631862445306618670890688569376),(477,299615645461932311582196629529),(479,129206509445262),(484,4464359791308229099552),(499,8855473096552094556231),(500,111225640025567413313937456),(508,299615645461932311582263738393),(509,108202698242195238399959087),(516,299615645461810701747874029590),(528,8781686124661678653574),(530,15089887040847405711394),(532,3023169),(533,2810167),(535,3318025),(537,108202661326189092844003375),(538,3547417),(541,11142297321521979711530),(545,3383599),(546,31435871654537908059422734),(549,3547439),(550,1071963375687286918),(551,3383607),(555,3547447),(556,13872496542762679066649),(563,3547457),(568,15436136550),(577,3383639),(582,16107225200),(589,13825368142),(592,3383655),(594,31435871654542306642878486),(597,1441214006924009504),(604,13893132463),(606,131948912025659),(608,4464634536726706454560),(609,127008023109713),(615,3383631),(616,118208238592135),(617,10201022497),(618,1080987069696835665),(624,138553900974139),(627,16913317990),(635,1117019163707097185),(642,1445717609303105568),(645,1053965468308422689),(667,127008090284239),(671,1097786),(672,1441184320109936669),(674,16510754991),(675,1135033563759697991),(678,15033483360),(679,113811735830679),(682,1445722007819452472),(684,36574175471422334782791712),(686,596759038729620380977033838624),(697,7600743172038122463310),(698,34154220687175000105730080),(699,34155991763778151293124625),(705,128653129293930),(710,1585333595798167584),(722,16913449135),(751,4169450602749730611232),(755,15705161806),(761,12987052816778589241376),(764,55500299371676765250809424672625123375),(765,1072130429711229515070120919054),(786,15705358438),(794,2064618),(804,9150621011627119288416),(806,3449209),(809,69520872399639044158505094),(810,36574286124865180886564896),(811,100616052613262),(812,36573843430029008950460454),(814,130857723322563),(815,108211921663782136115421254),(819,124523824041332732282142752),(820,123705125642382),(821,1396182408629731366),(825,1139543212849717474),(827,15503909039),(828,14362394710),(830,3514721),(831,2892097),(842,9150593984536427307062),(849,12987016787981636993041),(850,14429905030),(852,16108044400),(853,2213825487468333629454),(857,1548437),(860,16913399920),(862,15435874365),(865,127007553347719),(867,3481969),(869,130857656139950),(870,1112502919226581127),(873,9664471073),(874,16175128759),(875,10268844167),(876,78620316352528),(877,13208332681418425950255),(878,13872496536165609562167),(882,13892968582),(883,1112517762566373518),(885,136349642858551),(893,123159127375905),(894,66526963531801),(895,96217536315537),(896,13892706350),(897,87970997190702),(898,131951059410991),(901,13960339631),(906,135254360268950),(907,13577348635934461648913),(908,13893157039),(914,1585320400987095065),(919,29319698144468883111936022),(921,16644915320),(922,4169432579003828797472),(925,1108016364646948999),(926,4169450606599229603920),(929,8781546491630270398599),(933,16912310330),(934,13208413754460270772294),(935,436897546393485341),(940,16510705871),(943,132506923581614),(944,16510755051),(947,135253017944150),(952,1085498367919333575),(954,16712032487),(955,8486511180284925698087),(960,139104396075234),(961,8892366589103936233606),(966,15704965174),(970,15435980902),(972,1071985919098740931),(974,13208413754460270772262),(978,96218006077575),(979,96218006102151),(980,135254360244247),(988,1008919575892967457),(992,11745222672),(998,1585329197751590944),(1000,1139544862318485692),(1003,123708951093393),(1006,1107992173310566534),(1007,1117015863091470423),(1008,1117015867252736089),(1011,8855364996965891448886),(1016,9298194954321929101383),(1018,1107992173310566575),(1019,8781523978030515675278),(1021,123706803404945),(1022,9150639029324163661929),(1023,129206509420559),(1027,1053965467771551777),(1032,1917043),(1033,9150620988537844391975),(1037,1441214007192444960),(1038,12322888959833724805134),(1039,129206576603278),(1040,1441218407722090521),(1042,1657386792259280913),(1043,127006613635255),(1044,100616052547719),(1045,9150512881256066572303),(1047,129206508961863),(1048,9664618512),(1050,10201489432),(1052,15704719384),(1054,16107069552),(1056,16643981427),(1058,1117015867252219962),(1059,15705309280),(1063,118210520572055),(1064,1917062),(1066,138552290164795),(1067,1139543212648112304),(1068,1441214007192518703),(1069,130857655713891),(1070,8855473083357954695207),(1072,131956428636193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400370,get4 s2400370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x8a0f4c1a10eb1 0x140a011c22100a6 0x612029c5ed0356 0x7441194185837a) (w 0x91c06641bd819a 0x484111811c83d7 0x3440f581bd01fa 0x214207ec0cd03da)) (q (w 0xba42e1411d870e 0x101c2ee8111000e 0x91c29f80d10466 0x106c08e81210ebe) (w 0x44607e80cd01a2 0x34408886cb0241 0x33425c85ba823b 0xad439e411d823a))) (q (q (w 0x19c12c83390cf2 0x17641b28413091a 0x2144001865d0ce6 0x7e417980d1048e) (w 0x444238811d03ee 0x19e17a80cd01fa 0x170c07ec2e90285 0x502033c0cd00ce)) (q (w 0xe3a066c50d07ce 0xb1c14a411182de 0x5be01e80788243 0x4401e812100f1) (w 0x5ba01ec0a7010e 0x29c01e8097058e 0x181a01ec011010e 0x3c204bc4e90176)))) (q (q (q (w 0xf405240f1824e 0x27c01ec087014e 0x48605384d0813f 0x48405a80dd04c1) (w 0x14043803d013e 0x5240878124807b 0x102c101409f828e 0xf4352853f01a2)) (q (w 0x3460b0806e807b 0x3762858583100d 0x1cba087c24f0ab9 0x19c1b14015802a) (w 0x48604f838e80cf 0x127a015c1610055 0x482000c2890002 0x211207ac0f50222))) (q (q (w 0x3d2088c2ad0a6e 0x89403740f58716 0x3ae12780ea8243 0x118206fc22501bd) (w 0x169a04dc1970136 0x155a092c5b50b1a 0x1a061c0c3050a 0x56c02b412782ea)) (q (w 0x5261c0806e80af 0x7720b7c1a10a89 0x56c39a41758aaa 0x5a20eec25f037b) (w 0xc4410c416182c2 0x12c037416986d2 0x7ae42b80988097 0x5a2015c02b00dd))))) (q (q (q (q (w 0x4ec037415f82be 0x7b611b84c08277 0x7920afc1b302bd 0xda404c82670ee2) (w 0x1c540ff41e581f6 0x11442d41f38366 0x91412482050e9a 0x101c3204045870a)) (q (w 0x842d141f78b6a 0x60c1ce82628043 0x15cc2f641838392 0x7e6104806e8393) (w 0xe3412687430ca5 0x6064800083fb 0x128402282690131 0xaa2022c58d091e))) (q (q (w 0x76409f40c983ca 0x826070814083ff 0x17b402981c90255 0x19a029c5e90bca) (w 0x1341074067800a 0x23403d86e48257 0x8fc03787030e32 0x72633b806e811b)) (q (w 0x2440c98061018d 0xefc14040618516 0x52026c04d0e16 0x18422c4015840e) (w 0x142431581ab00e6 0x14c09c80150236 0x115c24184a10c9a 0x12642478491086a)))) (q (q (q (w 0x14e00b87e105fa 0x4fc0ab80810239 0x1e62030c23f0eb2 0xd42039c38503de) (w 0x1432040c3870f4e 0x332048c1910672 0xe1c03740c78672 0x3ce079806e8237)) (q (w 0x13a023c04700dd 0x51c037404f826e 0x106020806e823b 0x1ba09cc38d00dd) (w 0x41c03741478dce 0x55e09b86ca820f 0x1ba0c8c44d00dd 0x1f0403741938f4e))) (q (q (w 0x8563eb806e8357 0x1ba10bc7f500dd 0x1b3403742198fee 0x87e3c1806e843b) (w 0x1ba110c7fb00dd 0x4dc09f42238b4a 0x896129806e827f 0x1ba11bc54500dd)) (q (w 0x394037403f807e 0x5360a6806e81cb 0x1ba0f8c1f100dd 0x3b403741338266) (w 0x8ee37f806e81db 0x1ba120c54f00dd 0x2c4037409d813a 0x90e372806e8163)))))) (q (q (q (q (q (w 0x1ba0c0c18100dd 0x1e94037409f813e 0x79e0f3806e848b 0x1ba093c12700dd) (w 0x4ac037416f82de 0x6e609b81b88257 0x1ba09bc13703fd 0x3d4037416182c2)) (q (w 0x5660ac806e81eb 0x1ba0fec1fd00dd 0x204037404d809a 0x20601e801680df) (w 0x14602a80510279 0xa0a02ac1ef00cd 0x4fc0954067829a 0x472095c1d900e6))) (q (q (w 0x14fa08ec0e70296 0x77441a88310dae 0x168c19c80d90776 0x6a42d385ad0b62) (w 0x4ae420812b0816 0x4ae09581d90f01 0x11607d8045001d 0x1cc09581dd09b6)) (q (w 0xce40c782710b4e 0x90a0f7c5ad0b6a 0x7bc053832d0326 0x21140d9822e83df) (w 0x9c4255855908c2 0x3a42da8339031e 0x92c127839483ff 0x196426282050d8e)))) (q (q (q (w 0x2ec0ce86dd0db2 0x54c0ff803d0102 0x9c419c81ef01d2 0x169c2d685b10b6a) (w 0xe1411f812b031e 0x1c04039820e8177 0x3ec2c6800e83df 0x63c25584650cfa)) (q (w 0x12410740fb8352 0x1cc09580fb091a 0x3ac39a404983de 0x1ddc324815305e2) (w 0x6a40c780490c16 0x20bc32c404983de 0x1e419c80e90086 0xad443081a9025a))) (q (q (w 0x119c0ed40438102 0x149419181cf0952 0x19240a9813f0602 0x10c303860b0eee) (w 0x63c0d481ef0092 0x1ffc35540438176 0x14c419381cf040a 0xe4c09f84a90602)) (q (w 0x204c054863902a6 0x2ec021862b03de 0x1b5c0c84043831e 0x13f426d80498082) (w 0x8419c827703ba 0x4740f040738b5a 0x70c23384570cd6 0xad436e81750992))))) (q (q (q (q (w 0x6a40c780a3001e 0xce40ee81ab0177 0x46c05140eb8352 0x126406a852881f7) (w 0x96409580fb02e6 0x1cc07580430bca 0x46c02a812b0352 0x6f427240738086)) (q (w 0x1f8410440eb89aa 0x12408ec5f10a0e 0x28c2f8820701d6 0x1cc30385e10c92) (w 0x10c08d80550352 0x21c0b540498256 0x1ce08d80550366 0x122c23385410a59))) (q (q (w 0x5426a86d7018e 0x2ec01d8073001e 0x189c2f4848d008e 0x1242d8860b0aae) (w 0x63c021812b0352 0x6040c840498236 0x29c05c80db0326 0x4740c9854c80e7)) (q (w 0x182c2f08649040e 0x2040d480730c0e 0x10c02480a7007a 0xc0c024c11b00aa) (w 0x1b5c02b84f080e7 0x96403980fb00a6 0x10c31c860f0bda 0x1242da818f0256)))) (q (q (q (w 0x56c282810c80a7 0xc0c36b84f10a62 0x17b42da80530dd6 0x12431c860f0086) (w 0x15d2024c0490152 0x3a40ff843b038e 0x12ac22e844302a6 0x14c3e685e480a7)) (q (w 0x4ac25584650cfa 0x12a202bc0490086 0x81436d852d01aa 0x80c04382ab0602) (w 0x12342d8818f0366 0x24421580cc80e7 0x196426a86d70c4e 0x1cc0078207002a))) (q (q (w 0x16c40d4848d0076 0x63c42e86270aae 0x4ac0d480570bd2 0x182a01dc0490086) (w 0x6a401d860700a6 0x19aa01dc0490256 0x168c42c80578386 0x1324103846708ae)) (q (w 0xce407486dd0cb2 0x4b443082b50352 0x10c024803b0102 0xac415c81e280e7) (w 0x1d403b803902f2 0x129422283fb0cb2 0x17843248153040e 0x180c303860b0eee))))))) (q (q (q (q (q (q (w 0x2040d480730a96 0x124021818f0076 0xe4c24c87cc8073 0x54c31585ed0b6a) (w 0xe430780a90c72 0x79201cc0430092 0xe401dc37b00aa 0x43c2f940438256)) (q (w 0x1acc1d54049856a 0x1ec04c87d1030e 0x19cc2a6816d01da 0xdec02a881d006a) (w 0x8dc0d9800f05ba 0xcdc24e865e80e7 0x95411a855d0376 0x5042838073049e))) (q (q (w 0x181c2f084e5040e 0x128433e80490c06 0x117423284cf0906 0x10c0d4828702c2) (w 0x3c1bd836906a6 0x4ac01c82370366 0x2743694073831e 0x1d605380b901b6)) (q (w 0x1cc175802b00f1 0xe41bd805506d2 0x6341d5809880e7 0x1ec07282650316) (w 0x1f7c181804701da 0xac278825b002a 0x1d401d85ed05d6 0x16d4307855f0c56)))) (q (q (q (w 0x6cc00782dd00e6 0x1ac095818f046e 0xe41bd805506d2 0x57c13a81688057) (w 0x6cc1bd805505d6 0x1d610287a880e7 0x1de01c812b00e5 0x12430384330bc1)) (q (w 0x19f40218077001e 0x6a422e84650942 0xda41bd818f050e 0xe401587810602) (w 0xe4c254843280ef 0x7ac039814b001e 0x16d4315803b0bda 0x154095818f00ee))) (q (q (w 0xac3c0830106f6 0x6641f7403b8072 0x128423384bf03b6 0x52c37d84330952) (w 0x4b40f581a90102 0x2041bd8055056a 0x76a039c7810602 0x52c233845700ae)) (q (w 0x178421981eb0952 0x1cc2d386070eee 0x1540c781a90086 0xac3c0830106f6) (w 0x2a401d80810072 0x19f42c6402b8076 0x87402c80ac8073 0x207c0ee8421011a))))) (q (q (q (q (w 0x139c11180a30672 0x1c0411382a50d72 0xac0d48385031e 0x1ae402984e68077) (w 0xac0d4803b026e 0x2b405e806e8077 0xce41fc81dd005a 0x50c09184e700a6)) (q (w 0x6a411382a50d72 0xba01dc02b0076 0xec15280438166 0xee01581f70056) (w 0x6a4299822d0a81 0x1cec29f4053801e 0x6740f640578366 0x16dc02b8073801e))) (q (q (w 0x15e11381a9031e 0xc40d980ef03f5 0x89c02b840700a6 0xec1bd802b031e) (w 0x89c1bd80a28063 0x6a40c7807280a7 0x65403a86da80af 0x1ce074844f0942)) (q (w 0xec2db805300ad 0x89c05140538056 0xcdc09a839e80af 0x39c009865900b6) (w 0x93c06880410162 0x4c43f88015015a 0xdec02b800f01c6 0x158c2738123044e)))) (q (q (q (w 0x75c0cb4013880e 0x80c180807308ba 0x89c0d4818f0366 0x3c0eb823080af) (w 0x139c029801300ae 0xec015818f0062 0x4e01582a50352 0xa94009802b0085)) (q (w 0x4e01581f70056 0x4a015c25d0e69 0x2fc037403185d2 0x50415d80e08077) (w 0xce40ad802a8087 0x16b42d885a309b6 0x16c4000879c8057 0x71c005802900c6))) (q (q (w 0x10ec1e4813d032a 0x1284227844301d2 0x60d481e108ba 0x207c056824f0379) (w 0x10a005c701042a 0x28c0074029840e 0xb400581230052 0x63c35c803b0672)) (q (w 0x46c0d48143044e 0x44c18f81408017 0x5d422e844f0906 0x3c0eb82bb032e) (w 0x2c08580a3005a 0x50c113818f0236 0x54c000400b8352 0x7ca000c2270d72)))))) (q (q (q (q (q (w 0x3c03681b3015e 0x11742278113032a 0x42c01681d7032e 0x6a400580e90002) (w 0xc4113814309ce 0x60098353031e 0x48a005c2150735 0xce4016800b0052)) (q (w 0x139c35c806f0352 0x20405380130286 0x172005c0310002 0xcc13e80d10082) (w 0x29c08582010736 0x40058225007a 0x2e08d80550026 0x112c25780510729))) (q (q (w 0xc8c05684a90942 0x54c09f830104da 0x1b401a86688053 0x1c42048445015a) (w 0xce401481230a8e 0x1ae407481a902a6 0x4040801309ce 0xba005c00b0062)) (q (w 0x50c085802d0156 0x4c00080310016 0x417481f68003 0x872000c0030026) (w 0x207c10f835b0732 0x1c041bd828300c2 0x4e05e809c8017 0xa61c181590485)))) (q (q (q (w 0xfc0c8402d8002 0x52c0ad88310082 0x16c42d1850503c2 0xe0c2d085a704e2) (w 0x4016818f0816 0x102c06c402d8472 0x134c0c9853e805f 0xb6205802d014e)) (q (w 0xe5c007867f0091 0xe0c0c78369050e 0x169c2da8271044e 0xb4018c001031e) (w 0x4c07f40338816 0xba4016803300f2 0x41c18055044e 0xbf4261800e8027))) (q (q (w 0x14142d181110b1a 0x119433e85b50b4e 0x16c4255822705d2 0x4009818f04e2) (w 0x8e420580d90816 0x4c20580308027 0x4e11c802f0472 0x4c0e8818f0309)) (q (w 0xe422a40138002 0x16c401285a2805b 0x43ba8012805f 0x4e06280c28003) (w 0xc631781530141 0x82019c0011021 0x17cc0a580e70266 0x115c33e81e10cd6))))) (q (q (q (q (w 0x1b7426484c708ce 0x80c0ee800f09b6 0xcc312830d0672 0x23c0b387330b62) (w 0xc0c782710002 0xcc42780f68073 0xe201ec001011e 0xe601985a703f2)) (q (w 0xe401fc0010381 0x93c361853e8073 0x3c42285f3005e 0x16b4232803d0cfa) (w 0x16d413881ff0956 0x16c401c85a1031e 0x206a01cc0330b4e 0xd942ef40438a0a))) (q (q (w 0x10e02181cb041a 0x431a80030071 0xfc06c4039807e 0x73c19540398072) (w 0x374101810902ea 0x1ccc20681a90312 0xe4000818f061a 0x8ec0cf403f8066)) (q (w 0x19f403688390d46 0x73c232809b034e 0x1034354852b0a82 0x3c04781670072) (w 0x8cc00081a9007a 0x1260c7803303a2 0x19f42f9824f0195 0xc401284650bce)))) (q (q (q (w 0xf400781090092 0x1aa420681a901ba 0x7441198733108e 0xe4000818f007e) (w 0x431a80030066 0xc6000863505d2 0x7f201cc06509d9 0x40c78701023e)) (q (w 0xfc201ec03100d6 0x19340f081b1020a 0x7540bf84670906 0x9fc24c848f0922) (w 0x168c10381250462 0x16b4422851b007a 0x16a42da82710b4e 0x28c00781f90a7a))) (q (q (w 0x63c01881490066 0xcac0e78230807b 0x63c0078001108e 0x28c000803d0e66) (w 0xf601980310292 0x604052811f020d 0xf405381f9046e 0xc40358001031e)) (q (w 0x19aa019c2e90066 0x80c074800f005a 0xcc0c7830d0c4a 0x23c0b38811108e) (w 0x7d4018400f8002 0x1ccc00780011022 0x418c400f8002 0x18d400182e9001e)))))))) (q (q (q (q (q (q (q (w 0x16409d40018002 0x4e4026881f0842 0xf8c3808241014a 0x76409c836f0506) (w 0x4e41bc800100ce 0x1072007c81103b2 0x3c1098001029a 0x4033400f8272)) (q (w 0xc612080f4805b 0x7e44088029001d 0x5343ac400f801e 0x79c00740298002) (w 0x43c6400f805a 0x90a019c00f005b 0x3c019803d8096 0xc63808030801f))) (q (q (w 0xa600080290f19 0xf40ec800b001d 0x7a401e400b8052 0xa2005c0290016) (w 0xd9a005c00b0062 0x15dc26c400f8002 0x2c2c780450d2a 0x166c19c81190b12)) (q (w 0x3c174800102c6 0x165c2c984070b3a 0x2a014c0010b0a 0xb401481e9026e) (w 0x181c3f0817c8053 0x1f42fd40318c16 0xa600e80288067 0xdfc3c683670191)))) (q (q (q (w 0x7401480010b12 0x2c00781b88053 0x74016801d0052 0x4154400b8006) (w 0xa60db82d8803b 0x14fa016c1c9024d 0x126c00d85ad03be 0x2c420840b0456)) (q (w 0x20f4007802d002e 0x1f411d402d8006 0xb60168228807b 0x12dc25583e9025d) (w 0x842fd85050932 0x2104205849b00d2 0xf8c005802d02a6 0x86001800f0112))) (q (q (w 0x126a016c5fb022d 0x6c3ca403f8016 0xfc00b88410456 0x77c03f401b8042) (w 0xc007801b0043 0x12f4410850c801f 0x3c41e401b8dae 0x139401b802c801f)) (q (w 0x182c0a985e109aa 0x3e0078228807f 0x1e32022c00102c5 0x67a024c00100ce) (w 0xce441c81dd007a 0x1894399825904ee 0x27c08d800b0bce 0x85c0d181a502e2))))) (q (q (q (q (w 0x140798085008e 0x3c02481a1000e 0xf6001800f03f2 0x3d40f88047019d) (w 0x69401283b8808f 0x5541898095055a 0x114003808904c2 0x126005803d001e)) (q (w 0x98415681d7060d 0x6cc3b380890306 0x1240a9800b052e 0x12601e800f008a) (w 0x5400e80430d29 0x14e42c587e70b26 0x3c00580010b0a 0x10e0248017007a))) (q (q (w 0xce436b84d5003d 0x17b41dc85e5056a 0x16b419c801e8097 0x20aa026c5b5033a) (w 0x14615a87e10dae 0x5400f83390abd 0x684103802d00a2 0x5612c8153010a)) (q (w 0x126423386bd1035 0x964026801502e6 0xf400780070096 0x10c02480170016) (w 0x22407840158006 0x10e00a800f008a 0x206c07381c50509 0x1e3422184670206)))) (q (q (q (w 0x7c3338499066e 0x1f9c34a859b025e 0x3c00085850b16 0x54c02180150016) (w 0x2c2f34045807a 0x136a024c00f02ca 0xd401b80a5017a 0xd0c2f984990bf6)) (q (w 0x2c2da819d005e 0x54c00b800f03a2 0x10c022804904b2 0x209a017c03d002a) (w 0x4242e68025034a 0x3c0b28733081a 0x5402180450092 0x32017c02f007a))) (q (q (w 0x4c0bd81cd038a 0xc3c233844b1036 0x4bc00f83430932 0xbc03e87df004a) (w 0x4022804904b2 0x10c00b8015063a 0x36001803d02a6 0x3c009c1210d51)) (q (w 0x56000800d0b2e 0x6c38281150bf5 0x21400585b108ce 0x5a00dc0010b2e) (w 0x6c24c81770b1a 0x42cb81a1000e 0x3431c8015001e 0x540b286a8802b)))))) (q (q (q (q (q (w 0x36001800d001e 0x3c0d08283108d 0x5600680010b1e 0xc4c15681a50ab1) (w 0x1b5c2a6401b84c2 0x5c0188207007e 0x2c2f0860b0036 0x3c000858f0342)) (q (w 0x3430780150c0e 0x22403e80308037 0x42c7860f0036 0x560018015001a) (w 0x540b2800d108d 0x100c094400d801e 0x136a007c40b001a 0x16d42d185ad0e2e))) (q (q (w 0x19c0e040158016 0x35a00dc00d0002 0x1d2a00fc221010a 0x6c09085af05d2) (w 0x432012c00d001e 0x1ff401388250852 0x10340cf85e70656 0x48400f80250016)) (q (w 0x34007801b0342 0x7c1748210803f 0x34007801b0342 0x6c00985968037) (w 0x4e001800f0002 0x7200dc0850489 0x35a00ec00d05d2 0x96060801f9052)))) (q (q (q (w 0x12dc1a180370065 0x168c00a802b09b6 0x7400585b10b6a 0x215200ac0130e0a) (w 0x9400a800b05d2 0x3400e800f0342 0xae04481f2804f 0xce441282e909e5)) (q (w 0x118c26786c70bf2 0x75a017c00b08ba 0x34017881b05d2 0x1382009c013080e) (w 0x54013801305d2 0x684012802b002e 0x2c006801d001e 0x4c174863a8027))) (q (q (w 0x6840128015080e 0xc00e800d001e 0x37c007c00d01fa 0x7400680210382) (w 0x9e4105400d801e 0x3c16a820a801f 0x4e0d080d6801f 0x29c41480070a99)) (q (w 0x1e000800d0232 0xd40c0815300bd 0x2dc04b84d50cae 0x29c00587b9016a) (w 0x400681190102 0x46c10c4007800e 0x51a00ac0410442 0x10400a80250336))))) (q (q (q (q (w 0x3408c80070442 0x106c0ab40158002 0x3408c81d9004a 0x5600a80070002) (w 0x5400ec1a10049 0x1c000800d0232 0x408c801d1022 0xe6a00ac007001a)) (q (w 0x3400a80070076 0x744088012803b 0x408c80a70036 0x20c0fb4013801a) (w 0x139c05681230a8e 0x2040058657006a 0xe6c0008119014e 0x54382800d05d2))) (q (q (w 0x7a003c0070026 0x46400383e1014e 0x32009c001001a 0x11a00ac01300f2) (w 0x51200dc39b00fa 0x40431a829505ae 0x77c07c80190022 0x195c413804f035e)) (q (w 0x6c00580a700fa 0x408c8007002a 0x4c1cd8013001a 0x20a42464007801a) (w 0x40068119014e 0x1e003800d0072 0x3fc1eb81b70fb9 0x46403c80a71052)))) (q (q (q (w 0x1c00780118002 0xf5c014400f801a 0x1c008800f0736 0x40068119014e) (w 0x1411e85c2800f 0x1e006800701fa 0x89a006c6d709ed 0x20440ec80070f02)) (q (w 0x3e003800102ba 0xdc0a8825b0059 0x4e085839a8023 0x1e340f5814b0e9d) (w 0x163c00381630d2a 0x42c28519039e 0xcfc00082a9001e 0x25404540158002))) (q (q (w 0x68404483130436 0x66007800b002a 0x6c200dc6d701ad 0x17cc32a848f0906) (w 0xa340498498803b 0x8c0df87250662 0x10bc00e825104ae 0x6b40a780d3084a)) (q (w 0x119433e8724803b 0x78429e801c803f 0x7540e9801f039e 0x3441c81ad0dfa) (w 0x240428011033e 0x189408481b5040e 0x179c39982bf108e 0x1c0b787610656))))))) (q (q (w 0x3c00580150342 0x702004c019002e 0x3c0d0841d06f6 0x260038009002a) (w 0x2400781f5000d 0x1e400d80fe8013 0x400481190342 0x94009400b801e)) (q (w 0x4640d080070016 0xc00780010012 0x6d400185d88013 0x240008589000a) (w 0x1c36a80090b86 0x3f400480010b12 0x12 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h32 h55 h59 h61 h79 h95 h96 h101 h105 h109 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u110 := (R (R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2329 110)
  have u13 := (R u77 Z618 77)
  have u78 := (R u109 (R u79 (R u77 Z648 77) 79) 109)
  have u73 := (R u109 (R u79 (R u77 Z657 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z659 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z660 77) 79) 109)
  have good : Claims4 f s2400370 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1739 98),(R Z3123 u128 128),Z4123⟩,⟨Z546,Z2063,Z3706,Z546⟩,⟨(R u18 Z981 18),Z2488,Z3927,(R u18 Z981 18)⟩,⟨(R u82 Z1316 82),(R u127 Z2841 127),Z4032,(R u82 Z1316 82)⟩⟩,⟨⟨Z139,(R u34 Z1812 34),Z3318,Z4151⟩,⟨(R u79 (R u77 Z751 77) 79),Z2205,Z3784,(R u79 (R u77 Z751 77) 79)⟩,⟨(R (R Z1075 u69 69) u93 93),(R (R Z2615 u55 55) u59 59),(R Z3949 u78 78),(R (R Z1075 u69 69) u93 93)⟩,⟨(R Z1392 u95 95),(R Z2909 u128 128),(R Z4052 u93 93),(R Z1392 u95 95)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1979 u47 47) u55 55),Z3498,Z4167⟩,⟨(R u79 Z812 79),Z2252,Z3860,(R u79 Z812 79)⟩,⟨Z1158,Z2681,Z3991,Z1158⟩,⟨(R Z1446 u96 96),Z2992,Z4085,(R Z1446 u96 96)⟩⟩,⟨⟨(R u1 Z415 1),Z2040,Z3616,(R u1 Z415 1)⟩,⟨(R u82 Z912 82),Z2273,Z3906,(R u82 Z912 82)⟩,⟨Z1218,(R (R Z2751 u101 101) u125 125),Z4014,Z1218⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u127 Z3062 127),Z4105,(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z1777,(R u63 (R u61 Z3135 61) 63),Z4136⟩,⟨(R u79 Z557 79),(R Z2089 u45 45),Z3722,(R u79 Z557 79)⟩,⟨(R u82 Z998 82),Z2538,Z3934,(R u82 Z998 82)⟩,⟨(R u82 Z1328 82),(R u127 Z2849 127),Z4037,(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1836 98),Z3335,Z4155⟩,⟨Z788,(R Z2221 u111 111),Z3792,Z788⟩,⟨(R u82 Z1108 82),Z2629,(R Z3955 u78 78),(R u82 Z1108 82)⟩,⟨(R u32 Z1401 32),(R u61 Z2918 61),(R Z4057 u93 93),(R u32 Z1401 32)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z2008 u101 101) u111 111),Z3542,(R u79 Z344 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2257,Z3864,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1181 u95 95),Z2693,Z3996,(R Z1181 u95 95)⟩,⟨(R (R Z1468 u13 13) u31 31),Z3003,Z4092,(R (R Z1468 u13 13) u31 31)⟩⟩,⟨⟨Z471,Z2044,Z3620,Z471⟩,⟨Z935,(R u110 (R u109 Z2358 109) 110),Z3912,Z935⟩,⟨Z1236,Z2781,(R Z4018 u93 93),Z1236⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3091,Z4110,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1789,(R u61 Z3184 61),Z4140⟩,⟨Z588,(R u98 Z2157 98),Z3760,Z588⟩,⟨(R u82 Z1009 82),(R u34 (R u18 Z2560 18) 34),Z3938,(R u82 Z1009 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2881 u55 55) u64 64),Z4043,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z262,(R u98 Z1841 98),Z3399,Z4159⟩,⟨Z792,Z2226,Z3829,Z792⟩,⟨(R u82 Z1119 82),Z2644,(R Z3959 u78 78),(R u82 Z1119 82)⟩,⟨Z1424,Z2940,(R Z4061 u93 93),Z1424⟩⟩,⟨⟨Z362,Z2013,Z3575,Z362⟩,⟨(R u82 (R u65 Z866 65) 82),Z2262,Z3895,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u32 Z1190 32),Z2699,Z4005,(R u32 Z1190 32)⟩,⟨(R u32 Z1504 32),(R u127 Z3045 127),Z4096,(R u32 Z1504 32)⟩⟩,⟨⟨Z521,Z2051,Z3668,Z521⟩,⟨Z952,(R u110 Z2369 110),Z3916,Z952⟩,⟨Z1265,Z2788,Z4023,Z1265⟩,⟨(R u34 Z1723 34),(R (R Z3096 u59 59) u64 64),Z4115,(R u34 Z1723 34)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1794,(R (R Z3225 u125 125) u128 128),Z4146⟩,⟨Z615,(R (R Z2191 u47 47) u59 59),Z3764,Z615⟩,⟨Z1038,(R u98 (R u82 Z2586 82) 98),(R Z3944 u78 78),Z1038⟩,⟨Z1369,Z2901,Z4047,Z1369⟩⟩,⟨⟨Z316,(R u110 (R u98 Z1942 98) 110),Z3488,Z4163⟩,⟨(R u32 Z796 32),Z2231,Z3848,(R u32 Z796 32)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2652,Z3983,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1436,(R (R Z2963 u105 105) u125 125),Z4079,Z1436⟩⟩,⟨⟨Z399,Z2019,Z3596,Z399⟩,⟨(R u82 Z906 82),Z2268,Z3901,(R u82 Z906 82)⟩,⟨(R u32 Z1200 32),Z2733,Z4010,(R u32 Z1200 32)⟩,⟨(R (R (R Z1547 u78 78) u93 93) u96 96),(R u127 Z3055 127),Z4100,(R (R (R Z1547 u78 78) u93 93) u96 96)⟩⟩,⟨⟨(R Z534 u15 15),Z2055,Z3684,(R Z534 u15 15)⟩,⟨Z963,(R (R (R Z2458 u46 46) u47 47) u64 64),Z3922,Z963⟩,⟨(R u18 Z1297 18),Z2805,Z4028,(R u18 Z1297 18)⟩,⟨(R u98 Z1732 98),(R Z3119 u128 128),Z4119,(R u98 Z1732 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 (R Z1745 u66 66) 98),(R u63 (R u61 Z3125 61) 63),Z4133⟩,⟨Z548,Z2067,Z3716,Z548⟩,⟨(R u18 Z982 18),Z2513,Z3928,(R u18 Z982 18)⟩,⟨(R u82 Z1322 82),(R u127 Z2843 127),Z4033,(R u82 Z1322 82)⟩⟩,⟨⟨(R Z164 u2 2),(R u98 Z1826 98),Z3327,Z4152⟩,⟨(R u79 (R u77 Z752 77) 79),Z2216,Z3787,(R u79 (R u77 Z752 77) 79)⟩,⟨(R u18 Z1089 18),(R (R Z2616 u55 55) u59 59),(R Z3950 u78 78),(R u18 Z1089 18)⟩,⟨(R Z1393 u95 95),(R Z2910 u128 128),(R Z4053 u93 93),(R Z1393 u95 95)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1983 u47 47) u55 55),Z3536,(R u79 Z335 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2253,Z3861,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1177 u95 95),Z2682,Z3992,(R Z1177 u95 95)⟩,⟨(R u61 Z1454 61),Z2995,Z4086,(R u61 Z1454 61)⟩⟩,⟨⟨(R u1 Z420 1),Z2041,Z3617,(R u1 Z420 1)⟩,⟨(R u82 Z914 82),Z2275,Z3907,(R u82 Z914 82)⟩,⟨Z1224,(R (R Z2752 u101 101) u125 125),Z4015,Z1224⟩,⟨Z1659,(R u127 Z3063 127),Z4107,Z1659⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1778,(R u63 (R u61 Z3137 61) 63),Z4137⟩,⟨Z558,(R u34 Z2125 34),Z3724,Z558⟩,⟨(R u82 Z999 82),Z2539,Z3935,(R u82 Z999 82)⟩,⟨(R u82 Z1329 82),(R u127 Z2850 127),Z4038,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1837 98),Z3337,Z4156⟩,⟨(R u32 Z789 32),(R (R Z2222 u105 105) u111 111),Z3813,(R u32 Z789 32)⟩,⟨(R u82 Z1109 82),Z2633,(R Z3956 u78 78),(R u82 Z1109 82)⟩,⟨Z1404,(R u61 Z2919 61),(R Z4058 u93 93),Z1404⟩⟩,⟨⟨Z345,(R Z2009 u111 111),Z3543,Z345⟩,⟨(R u82 (R u65 Z859 65) 82),Z2258,Z3866,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,Z2695,Z3999,Z1182⟩,⟨Z1500,Z3004,Z4093,Z1500⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z2045,Z3632,(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨Z941,(R u110 (R u109 Z2361 109) 110),Z3913,Z941⟩,⟨Z1247,Z2782,Z4020,Z1247⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z3092 u59 59) u64 64),Z4111,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1790,(R u110 Z3220 110),Z4143⟩,⟨Z591,(R u110 (R u98 Z2160 98) 110),Z3761,Z591⟩,⟨(R u82 Z1011 82),(R u34 (R u18 Z2561 18) 34),Z3939,(R u82 Z1011 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2883 u55 55) u64 64),Z4044,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z1850,Z3422,Z4160⟩,⟨(R u32 Z793 32),Z2227,Z3830,(R u32 Z793 32)⟩,⟨(R u82 Z1120 82),Z2645,(R Z3960 u78 78),(R u82 Z1120 82)⟩,⟨Z1428,(R (R Z2959 u105 105) u125 125),(R Z4062 u93 93),Z1428⟩⟩,⟨⟨Z372,Z2014,Z3577,Z372⟩,⟨(R u18 (R Z900 u2 2) 18),Z2265,(R Z3896 u78 78),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1191 32),Z2700,Z4006,(R u32 Z1191 32)⟩,⟨(R u32 Z1512 32),(R u127 Z3049 127),Z4097,(R u32 Z1512 32)⟩⟩,⟨⟨Z522,Z2052,Z3670,Z522⟩,⟨Z960,(R u110 (R Z2381 u78 78) 110),Z3917,Z960⟩,⟨(R (R Z1282 u73 73) u93 93),Z2793,Z4025,(R (R Z1282 u73 73) u93 93)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3099,Z4116,(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1795,(R u127 Z3257 127),Z4147⟩,⟨Z616,(R (R Z2193 u47 47) u59 59),Z3765,Z616⟩,⟨Z1053,(R u98 (R u82 Z2587 82) 98),(R (R Z3945 u78 78) u93 93),Z1053⟩,⟨Z1387,(R Z2906 u128 128),Z4048,Z1387⟩⟩,⟨⟨Z319,(R u110 (R u98 Z1948 98) 110),Z3491,Z4164⟩,⟨(R u32 Z797 32),Z2233,Z3849,(R u32 Z797 32)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2653,Z3984,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1440,(R (R Z2964 u105 105) u125 125),Z4080,Z1440⟩⟩,⟨⟨Z402,Z2020,Z3613,Z402⟩,⟨(R u82 Z907 82),Z2269,(R Z3902 u93 93),(R u82 Z907 82)⟩,⟨(R u32 Z1202 32),(R (R Z2747 u101 101) u125 125),Z4011,(R u32 Z1202 32)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u127 Z3056 127),Z4101,(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩⟩,⟨⟨(R u79 Z543 79),Z2056,Z3686,(R u79 Z543 79)⟩,⟨Z964,(R (R (R Z2459 u46 46) u47 47) u64 64),Z3923,Z964⟩,⟨(R u18 Z1299 18),(R u127 Z2834 127),Z4029,(R u18 Z1299 18)⟩,⟨(R u98 Z1735 98),(R Z3120 u128 128),Z4120,(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1746,(R u63 (R u61 Z3126 61) 63),Z4134⟩,⟨(R u79 Z555 79),Z2068,Z3719,(R u79 Z555 79)⟩,⟨(R u18 Z983 18),Z2525,Z3929,(R u18 Z983 18)⟩,⟨(R u82 Z1323 82),(R u127 Z2846 127),(R Z4034 u93 93),(R u82 Z1323 82)⟩⟩,⟨⟨Z175,(R u98 Z1827 98),Z3328,Z4153⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R (R Z2217 u105 105) u111 111),Z3789,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R (R Z2619 u55 55) u59 59),(R Z3952 u78 78),(R u82 Z1103 82)⟩,⟨Z1394,(R Z2911 u128 128),(R Z4054 u93 93),Z1394⟩⟩,⟨⟨Z336,(R (R Z2005 u101 101) u111 111),Z3539,Z336⟩,⟨(R u18 (R u1 Z836 1) 18),Z2254,Z3862,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1179 u95 95),Z2690,Z3994,(R Z1179 u95 95)⟩,⟨(R u61 Z1456 61),Z2997,Z4090,(R u61 Z1456 61)⟩⟩,⟨⟨(R u1 Z421 1),Z2042,Z3618,(R u1 Z421 1)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u110 (R u109 Z2356 109) 110),Z3909,(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1229 u96 96),Z2753,Z4016,(R Z1229 u96 96)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3068,Z4108,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1779,(R u63 (R u61 Z3139 61) 63),Z4138⟩,⟨(R Z562 u73 73),(R u34 Z2137 34),Z3756,(R Z562 u73 73)⟩,⟨(R u82 Z1000 82),(R u34 (R u18 Z2551 18) 34),Z3936,(R u82 Z1000 82)⟩,⟨(R u82 Z1331 82),(R u127 Z2852 127),Z4039,(R u82 Z1331 82)⟩⟩,⟨⟨Z249,(R u98 Z1839 98),Z3339,Z4157⟩,⟨Z790,Z2223,Z3817,Z790⟩,⟨(R u82 Z1113 82),Z2641,(R Z3957 u78 78),(R u82 Z1113 82)⟩,⟨(R u32 Z1413 32),(R u61 Z2929 61),(R Z4059 u93 93),(R u32 Z1413 32)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z2010 u101 101) u111 111),Z3560,(R u79 Z346 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2259,Z3875,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u32 Z1184 32),Z2696,Z4000,(R u32 Z1184 32)⟩,⟨(R u32 Z1502 32),Z3015,Z4094,(R u32 Z1502 32)⟩⟩,⟨⟨Z512,Z2046,Z3639,Z512⟩,⟨Z949,(R u110 (R u109 Z2363 109) 110),Z3914,Z949⟩,⟨Z1248,Z2783,Z4021,Z1248⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z3093 u59 59) u64 64),Z4112,(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1791,(R u110 Z3222 110),Z4144⟩,⟨Z610,(R u110 (R u98 Z2161 98) 110),Z3762,Z610⟩,⟨Z1021,(R u98 (R u82 Z2577 82) 98),(R Z3942 u78 78),Z1021⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2884 u55 55) u64 64),Z4045,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z300,(R Z1877 u45 45),Z3439,Z4161⟩,⟨(R u32 Z794 32),Z2229,Z3831,(R u32 Z794 32)⟩,⟨(R u82 Z1121 82),Z2646,Z3981,(R u82 Z1121 82)⟩,⟨Z1429,(R Z2960 u125 125),(R Z4063 u93 93),Z1429⟩⟩,⟨⟨Z373,Z2015,Z3578,Z373⟩,⟨(R u82 Z901 82),Z2266,Z3899,(R u82 Z901 82)⟩,⟨Z1192,(R u61 Z2717 61),Z4008,Z1192⟩,⟨(R u32 Z1514 32),(R u127 Z3050 127),Z4098,(R u32 Z1514 32)⟩⟩,⟨⟨Z528,Z2053,Z3680,Z528⟩,⟨Z961,Z2435,(R Z3918 u78 78),Z961⟩,⟨(R (R Z1286 u73 73) u93 93),Z2794,Z4026,(R (R Z1286 u73 73) u93 93)⟩,⟨(R u98 Z1730 98),Z3112,Z4117,(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1796,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),Z4148⟩,⟨(R (R Z694 u13 13) u46 46),(R (R Z2195 u47 47) u59 59),Z3773,(R (R Z694 u13 13) u46 46)⟩,⟨(R (R Z1070 u69 69) u93 93),Z2594,(R Z3947 u78 78),(R (R Z1070 u69 69) u93 93)⟩,⟨(R Z1388 u95 95),(R Z2907 u128 128),Z4049,(R Z1388 u95 95)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1950 98),Z3495,Z4165⟩,⟨(R u79 Z808 79),Z2242,Z3854,(R u79 Z808 79)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2654,(R Z3985 u93 93),(R (R Z1154 u31 31) u55 55)⟩,⟨(R Z1441 u96 96),Z2965,Z4081,(R Z1441 u96 96)⟩⟩,⟨⟨Z403,Z2021,Z3614,Z403⟩,⟨(R u82 Z909 82),Z2270,Z3904,(R u82 Z909 82)⟩,⟨Z1212,(R Z2748 u125 125),Z4012,Z1212⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u127 Z3057 127),Z4102,(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩⟩,⟨⟨(R u79 Z544 79),Z2057,Z3688,(R u79 Z544 79)⟩,⟨Z967,(R (R Z2460 u47 47) u64 64),(R Z3924 u93 93),Z967⟩,⟨(R u18 Z1303 18),(R u127 Z2837 127),Z4030,(R u18 Z1303 18)⟩,⟨(R u98 Z1736 98),Z3121,Z4121,(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z1763,(R u63 (R u61 Z3128 61) 63),Z4135⟩,⟨(R u79 Z556 79),Z2080,Z3721,(R u79 Z556 79)⟩,⟨(R u82 Z997 82),Z2537,Z3931,(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),(R u127 Z2847 127),Z4036,(R u82 Z1325 82)⟩⟩,⟨⟨Z176,(R u98 Z1828 98),Z3333,Z4154⟩,⟨Z777,(R (R Z2219 u105 105) u111 111),Z3791,Z777⟩,⟨(R u82 Z1107 82),(R (R Z2620 u55 55) u59 59),(R Z3954 u78 78),(R u82 Z1107 82)⟩,⟨(R u32 Z1400 32),Z2912,(R Z4056 u93 93),(R u32 Z1400 32)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z2006 u101 101) u111 111),Z3540,(R u79 Z343 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2256,Z3863,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1180 u95 95),Z2691,Z3995,(R Z1180 u95 95)⟩,⟨(R u61 Z1465 61),Z2998,Z4091,(R u61 Z1465 61)⟩⟩,⟨⟨Z460,Z2043,Z3619,Z460⟩,⟨Z917,(R u110 (R u109 Z2357 109) 110),Z3911,Z917⟩,⟨Z1235,Z2778,Z4017,Z1235⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3071,Z4109,(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1780,Z3177,Z4139⟩,⟨Z565,(R u110 (R u98 Z2154 98) 110),Z3758,Z565⟩,⟨(R u82 Z1007 82),(R u34 (R u18 Z2557 18) 34),Z3937,(R u82 Z1007 82)⟩,⟨Z1341,(R (R Z2880 u55 55) u64 64),Z4041,Z1341⟩⟩,⟨⟨Z261,(R u98 Z1840 98),Z3357,Z4158⟩,⟨(R u32 Z791 32),Z2224,Z3826,(R u32 Z791 32)⟩,⟨(R u82 Z1115 82),Z2642,(R Z3958 u78 78),(R u82 Z1115 82)⟩,⟨Z1423,(R u61 Z2931 61),(R Z4060 u93 93),Z1423⟩⟩,⟨⟨(R Z349 u69 69),Z2011,Z3572,(R Z349 u69 69)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2261,Z3881,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u32 Z1187 32),Z2697,Z4004,(R u32 Z1187 32)⟩,⟨(R u32 Z1503 32),Z3017,Z4095,(R u32 Z1503 32)⟩⟩,⟨⟨Z516,Z2047,Z3661,Z516⟩,⟨Z951,(R u110 Z2367 110),Z3915,Z951⟩,⟨Z1260,Z2787,Z4022,Z1260⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z3094 u59 59) u64 64),Z4113,(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1792,(R u110 Z3223 110),Z4145⟩,⟨Z613,Z2170,Z3763,Z613⟩,⟨Z1023,(R u98 (R u82 Z2583 82) 98),(R Z3943 u78 78),Z1023⟩,⟨(R (R Z1367 u31 31) u59 59),Z2897,Z4046,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z310,(R u34 Z1911 34),Z3452,Z4162⟩,⟨Z795,Z2230,Z3832,Z795⟩,⟨Z1129,Z2647,Z3982,Z1129⟩,⟨Z1430,(R (R Z2961 u105 105) u125 125),(R Z4064 u93 93),Z1430⟩⟩,⟨⟨Z377,Z2016,Z3579,Z377⟩,⟨(R u82 Z903 82),Z2267,Z3900,(R u82 Z903 82)⟩,⟨(R u32 Z1197 32),Z2727,Z4009,(R u32 Z1197 32)⟩,⟨(R u32 Z1516 32),(R u127 Z3051 127),Z4099,(R u32 Z1516 32)⟩⟩,⟨⟨Z532,Z2054,Z3683,Z532⟩,⟨Z962,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3921,Z962⟩,⟨Z1288,Z2795,Z4027,Z1288⟩,⟨(R u98 Z1731 98),(R Z3118 u128 128),Z4118,(R u98 Z1731 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1799,Z3317,Z4150⟩,⟨(R (R Z695 u13 13) u46 46),(R (R Z2196 u47 47) u59 59),Z3774,(R (R Z695 u13 13) u46 46)⟩,⟨(R (R Z1074 u69 69) u93 93),Z2604,(R Z3948 u78 78),(R (R Z1074 u69 69) u93 93)⟩,⟨(R Z1389 u95 95),Z2908,(R Z4051 u93 93),(R Z1389 u95 95)⟩⟩,⟨⟨Z332,Z1958,Z3496,Z4166⟩,⟨(R u79 Z810 79),Z2250,Z3858,(R u79 Z810 79)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2678,(R Z3986 u93 93),(R (R Z1155 u31 31) u55 55)⟩,⟨(R Z1442 u96 96),Z2990,Z4082,(R Z1442 u96 96)⟩⟩,⟨⟨Z405,Z2031,Z3615,Z405⟩,⟨(R u82 Z910 82),Z2271,Z3905,(R u82 Z910 82)⟩,⟨Z1215,(R (R Z2750 u101 101) u125 125),Z4013,Z1215⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u127 Z3061 127),Z4103,(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩⟩,⟨⟨(R u79 Z545 79),Z2059,Z3704,(R u79 Z545 79)⟩,⟨(R u18 Z972 18),(R (R Z2486 u111 111) u128 128),Z3926,(R u18 Z972 18)⟩,⟨(R u18 Z1306 18),(R u127 Z2840 127),Z4031,(R u18 Z1306 18)⟩,⟨(R u98 Z1737 98),(R Z3122 u128 128),Z4122,(R u98 Z1737 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
