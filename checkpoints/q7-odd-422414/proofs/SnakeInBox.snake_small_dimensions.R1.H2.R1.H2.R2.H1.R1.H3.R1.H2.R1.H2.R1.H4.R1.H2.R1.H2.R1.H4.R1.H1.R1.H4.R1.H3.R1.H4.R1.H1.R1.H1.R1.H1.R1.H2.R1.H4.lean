import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2394478 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 96218677297294) (lf 136904298930391) (lf 2031736)) (node (lf 12013723795) (lf 136901614297257) (lf 127558852591782) (lf 12013723795)) (node (lf 1269787) (lf 1035941177416278150) (lf 958549) (lf 1269787)) (node (lf 1482921) (lf 132505178595529) (lf 3547567) (lf 1482921))) (node (node (lf 11208417415) (lf 434227) (lf 9150593986187708924056) (lf 117658213859356)) (node (lf 47830836387863) (lf 1548349) (lf 1941731) (lf 47830836387863)) (node (lf 121506840682651) (lf 1663051) (lf 208914994790492) (lf 121506840682651)) (node (lf 1035927981128999046) (lf 6241820755) (lf 3539291) (lf 1035927981128999046))) (node (node (lf 13624254603) (lf 1499191) (lf 123709890928797) (lf 131953073193006)) (node (lf 118208171548823) (lf 1441187618913452064) (lf 15906480301) (lf 118208171548823)) (node (lf 87971601793174) (lf 14027432139) (lf 3490077) (lf 87971601793174)) (node (lf 11745468587) (lf 1761367) (lf 3285391) (lf 11745468587))) (node (node (lf 113811198697611) (lf 35737953558553) (lf 123709555343520) (lf 126457662455886)) (node (lf 48932092846101) (lf 1745101) (lf 7583965233) (lf 48932092846101)) (node (lf 106113677910173) (lf 5302214671) (lf 3326251) (lf 106113677910173)) (node (lf 12684992653) (lf 53332287348821) (lf 3416479) (lf 12684992653)))) (node (node (node (lf 9799024774) (lf 62126769446959) (lf 136903762043033) (lf 100065759117336)) (node (lf 14161436819) (lf 136901614280857) (lf 66527500754985) (lf 14161436819)) (node (lf 1946378251) (lf 5973352521) (lf 2039929) (lf 1946378251)) (node (lf 30239724216359) (lf 1008921229322191048) (lf 3342663) (lf 30239724216359))) (node (node (lf 109962438189190) (lf 4094107701) (lf 190221015138330) (lf 136349911810076)) (node (lf 30238650327059) (lf 532541) (lf 1941675) (lf 30238650327059)) (node (lf 8117288054694580748428) (lf 113813212455051) (lf 3162371) (lf 8117288054694580748428)) (node (lf 12416524455) (lf 7852433429) (lf 3440993) (lf 12416524455))) (node (node (lf 11476885643) (lf 1396146124410372118) (lf 123160135041180) (lf 117659958689846)) (node (lf 100615985488019) (lf 106115557171361) (lf 925775) (lf 100615985488019)) (node (lf 1318945) (lf 14832771277) (lf 3440927) (lf 1318945)) (node (lf 4094009387) (lf 1540279456911376406) (lf 3506547) (lf 4094009387))) (node (node (lf 113811198828687) (lf 35737953542169) (lf 1884387) (lf 126458199326806)) (node (lf 101715094462601) (lf 47834057990151) (lf 132506990739664) (lf 101715094462601)) (node (lf 123708011454623) (lf 113813078204559) (lf 3506487) (lf 123708011454623)) (node (lf 3288719403) (lf 53332287348761) (lf 3383707) (lf 3288719403)))) (node (node (node (lf 2617434119) (lf 132503030849705) (lf 136904298930377) (lf 123155503644696)) (node (lf 99516339626131) (lf 136901614182553) (lf 136904835915977) (lf 99516339626131)) (node (lf 221203) (lf 15638012103) (lf 1693419988130136120) (lf 221203)) (node (lf 100616656707719) (lf 5839167571) (lf 3408215) (lf 100616656707719))) (node (node (lf 2885804043) (lf 12685058227) (lf 794717) (lf 117658348077086)) (node (lf 47830836371463) (lf 4362575925) (lf 15235375275) (lf 47830836371463)) (node (lf 8117414157133615890572) (lf 5436448843) (lf 3326211) (lf 8117414157133615890572)) (node (lf 15637815465) (lf 14295916693) (lf 3162467) (lf 15637815465))) (node (node (lf 112710479093899) (lf 101167352135846) (lf 1585320401323098192) (lf 136351656640566)) (node (lf 118208171532423) (lf 106115490054320) (lf 647215) (lf 118208171532423)) (node (lf 35736342749209) (lf 14832738445) (lf 3227941) (lf 35736342749209)) (node (lf 7315365933) (lf 118211661586583) (lf 3408249) (lf 7315365933))) (node (node (lf 1543675923) (lf 66524816023577) (lf 6913024071) (lf 131956428636256)) (node (lf 101715631349897) (lf 113812943986823) (lf 1085497268139327664) (lf 101715631349897)) (node (lf 123708011454617) (lf 113813011087502) (lf 3506491) (lf 123708011454617)) (node (lf 3154468879) (lf 66526963769417) (lf 1425454) (lf 3154468879)))) (node (node (node (lf 11208302727) (lf 864788446912544936) (lf 8265118743802991411352) (lf 86871887822876)) (node (lf 954862087250813074) (lf 172627352502314) (lf 1117024664621465768) (lf 954862087250813074)) (node (lf 85772310036618) (lf 15638143177) (lf 136905574121656) (lf 85772310036618)) (node (lf 127005338427527) (lf 118211795902611) (lf 3359067) (lf 127005338427527))) (node (node (lf 5033517067) (lf 12416622741) (lf 761885) (lf 136350046027806)) (node (lf 100615582834835) (lf 103915929829532) (lf 7315497005) (lf 100615582834835)) (node (lf 1288047087694561294) (lf 7315529805) (lf 3547567) (lf 1288047087694561294)) (node (lf 1400875) (lf 16443482325) (lf 3244397) (lf 1400875))) (node (node (lf 43433863667727) (lf 1515577) (lf 123709622460577) (lf 131954281152576)) (node (lf 7895918115861830975622) (lf 630857) (lf 7584194641) (lf 7895918115861830975622)) (node (lf 53328528777241) (lf 5436465227) (lf 3309863) (lf 53328528777241)) (node (lf 15906218155) (lf 972895731106496662) (lf 3187075) (lf 15906218155))) (node (node (lf 10134659219) (lf 106115288719529) (lf 127008828350631) (lf 136355548954736)) (node (lf 7969822190145161576596) (lf 118211393151111) (lf 203417436438578) (lf 7969822190145161576596)) (node (lf 1008911880453062808) (lf 62128917192783) (lf 3408193) (lf 1008911880453062808)) (node (lf 97318524477583) (lf 123709622509781) (lf 1753174) (lf 97318524477583))))) (node (node (node (node (lf 1138823) (lf 1450033) (lf 123709622509721) (lf 85772107743256)) (node (lf 14161207443) (lf 136901614297241) (lf 127008761233574) (lf 14161207443)) (node (lf 2080612379) (lf 1035945575462789254) (lf 136905641074869) (lf 2080612379)) (node (lf 1482925) (lf 132506252353743) (lf 3178821) (lf 1482925))) (node (node (lf 13355901063) (lf 450611) (lf 190221686292554) (lf 123155772080156)) (node (lf 30238247673863) (lf 4362575925) (lf 15906660555) (lf 30238247673863)) (node (lf 103914386186389) (lf 5302214667) (lf 208914994790460) (lf 103914386186389)) (node (lf 3825541159) (lf 7852433491) (lf 3318163) (lf 3825541159))) (node (node (lf 10403045515) (lf 1396146674501828646) (lf 123709890863261) (lf 136351119769646)) (node (lf 100615582834823) (lf 1441187618913386528) (lf 132507057627309) (lf 100615582834823)) (node (lf 87971601793166) (lf 14832738507) (lf 3522845) (lf 87971601793166)) (node (lf 11745452171) (lf 48934106587159) (lf 3359091) (lf 11745452171))) (node (node (lf 96217938911367) (lf 66524816023607) (lf 1013430876934635680) (lf 131955220676686)) (node (lf 101715094462613) (lf 14228750536) (lf 132507057856721) (lf 101715094462613)) (node (lf 123705863954589) (lf 114912858300615) (lf 3359031) (lf 123705863954589)) (node (lf 15906349229) (lf 48934106603545) (lf 3441021) (lf 15906349229)))) (node (node (node (lf 1543626759) (lf 106114751783085) (lf 136904298930389) (lf 105563317338136)) (node (lf 10182981059645284720658) (lf 106115288604825) (lf 136905372803303) (lf 10182981059645284720658)) (node (lf 237595) (lf 7047159881) (lf 66528305946681) (lf 237595)) (node (lf 10847144907794660253702) (lf 1080978823360118984) (lf 3162443) (lf 10847144907794660253702))) (node (node (lf 1138699) (lf 3825639445) (lf 1810525) (lf 100066161770526)) (node (lf 47830836371475) (lf 499765) (lf 15906463915) (lf 47830836371475)) (node (lf 8117414157133615939732) (lf 13758980235) (lf 3187075) (lf 8117414157133615939732)) (node (lf 15637749927) (lf 14564368595) (lf 3490145) (lf 15637749927))) (node (node (lf 13624369291) (lf 101717107859607) (lf 121510263619740) (lf 123157516910646)) (node (lf 118208171532435) (lf 106115557105825) (lf 925743) (lf 118208171532435)) (node (lf 18144022470681) (lf 15906513101) (lf 3490079) (lf 18144022470681)) (node (lf 7315234859) (lf 1540278906820018198) (lf 3539315) (lf 7315234859))) (node (node (lf 783713206178758790) (lf 66524816023605) (lf 1892455) (lf 131955757547606)) (node (lf 119307280507017) (lf 12027736546106405347334) (lf 132506990739632) (lf 119307280507017)) (node (lf 106113677893785) (lf 114363102478534) (lf 3522871) (lf 106113677893785)) (node (lf 3288719399) (lf 48934106505241) (lf 1245208) (lf 3288719399)))) (node (node (node (lf 4764917767) (lf 132504104607919) (lf 123709622395033) (lf 126454038577176)) (node (lf 99516339658901) (lf 7084382990303170461848) (lf 136904835915945) (lf 99516339658901)) (node (lf 221195) (lf 14564335817) (lf 1693419987324829752) (lf 221195)) (node (lf 127005875314855) (lf 696403) (lf 3424599) (lf 127005875314855))) (node (node (lf 5033287691) (lf 12148170901) (lf 6510321693) (lf 123155906297886)) (node (lf 47832447049751) (lf 4362575901) (lf 1663147) (lf 47832447049751)) (node (lf 1302559) (lf 6241755211) (lf 3350935) (lf 1302559)) (node (lf 12416524425) (lf 14832836821) (lf 3195235) (lf 12416524425))) (node (node (lf 112711552966797) (lf 101167352135830) (lf 1585320401323098144) (lf 113262583201856)) (node (lf 118209782210711) (lf 106115490054304) (lf 1648379043114500142) (lf 118209782210711)) (node (lf 53328528793625) (lf 15906480269) (lf 3260709) (lf 53328528793625)) (node (lf 7315234829) (lf 118761685926086) (lf 3424633) (lf 7315234829))) (node (node (lf 5570207763) (lf 106115288719541) (lf 128108608643271) (lf 136354475212896)) (node (lf 119309428072601) (lf 127008023060679) (lf 7852417075) (lf 119309428072601)) (node (lf 864779649745649816) (lf 1712209) (lf 3522875) (lf 864779649745649816)) (node (lf 3154436111) (lf 53332287234073) (lf 1490998) (lf 3154436111)))) (node (node (node (lf 10134610055) (lf 1080961229026328744) (lf 9150593986187843240088) (lf 100066027552796)) (node (lf 954862087519248530) (lf 172627352502298) (lf 1080992019110232232) (lf 954862087519248530)) (node (lf 86871821664394) (lf 14564270217) (lf 136905573990584) (lf 86871821664394)) (node (lf 127005875298439) (lf 14228807826) (lf 3391835) (lf 127005875298439))) (node (node (lf 9597722763) (lf 16443187381) (lf 6510321749) (lf 105564793733166)) (node (lf 118207768879251) (lf 1581121) (lf 1639371844329504812) (lf 118207768879251)) (node (lf 1288046537603203086) (lf 5436448781) (lf 3383707) (lf 1288046537603203086)) (node (lf 3154485291) (lf 14832803989) (lf 3309933) (lf 3154485291))) (node (node (lf 9961593105863866925062) (lf 35737953558581) (lf 123709823844560) (lf 136352327729216)) (node (lf 7896026202252887867526) (lf 178126521466952) (lf 7584194609) (lf 7896026202252887867526)) (node (lf 53330676293661) (lf 5436465223) (lf 3326247) (lf 53330676293661)) (node (lf 12685025453) (lf 118761685827734) (lf 3219847) (lf 12685025453))) (node (node (lf 10403094675) (lf 106115288719513) (lf 127558852821190) (lf 10403094675)) (node (lf 7969822186296669536392) (lf 127007486173319) (lf 203416228479026) (lf 7969822186296669536392)) (node (lf 368681) (lf 123709085573325) (lf 3440961) (lf 368681)) (node (lf 96768768688294) (lf 136903762043093) (lf 1835104) (lf 96768768688294))))) (node (node (node (node (lf 1204359) (lf 35737416622125) (lf 136903762043081) (lf 86871619387416)) (node (lf 12013756563) (lf 106115288703129) (lf 1908841) (lf 12013756563)) (node (lf 2080612379) (lf 5436416071) (lf 16645005492) (lf 2080612379)) (node (lf 12081004712) (lf 132506252353741) (lf 3293509) (lf 12081004712))) (node (node (lf 13356032135) (lf 100617462112403) (lf 190221686292506) (lf 126454307012636)) (node (lf 47830433718279) (lf 4362575917) (lf 15906660523) (lf 47830433718279)) (node (lf 121508719730837) (lf 1486230763086635018) (lf 208914994659388) (lf 121508719730837)) (node (lf 3825606697) (lf 6241853525) (lf 3375457) (lf 3825606697))) (node (node (lf 11476787339) (lf 1396146674501828630) (lf 123160135106764) (lf 105565330604086)) (node (lf 118207768879239) (lf 1441187618644951072) (lf 131957301805228) (lf 118207768879239)) (node (lf 87971601760398) (lf 15906480331) (lf 3359007) (lf 87971601760398)) (node (lf 95669055742090) (lf 1540279456911474758) (lf 3391859) (lf 95669055742090))) (node (node (lf 113810124955783) (lf 66524279136297) (lf 1859683) (lf 136353267253326)) (node (lf 119307280507029) (lf 1630279) (lf 132507057660081) (lf 119307280507029)) (node (lf 106113677910169) (lf 114912858300559) (lf 3408183) (lf 106113677910169)) (node (lf 1433647) (lf 53332287348809) (lf 3506557) (lf 1433647)))) (node (node (node (lf 2617368583) (lf 132503030849709) (lf 123709622493337) (lf 113259898847256)) (node (lf 86321931657363) (lf 136902151184553) (lf 132506789404873) (lf 86321931657363)) (node (lf 2080595987) (lf 14027399367) (lf 1693419988130267224) (lf 2080595987)) (node (lf 100617059377319) (lf 1080987069898653896) (lf 3342667) (lf 100617059377319))) (node (node (lf 1006739467) (lf 7852204085) (lf 6510321749) (lf 105563719991326)) (node (lf 47832446984211) (lf 499757) (lf 1859787) (lf 47832446984211)) (node (lf 8117414157133615939724) (lf 13893197963) (lf 3227907) (lf 8117414157133615939724)) (node (lf 12416589993) (lf 14832804051) (lf 3514795) (lf 12416589993))) (node (node (lf 13624500363) (lf 100617327796375) (lf 1843297) (lf 126456051843126)) (node (lf 118209782145171) (lf 106115288670369) (lf 843855) (lf 118209782145171)) (node (lf 35736342749213) (lf 14027432077) (lf 3522847) (lf 35736342749213)) (node (lf 3288702989) (lf 119311441748119) (lf 3252619) (lf 3288702989))) (node (node (lf 927828394254614662) (lf 35737953443865) (lf 7047274595) (lf 136353804124246)) (node (lf 119309428007063) (lf 118211393167559) (lf 132506990543024) (lf 119309428007063)) (node (lf 123705863938201) (lf 114363102478478) (lf 3359035) (lf 123705863938201)) (node (lf 3288719375) (lf 66526426882073) (lf 1277980) (lf 3288719375)))) (node (node (node (lf 4765048839) (lf 132504104607917) (lf 136904298930329) (lf 131951596797976)) (node (lf 117108525703317) (lf 9150418326558640242840) (lf 136905372803273) (lf 117108525703317)) (node (lf 87421711769747) (lf 15638077641) (lf 136904835801273) (lf 87421711769747)) (node (lf 100617059360903) (lf 712787) (lf 3490135) (lf 100617059360903))) (node (node (lf 2885902347) (lf 16443154611) (lf 761941) (lf 126454441230366)) (node (lf 47832446984199) (lf 106115557138589) (lf 129757540335786) (lf 47832446984199)) (node (lf 1288047087694594070) (lf 7315497035) (lf 3449251) (lf 1288047087694594070)) (node (lf 15637881001) (lf 16443449557) (lf 3309923) (lf 15637881001))) (node (node (lf 112161729912970) (lf 101167352037526) (lf 1585320401323032608) (lf 123158187999296)) (node (lf 118209782145159) (lf 106115489988768) (lf 1974385) (lf 118209782145159)) (node (lf 53330676293663) (lf 8707854109071898132620) (lf 3309861) (lf 53330676293663)) (node (lf 11879686315) (lf 972895731106496662) (lf 3449251) (lf 11879686315))) (node (node (lf 1812127763) (lf 101717107974297) (lf 128108608643239) (lf 131956831289446)) (node (lf 6789122479188201341064) (lf 118210990497927) (lf 203417436569682) (lf 6789122479188201341064)) (node (lf 1008894837821505688) (lf 53331750412365) (lf 3350935) (lf 1008894837821505688)) (node (lf 97318524510375) (lf 66526963769369) (lf 1572928) (lf 97318524510375)))) (node (node (node (lf 11208351879) (lf 1080969475564863656) (lf 9150562459341049888920) (lf 105563585773596)) (node (lf 1237015) (lf 172627352436762) (lf 1117020816129196200) (lf 1237015)) (node (lf 85837127663781805736280084) (lf 15638012041) (lf 136904768684216) (lf 85837127663781805736280084)) (node (lf 819750800968704134) (lf 14363025554) (lf 3440987) (lf 819750800968704134))) (node (node (lf 10403029131) (lf 12685058197) (lf 6510321741) (lf 123156980039726)) (node (lf 87421443301511) (lf 35738222010417) (lf 16175177933) (lf 87421443301511)) (node (lf 88521357582479) (lf 7315628109) (lf 3244303) (lf 88521357582479)) (node (lf 1342097980676988938) (lf 16443416725) (lf 3342701) (lf 1342097980676988938))) (node (node (lf 96217938911371) (lf 66524279136309) (lf 123709823844512) (lf 117661569302606)) (node (lf 7896026205551422750854) (lf 1679561) (lf 7584161873) (lf 7896026205551422750854)) (node (lf 53330676293657) (lf 5436465167) (lf 3244331) (lf 53330676293657)) (node (lf 11879686285) (lf 118211594469526) (lf 3375485) (lf 11879686285))) (node (node (lf 12013707411) (lf 136902151184567) (lf 127558852821158) (lf 12013707411)) (node (lf 7969822190145161576584) (lf 127008023044231) (lf 2007157) (lf 7969822190145161576584)) (node (lf 160532187676712) (lf 132505178595533) (lf 3506497) (lf 160532187676712)) (node (lf 96768768688270) (lf 119311441764505) (lf 1884262) (lf 96768768688270))))) (node (node (node (node (lf 1204363) (lf 35737416622121) (lf 119311441666201) (lf 95667712540696)) (node (lf 14161240211) (lf 136902151184565) (lf 66527500755017) (lf 14161240211)) (node (lf 1946378259) (lf 5973286983) (lf 16443408564) (lf 1946378259)) (node (lf 1368103) (lf 132506252353737) (lf 3342661) (lf 1368103))) (node (node (lf 92369178402950) (lf 12081062034) (lf 190221686226970) (lf 131951865233436)) (node (lf 47832447000599) (lf 4362575901) (lf 1941707) (lf 47832447000599)) (node (lf 6936696433977169445004) (lf 13893214411) (lf 208914457788476) (lf 6936696433977169445004)) (node (lf 11879653543) (lf 5973385237) (lf 3408225) (lf 11879653543))) (node (node (lf 13624270987) (lf 1396146674501730326) (lf 123160135106716) (lf 113261912113206)) (node (lf 118209782161559) (lf 106115557171377) (lf 925799) (lf 118209782161559)) (node (lf 87421510402190) (lf 13758980237) (lf 3408159) (lf 87421510402190)) (node (lf 3288703019) (lf 1540279456911474710) (lf 3424627) (lf 3288703019))) (node (node (lf 113811198697607) (lf 66524279136281) (lf 23757373539) (lf 123159664394326)) (node (lf 119307817394327) (lf 56630687899719) (lf 132506789224625) (lf 119307817394327)) (node (lf 123705863954585) (lf 114912858267791) (lf 3424567) (lf 123705863954585)) (node (lf 26941189349415) (lf 66526963769431) (lf 3539325) (lf 26941189349415)))) (node (node (node (lf 4764852231) (lf 106114751783081) (lf 136903762026649) (lf 117657945423896)) (node (lf 117108257235091) (lf 136902151184537) (lf 132506789404841) (lf 117108257235091)) (node (lf 253979) (lf 14564270279) (lf 1693419988130267192) (lf 253979)) (node (lf 127005338443943) (lf 1728595) (lf 3359063) (lf 127005338443943))) (node (node (lf 1812062219) (lf 12416622771) (lf 6510321741) (lf 113260301500446)) (node (lf 30238650327047) (lf 499741) (lf 1859755) (lf 30238650327047)) (node (lf 8117414155484147122316) (lf 113263389532298) (lf 3293443) (lf 8117414155484147122316)) (node (lf 11879653513) (lf 16443416787) (lf 3539297) (lf 11879653513))) (node (node (lf 95118293049483) (lf 828762948696850582) (lf 53332555800657) (lf 131953610063926)) (node (lf 100615985488007) (lf 869298094524989600) (lf 843823) (lf 100615985488007)) (node (lf 53328528793629) (lf 15906611405) (lf 3178789) (lf 53328528793629)) (node (lf 7315267629) (lf 119311441649815) (lf 3375481) (lf 7315267629))) (node (node (lf 927837190347636870) (lf 66524816023593) (lf 57731273482279) (lf 126458870415456)) (node (lf 119309428007061) (lf 127007486189767) (lf 132506722107568) (lf 119309428007061)) (node (lf 123708011454621) (lf 114363102445710) (lf 3391803) (lf 123708011454621)) (node (lf 3154468903) (lf 66526963769429) (lf 1294366) (lf 3154468903)))) (node (node (node (lf 9597689991) (lf 132504104607913) (lf 136903761928345) (lf 136349643374616)) (node (lf 117110136316053) (lf 9150449853405299277976) (lf 136905372803241) (lf 117110136316053)) (node (lf 87421711769739) (lf 14027399305) (lf 136905574121688) (lf 87421711769739)) (node (lf 127005875364007) (lf 5839151123) (lf 3539287) (lf 127005875364007))) (node (node (lf 5033385995) (lf 12685090997) (lf 761933) (lf 131951999451166)) (node (lf 87421443301523) (lf 106115557073053) (lf 1941613) (lf 87421443301523)) (node (lf 1288047087694594062) (lf 6241787981) (lf 3514795) (lf 1288047087694594062)) (node (lf 15637749897) (lf 14564368533) (lf 3342691) (lf 15637749897))) (node (node (lf 1171471) (lf 100617260679318) (lf 1585320401054597152) (lf 126456722931776)) (node (lf 6715326495144419672198) (lf 106115221553312) (lf 7584194665) (lf 6715326495144419672198)) (node (lf 35736342732825) (lf 1695823) (lf 3326245) (lf 35736342732825)) (node (lf 12684992683) (lf 118761685926038) (lf 3539321) (lf 12684992683))) (node (node (lf 5570256915) (lf 136901614297269) (lf 128108608413863) (lf 136354877866086)) (node (lf 7969714099905612644488) (lf 127008023109831) (lf 203417436569650) (lf 7969714099905612644488)) (node (lf 1008911880453079192) (lf 53331750412361) (lf 3375425) (lf 1008911880453079192)) (node (lf 97318524510351) (lf 66526426767385) (lf 1687630) (lf 97318524510351)))) (node (node (node (lf 13355835527) (lf 1466419) (lf 9150593986187843141784) (lf 113260167282716)) (node (lf 30238650343447) (lf 172626681348122) (lf 1117024664621220008) (lf 30238650343447)) (node (lf 85837127663781805736280076) (lf 8560262142083443769480) (lf 7852499005) (lf 85837127663781805736280076)) (node (lf 1035923583082487942) (lf 1744981) (lf 3490139) (lf 1035923583082487942))) (node (node (lf 11476770955) (lf 16443220149) (lf 6510321693) (lf 126455514972206)) (node (lf 100615985504407) (lf 1441187618913452080) (lf 16175177901) (lf 100615985504407)) (node (lf 720663361889681550) (lf 7315496973) (lf 3277077) (lf 720663361889681550)) (node (lf 96218878664843) (lf 9003002018649834406036) (lf 3211631) (lf 96218878664843))) (node (node (lf 113810124955787) (lf 35737953558569) (lf 123709823778976) (lf 123159127523406)) (node (lf 1253401) (lf 1745097) (lf 7584161841) (lf 1253401)) (node (lf 88521357631641) (lf 5302214727) (lf 3309867) (lf 88521357631641)) (node (lf 15906250925) (lf 1777753) (lf 3391869) (lf 15906250925))) (node (node (lf 10403111059) (lf 101717107875993) (lf 1044962122311188646) (lf 10403111059)) (node (lf 7969822190145161560200) (lf 963883583378350214) (lf 991349) (lf 7969822190145161560200)) (node (lf 1417385) (lf 123709085573321) (lf 3522881) (lf 1417385)) (node (lf 96768768655502) (lf 123709622509769) (lf 1966192) (lf 96768768655502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19ee2f882090be9 0x19f626384c90cc1 0xb8a33fc4c70bf9 0xc341b646818626) (w 0x314004468386e2 0x19d4265863e8d0b 0x131c26786408c7f 0x17a42a2463f8c7e)) (q (w 0x184a343c5770c83 0xfd430a468987ea 0x4d2345c6790ce2 0x14e42bf468d821e) (w 0x1a3e1fa85ea8aff 0x1a2633b86890cdd 0x152c16285370af9 0x1a4e2ea85d28d23))) (q (q (w 0x1a3c30046958af6 0x1a5e18984208d1f 0x16a234cc40705c5 0x174e2e9869b8baa) (w 0x169234ec01b0011 0x17a42b6469f8c82 0x94a350c5a50adb 0x6ac24f46a384b2)) (q (w 0x1a9e00d836e8d4b 0xdbc354c3410d01 0x1ab619482e28d57 0x189a2a6c5390a99) (w 0x2cc34646af8866 0x1ace15386268d63 0x7f410081a70341 0x1ade04e82528d6b)))) (q (q (q (w 0xdc235cc10f026d 0x5542fd46ab8d56 0x17e417b85fc8d77 0x1afe06981468d7b) (w 0xafa360c2630485 0xd2c27546c38552 0xc4c1ed46c589de 0xdf417146c7861a)) (q (w 0x15da364c30d0602 0x1b3614c86cb8ada 0x1472354c3ab0d51 0x1a1c09c46cf8812) (w 0xa140c246d18586 0x177c2f085a68da7 0x1b5e1c184608dab 0x50a36cc0c10289))) (q (q (w 0x14ec2ee46db80d2 0x16ae2d685aa8dbb 0x1b8622a86df8afa 0x1182371c21705ad) (w 0x14d42b346e5870e 0x151636e85448a6b 0x15e22b3c69f08a9 0x1662373c5df0bc2)) (q (w 0x1bae2d286e98bd2 0x15ba376c5370ae1 0x1bbe2a3856f8bc2 0x1772376c6ed0b3d) (w 0x45c00446f18dd2 0x154a37ac1150de7 0x22c0be853f0b82 0x14fe0ed82b88117))))) (q (q (q (q (w 0x161a2a9c2d305ae 0x155c16d85c18a66 0x1be617b836a8def 0x1a62369c28b0da5) (w 0x65c0fd469987fa 0x2402f865e8df7 0x1bfe02f80088dfb 0x18f632f80690c79)) (q (w 0x158a380c37b05c5 0x1a5428845638bd2 0x1c162b185768e07 0x164a383c5370ad1) (w 0x1c2e2a487098baa 0x173c2c7c5e90b1d 0x1c3e29a85488e1b 0x1c4613d80bf01e9))) (q (q (w 0x95a389c20b05a9 0xf9c3284715832e 0x169238bc64b0c92 0x17842ef47198b1e) (w 0x14de29b854a8e37 0x19ca2a5c4090a35 0x1c76325865504c6 0x61238fc05f0285)) (q (w 0x1a40fe47218416 0x1c962c182da8e47 0x18ba393c28b0309 0x194a394c6370992) (w 0x155a395c6590992 0x50a299c17d0a66 0x2dc0a0455780ba 0x1c8610787208e5b)))) (q (q (q (w 0x51a397c6df0585 0x1a40a3473180ba 0x1cd610982d08e67 0xa6c39bc56f0ac9) (w 0x1a430647398492 0x17842cd46078c0e 0xdba39ec5910e77 0x122c334473f85ee)) (q (w 0x123c24047418cd6 0x6c40c24743831e 0x76c28d851d047e 0xdb41a1845e8e8b) (w 0xb523a3c06906f6 0x10543a24749842a 0x9ec0b882d305ae 0xeec092809a8e8b))) (q (q (w 0x11c0354125847a 0xb8a3a5c36f06d6 0x1d3622f836b0686 0x1d323a7c23104a1) (w 0x1e4092475186f6 0x3fc07e845d024b 0x65c3a787208ea7 0x1ec091809a8e9f)) (q (w 0x1d4c0a083b7047a 0x5c416980bf0e22 0x65c100412384f6 0x18d4266862e8e23) (w 0x1d5626886528ea7 0x1a4409c463b8c76 0x1d66119809a8eaf 0xc9c0e084c10969)))))) (q (q (q (q (q (w 0x1d6e1cc83d68983 0xc5424e475d87fa 0x89a3afc4ed09d6 0x83c0ff4761846a) (w 0x40c3124763831a 0xc6427747658c6a 0xd041c647678626 0x1da61b783710626)) (q (w 0x13123b5c4390c45 0xb841c6476d8696 0xbec1b7476f85be 0x5fc0c182948ee3) (w 0x171e2ea85c68ee7 0x15dc2eac5e90b85 0x3040af81408bd3 0x1dde0d682188eeb))) (q (q (w 0x1de629286e70581 0x17143bdc5e10ac9 0x170e36e85c28efb 0x2236ec2370571) (w 0x1e06068877f8196 0x17423c1c37306dd 0x7540c247858e36 0xb04365829a8f0f)) (q (w 0x1e2e0d681848f13 0x14423c6c5d90a51 0x13fc31c478f87ea 0x17162f085c48f23) (w 0x19c3c9c0610011 0xc6e18d80288f2b 0x14a629585290001 0x22295c30d0605)))) (q (q (q (w 0x1e6606787978192 0x13e23cdc02306dd 0x14ac1b6479d89fe 0x98c30b452b86e2) (w 0x1b2c14e479f84c2 0x85c15c82d08f43 0x1e960bf81810f47 0x223d3c38105c5)) (q (w 0x14e42b947a980fe 0x15ce27f85248a73 0x17723c7c2670f1d 0x1940a247ab8ada) (w 0x1ebe2e985128f5b 0x18b239bc7370485 0x69c0cf47b184c6 0x1ed603180088f67))) (q (q (w 0x1ede02480450285 0x7f23dcc0490389 0x7f23ddc1d703b6 0x840d047bd834e) (w 0x1efe0fe8201034e 0xb423e0c2230535 0x2dc00447c384f2 0x1f1e24684e88f8b)) (q (w 0x162a3e4c0690be1 0xe0c22d458b8bb2 0x82610485fe8f97 0xb8a3e6c2670cb5) (w 0xf741eb82ed07f2 0x1f4618783008f9f 0x223e9c3dd07ae 0xbb41ed47d5810e))))) (q (q (q (q (w 0xd8c1ed47d787fe 0xb8c1d583ad08b6 0x94a1b1c7d70f9e 0xbdc1b847cf844e) (w 0x1f66157861c8faf 0x1f6e010802507b9 0xdb23eec3b305c5 0xbb41b547df80d2)) (q (w 0x1f8e0c1821c8fc3 0x1272354c6a907b5 0x1f9627484ed0362 0xb8a3f3c3b505c5) (w 0xf723f4c3f907fe 0x104417147eb85f2 0x1dee3bd859a8fdb 0xf6a3f7c17f052d))) (q (q (w 0xeb417147f18fd2 0x147411d85068fe7 0x17842c847f58a2e 0x1fe61f685108fef) (w 0x145c28d81b50935 0x1ff60e182008ff7 0xdc2380c37f0e01 0xe0c1b547ff80d2)) (q (w 0x94c0d4819e9003 0xdec3f9480384ae 0x8dc16a480586fe 0x1774293480785ae) (w 0x1e342c1453b8a76 0x49a3c6c2db0002 0xa52027c04f056e 0x202616a82d3035a)))) (q (q (q (w 0x1172405c38705c5 0x1074406c4610692 0x5f220ec2dd05c2 0x76c16946f78dee) (w 0xc4c22e480f85ae 0xc3c17f481188be 0x1cbe39784529027 0x111e22382e10891)) (q (w 0x1126021801d0011 0x20561ee830f07ad 0x205e06680d50011 0x4d240cc69f08a5) (w 0x11e4234481b8142 0x207e1398720903b 0x151a410c22504a5 0x1dec12245e18bc2))) (q (q (w 0x1dee1ca8223084a 0x208e18a830d0901 0xf5a412c6ef0539 0x1c3c09c48278802) (w 0x1c0c1604829848a 0x20ae1c5845a8e07 0x14ee211853b0b31 0x13ba2ccc21709d5)) (q (w 0x5ac169482d8916 0x166e2f0859a905f 0x178608784270d1a 0x104e209840d05c5) (w 0x20c6101848509dd 0x202a3f6c40b0fd9 0x1a7c22b480b870a 0x20d608181349067))))))) (q (q (q (q (q (q (w 0x2241bc2f707b9 0x10c42134839822a 0x1ef63de82009077 0x20f61b7801d0e95) (w 0x20fe025804306d9 0x210621286eb08a5 0x16320d9c1b30051 0x419285310aea)) (q (w 0x1c1e38385949087 0x612422c70f0489 0xa340c24847897e 0x164c34d84529093) (w 0xf1c38581388b27 0x212e41981348d37 0x21360c9848f08f9 0x3ea427c37708ad))) (q (q (w 0x161c16d4097812e 0x214613c81848b0f 0x177e2ef87f70791 0xb043fbc6e70a4d) (w 0x1652429c2a902ba 0xcb400445958b5a 0x15ae2c0856a90ab 0x215e1e9802307ad)) (q (w 0x21661b6801f06d5 0xdc242dc2af0535 0x6d416b485d8046 0x21861c1885890bf) (w 0x922431c17105a5 0xc041e948658ad6 0x2164181486790ae 0x1a7c09b485986d6)))) (q (q (q (w 0x10043fd469f88aa 0x21ae200845a90d3 0x9441298021033d 0x21be059813490db) (w 0xb6c2d885d90b05 0x21c60d682548b07 0x1472439c08304a5 0x21d6249847d0352)) (q (w 0xbfa43bc22f0309 0x21e623d847d004a 0x120a43dc2fb0905 0x145a352c47b0d4a) (w 0x741b7487d8916 0x2166193885890ff 0x1492440c1ab0935 0x43c213488389fa))) (q (q (w 0xf2438c8450910b 0x16162c282da910f 0xb6e16d85c10ab5 0x167a2adc40110cd) (w 0xb841c5459f8b5a 0x222610a81848b83 0x1182445c2a105a1 0x22446c45f0766)) (q (w 0xbdc1e9488f8102 0x224e3d585249123 0x20aa44ac48b09d1 0x10c0a2482b875a) (w 0x9c438148978282 0x226e13e851a9133 0x1d723acc07d0eb1 0x1743fe475d8176))))) (q (q (q (q (w 0x1d3e163874e913b 0x23a8c2dd0ea1 0x14c4000452f8a5e 0x629680008a63) (w 0x5f2296c54f02f9 0x15540be454f8aa2 0x134e2df84d282fb 0x150a2a0c5ad0a81)) (q (w 0x17642d845438b02 0x15562ed85b28aa3 0x153a000c5cd0001 0x168c297454f8b9a) (w 0x16062d185848a5f 0x14c22b0c5750ac1 0x75c0c245318aea 0x16162b7829a8aeb))) (q (q (w 0xb022d1c10b10b5 0xd3c27645ad854e 0x121c24486f68b63 0x1404188028913) (w 0x16fe10b81848b67 0x1736288870d078d 0x151a2ecc2150b7d 0x1bc421345858b0a)) (q (w 0xabc21c810b0a4e 0x1bde3fb82c28bb7 0x4b403c823d0131 0x16da3fbc1410252) (w 0x1a54289485b8a62 0x1408c489f858a 0x1a8e10f86a29143 0x13bc25b82030ded)))) (q (q (q (w 0x222a451c48b09d2 0x69c128488b84b2 0x229e3788424914b 0x1cf6212873d078d) (w 0x22a61ca83ed0142 0x21222e6c0a70b99 0x166c2124849850e 0x42c45385249157)) (q (w 0x13cc21248a7855e 0xb02456c5250b46 0x87c35b48af8d0e 0x173613385cc8d6f) (w 0x16ee25d85810b75 0x216c23348b183a2 0x22ce23884f490b7 0x210a45ac1670db1))) (q (q (w 0x10e445348b7866a 0x22e615a8184914f 0xb5c16981db0435 0x22f615082d29177) (w 0xf5a45fc48b10f1 0x13f428d48c1871e 0x10e408588ac9187 0x41421c8424915b)) (q (w 0x16ce04485b2918b 0x262463c5c70b39 0x4c4464c12d00f6 0x76c0d7821a9197) (w 0x48c13d82d305ae 0x233e00f83dc919b 0xf5a468c3490711 0x1c9c16b48d38182)))))) (q (q (q (q (q (w 0x23560ae82c08e4f 0xf6c1e980830735 0x16e62dc84ba91af 0x114a46cc0830011) (w 0x1bc0a348db8daa 0x120c188847c91bb 0x238617e83da91bf 0x222b3c5670269)) (q (w 0x94a471c0c50176 0x202c22f48e5810a 0x3f409280fe91cf 0xfe422e412585a6) (w 0xc3446b48e991ce 0xbcc46b48eb85be 0xe3c27c48ed85be 0x23c600d88d891df))) (q (q (w 0x149412c84fd0a31 0x169c2bf871b0582 0x228c1b984550b5e 0x153c2ae81bc9147) (w 0x228a479c1c70abb 0x9f416848a38916 0x115436a852691eb 0x11ec012819c91ef)) (q (w 0x8bc11348f988fa 0x66c47dc25704aa 0x10141ed48fd819e 0x2ac1e542f385e6) (w 0x125417140ab872e 0x10141fd82e2872f 0x2406248847a91ff 0x21e2481c0d511c1)))) (q (q (q (w 0xb8a482c47b061e 0x212a20bc417081e 0xee43fa49078142 0x242e245887d1213) (w 0x1a061d983490d01 0x243616f84950fe9 0x1472487c4bd09d1 0xaa41604911851e)) (q (w 0x245615482c29227 0x245e16f83150fe9 0x2248cc23f0a0d 0xa0428e491b8086) (w 0x8660ea8218923b 0x247e24d81810a0d 0x243a490c2a90e5d 0xaa4451490f9016))) (q (q (w 0x248e04f81349147 0x20bc492c2b71171 0x24a6141851a924f 0xb8a456c2af1159) (w 0xb64175492b897a 0x1d429888430b12 0x108c2128013006e 0x146a009c3c7078a)) (q (w 0x1a9c1ed40378a06 0xebc17142d985f2 0x1c942c5832485d7 0x125c245819e8a63) (w 0x143426b85208b13 0xe5400944d789fe 0xb7c17688d68027 0x1a9e022836c8b17))))) (q (q (q (q (w 0x16a438d869309ad 0xb1226bc4510b4e 0x94a26fc51309be 0x114a496c4f7043e) (w 0x1e1428645d38ba6 0x135c26c84dd0a42 0x2cc09c44d789fe 0x24be190836c8f0b)) (q (w 0x1f72498c27d05a5 0xcb41b649338686 0x1be41a284e8926b 0xdaa49bc37d0916) (w 0xdf43d34939864e 0x1f861c087e08f4f 0x50a42cc2dd10b1 0xb5249dc3710096))) (q (q (w 0x854276893d83c6 0x25062478598927f 0x16942c786e90025 0x14f402d401388a6) (w 0xb943c140018002 0x14f617d837080b7 0x1e0e0cd82fb0901 0xe6a4a1c3ab0735)) (q (w 0x20c448494587f6 0x20da4a3c2f707b6 0x1a924a4c08700fe 0x6124a5c47b0632) (w 0xa4428e494d8476 0xbbc48042918926 0xd2e1a582e29203 0x152178c2f106dd)))) (q (q (q (w 0x253e094812b03c2 0xf124a8c395078d 0x13fc38143c5872a 0x2841ca869a8e07) (w 0x2556064814092a7 0x13a24abc3b905c5 0x11ea4acc2e3069e 0xdec3f6495b8916)) (q (w 0x257e146851c92bb 0x146c16983b91231 0x25861da85069233 0x60c10d49638a32) (w 0x2fc0a249658302 0x25a61a3805492cf 0x23624b5c10b0849 0xbe41ed48d98042))) (q (q (w 0x2486218892092db 0xe9c11580730115 0x10940d281cd01c2 0xb04161811f023a) (w 0x16942bf85430dd2 0xf6a039c2a70b5e 0x9c4328408b8806 0x10c4370891481c3)) (q (w 0x8ae1578526839b 0xe9e1ed83ab0d55 0xb022a1c7eb05f2 0x14924b7c26b0562) (w 0x8b615882c1045a 0xac610282070a59 0xaa43d0c7a11229 0x110c22082e292e3)))))))) (q (q (q (q (q (q (q (w 0xb024bac45b12e7 0x5f2134c2a304d2 0x21020bec205040e 0xaa42b942058866) (w 0xa8e27281fc840f 0xdc24bbc20d03f9 0x10c4228497980c2 0x25f6012820092f7)) (q (w 0x25fe205890f0fd9 0x13b24c0c18f08f9 0x1a41b749838952 0x1bae3758422930b) (w 0x106e20d82df083d 0xb4a20fc28b05ad 0xb4a4c3c2b5050a 0x1ec0984989856a))) (q (q (w 0x6ac0d0498b825a 0x263e0c781fa931b 0x1fea484c9090a2d 0xdaa3fdc7f5123e) (w 0x23641ed491f8702 0x8343af499187a6 0xd041c4499382fe 0x265e1308610932b)) (q (w 0xdba4a1c94307b5 0x1fac3ff86a98d52 0x65c12a499985f2 0x1a406889989337) (w 0x267610981789333 0x67249dc05f1275 0x267e23d84830356 0xb521d3c3a707b9)))) (q (q (q (w 0xeac1ed49a18dba 0xa6a4d1c2f90fd6 0x32c0a047378e6e 0x269e17b8482934b) (w 0x1f3a4cfc2f7133d 0x23ec0cf81810352 0x26a611184f88f9f 0x90a4d5c3490719)) (q (w 0x1aa441b49ad8446 0x1202354c2f70fae 0xc441ed49af85ee 0x7c3e849b18632) (w 0x23ea3e8c3dd07ae 0x120a4d9c7cf003a 0xf5a4dac01d003e 0x1c06d49b78842))) (q (q (w 0x1e640a349b98006 0x24be1b9892e9377 0x95412880cf111d 0x26fe05e8008937b) (w 0x1c024e0c3810605 0x270e22e84610882 0x24aa3b8c0650ee1 0xc44181492b8ece)) (q (w 0x271e1878302938b 0x17ba4e4c49509d1 0xf1a4e5c5f700b2 0x40c30f49cd8166) (w 0x132432f49cf8c5e 0x132432749d18ce2 0x1aec2fa49d38c8e 0x1184090844a93ab))))) (q (q (q (q (w 0x18c0a2412188b6 0x17224ecc0bd13af 0x11240fd49db8b56 0xe54420444983fa) (w 0x1ed602e87b493bb 0x229a4efc9d90be1 0x278e1ca89e189fe 0x279646980f30289)) (q (w 0x14424f3c0870f69 0x237c17f45d38ba6 0x27ae1ca88a693d3 0x8024f6c08504ad) (w 0x59c0a249ef8382 0x27ce25f875e93e3 0x6124f2c0bf13c9 0xfd430149f584e6))) (q (q (w 0x26c424e49f78c52 0x27e640584ee9363 0x6824fdc2b70309 0x7f40fd80630352) (w 0x269608a89a493fb 0x110c22f834d0261 0x2806218884093ff 0x27d2501c2870309)) (q (w 0x203422549f584f2 0x6b43c34a0588ba 0x164e2c98950940f 0x152504c1af01e9) (w 0x282e093812b06a2 0x283616e82df0895 0x20423b5c4310ed5 0xa3416b4a0f941a)))) (q (q (q (w 0xf5c42b80d69423 0x28560cc81fe9427 0x285e00d802103fd 0x8340c24a19911e) (w 0x11a425a4a1b8422 0x146c18c8880943b 0x220428e4a1f8a32 0x287c28383b505be)) (q (w 0x288617083889103 0x13aa511c37908a9 0x202c22d4a258916 0x28a61d78700944f) (w 0xe6c46b80050601 0x28b618c849e9457 0x1732517c49308f9 0x1c4c0c245cd87da))) (q (q (w 0x944c84a31924a 0x28ce13e851c9323 0x28d61f383ed0c21 0x28d430b83e90ce5) (w 0x199c1fa860e946f 0x28ee1fa86049473 0x27b606489ed12a9 0x203422e831512ad)) (q (w 0x28f628d851d08c2 0x28fe11a8089044d 0xc5424d84e703f9 0x170616f85c09483) (w 0x290e51b8a390cd9 0x291630683e90cb9 0x94a523c23504a1 0x9f444d83d7147e)))))) (q (q (q (q (q (w 0xf4c18888669493 0x11602281fa8623 0x9441e9c081044d 0xc5c0144a4b84aa) (w 0x11602281fe949b 0x293e16e84130dc9 0x24aa528c3831395 0x24ae28e8519076a)) (q (w 0x294e4e28a4106dd 0x290a52ac28f10c5 0x163252bc3df0a3a 0x1aec2f7458d8ac2) (w 0x296628182e28d77 0x296e22f83f90e01 0x3fa52ec7e908c1 0xf402a4a5f8126))) (q (q (w 0x25a2530c12b0262 0x1aec2fa40418082 0x25a60b589868d77 0x27224c3ca351471) (w 0xc4c47543818702 0x1d46170875091d7 0x27ca47ec00511f9 0x10142c549c982fe)) (q (w 0x28d63de8a5293e7 0x233a039c10b00e5 0x65447d48cf8036 0x294e15987789473) (w 0x282a531c0210289 0x1c15a8091022a 0x228600188a09417 0x299601284771319)))) (q (q (q (w 0x226a533c27305a1 0x28345134a698fda 0x29ae0648820944f 0x27063ef89c10ffd) (w 0xb5c16a82b713e9 0x89c002819e93eb 0x29be1188a6d9496 0x1b2538c23104a5)) (q (w 0xc041ed4a73808a 0x75c37d899294eb 0x6c12a4a7783c6 0x226c073817494f3) (w 0x29f608a895494f7 0x17c253fc197143d 0x1242244a8183fa 0x11f446f849e8893))) (q (q (w 0x237e535818488fb 0x255606488e512a9 0x1182541c1170285 0x2a1620e845f0fba) (w 0x20aa543c1690bf5 0x502415c2df05c2 0x5844c44a89817e 0x26f40ca80089517)) (q (w 0x2a3e11f8518951b 0x4c2548c0670f35 0x8d41294a938126 0xabc2b94a958a32) (w 0x654067824e952f 0x27a64f484829533 0x14aa472c0c911c9 0x1cca54dc003065a))))) (q (q (q (q (w 0x2396546879911ca 0x106254ec9510ccd 0x7040fd4a9f8ede 0x2a8e15087349543) (w 0x1bc646286f10a49 0x5d2552c3fb1135 0x85c3e14aa78706 0x2aa606382528f87)) (q (w 0x22a2555c4430fd1 0x10e431448a98872 0x14f6033853c955b 0x146a557c02506dd) (w 0xf3c06c48839106 0xf7418787dc9563 0xfb44a847dd87ae 0x29e600e8a789567))) (q (q (w 0xc5618a83130a39 0x2ad6200841501b1 0x2255bc1950401 0x94a55cc04314f2) (w 0x65c1284abb819a 0x170e2e18572957b 0x1b5622986d50ae5 0x125c55fc9631465)) (q (w 0x2b0e107898e9583 0x2b1628c89610a39 0x492563c28d0926 0x5c416b845d035e) (w 0x2b261468518824b 0x912565c0d31335 0x2b245014acd8446 0x251c0044a038a32)))) (q (q (q (w 0x132c2648606928f 0x2b2611282508c0f 0x1522567c48b11f1 0x6e40fd4ad18b8e) (w 0x1fcc42b4ad3830e 0x2cc04f860e8fe7 0x2b560ac85ea8c1f 0x2642491c10f1245)) (q (w 0x43c30c49918006 0x2843244ad78216 0x17ea307c60f0c12 0xd40de464982a6) (w 0x94256cc2990536 0xc1c2c14adb84fa 0xe544d44add88ce 0x28f620a8a3c9353))) (q (q (w 0x19ec32c4adf82ce 0x110c20942098412 0xacc21c86f08cf7 0x1bc60c187ee8567) (w 0xbc6380806505e1 0x161a379c6f30285 0x213a21dc43d0876 0x30c12a47ef87e2)) (q (w 0x21ea570c19b109f 0x440c5487b8332 0x1cb608a872c95c7 0x13da572c06103f9) (w 0x6540ff49db93b6 0x122c28c4ae780ce 0x2bae20a851a95d3 0x16e2517c18f145d))))))) (q (q (q (q (q (q (w 0x1e9c276454f8a9e 0xe0c0b384608b73 0x2dc08a813e95db 0x2bbe4038184827f) (w 0x6f2578c9690e41 0x1bbc09d4af38ac2 0x1ce257bc29d15eb 0xbfa57cc187013a)) (q (w 0xdec2094afb861a 0x2bfe18e802895fb 0x1e32580c2030585 0xea4038800b0612) (w 0x1154292833b005a 0x47409b813508a6 0x14dc2d585dd023e 0xa6c2b8856d0a82))) (q (q (w 0x2e1578103087e 0xb608784310acd 0x1c6118822f0e69 0x47618e831709dd) (w 0x3e407a80190635 0x263218ec237047a 0x131c334433b803a 0x2c0e219896a8753)) (q (w 0x2c1635c805703f9 0x27e2477c4fd11dd 0x102c22e49f9892a 0x27643794b0791ce) (w 0x4c2379c069027e 0x15b43e043b7876e 0x26ac1b64b098aee 0xa1443149ab8d06)))) (q (q (q (w 0x107e0b2841e90c7 0x13b43b3834f05c5 0x9940c482429617 0x99614382d28313) (w 0x1182586c4310a49 0x110c3808b0f8fda 0x110c3f64b118882 0x119a589c45f08c2)) (q (w 0x2c5e2968b158aa2 0x18c258cc8230f8d 0xecc58546318c1e 0x2c6e1ef845a9617) (w 0xe5a58ec38309dd 0xe5e27684ef0986 0x2862261c09d0d19 0x65c4cd8251008a))) (q (q (w 0x287c11a88809433 0x1a3435b829a963f 0xb0c2bb86410ada 0x2e400446b7821e) (w 0x2c8e268865c9643 0x2c96118823704a1 0xcf4593c1cf0a9d 0x16602c86b89653)) (q (w 0xcba0eac1d510ed 0x634525432f808e 0x60418e824e90ef 0x24ac275431d8462) (w 0x122c109886c9257 0x98c30d4b2b84fa 0x2cb61ca879c8c37 0x17c227cc39509f1))))) (q (q (q (q (w 0x13442fb4b2f89a2 0x160419c85269663 0x17c20bec25b02fa 0x7ec2f84b3383fe) (w 0x2cde0db80fa966b 0x2116059884510dd 0x28923dec0610f79 0x80259cc1e303b6)) (q (w 0x134432f4b3b80ce 0x114c1f38600967b 0x2d061f38452967f 0x2cfc5a1c43f0bd9) (w 0x17dc1bc85fe967f 0xf9c08289dc968b 0x1982082c6010bda 0x182a330c4d1099e))) (q (q (w 0xc6420c4b4787d2 0x2d2628d85190766 0x18225a5c2610bd5 0x182a070c79f01c2) (w 0x1812304c79f0f9a 0x1f361e0860f014e 0x2d3621884cf0025 0x2d325a7c7110be1)) (q (w 0x2d462f88b4d89a2 0x17fa144c2890a35 0x2d562f88b538996 0x2d5e26884cb0cc5) (w 0x2d6630082630be5 0x17da5adc43108a9 0x7bc14f4b5d965e 0x7a41614b5f8492)))) (q (q (q (w 0x19042b78577053a 0x10c42294b618a8e 0x19045b2c5a516c7 0x2da6085861e96cf) (w 0xa725b5c1931495 0x7c44b84b6d83e2 0x43c5b086b903da 0x122c28e41ed8552)) (q (w 0x149419c88b092e3 0x21942cb48b18a42 0xc002811a90cb 0x296652c851a96c3) (w 0x13ba5b7c1ab1495 0x56c2f64b71891e 0xecc1dd80f696e7 0x2dde281828896eb))) (q (q (w 0x18a25bccb570be1 0x254098461b8c36 0x2df625e889496f7 0x2dfe111839509f5) (w 0x44608881130a5d 0x14c442182e70155 0x1094214842d085e 0x10cc30e40ab872a)) (q (w 0x105c3d38b7c85cf 0xa0c245851d081e 0x210e0f184ea881f 0xb525bec28f0d9d) (w 0x53c2f64b819112 0x1c9a5c2c5ef1707 0x2c30f45bf8b7e 0x2e1e2d584548e4f)))))) (q (q (q (q (q (w 0x2d7a5c4c96913f5 0x151c2a4856f0a6a 0x2e364b481849717 0x189a5c7c4cf0bf9) (w 0x132c3354b918996 0x5540a9860a9727 0x5540ae8604972b 0x2e5e0a985ea82ab)) (q (w 0x2e6630683f50cc9 0x1662d7854d00b1 0x17b2347c68f08a5 0x206c2f54ad595aa) (w 0x187a5cec10f1737 0x2e5c2f74b9f887e 0xb4c54589fa972f 0x24945c04ba182c2))) (q (q (w 0x2e8e13c86e29703 0x2c8a5d2c3e90c25 0x292a5a8c1e516a2 0x15cc3364ba7964a) (w 0x12dc18a87c69753 0x13f41da85210832 0x2eae2458ae90a3a 0x49c09683bb0131)) (q (w 0x10c440c868c975b 0x2ec62818418975f 0x2d8c2d7854d1739 0xfa40a98b9d81be) (w 0x2544385868c9767 0x2ede2188012976b 0x2c16882b70c41 0x1f4a5dcc185042a)))) (q (q (q (w 0x2eee12a83dd004a 0x226c28c84050935 0x7740974bbd84fa 0x1a3a5dfc2b705a2) (w 0x2e645d74bc18862 0x2f0402c85f69787 0x2f160a980df00b3 0x18025e3c47707b9)) (q (w 0x1a325e4cb6307ea 0x2f265e485af0a9a 0x19725e5c2e10841 0x295c1bc847706d6) (w 0xc845d584530cd6 0x19042f0871b0b4a 0x1a3421883730a8e 0x2eba1bcc44d005a))) (q (q (w 0x2eae2458a3307be 0x5d45d7c2b514cd 0x86e0c188bb0436 0x2eae0a98bab16ad) (w 0x122c49b88ff1465 0x2641a48bbe979b 0xe343b78175030a 0x1f5c02188bb0436)) (q (w 0x2f34004832d0df2 0xde455d8bab13e6 0x2ecc0a980df089a 0x9f40f2886d15b6) (w 0xde604e8adb0042 0x2eae13e8ae90435 0x1d2c4e58b670271 0xf3c5d58bbd09ce))))) (q (q (q (q (w 0x11340f285f901aa 0xf7c13e8519013a 0x8c411a88f51136 0x37c1bc8081044e) (w 0x2f221bccbb302a6 0xde61bc809d02a6 0x8c4537848b157d 0x25145dd4b6784fa)) (q (w 0x139c01285f9107a 0x2a5444d8ae90f9e 0x8540c28235044a 0x9540f28b6711ea) (w 0x141a4a2c27d04a6 0x2efc1ee8b490772 0x11dc042807d0112 0x5d455f8185044e))) (q (q (w 0x94c58f88bb0436 0x7944a2827d04aa 0x2a5455f4085889a 0xbdc4a1421b84fa) (w 0x8942fc8945906e 0x22441b4b6784a6 0x87c5b382271772 0x268c3d34b6784a6)) (q (w 0x67c012883d0bf2 0x2140f28bc516ce 0x95406f81531766 0x20dc1c44b6786f2) (w 0x85425f875f09da 0xc3c21082e1030a 0x95c04483dd07ae 0x9cc2fc844d11f6)))) (q (q (q (w 0x37c1bc808516ce 0xeac3d34b679766 0x20dc17b883d07b6 0x1f6c4d1839a9757) (w 0x2cc45d5819f000a 0xde42fc8b6703ca 0x79431f47db9766 0xde4042805896cf)) (q (w 0x16606f81531766 0xeac25686970df1 0x20dc17b83db1296 0x2142268b9300b2) (w 0x1f6c06f8bb306f2 0x2161d4866a80b3 0x1663ed805916cd 0xbdc4a588ed0d49))) (q (q (w 0x26cc55787ce86f3 0x6045b543a991f6 0x1a9627f85228d2f 0x115c30085a70e36) (w 0x13bc2cc8373096e 0x54c52581ab157e 0x85c16882a10302 0x1a5c31f805904f2)) (q (w 0x1f6e02c827903ca 0x292c0d58a330c01 0xfd41ef82790302 0x1a5a02cc0590fb6) (w 0x60456041ab84f2 0xbdc1ed47db84f2 0x2abe26586789297 0xf5c1ee830f0841))))))))) (q (q (q (q (q (q (q (q (w 0x21b40d382d09583 0x2a941cd4b6b84a2 0x17ba552c089147e 0x2ece2f5805980b2) (w 0x204e01183cf1025 0xb5c0ed8b8d1705 0xb3a5c1c14905a6 0x17aa5c6c16b124a)) (q (w 0x86c11f893101ce 0x122c5748a33157e 0x87c00585ec9773 0x1534346809d04a6) (w 0x5ac3b584530b5e 0x2ecc22681e51176 0x1a5c02c8bb9177b 0x2e265c48b90977f))) (q (q (w 0x2efc0a4814f1262 0x1a5c02c8bb91766 0x2ee64e586b89723 0x2ee45d581050bf1) (w 0x1534346809d04aa 0x249c3b584530b5e 0x2e4434b844d03ca 0x17ac5c180590bd6)) (q (w 0x1852082c69700b2 0x2e241694b838996 0x2e0c5de8149029e 0x41634b8059020a) (w 0x1b52410c0b91041 0x122c5194b83855e 0x2eac10f87269713 0x17e40638aa904aa)))) (q (q (q (w 0x2e14268860107ce 0x1640f285eb124e 0x1a5c08283df1712 0x259411f88f48e4f) (w 0x1dbc41e8b569723 0x2e44525850708ee 0xf7c28d8a3303ca 0x2eae0828727089a)) (q (w 0xe6c0148097044d 0x240c1eb88ed0112 0xf9c5c980c71552 0x2ecc34b83df0c02) (w 0x25e5d581050e4e 0xf5c07c83b10eb1 0x292a082c0c71552 0x25c5c747279102))) (q (q (w 0x1d66012819e812f 0x17ba440ca6d10d9 0x9ec2f54097812e 0x26ea02cc059012e) (w 0x25e0018a790232 0x256a3d1c17f0f45 0xc5418787c70942 0x86c1da80d30832)) (q (w 0x240e5c4848b15d2 0xf2417286ff06e1 0x256e45686208dff 0x27406488550dfd) (w 0x17c3d3836c8dff 0x1d8411983bf0012 0x29b61ce8855044e 0xefc10a84bf0b71))))) (q (q (q (q (w 0x1f4044850511be 0x1bfc1298a6d14d6 0x163c374871b12b6 0x16bc2d285a70a72) (w 0x290c20d845316a2 0x111c3b581ab11fa 0x1f622680591206 0x16bc29c85a30bd9)) (q (w 0x11343b58ad50d1e 0xefe0698253043e 0x6ac5d08ad500fa 0x1f622680591206) (w 0x34c55283a91775 0x14e45a6895a8a0b 0x1c6c2d286e90b5e 0x11343b584530b4e))) (q (q (w 0xf7c27385050b73 0x2b54168889b0a32 0x29ac54582310ec2 0x7943ed888110da) (w 0x2202282c07d00b2 0x58454582d7042e 0x113452185b88d1f 0x67c53580968b73)) (q (w 0x16e406982551102 0x14143478ad50f4a 0x1f603e805903ca 0x25e30a83e90cd5) (w 0x14161b9836f1689 0x18822dcc1170e3d 0x712310c60307d2 0x1a5c5b3468f8f6e)))) (q (q (q (w 0x1640f281611176 0x2a945e346ff80fa 0x34c12982550436 0x1ede26880128e3f) (w 0x14e4374871b12b6 0x114c2d785a50b4e 0x168a3edc44d0ed6 0x141409e8253043e)) (q (w 0x179429c85ab08aa 0x2b5415785250bce 0x2e4452584770c42 0xf7c52b851b09fa) (w 0x2b5402c871f0fb6 0x1f434b88bb08d6 0x1bfc226876b03ca 0x17963db8b928a0b))) (q (q (w 0x141437f83bf00b1 0xefc52185e4877f 0x1134235876b0a0a 0x18fc37f8ad500fa) (w 0x26f203ec07d03ca 0x5121dfc0090336 0x29f405f81411572 0xc7429f450582ca)) (q (w 0x59428282d305ae 0x1f602c807d017e 0xb52282c05f0d51 0x61429fc2151086) (w 0x22289c513090a 0x1796021806f1292 0x1bfe002819f13d9 0x1ebc38fc8ad0c51)))))) (q (q (q (q (q (w 0x169437485a70e36 0x1dac22a85af0a72 0x22b44fb47af889a 0x14e4374871b0f5e) (w 0x11542d785a50b4e 0x13b42758373090a 0x11343b58185097e 0x9f413d827304b2)) (q (w 0x1f4166814904f2 0x2f023d7c05902c2 0x1ebc5a947b78b4a 0x9cc423875e8f5f) (w 0x1d2615b87488fb7 0x210e13c82731701 0x1c6c34985130e3d 0x169c2d485390dd2))) (q (q (w 0x1dac22985af0b4a 0x9e4139844d1486 0x9ec13e8ad50f5e 0x512289c07d04b2) (w 0x179606981410bca 0x179403e88430a25 0x79402c87af11fa 0xec4fd8bac908f)) (q (w 0x29f400481170286 0x211e4238b5291bf 0x144c03e87af1085 0x1bfc4d981448a27) (w 0x144c31f46ff81a6 0x7943d788470dfe 0x16603e827900b2 0x1f3203ec1e50411)))) (q (q (q (w 0x57c09f42098482 0x144e13b8a94827f 0x2b1a37fc1831415 0xa2c09247af8302) (w 0x1f3624b8b2a824b 0x20aa421c23714e1 0x8dc18e482b8756 0x211e16f89f8863b)) (q (w 0x2afa005c14f0015 0xb7c178414f84fa 0x1bfe0b086fe85e3 0x114a481c313122d) (w 0xb7c51049179686 0x27b627f87f892b7 0x27e630a86790cd6 0x233e467801f1285))) (q (q (w 0x8124a1c2170c7d 0x2e8c0c242058216 0x60413c8b6e93f7 0x72c14c49b19362) (w 0x288602c8a869417 0x17aa52bc0590bf5 0x1e444f54a6b87da 0x22a43094a6d8c32)) (q (w 0x180a454c7650c4a 0x2ed40508a7193d6 0x120a536ca6d09fe 0x29b241ec83d095a) (w 0x1804535c5f914d6 0x52452b816f02e2 0x28441a4a219442 0x122c4bf8b8894db))))) (q (q (q (q (w 0x28842658b8f0bfe 0x25541df4a2194ae 0x2a1e4f58622877f 0x22ea54ac0cf0f59) (w 0xfb453846978d2e 0x22b43134a7189fe 0x132c29c86e90e36 0x14442eb85cf0ba2)) (q (w 0x237c55784ff14e2 0x96447e88cd1726 0x79434b827304f2 0x173e5108a5716ce) (w 0x48c4f880170051 0x48e5d180bf149e 0xb4c16a82731111 0x28842e785d19746))) (q (q (w 0xb5c0ed89fa8baf 0x27ac30f48cd9442 0x27c633284ff11bf 0x2a141c18b2309a2) (w 0x48c4668a8b141e 0x295c51085cf0bae 0x2a141c189f0919b 0x13445c089f1941e)) (q (w 0x2a141c18b2293f7 0x9cc4fd8925141e 0x295c2e781231746 0x48e46685d71442) (w 0xede22083b708b9 0x173e31b814b0c4d 0x17ba2ebc41308c1 0x52c2f648cd8246)))) (q (q (q (w 0x48c53589fb8bd6 0x103447348cd919a 0x28842e848e788ba 0x2db409d45d196a6) (w 0x43c2cb854d0a72 0x290c30880a1153a 0x22e2535c6670c66 0x27c43364a718e92)) (q (w 0xa845358a71119a 0x2e8c09180590ba2 0x48e2688b531442 0x61427f82b5150d) (w 0x17465d186730cce 0x10ac17285df0a49 0x237c1c1845f0e9a 0xf7c04e82a109fe))) (q (q (w 0x30c01480ff081a 0xae411e8a4f063a 0x16416b81db0ba2 0x2e8c26882d30bf2) (w 0x2d4c091827b1442 0x9ec16989250c02 0x28845a98ba30246 0x6040d8814e8247)) (q (w 0x6c40f288ba8363 0x48c510827d05ae 0x8fc3e685188ba3 0x22022efc27d0462) (w 0x17442ef814f0916 0x9f449882d70362 0x48e51081e50246 0x17c20a7c10b0c49))))))) (q (q (q (q (q (q (w 0x9e4091818110ee 0x19e426386768363 0x19b60cb847c8ba3 0x1f3626484c7176d) (w 0x1c6c3e68a970c4d 0x22063b584530b4e 0x1f3431b8b9d0c29 0x290c0a4888102c2)) (q (w 0x131c33747cd810a 0x1f363e688cd8ce2 0x212440c8810109 0x188a042c88107ce) (w 0x214333888193c6 0x5243e6882f010b 0x19d4266866291bf 0x237c30049f18cfa))) (q (q (w 0x237c13d87cc91bf 0x153435c47cd8c02 0x2d1422a87290b5e 0x20bc4e8876b0292) (w 0x4f400480d900c2 0x6144cd8a791592 0x7ec02b820b059a 0x65c23e84af0e22)) (q (w 0x6c409185f10f9a 0x19fe33f85fe88fb 0x18d23e6ca970c05 0x22a626386691152) (w 0x20406c48df8bfe 0xb344cd825114f2 0x19b4257871103f6 0x5a433f85f1032e)))) (q (q (q (w 0x6c4091847d02e2 0x24940a4808488fb 0x65c5d34a218ba2 0x48c2f88a2114d7) (w 0x6c623e82c90362 0x17c246fc8df0ba1 0x5c40b488df1432 0xb2416581b102de)) (q (w 0x17c20d8c12308fa 0x84c3ed447d8e6a 0x6c43e185f10e6a 0xd9c4f447db8246) (w 0x12bc4da84ed0906 0x7ec0ff818503b2 0x1cd40cb821304e6 0x48c3e187db0be2))) (q (q (w 0x1c6c11541d98362 0x13342d3861f173e 0x197a3e1c5fd122e 0x1f0c3edc66f099a) (w 0x17c425589c10f87 0x1f0a46fc4b70246 0x17c446f81fd00d2 0x17c454c84b70246)) (q (w 0x1d4a46fc1490246 0x26d62f3854d0272 0xae403888df02e9 0x17c4165875f03c6) (w 0xb243d28a430246 0x61246fc1b103b2 0x237c15a82b710ee 0xb2409185f114d6))))) (q (q (q (q (w 0x29e459048df83b2 0x93e0ff8045049e 0x27060fe84ab0a55 0x270403088210011) (w 0x12dc12781950f86 0x29ac3af81e30572 0x47608e80288f87 0x2429380611369)) (q (w 0x12a40fe876b00ae 0x47407d809d0172 0x1f0c1ef824f032a 0x78c15c8071047a) (w 0x5ac3d2875f096e 0x17c453588df02ca 0x76415082c90596 0x4760d881490246))) (q (q (w 0x200455389c509dd 0x1142558a7900da 0x289a127c1fb03fe 0xb2e24e82df0ece) (w 0x17f2255caa709de 0x36412947c3899a 0x12a40fe806d000e 0x1c412781950956)) (q (w 0x1e943af81e30572 0x84c0ec82c914d6 0x5bc0b881690be2 0x47609181b1023a) (w 0x17444668ad50109 0x76613982d28363 0x82c10781850e9e 0xb265c285fa849f)))) (q (q (q (w 0xc7405f85d1010a 0x6c413d82d30572 0x6c2042c20b049e 0xae413d81d70df6) (w 0x21440382d505ae 0x207c45c82d2810b 0x27d4105820f010a 0x47409185f1010a)) (q (w 0x6c60308a9a810b 0xc762308a4d01fd 0x48c2f8824f0cfd 0x173c4a946fb823a) (w 0x185402b80690c6e 0x27c426387bb0cd6 0x2ea41f687cc8b9f 0x1a4c26389f88e9f))) (q (q (w 0x1174215874f0bc6 0x173e15085cf07be 0x27c43dd80691151 0x174415c85cf0cea) (w 0x17c40428851056e 0x96416a88070246 0x47437d82d704f6 0x65c25781fa810b)) (q (w 0xb5c13c80850cda 0x47409185f10df6 0x17c41098aee810b 0x29dc2f845cf9746) (w 0x2142e7821505aa 0x1c4a042c123023a 0x69c45d411d856e 0x7f40dc829c8247)))))) (q (q (q (q (q (w 0x28740fb836c8ceb 0x1bee0c0887683ef 0x27fa389c16f0bf5 0x1d3e3f484431192) (w 0x16123e6c4cb0be1 0x187c5b48835055e 0x87c03084c90e52 0x94453c809d111e)) (q (w 0x7ec1668acb1336 0x65c33684af0e22 0x6ac0a480850f9a 0xa6a2c2c5ff0cfe) (w 0x19fa40fc2af0206 0x1792428c5850d2e 0x92c3f845e591fa 0x92e17b84810ea2))) (q (q (w 0x19c41258a0f093d 0x17c402c84cb16ae 0x19fc042885104f2 0x75c36e424b8b0a) (w 0x93c16b82d503f6 0x19fc2c2824b032e 0x17c402c87130497 0x203447682e2893f)) (q (w 0xb540ee83b70e9e 0x9ec2fd8185056e 0x1640d5869704e6 0x19fc125849f0be2) (w 0x7640c2449f810a 0x83c50c41d9924a 0x13245e1458584f2 0x43c42546978bf6)))) (q (q (q (w 0x19c4345874f968a 0x205c03085ef0d2e 0x5840b5899b013a 0x93c166814902de) (w 0x92c257871103f6 0x2140cb85850cda 0x412125c49f0cfe 0x17c2082c27b0806)) (q (w 0x1d240ec424f971e 0x294439f89ca83b3 0x20dc32f427b80ae 0x13fc45384d1071e) (w 0x21406981690c46 0x127e2f88059049e 0x179c41b854d0985 0x1dac4538573071e))) (q (q (w 0x13fc15784d10cbe 0x17c402c86330c46 0xe0c41e88008cdb 0x10e454b469785ee) (w 0x134434b85f68e7f 0x93c042849f0cda 0x1c4c2f881490496 0x1c7a24fc5f100b2)) (q (w 0x151c2b7873b0e36 0x18e413d8103026e 0x19cc0b781690c52 0x52424f864300b2) (w 0x127e125824f010a 0x1cfa321c2c90cd9 0x187c4fd81370a8a 0x134434b862f139e))))) (q (q (q (q (w 0x1794321810504f6 0x92c042824f093e 0x93c24f81ab03b2 0x4162f886010496) (w 0x6ae0c082790f45 0xe2403484a903f9 0x26c427786c50d8e 0x76610980d302d2)) (q (w 0x1c41398aa902e9 0x1d7c0ec84bf030a 0x21408282130356 0x1a9438f41758496) (w 0x4e42a3856f0e76 0xa8404e89b50ea6 0x299c255805704a6 0x6140fe807104e6))) (q (q (w 0x5d40b889c90952 0x6ac3af84b703b2 0x21412581050426 0x9e437d40858292) (w 0x12fc5d7818482eb 0x84c0ba875f010a 0x173a042c24b020a 0x5d43af8085127a)) (q (w 0x92c082821303ca 0x9cc0e08184810b 0x65c0fd85851432 0x92c0828213010a) (w 0x416452886c810b 0xa620bac9fb0bdd 0xf9c33841d98372 0xb5a125c6790cd6)))) (q (q (q (w 0x5543164279841e 0x131c32c4155972a 0x77c3b6427b8cae 0x1840fe8a1d06da) (w 0x18d224fc1c3065a 0x236c58644ab898e 0x22447d45458862 0x564305458584ae)) (q (w 0x45c0a2861d017e 0x17e20acc0430292 0x173e1ef83e707ae 0x180a2f2c7a90faa) (w 0x14c2321c117017e 0xe8e21384250746 0x274063868d0c09 0x15fc34984de8cd7))) (q (q (w 0x227a26fc5af0b52 0x137c22b84e109ba 0x3e418d80f489bb 0x137e29c86748637) (w 0x1d7434c858b05c5 0x19b602e86be8b17 0x2a2233ac0c90e65 0xeac53a469782be)) (q (w 0x1a9a352c39b05be 0x34c33546a7809a 0x1c7e1f38b4c8cd7 0x1f4a3d1c5f10bf2) (w 0x7b431a46a58d4a 0x17c43e780d30f53 0x1e8c3eac4cf0cae 0x1e8e00380850be2)))))))) (q (q (q (q (q (q (q (w 0x2aa3f8c1770255 0x2c42fe84cd021e 0x254404e87310ea6 0x2d8c2d2858f0dd2) (w 0xac2fc83e70362 0xdb415184b48057 0x2ae0e1832d00c2 0x2c63a987c31785)) (q (w 0xa8e34484cd1731 0x274058c0c70161 0xac33680ab0d4a 0x1c33f84690f46) (w 0x19b615485448057 0x20f632b875389fe 0x173a425c5f1099e 0x212c00480cd0b66))) (q (q (w 0x17c4015871f0bf2 0x19b432945b3810a 0x1e4427a466d89fe 0x21042d2810f0baa) (w 0xe54238843108a6 0xf142c78b6489eb 0x1334336867509ea 0xac2d983e70012)) (q (w 0xf9c41e80850bf2 0x24b227ac0850bf2 0x1434288846d04b2 0x16942d485d50d26) (w 0x10c427f845308db 0x33427f846c8a23 0x81c32b446d88a6 0x114c2d3871b08da)))) (q (q (q (w 0x612103c0850862 0x81c004446d844a 0x1de2103c4f50056 0x19d621884ff0552) (w 0x9d42c584c10309 0xfd433a860b0ca6 0x19d432b44c184b2 0x11a404284c1099a)) (q (w 0x161455d818d04b2 0x33410385cf0112 0x16cc01584f50012 0x8440c681fa8057) (w 0x130625f8992840f 0x17da27ac4cf0cad 0x224439458b899a 0x16ce3d3836a8113))) (q (q (w 0x19ac06386410f6d 0xe5450045cf8d4a 0x133449086568cd7 0x17c40fe82030cda) (w 0x10c2fc8a9b0e3e 0x19b6042802b0092 0x21400387d50be1 0x34c05846758cda)) (q (w 0x19d405586a5013a 0x11a433f80070cda 0x1e8c05585ce8163 0x2c41f383f50bf2) (w 0x2ae33f8469000e 0x1fc3a985110cad 0xac04280ab0012 0xae01580ab0bca))))) (q (q (q (q (w 0x2fc055c15d0bd5 0x1aec0a481410bea 0x2c6015844d010a 0x5140ad815d0c85) (w 0x5660a4804302b2 0x4540adcb730be9 0x2c435d81590012 0xae015844d010a)) (q (w 0x1a8c14d40b18c02 0x5662be85710582 0x5120aec1630231 0xe6c3f543f582c6) (w 0x233a288c0051346 0x11c1b745cf800a 0x26604c812e8bcb 0x24d2321c9030715))) (q (q (w 0x207c30f466d80be 0x4043e046758c5e 0x1c7e19387e88d47 0x1832104c2090c61) (w 0x55c2f6463187da 0x1e8e05e87ac8ea7 0x1de217ac2f507a9 0x147428b825909fa)) (q (w 0x1ede0b3845c87ab 0x122c28182930a39 0x11723eac87d10ea 0x25cc22e47eb82d2) (w 0xee44488868907b 0x1b72425c401075a 0x1dce16b82d50ee6 0x17aa428c065028d)))) (q (q (q (w 0x182432248738ea6 0x21d60a685ec8c13 0x166c43bc10f0849 0x1924319489f8d1a) (w 0x2452324cb970c22 0x18b2452c2030afe 0x52e30e860b0296 0x2a2a454c1510c05)) (q (w 0x16ac22948b9850e 0x233e10685f09193 0x236e16e82df0889 0x2842055c0ab0bf5) (w 0x96444148df842e 0x16c61a485b09107 0x24b632984cd0cad 0x1f9249ac74915dd))) (q (q (w 0x13aa1a7c349069e 0x125c48e485f90be 0x24f60eb868e923b 0x2c4a4c9c2831551) (w 0x53445449a382de 0x22a62648678829b 0x9e24d8c20f1421 0x26d60c282798516)) (q (w 0x3da4e0c969023a 0x17c2046c08d0176 0x2ac2fa49c58386 0x27a656b829a9393) (w 0x189a359c6b30cb1 0x55c30c49f58992 0x52e0a5814d0c0a 0x100c0a6c8730be9)))))) (q (q (q (q (q (w 0x187c462862e82af 0x27e61d687dc918b 0xbf617e81990905 0x219a4fdc09f0bd5) (w 0x5024ffc3ad0766 0x125c2744a0182f2 0x21d643a85ee9443 0x219e43389ff1455)) (q (w 0x168a4ffc4ff0cc9 0x23b239fc73f0f56 0x1a7a3d5c9731556 0x115234fc36106b2) (w 0x15342d2813706ba 0x1a7c21385a10dd2 0x96410f878886bb 0x1a7e0cb899b04ae))) (q (q (w 0x257a3c4c01b156d 0xa1c01b4a27892e 0xa344b18a26806f 0x18aa146c181092e) (w 0x1872104c60f0412 0x84c2f8460f82c6 0x28ae157873892c7 0xf2a526c215072d)) (q (w 0xabc3124a518e16 0x29ae537886c94cf 0x25aa537c01d0341 0xcec0fe4a718dda) (w 0xe54462433b83f6 0x6c2e7465d8cba 0x231611d82928b9f 0x1c061bf884b0e01)))) (q (q (q (w 0x212e13b8a470a35 0x296253acb0b08c1 0x89455d4a5991fe 0x336066875a94ef) (w 0xbaa4b6c0d512d9 0xbae28e851b092a 0x2a1e17185030309 0x1bea081c103026d)) (q (w 0x291c5744a97835a 0x1c06c4a4784ee 0x1dc3c64a998006 0x77c41640778742) (w 0x12fc51243a1912a 0x2a9e41c8140954b 0x2abe094868101fd 0x112255bca330109))) (q (q (w 0x5940a04449800e 0x2afe59d87929573 0x2acc27f870d0ff1 0x195421c860e8e1b) (w 0x88c422460f8862 0x2b1e38383c88ff3 0x17c2565c3950851 0x166c2144b218422)) (q (w 0x122c4bf887c9647 0x2d3654685f09657 0x25da482c48b1209 0x21625a8c1850382) (w 0xe043d382e3112a 0x2db610085f096cb 0x2dbe30580a70c89 0x7460e881cb0539))))) (q (q (q (q (w 0x1cda070c0e10c11 0x1efc2f846098446 0x1efe50d85f08e6f 0x23ea50dc3950849) (w 0x11ea5b9c005019e 0xf1a23dc879061a 0x6f21e3c3ed0142 0xe419983250b1a)) (q (w 0xa6c43b84290392 0x172429c859f053e 0xc9608784fb0b96 0x6363b1818d14e5) (w 0x239a2c6c5c10fed 0x26a2e0ca4f12e6 0x8dc547409b8776 0x7e00f82fe90f3))) (q (q (w 0x145e28b88c50a39 0x23160fe8a6f03f5 0x1f8a473c433084d 0x2afc10047e38302) (w 0x11fc186801e94df 0x123c0c78b7103fe 0x17060b685c0803f 0x26a2539c9410309)) (q (w 0x2cc4e68acd0a16 0x171c38485a10ad6 0x17c22e3c3950b3a 0x281c16949cd9676) (w 0x1c644a84a8f85aa 0x239a55fc3e908ae 0x2c2c22f48e78216 0xc3e18789329703)))) (q (q (q (w 0x11825c9c36d06de 0xdb41b7845f061e 0x21ac2008866861f 0x5c078802690d7) (w 0xc7c240836f0352 0x124417784610a3a 0x230421240278822 0x11610e804481e3)) (q (w 0x180218fcb950ca9 0x207a208c5eb04ce 0x8444c744818dde 0x263e26485f69183) (w 0xf24383c7071599 0x1c163828912972b 0x1245204b9d959a 0x6c241fc069107e))) (q (q (w 0x9dc472883f0d7e 0xe3235fc18100d2 0xc6424d43138626 0x20fe39385190302) (w 0x1aa520c4bd16c9 0x1a045854b65800e 0x100457580d89617 0x2d165a285fa973f)) (q (w 0x18443198151063d 0x1b9c586415582aa 0x11643b4431f8586 0x25c33846e786de) (w 0x2e7e5cf851a812f 0xc0a5d0c4310c65 0x133c3374ba9879e 0x2eb60b282d69757))))))) (q (q (q (q (q (q (w 0x2ebe1ca8431113d 0x18cc53686ef13d1 0x199e30886670c46 0x1a436d807f0289) (w 0x6c40e1871093d3 0x1e6603480d30f32 0x14644e383b50d55 0xc03486bf156e)) (q (w 0xed6042827d11ca 0x29b60738ab10dcd 0x2adc3fd89f31469 0x840cb81f914da) (w 0x65c2f84ab1810a 0x1e4e00d87929767 0x954129899b163d 0x19f25dbc08504fa))) (q (q (w 0x65c33e4bb99432 0x1d3c32f467d8cc6 0x1e2409e8ab50c5e 0x126c24184af0e22) (w 0x204c28c81490632 0x212c11a893107be 0x9f41078721164a 0x21456d8081013a)) (q (w 0x9f4331867d1772 0x1c9a241cbb7010a 0xb445d38a7f047e 0x126e042827d1432) (w 0x1aaa1dac0d30769 0x19f651a8ab7138e 0xed433e8abb1561 0x1c9c11f85031262)))) (q (q (q (w 0x65c53f81f503f2 0x21413e8021049a 0x1a9c0b48a9e876b 0x8c17b800914da) (w 0x1e4c07382010dce 0x8d428c883f0632 0x292c04089311096 0x9f41da8adb174e)) (q (w 0x2edc241849b010a 0xdc41a0836e876b 0x146423b86e68907 0x126e042827d1136) (w 0x132c31389eb0e81 0x5bc373c8910cfb 0x120c171838d075e 0x2adc248847706de))) (q (q (w 0x24c424d84fd12c2 0x69c235818503b6 0x17c4042827d020a 0xebc3734711849a) (w 0x11dc27e848305c6 0x17c455b889b0922 0x9f416882b708d6 0x141c24d46e7810a)) (q (w 0x64c0c286e70816 0x21413e871105ae 0x1b9e2f880590bf6 0x1c4e0bf87130571) (w 0xb5c16886e710da 0x164042827d0e22 0x22ea373c24d0be2 0x21413e8b910936))))) (q (q (q (q (w 0x1b9c0c0819f0302 0x1c4c16b449b8042 0x9f45b587b310da 0x93401085f100b2) (w 0x1be451488908dcf 0x1d1455a8b9f1532 0x1ac00380470bf6 0x9f40c988bb027a)) (q (w 0x8fc37347118042 0x9f43888b6b143e 0x126c12685f100b2 0x120441a449b810a) (w 0x29e401186aa8903 0x1d8444d8b9f0816 0x23d44b28a4a8817 0x1b9e24d808504fa))) (q (q (w 0x204042827d0815 0x9f45d386e68817 0x292224dc49b010a 0xb5a373c0850802) (w 0x13f433e41238246 0x1d2c0b784591136 0x11ac37385f10246 0x2c7c10d84770336)) (q (w 0x9f424d825504a6 0x9540918169010a 0x17ec042827d0936 0xed42fb85f100b2) (w 0x86e0b48ab48247 0x2dcc09e8ba906dd 0x9cc59282d2876b 0x9cc44482d684e7)))) (q (q (q (w 0xed420585fa84e7 0xf4c59288f509ce 0x226c28c849504e6 0x954040876115d2) (w 0x21402c827d15b6 0x139c1d440598246 0x89411a851315d2 0x1d2a040c27d049a)) (q (w 0x2433680d9079e 0xdb2073c7a701ce 0x1c064806b094e 0x140c3d3889501ce) (w 0x4140108b8915d2 0x20613e808104a6 0x8c411f8ae910d9 0x20613e808111ea))) (q (q (w 0x23d40c28b3914d5 0xb5a073c88904fa 0x39c04089310bbe 0x17c402c808504fa) (w 0x1d6443f40598246 0xa340424081833e 0x17dc091805901cf 0xb5c2ef888880b3)) (q (w 0x41613e8ba31262 0x89643b84f31619 0x15bc39d871b0536 0x10c435c810f0a8e) (w 0x9ce13e8084849b 0xad412986bf14f5 0x1cd40388879047e 0x84c1398a1905ae)))))) (q (q (q (q (q (w 0xd9450e43a9810a 0x75c3dd81e309da 0x286439a83a9030a 0x39e073821304e6) (w 0x2c7425e8a690595 0x61411f838309da 0x5bc27681e30356 0xb5c50c80e70706)) (q (w 0x84c2fb82730e6a 0x17c202cc12300b2 0x64404040e7832a 0x6ae43a85f48247) (w 0x9a139c2e1121d 0x9d4410402786fe 0xea60af872c8597 0x1d2a1a7c2dd069d))) (q (q (w 0x84400f43b58006 0x5f615e817c803f 0x287427584750969 0x7ec25f8977008e) (w 0xaa1e9c20d0382 0x83c0c6402b8a12 0x102e245892a831b 0x18aa23bc7230be1)) (q (w 0xb6c0c5449b8f62 0xb6e3a185f08317 0xd2e341834b06d9 0x188a273c16f08b9) (w 0xe5444f44f38216 0x12ae25586368a13 0x177e10587bb05a9 0x17fa315c39512d5)))) (q (q (q (w 0x1a0e02c867d8992 0x12d235fcb2f00b1 0x12fc0e084ed132a 0xd5c5628185092a) (w 0x2864234828d00b2 0x295c2f886830426 0x60c373c08504fa 0x8fc53d82528e23)) (q (w 0x1cd415c80710e27 0x295c2f8821305ae 0x1c44341808504fa 0xad40c681848e4f) (w 0x1641ab8a790e4e 0x1a0c52b85f10e6a 0x636388808504fa 0x61403882b50e25))) (q (q (w 0x1cd4388818d0ec6 0x295c2f8821305ae 0x636042827d0d06 0x34c20c895b1305) (w 0x8fc12984951136 0x1eec0c2807110f2 0x1cd402c835703fa 0x6340b087a502ca)) (q (w 0x295c2f8821305ae 0x1256341808504fa 0x4f412980710dcd 0x84c16b818d092a) (w 0x1a0c13e8a570be2 0x1c4113418d810a 0xe1417540718d06 0x86c06c886b0ab6))))) (q (q (q (q (w 0x1b4003807104a6 0x211c16b8a1902d2 0x1a0c02c83570426 0x9f453c818d0e8a) (w 0x4140424071810a 0x84c59740d98d06 0x25da02cc68300b2 0x23d40eb868300e2)) (q (w 0x1afc082c08500b2 0x23d4118816f0572 0x2140c680d900b2 0x28cc22c84ee8437) (w 0x1640c680d90d06 0x11644c14227810a 0x1c411f81fd1136 0x89c24b8589030a))) (q (q (w 0x23d40c680d90d06 0x94c128802100b2 0x1c6042827d0436 0x1c40bf810510d9) (w 0x1a0c02c821b0816 0x4da02cc08504fa 0x18ba038c4250b36 0x7044624085821e)) (q (w 0x4160d3887081b3 0x1b6002800700d9 0x19920c6c49b0c71 0x98c48941a79152) (w 0x89e41981368437 0x8c633284cd0ced 0x29ba13ec2a90ded 0x65c05c888f0386)))) (q (q (q (w 0x5e215cc99b157a 0xe0c3534459822a 0x9c4ab845a892b 0xe0c1398b2b12fe) (w 0x105c48840278916 0xecc340895884e7 0x56e0ad85fa8767 0x52405e80170289)) (q (w 0x2f625e8a20802f 0x114c22b83770875 0x8b40e7852c86ef 0xb0c16081a50a4e) (w 0xa6401a88f2839f 0x9c431c422d8536 0x2aa4069843b8c0a 0x1f8224bc25904a6))) (q (q (w 0x14b617687a70bca 0x156e24583b31215 0x17322c4c2230e7d 0xa0c575459b872a) (w 0x100436b88668bcb 0x1a0e266860c8d03 0x3da353c58b0bf9 0xf1a07ec0fd0472)) (q (w 0x22ac09a43c78e16 0x1b9e2cf81588d7f 0x1bde30f82a70ca5 0x1f02385c21716e1) (w 0x151c2b78acd1116 0x1852388c5490a6a 0x1642f947138992 0x1d061ef8b628e4f)))))))))) (q (q (q (q (q (q (w 0x1be41b78047128d 0x5442f5404785b2 0x1d161708a4085b3 0x1a641fe83270b65) (w 0x1d66449829c8e9f 0x213a0dbc1b715fd 0x17042f547638506 0x21da3c4c5f502a2)) (q (w 0x25e22e3c3950b8e 0x13fc4d44793865a 0x16bc29c82988f63 0x1eee0318a148f67) (w 0x5523f0c0590be9 0x204e02c8149152a 0x10a61ca810f0851 0xf12410c0cf10a1))) (q (q (w 0xeac07b483387be 0x127418c86d6906b 0x2b9c2f843198932 0x20fe59686008933) (w 0x211e588895d08b9 0x27bc0c2484f9626 0x199a436c067032a 0x21c63b582a90e5e)) (q (w 0x6540ff8a9710d9 0x2d243f8486d80ce 0x8cc11a8b2500b2 0x2a340ca8b6104a2) (w 0xc002886d04ee 0xfa424086048467 0xaa443886670c42 0x80c2fc87e10466)))) (q (q (q (w 0x14546881303fe 0x94410f8255013a 0xc0ca886d04ee 0x8ce0ca876300ce) (w 0xc5428d83bd05c5 0x204241841701f6 0x7411982830186 0x6401281910336)) (q (w 0x122c3c140198ec6 0x113411987cc803b 0x64600e85fe804b 0x18dc33889070c29) (w 0xc40b8510846b 0xc540128190862b 0x43c11a40258bf6 0x61204bc637012e))) (q (q (w 0x66c59d81c11096 0x25745aa87830926 0x25c2fc4191803a 0x640aa85f10996) (w 0x1641b981910466 0x7418a819b16e6 0xee42f281728033 0x223422d8975003b)) (q (w 0x9449c82e30fda 0x1e0c2488b730032 0x6602c819b05f6 0x1d8414180c304a5) (w 0x96002828315d6 0x25e48986870d19 0x21841b880670c7d 0x2b2c1e5832105ca))))) (q (q (q (q (w 0x151c39d85f9072a 0x5ce00c85490e12 0x2b2c30a832110c1 0x5cc0508613098e) (w 0x642fc85470e76 0x6460028a3882e7 0x17e408781731735 0x644259885c82e7)) (q (w 0x66e03381951676 0x9400c81730c69 0x5ce0cd85f1099e 0x5cc0a4884f0295) (w 0x25b2012c02500b2 0x574410414b8802 0x140018025152a 0x6c3cd40258296))) (q (q (w 0xa0404088fa8297 0x9411980050032 0x48c12a40818296 0x8cc00c814b0102) (w 0x24e447f4081804a 0x206040896d05f2 0x2041be88ff12d9 0x204119824e8103)) (q (w 0x2d9c040c019004a 0xbe43b440198032 0x94033823312da 0x642f840258102) (w 0xec441a4019804a 0x2064c38898804b 0x187a091c0590355 0x17543ce415d8f86)))) (q (q (q (w 0x5ce5ce85770786 0x66e22f8afd08b9 0x8ce26d84e111ed 0x2ae211ac6df1225) (w 0x120c17142fb8182 0x12462008460877b 0x2a0a1dec2f70779 0x2e94337449382c2)) (q (w 0x95c08281d489b7 0x58c53e4105951a 0x95e0b38a8883ab 0x2282082c1f50209) (w 0x3440a2814702c2 0x199e0b089a483eb 0x11fa343c13d07b9 0x994547447f8946))) (q (q (w 0x128e03281f484cb 0x16fe3a489690b7d 0x117a36fcb810dad 0x45c2ab476194ea) (w 0x1da64ce81fe8ec7 0x40e40f86ef0205 0x6f425d85610b79 0x12ee0b8819a837b)) (q (w 0x11ea2b0c28304a5 0x1c522dec3a10916 0x2fc4cd422f845e 0x1e6e1098bac8f07) (w 0xdba3e6c16b04f1 0x1a623f8c1ff14ca 0x13943b64345868a 0x1f7c40e84b503be)))))) (q (q (q (w 0x1fc427744e58ffe 0x1fc6177891e8edb 0x16941e4805b08ad 0x16e2a486410e12) (w 0xdee3f4837b1271 0xe141c1832f0969 0xcbe27584ed08ea 0x72c01c83350379)) (q (w 0x15dc374827d084e 0x1b944b941bd922a 0x175a275cb0b066b 0x1c4c30645d782e2) (w 0x7e60fc85f08e27 0x1684276857f1601 0x176c0858427096e 0x14b22edc2a90872))) (q (q (w 0xbdc023452d85be 0x2af2409c383008f 0x220c489481d843e 0xe6c509481f8552) (w 0x190e1a486429043 0x20d64d68ad30531 0x2176111856b0a72 0x10b6216842f0e49)) (w 0x88c4d681e70531 0x10be341861283cf 0x1a0e30a80a70c9d 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2877899250978160459782),(5,53329669644317),(9,30831187482902893676838944),(11,716156462586454049),(12,136903090692231),(14,5050877131127955068161976922521756),(15,72846304045474638944657577),(18,7859263322892843270280),(19,1121528813870391503),(21,1035928528602734689),(22,436893146467786774),(27,1121515068766822581),(32,13624508557),(34,72542633514826559015665803),(35,1040450275608494287),(39,58337054090517623562469515),(44,1581239),(45,710640149700285549333606301718),(54,113260302065807),(56,3394570222326268510222),(57,13023815696137291300893),(59,28110587807869520008265734),(62,131954280636463),(64,4543789635498434097596882393235481),(66,113260301500443),(68,116010826260627),(69,1013428126947156118),(70,65289927079803932852248712),(75,292764764252397590),(76,4462655056206179551408873255616652),(77,995394484165582994),(85,123155503390753),(88,1117019163707097185),(94,1121528812326723753),(102,972895731307700371),(108,8486322025807343886504),(112,1116998272919207993),(115,100616522227758),(120,12766119794734088814618),(126,7969808679346279465096),(129,225197575635181582),(130,453139555803097756709925568650),(136,27179311110),(142,869290946961080477),(144,8302007727251003113627),(145,100615918420001),(146,1013428676367556761),(159,716158662683549838),(165,114363102060679),(166,105563586494497),(167,126454307012635),(170,1008911880251703329),(171,8302012232498823790625),(172,129361814882671981649723418),(173,123158188490785),(174,126457662898204),(185,6510953091163502780772683646124064),(186,86871888822305),(190,63140195989465449921024832864002646063),(196,11437526291494759424041),(197,252565158260658866960564805638),(198,9150449851754554531870),(200,100617059221639),(205,1013430876330262681),(211,136355549659256),(213,105563720744993),(216,1035945575932354699),(217,109963579039878),(219,15637487750),(222,277326376492069245704430944282),(230,436893148682518560),(231,117279825469317511861731360),(232,172630640795674),(234,1013410532143898771),(236,172634801668146),(243,94912114091320857795633199),(246,35737282281503),(250,968380033428209799),(251,71335109796399563205386415),(252,97317987409966),(258,436897547869749277),(259,1085468127255675049),(260,963870386419859479),(268,864788446912536744),(269,1441218405574565920),(274,114860718447188524023570463),(275,29319698112917294823981070),(277,208914457788445),(278,94902890683251907063300136),(279,8523229028602338467990),(280,136354878570616),(281,4169401060403775414304),(282,194068164837408),(293,9150666047630171045977),(294,436882151351509006),(295,1884334),(299,1013410532143874201),(306,1121502422705201312),(308,1441187618443493401),(313,1121523864255864985),(316,869290946692645017),(317,131956831944768),(318,486439341653360672),(324,1121530462130839705),(326,136905372475561),(328,1121523315305160857),(337,74961887327300491655520345),(344,1747432393037717551),(345,522462641114046493),(348,69823103863554299089068166),(356,123155906789409),(357,100617461899411),(364,83567246057503),(365,1085494517078237230),(371,864776896872423488),(373,9187564034978970435768),(376,1013423729102020743),(377,1121523315238314134),(378,7969961829224621981831),(381,968380033428308121),(382,1040455773166362759),(391,1013424279260496014),(392,8597218685024632193230),(393,1080987070435565772),(394,118211393020039),(396,74961998034796980729086112),(397,55616786528941771532173446),(398,557138306461838825513752363142),(399,4280081510002625740832),(402,3615931176500825800735),(407,596758434082319724361089867919),(410,8892344074954693935261),(413,8597218666330316988586),(418,1067472423128490137),(421,1067469673812541582),(423,1117025214175879373),(430,3579082724898228133914),(433,8302003220902328230038),(443,15054128484548048707616),(444,9150666051479267893455),(445,1013429227600076998),(448,1121528814205788361),(459,9187564032779745624237),(464,1121528813870252205),(465,856689871660259110253320421386),(467,968387732626915470),(468,87421711753363),(473,1085495068377948360),(474,7674777888649368551563),(475,8301994203254759858316),(478,8523364152535823220878),(479,8523224525001301680266),(482,188022394642502),(483,10588976081698453446681),(489,132502896615563),(490,75264192533088968766881824),(506,1013397337870090382),(517,1121528813870055600),(519,9187564043225039036569),(520,136349642858551),(521,123709622419609),(523,136903761952921),(525,1117015867454570648),(526,9150598488137598763160),(527,869291496448450713),(532,190221350682655),(534,213311766110280),(535,126457662865432),(541,9150296712868308394014),(547,15034196124),(548,96768768565387),(556,67706930173310499835543699),(566,824257149643587731),(571,932341891298746414),(573,8560329705974331482318),(574,1085473625686343726),(575,8744801653059095150758),(576,225197575635181590),(577,113813212414094),(580,36573880323514957748928556),(584,1121520016703488160),(585,869282149794168971),(586,1085491219147350155),(587,74961333740315296645193758),(588,932345739991900206),(589,7084369466306188484638),(591,1080990368299081867),(593,968387732291444871),(597,131956831666206),(605,1013430876330533017),(608,1117025214175502509),(609,157240296472607),(617,1765472633426133038),(619,544997683829112920),(621,8486511163792654278743),(622,36574175444400737622622240),(623,15975673097583686287386),(626,62569364446896191171780767),(627,1013430876934512797),(629,8892344074952009580701),(633,123155772080155),(634,126456722620463),(636,203417436479538),(642,8523364149783822516363),(644,414378996621631510),(648,118211392749703),(649,1121523862846480534),(651,75264192533143952200892568),(660,213856219643910),(661,8486466158039661658246),(662,1085485721589457035),(663,222652312666118),(664,3099404326940615180298),(665,224853617901608),(666,3449143),(667,3514655),(668,3547451),(669,486439342794424380),(670,1040445326933483655),(671,1085495066498539680),(672,3514653),(673,968387729405624455),(674,522470888994996256),(677,1121530462063755417),(678,3547423),(679,4132561606655254822952),(680,3187043),(681,869295895233167516),(682,3219811),(683,788217906391629963),(685,1121528813870358728),(686,1918668573440794230794),(688,1121496924475826326),(689,3383607),(691,29319845686869884500394006),(693,3547447),(694,3383611),(695,3416379),(697,208915330203708),(698,103915929821352),(703,3547457),(704,222656742391880),(705,195168951697480),(706,116010759012502),(707,224306009833544),(708,8120623133),(709,1687655),(710,39881302521181481559280850763831771276),(711,3383639),(713,3579082729849721454614),(714,3514711),(716,1085497268139204777),(717,544999332425162777),(719,3514715),(721,21072592925),(725,3514721),(726,1441187618644819997),(728,132505983885488),(729,1085484072322023622),(732,932333094467510411),(733,4132561611054912176172),(734,75264524642109967228846253),(735,1085473623807074457),(736,132506251927705),(737,203967527878716),(738,3416435),(739,544986138285629471),(742,4464634531228745654297),(743,14429577351),(744,136355549855864),(745,36574286124867380446691360),(746,3383667),(747,1013424279059439769),(748,132504104632497),(749,8892267432936789508125),(751,869290946961080462),(752,414371849796050966),(754,1121530462734835865),(756,3039553),(771,716155913233113112),(772,270246767659106330),(775,864779649812242496),(781,9150404801458388541468),(784,7895909108658951888924),(789,190221686333469),(792,7600743172038122463310),(797,113262583988288),(798,8264857495984155508782),(799,16108011694),(800,3383583),(801,1121528263443357902),(804,123155906756641),(814,12766110782587569143886),(816,15436726319),(819,968380033428332691),(821,436897548205293594),(822,114363102126219),(826,11585483106684724953138),(829,1013431426757140633),(830,1966159),(831,1966310),(832,616566985831266863640556929184),(833,8855256894083166822423),(834,968358042658816138),(835,7933045816479311978639),(836,9150621011629736509529),(837,9150666047626010296409),(838,157232310509590),(839,783720904639381663),(840,1292568830941724704),(841,3449209),(842,3088705),(843,824246153520562329),(844,119311441690777),(845,26599578134303431016497166),(846,83022926962826),(847,571983612963129057768741535770),(848,2892091),(849,172633727926327),(850,8486470661086043586694),(851,1884366),(852,1040449725315334286),(853,977397681265098894),(854,954876934080757899),(855,1080949679992873053),(856,1288077325875019807),(857,1080969474155085885),(858,8486322025257252274310),(859,55617339503370884081778719),(860,157232310509582),(861,123158188507169),(862,113812808974422),(863,3394570222326268510230),(864,11437526296992653131814),(865,175926222979120),(866,132506722082992),(867,118211527385238),(868,8892366588004559020166),(869,2629947),(870,176475643199530),(871,1121523864993988761),(872,19647258394216945615552526),(873,106115288629401),(874,4464548965585007378464),(875,1085491219751624864),(876,968361891486441614),(877,932341340871843994),(878,103916265373852),(879,8892344067807264506016),(880,1445708812874547232),(881,1085473625417785504),(882,1085491219751575712),(883,104881067035475740861923354),(884,3383643),(885,194069976989770),(886,2842939),(887,2580767),(888,1116998273120706712),(889,7637740264422146023577),(890,87421711769734),(891,927847086824210493),(892,1040449725382910154),(893,101167352111273),(894,67705712620638843091812430),(895,869294244556415123),(896,75264487721597473333584079),(897,4464508418343074988064),(898,170978420654112),(899,188570002710550),(900,3449175),(901,1085494517749522601),(902,544983387425939478),(903,2547999),(904,10589300389798079578134),(905,131955221004312),(906,1040432131183337622),(907,9150593984536427307062),(908,2892119),(909,3416445),(910,9150593972441799458873),(911,1013429227600077003),(912,106114953126063),(913,932341891634380959),(915,1581110),(916,131955221053470),(917,131955221332032),(918,720663362091032723),(919,29319845722916825407553568),(920,788217356300238987),(921,932341340804694166),(922,1085473625686343855),(923,8486322022507198136366),(924,2213857014314992615446),(925,3416411),(926,3394597274164025049110),(927,8120582173),(928,193528609906720),(929,1085494517078286505),(930,1121528812729393357),(931,8301967191003851128991),(932,1085473624679514269),(933,7674777888649368551558),(934,68009899709672679297040544),(935,8892308042858536419481),(936,1013423729370775712),(937,85766269313049),(938,113262583087151),(939,19647110820264355939139598),(940,522468138336731162),(941,972895731307430035),(942,118211795427475),(943,9150670557827942449320),(944,1085491219214500000),(945,788217906391654539),(946,1035914786183626779),(947,132505715417264),(948,596754805238559823592804253838),(949,15033663581),(950,72845455409661261185933454),(951,131956429463761),(952,1040445877024710791),(953,74960522079071360662077592),(954,968361341596418201),(955,864792845160399020),(956,4280058992004488953888),(957,3394592753520155508758),(958,3039543),(959,968361341193633926),(960,118208171532426),(961,8523224525002308313241),(962,10551929453568162258958),(963,98967926169768),(964,8892344059007814869023),(965,101716906614956),(966,3099395317538511470598),(967,13872496542762679066649),(968,136350046003230),(969,113812742463627),(970,113811198722191),(971,824246153117778054),(972,932345739924988055),(973,8892199939422901493913),(974,203417771982898),(975,1116976274834137143),(976,2398346971950981840922),(977,932333094467477639),(978,1085473625417785500),(979,132505379938511),(980,8486213898726973759520),(981,1040455223813529757),(982,932333094467453063),(983,136904701386921),(984,203417772023863),(985,194067829243946),(986,96217938935951),(987,1013430876934234265),(988,95669055742107),(989,1040428282691182727),(990,932341341543014539),(991,132503232192558),(992,172627352543258),(993,1884239),(994,716156463526002822),(995,1085497268072218825),(996,113810124955694),(997,1085491220020134095),(998,869290946692620441),(999,8486326528305781686406),(1000,8486470663288824971407),(1001,8486470663288824971398),(1002,5050916748232006472816148891484312),(1003,1040449725315760270),(1004,105563585773629),(1005,126458871267424),(1006,995413729243398294),(1007,936862535503962271),(1008,1499200),(1009,131954281717937),(1010,9150670557827942711496),(1011,134704738697416),(1012,123709622509772),(1013,1013430876934512799),(1014,136904298930380),(1015,12987052816778052313120),(1016,1085494517682487497),(1017,8154433776310325674119),(1018,136904768684244),(1019,544757696257681158551681302668),(1020,3209985700643312230426),(1021,9187559539076260069576),(1022,96218408665227),(1023,932356186829086879),(1024,1085491219147604166),(1025,8486326530506415587462),(1026,1013431426354913487),(1027,106115020226720),(1028,74960522106096258303393944),(1029,132506252378321),(1030,123709555318944),(1031,106115221528736),(1032,123709823721632),(1033,8892371098751481864399),(1034,118211594494102),(1035,118209782145162),(1036,1292586425544015904),(1037,10551929440923711389721),(1038,1040432681274695731),(1039,114859759901112006355722272),(1040,65289927314004857706446994),(1041,127007620407462),(1042,157783945461786),(1043,1121520016703504534),(1044,16926990841650492131688462),(1045,1080987619922960590),(1046,1121528813870252208),(1047,869298094524833945),(1048,132505110650929),(1049,188031051685958),(1050,777520042916281023267349127218),(1051,1040449725517127830),(1052,716158662817693830),(1053,190222021771290),(1054,1013428676837245085),(1055,203426294849586),(1056,3579082729849385910298),(1057,103916131229846),(1058,26296202859679909463449626),(1059,9187491973536373014685),(1060,136902151184556),(1061,1121515066753458342),(1062,1085494518957400233),(1063,1121520016166224029),(1064,932332544376094855),(1065,3984933619667015499801),(1066,113813077770374),(1067,118761685926023),(1068,1035945575999725773),(1069,459421589025406982),(1070,15975673097578183327799),(1071,8892393599154747941024),(1073,1013416031648391321),(1074,1544764912113598486),(1075,8486497688185728516296),(1076,75264635363109005894017224),(1077,75264118786712700137881800),(1079,10551929453568162258970),(1081,85772108046369),(1083,190221686292511),(1084,136904768463029),(1085,1040455772629491847),(1086,1121530463808970968),(1088,1008892086558916695),(1090,190221686226975),(1091,29319845722928921377816598),(1094,123709354016928),(1096,1040450275608510671),(1098,1121528814205984976),(1099,87971601760395),(1102,96218408804491),(1103,414376247842562070),(1104,10470252679),(1105,75264524642039040540418080),(1106,238056146214944),(1107,7785299997),(1110,208930431516701),(1111,1292568831210225696),(1112,114852233012468613651243080),(1113,1666395640714379335),(1114,1013428124329910414),(1115,4021741530072511234054),(1116,1121502422235340957),(1118,106115221422141),(1119,75264524642109967228846280),(1120,1085494515534741673),(1121,136903694680181),(1122,8486322025807343861928),(1123,3039579),(1124,1932097572630626336),(1125,544757697290793403921059741836),(1126,131956832206944),(1127,132503030833198),(1128,1008927826593300680),(1129,972895731106177177),(1130,11806353092076122865689),(1131,118761685942470),(1132,116009685147786),(1133,15034196169),(1134,62266099893248066636038278),(1135,1121528811319795872),(1136,1040450275608019079),(1137,118207768879242),(1138,7637780809464249835658),(1139,190222021771293),(1140,1085491220020125856),(1141,14430118089),(1142,127008090284233),(1143,203426094538802),(1144,116008611340426),(1145,1918682085339187970058),(1148,8560329705972183711912),(1149,100616455241874),(1150,127005875232903),(1151,136903762043084),(1152,1121523315976560841),(1153,16711819465),(1154,75264524642109967430238414),(1156,136904768725208),(1157,1121528813870358744),(1158,136905372664009),(1161,175926222979104),(1162,175926222913568),(1163,1585352837251661856),(1164,9187473962985214902432),(1165,85221950218374),(1166,1121528812863414441),(1168,436897546729029664),(1169,1288059732145463321),(1170,106115557032093),(1171,869295894427836569),(1172,1121530462130856089),(1174,126457663193152),(1175,113808983597131),(1177,121510599155912),(1178,8892199935024385228957),(1179,9187564043225576104141),(1180,114363102503110),(1181,932353985255563403),(1182,851275998561566879),(1183,1085481872359006368),(1184,1085497268072095913),(1185,1035934029046988969),(1186,1040449725315334290),(1188,1040449725315375251),(1189,1040450275608486038),(1190,134702590951592),(1191,66498447071048940483936394),(1192,188022394642454),(1193,3247018787734728941582),(1194,828762947488833683),(1197,123159598211278),(1199,1121523865061171369),(1201,132504104607790),(1203,824246703410585742),(1204,106115020071065),(1205,190221686292509),(1206,972895730905047175),(1207,1441218405574549536),(1208,1121528813870317752),(1209,123709890822301),(1210,1013428677374443677),(1212,932356186829086859),(1213,193520556769360),(1214,896312544523829383),(1215,1121528813937500377),(1216,1044962122311000233),(1217,132505111232683),(1218,936862535235526815),(1220,869295895300276381),(1221,8117414157133615882380),(1222,1049465169229701254),(1223,1687665),(1224,118761685573767),(1225,1121514516997619865),(1227,8264825944946160115767),(1228,968387731083485319),(1229,1040432681274695830),(1231,69823804979453883109982342),(1232,7121276475151517745308),(1233,1121520016233603229),(1234,968361891486474387),(1235,1040455773166624934),(1236,203417436479543),(1237,8855446083207043825806),(1238,170428060852262),(1239,1044962121573064870),(1240,1121502421832769696),(1241,8486326528305781686415),(1242,7121253956603625078937),(1243,614085967264501865862002835606),(1244,963870386017198219),(1245,824246153319137418),(1246,828762947891486858),(1247,716156463526068362),(1248,869290946088640665),(1249,1013428677307007133),(1250,11476754478),(1251,1035947225669755014),(1252,123158188458017),(1253,113260301246479),(1254,932338592495231022),(1255,927828395126538267),(1256,131956429406304),(1257,131955221250102),(1258,123158187483167),(1259,788217906391597191),(1260,788217906391621767),(1261,194071587733554),(1262,3579082729849721454618),(1263,720663361822449710),(1264,8120844317),(1265,8120885277),(1266,64987511270063823201181838),(1267,950355739314184335),(1268,932341340871843987),(1270,1693419986183716889),(1271,96218878623886),(1272,16108011726),(1273,136903627759817),(1274,131951864963100),(1275,9150287705671201398812),(1276,995413729444724886),(1277,83566574952471),(1278,69520060742900351029821599),(1279,136353267228750),(1280,67706930164301651246252182),(1281,1121530463204679852),(1282,1013428677642551452),(1283,101716906614955),(1284,55617118610871343442477204),(1285,1414190210404991021),(1286,14832705692),(1287,123708548317340),(1288,1121502421899878560),(1291,96768768532615),(1293,190221686333466),(1294,129757808771242),(1297,12987016787981905813536),(1298,1121528814205984944),(1299,1121528812863496361),(1301,2029367048982086500374),(1302,1117024664621359272),(1303,1121523315976298665),(1304,7121253956603356643485),(1306,576949579437753854169768378502),(1307,1117015863091470423),(1309,5829855740962542395422),(1310,1121520014622720153),(1311,16443400371),(1313,1117015867252736089),(1314,7896134288640320413774),(1315,9187564043223428407462),(1317,101167352152230),(1318,9187564032779745763501),(1319,1085491218744606873),(1320,1292580927314640918),(1321,4280058992004220321821),(1322,1121520015226929305),(1324,9187446934790850674869),(1325,8302025744398761451680),(1326,1013428127618662560),(1327,65288783476248604570755208),(1328,66498447197157976790245524),(1329,752189109372567687),(1330,128106460790951),(1331,126454307012669),(1336,173179256061981),(1337,8892393620046609809580),(1339,968375087236817043),(1342,824246703410618515),(1344,96768432914478),(1345,720663362090942603),(1346,74961702814824861019668632),(1347,9187582042779671691432),(1348,824246703410593945),(1349,869295895300268189),(1351,869298094256513184),(1352,936862533691826311),(1353,66497856869815823421874316),(1354,932345738918355079),(1355,100617193644201),(1357,1035945575932084363),(1358,12618581870388051640342),(1360,96768768712870),(1361,1085473625417834557),(1362,1121528813869990061),(1363,5903674262249538666630),(1364,968375087236792473),(1365,1013431426757615773),(1366,136349911810141),(1367,4239479217460481894408915371786376),(1369,1540297598852866070),(1375,3579060207449847046166),(1376,74961665925842512922214550),(1377,1040437628540108969),(1378,136904768422068),(1379,1400667868462891030),(1380,828762948898177171),(1381,190221350682650),(1382,170428060852246),(1383,75264524642109965081100456),(1384,3039519),(1386,85772108308513),(1387,10604478491),(1388,11585897383967259476012),(1390,3763581696333763412039),(1391,1121520014622711961),(1392,1040432681274515591),(1393,10847144907794660253719),(1394,932341891634380939),(1395,932345739992227975),(1396,1121530463808970936),(1398,8892344072205310877849),(1399,869291496649851040),(1400,869292046606901401),(1401,1841997539315113994),(1402,1418650926796947470),(1403,2213798457073670995982),(1404,6161892597151763415066),(1405,963885233048445062),(1409,190222021836829),(1410,10552330339914956931103),(1411,1121528813467697312),(1412,176475643240474),(1414,208914994700348),(1415,1121520016233693344),(1417,1121520016233332893),(1418,26106183779),(1419,459421591307386920),(1420,1085497268072161446),(1421,123709823778905),(1422,1085495068646301872),(1424,132503030800430),(1425,157785422118938),(1427,4132561606655254863912),(1428,4132561616001103700008),(1429,1121530463808970977),(1432,1687599),(1433,96768164479022),(1434,96768433111086),(1435,70427898814747242390536340),(1436,1121528813870096557),(1437,932341341542989959),(1438,123159127523375),(1439,12987624806367529459744),(1440,12987052816778924843040),(1441,10469777501),(1442,131956429406289),(1443,7084234324780115484736),(1445,83567246254135),(1446,6789226065277897228334),(1447,1040432130646196270),(1448,1085466477988216974),(1449,1966127),(1450,1966254),(1451,16107814959),(1452,136351656190009),(1453,193520556703776),(1454,1687726),(1455,94912114068799560586838038),(1457,193520556769312),(1458,783713206447235206),(1459,16108011567),(1460,113260167282715),(1462,93469629595694),(1463,7084369463005371957271),(1466,8154420235271450837128),(1467,1121515068766724249),(1468,16107815086),(1469,66498779238544706291048588),(1470,1121523864994062489),(1471,203416228519991),(1473,4464548965585007149085),(1474,86871888371745),(1475,1932097572630560800),(1477,10588678823779733028886),(1478,7121271971551621914777),(1479,1884207),(1481,995414828620832910),(1482,3247018808627127836694),(1483,86871619936289),(1484,9150512885652569923662),(1486,292764765795909654),(1487,616567892340979451651708567686),(1488,123155906273310),(1493,126458870366255),(1495,436896994758483990),(1496,616568194535689516738900566168),(1497,127005875298350),(1498,396364598112149526),(1504,1585403418477600800),(1509,9150593986187239162008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394478,get4 s2394478 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394478 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a721e5c3950795 0x2c4a392c611014e 0x219a220c4411016 0x28fc1eb48618ab6) (w 0x1b7e1c186de90cf 0x4d21b6c38306d9 0x201c2ba486d8e22 0x2ac305457585aa)) (q (w 0x4c41a68a6090e3 0x17ba11bc239046e 0xe5415942d985b2 0x43c154829a8567) (w 0x88c12d822c90eb 0x83455041a5834a 0x21fe4df8144845b 0x220e4ff84310ba5))) (q (q (w 0x17d2444ca3b0c71 0x1024433488b96b2 0xa0c2a58993018e 0x50408a815a90cf) (w 0x1aa2449c149111f 0x84c205489980d2 0x226e03181f48817 0xe6a454c1610ec5)) (q (w 0x29c42d1482b9056 0x1740e186b49157 0x45c39848bb8006 0x23de060887291eb) (w 0x34447b87630011 0x1ed247bc1490196 0xf5a483c149134a 0x1d4c2f5840313ce)))) (q (q (q (w 0x5040a2890702b6 0x16ba3a9c14911ee 0x1cbc229820309be 0x24026872289bf) (w 0x1e3a026c0690fae 0x1c14123478f89fe 0x1cc404e889d030e 0x158c4d642478ea6)) (q (w 0x80416081870aee 0x1d4c12380490552 0x158c566424780ba 0x11d444e47058aee) (w 0x1d4e0608b4a88eb 0xbf43a982470011 0x1152123c2bb0196 0x24409742bb8d42))) (q (q (w 0xbf612c8aa28123 0x10cc102807308a9 0x1d4e339865b0c52 0x4b238cc7190789) (w 0x18a208dc98b0236 0x27ea47bc6731606 0xe541e3490782e2 0xb745e543c79036)) (q (w 0x243e0a489c09037 0x24460b78a5b09cd 0x25cc221837f14b9 0x148a1bfc16f1222) (w 0x268a488c5790e36 0x2b3a423c16f108e 0x247e0bf8a25041a 0x2dd2495c10b0c51))))) (q (q (q (q (w 0x24c61dd80f90366 0x251e1228ae30485 0x244a39ec3950e79 0x2694004495784b2) (w 0x173627f85cc92b3 0x14e415787c10be5 0xe544b5810b0b42 0x18324aec0590bda)) (q (w 0x27fc2cd496189a2 0x25842f984d10cca 0x25961078b7892c3 0x16941e2835b08a1) (w 0xd6e2ce86e90e12 0xd641af871912f5 0xd6e1ca835b0846 0x20d2211c5c30f61))) (q (q (w 0x10c41ad44518446 0x16765c385c886b7 0xa22e1c2050c4d 0x24c52f812911b6) (w 0xfe01f81bf030a 0x17cc4a8822310c9 0x664100471987be 0x27d430f483580c6)) (q (w 0x236e522865e90cb 0x21f64b8894d10f9 0x1c92106c211041a 0x1c962ca85ab08a6) (w 0x19ca4a6c42b0b25 0x98c16049778862 0x22fc482890c930f 0xc743b5895c917f)))) (q (q (q (w 0x9e418d809d0e32 0x46444e81870be2 0x154c11e831b00fe 0x9e44ec86d305a6) (w 0xea4004407f8be2 0x276403f81170aa7 0x1f6203fc5f90be2 0x177440f47d98552)) (q (w 0x234e20188d292bb 0x262e13183e709b9 0x1a724c9c0d50321 0x1bac22a469d80be) (w 0x14b435685b28dd7 0x1ab603088168a5b 0x16ce35685b316a9 0x115432a82a90da1))) (q (q (w 0x1640bb81290ed6 0xdcc09c86410b4a 0x9c45cf86788d5b 0x200432c875704b2) (w 0x132c1b586ad0bd6 0x17c40638059013a 0x17bc1e6896d0106 0xeb41d783b100ae)) (q (w 0xec02189790b66 0x52409481aa875f 0x17ec5a184548d5b 0xdac0bb83730252) (w 0x190403e85a51002 0x17c43568139075e 0x2744bc80430076 0x15c2f780c700b2)))))) (q (q (q (q (q (w 0x242d983ad0762 0xdc41e6896d0106 0x31e0878b2280fb 0x1a3209cc2d90be9) (w 0x25b442a40c7818e 0x1f603e8083079a 0x1f40bbc0830739 0xdae1e8817680fb)) (q (w 0x434000407d80fa 0x2d6c2fd4001805e 0xc84375402f8b4a 0x8c0a5837106e6) (w 0x19242fd84310036 0x20c03e838f01ae 0x4360b5812880fb 0x1d2c3208373005d))) (q (q (w 0x22017c1e50d1a 0x17bc01785f10f26 0x10c01d810c805f 0xb24004832d06e2) (w 0x1f4062802f0d76 0xeb41d88083013a 0x5dc1e683d111ae 0xdc42598200805f)) (q (w 0x18fc25689a680fb 0xdbc1b8838300fa 0x5dc1e888d911e2 0x2014230407d805e) (w 0x2d4a086c1710976 0xf441da85f10706 0x1e4c0bb802f00fa 0xbe0bb83d100fa)))) (q (q (q (w 0xbc0bb832d0f01 0x4a634e837080fb 0x4a20bbc15f0ec5 0xbc03e836b0106) (w 0x1b4c13c803e805f 0x224435a8049037e 0xbc0b5800300b2 0x1aaa01fc06106fe)) (q (w 0x2e3203ec3cf07fa 0x1d2410987cd0da6 0x1f401f408382d6 0x10c4d5403f80c2) (w 0x7740938131042a 0x20bc16a80e30da6 0x250c16b412982d6 0x4a415b86d3030a))) (q (q (w 0xfc1bf816b12d2 0x374017889101ae 0xc42a80590006 0x2abc37c863e8253) (w 0x6fe028832902d6 0x14b40df804300f9 0x3b4075869907fa 0xfc09483cf01ca)) (q (w 0x16400180d701ba 0x25a43908b78807f 0x2de206ec16b05ae 0x3b406e40e584f2) (w 0xfc02c800301ae 0x5ac0d782d681bb 0x16400180d701d2 0xc06b80e9124e))))) (q (q (q (q (w 0x13c36940e980b2 0x35c0b580e901fe 0x13e06e80590006 0x61206ec16b101d) (w 0x5ac16780dd12ca 0x13c04980e3007e 0x13e02c800301ae 0x35c01f816b01c9)) (q (w 0x13c49280590006 0x17c457881fc809f 0x13c021804916ae 0xc02c80d7007e) (w 0x13e14586e2807f 0x35c0b585bf007d 0x1a1401fc0590006 0xd341a984ec8127))) (q (q (w 0x35e095812f059a 0x17c206ec4bd0ebd 0x1bfc00440e392c2 0x1764143891881cb) (w 0x992074c5b1069e 0xa3c46540eb856a 0x61415b8053059e 0x14e17080eb0bb2)) (q (w 0x61415a88b90235 0xd1c1958341149a 0xb845138053143a 0x1ee2029c0e9097a) (w 0xad406e812d0426 0x28741a681810306 0x12f416e87e50682 0x176442f875e81bb)))) (q (q (q (w 0x12f4074805301ba 0x1d2425e8a7280a7 0x8dc16740dd80a6 0xad40c185b109da) (w 0xd2411b82d281d3 0x17e2075c2b50306 0x38e49c88d701c6 0x1040e284b508e6)) (q (w 0x8e406b8131007a 0xb8402c8989050a 0x84c07584e9056a 0x14c06e80e90306) (w 0xb84071403d897a 0x11cc3dc84b48083 0xa1411c81270082 0xb4c15a818300b2))) (q (q (w 0x13a401e83510686 0xad4074821301d6 0xf625e805301ba 0x14c01e848b0fe9) (w 0x25a44da403d85c2 0x1be41a284ec8083 0xbc4a54047808e 0x32c026402f9122)) (q (w 0x23fc017404d9132 0x61206bc93700a7 0x2a9442440dd9182 0xba071c2130816) (w 0x19c2a140e98802 0x3b610881fe81d7 0x1be207fc741103d 0x63c076411b8e3e))))))) (q (q (q (q (q (q (w 0x4a6457813481db 0x1aa095c691026d 0x1112035c7d70b9e 0x43c436412d93f2) (w 0x3660bf80d8825f 0x6be08788250269 0x454003800511b9 0x27435441bf8192)) (q (w 0x240c1c442118bf2 0xade26d866884cb 0x19bc31a800b0c49 0xb3e33e85f68593) (w 0xb76416895b0fe9 0x25ea194c43f1705 0x292a195c83b06b2 0x1c3c09a43419592))) (q (q (w 0x100c35d4245848a 0xd1638a85f08687 0x19e20c5c3370315 0x5445ce433789fe) (w 0x1f720a8c261013e 0x1c142d643478176 0xd461ca88aa869f 0x16ac473835908a9)) (q (w 0xabc3e085710b3e 0xd4e31386af0216 0xd6621886e11225 0x5b44e1867b0335) (w 0x66e2e289a882db 0xfa0e7c529039d 0x4cc0914007800e 0x48e23a8468807f)))) (q (q (q (w 0x8da1b5c0591011 0xe0c38042378306 0xebe2208b06873b 0x1c921dac0590ee5) (w 0x1e240d543cd8782 0x294443743cf8d76 0x6cc07c43d18166 0x961d583b1004a)) (q (w 0xb720d9c197148d 0x64216ec48b041a 0x13344e7401b8036 0x1e2c12a43b18eca) (w 0xec43d0425583fe 0x27b431c43fd8bea 0x102e2fc84c30c0a 0x61442583df12a1))) (q (q (w 0x163c349840b152e 0xb142bb857b0c82 0x7fc10185f913de 0x27406780d50186) (w 0x3560ca801b0322 0x87c15486cd1229 0x35412c81b904a2 0x6c0ff82030402)) (q (w 0x16409c87e1032a 0x6e0c880c3019e 0xd614c80350535 0x149a061cb090585) (w 0x183206ac2ad03a2 0x26020cac66504ce 0x6d45618941094a 0x84c16b8807052a))))) (q (q (q (q (w 0x134426685f10c26 0x13bc0da829484a3 0x102e10982d7100e 0x17da220c063172d) (w 0x298c004447580d2 0x11d42fb89e90b72 0x149e109893489b7 0x13242fe85ff031e)) (q (w 0x272456a84db099a 0x63e06f844d0292 0x136e01184b30ffd 0x27a42dc8009028a) (w 0x52423a85f70402 0x14a606f818f15aa 0x1ed43a1866715f5 0x201c0ff81850882))) (q (q (w 0x8b407182130816 0x133426485fd0bfe 0x2b5402c852906ae 0x11340a4818f1392) (w 0x37c226864901be 0xfa4218873c831f 0x2743c081010bf2 0x2b542dc81450286)) (q (w 0x166a205c14901be 0x85c508860109fe 0x199c37f85f9030a 0x1d2420580650012) (w 0x17fc02c85f30b72 0x17bc4e48ad50bee 0x63c2f884d10996 0x11340a480df02a6)))) (q (q (q (w 0x63e150842282a7 0x284416a86170862 0x1d242fc8185042e 0x2430a86670dfe) (w 0x16e402c85f302a6 0x16e42a984cb0292 0x28da205c5f10292 0x1cf412c83df12e2)) (q (w 0x17e408084310ef6 0x18543098143013a 0x1e8c03287ad01a2 0x17c426584cf0816) (w 0x17cc0a9844d0292 0x136c59d440b80b2 0x27a40a280090042 0x5242dc840b00d2))) (q (q (w 0x185407685268817 0x133426485f10c26 0x21fa220c60d09a2 0x4fe220813f0926) (w 0x110602e80630aa5 0x25a40c28217083d 0x11042f88b570e92 0x184c07182508883)) (q (w 0x185426884cd0be2 0x4fc22086070c1a 0x1640a981490816 0x19240a485be84a3) (w 0x243c324440b889a 0x17fc26585f1089a 0x1802128c2510816 0x11062f6840b8b12)))))) (q (q (q (q (q (w 0x2b5402c85f3051e 0xb94443449384a2 0x24ec1f3876b06e6 0x30400485f90cda) (w 0xc6c314809d016e 0x187c31287a315d2 0x2b545c2844d0292 0x17f4574840a8637)) (q (w 0x61411f823d0636 0x17c410a84d1099e 0x124c3cd82d705a6 0x1642f98149009e) (w 0x8fe1288b8515aa 0x1243fe84e50891 0x27a436d80090096 0x17c42fb84750f46))) (q (q (w 0x5242ff84cb0992 0x8fc1288b8515aa 0x276439680088093 0x56c35d814902ee) (w 0x2405b8892847f 0x1aec0a485b90f46 0x17c426885f702b6 0x1240a98871047e)) (q (w 0x2764553423f889a 0xc6e57a829e84a3 0x102e14e86ed1435 0xcda249c09d0491) (w 0x193a19bc9ff0992 0x11bc27b44db8446 0x43c1ae865288df 0x27c12245278552)))) (q (q (q (w 0x266a133c2670a53 0x88c133422f845e 0x150e218835c8a5b 0x16c63e086cb130d) (w 0xcc1c983f10f19 0x2c0c22984550662 0x167c2d58137110a 0x90a1f8c4330a6e)) (q (w 0xb440fd8259030e 0x1f0414f82a10372 0xb4611185690ae2 0x54e2fd81530bd5) (w 0xfe61fc8aab0fed 0x1af41c1875114b9 0x132c26785f70bfe 0xf060a483c109a2))) (q (q (w 0x24cc10b86f90631 0x1d841ff84010766 0xc661c186d711d2 0x221e0c3c102a5) (w 0xffe45489a51136 0x16ce48188610c85 0x16cc1da8213059d 0x11841e085f107fe)) (q (w 0x16ce0a987eb0292 0x128c4f4849f0011 0x5242d98319005e 0x16ce1e085f102a6) (w 0x11022ecc5890bd9 0x1642f983ff0802 0x54c1e085f10b66 0x43c57b41538292))))) (q (q (q (q (w 0x7ec0ff81b900ae 0x83c16b81a90542 0x84c33e41a9924a 0x27c2fb81a905aa) (w 0xdfc0a480590be6 0x17bc0a981750bd6 0x6a60a9864902a6 0x5d41bf87ab0cc1)) (q (w 0x54c0d485f10c92 0xf044748b568783 0x17c40ba864906fe 0x54e0a481530352) (w 0x234415809307b1 0x17044b9830d062e 0x100c22e846106fe 0xe2c1ce8440811b))) (q (q (w 0x1174230880d141a 0x17cc0a9808d0806 0x4ea049c14900b2 0x8542f889cb0e22) (w 0x2404e86d307a6 0x1fcc1a387dd063a 0xeec1d68319101a 0x17cc230810f1016)) (q (w 0x24c52785ef00b2 0x100c092814908ba 0x72c2a7409382a6 0x62458b84f6824b) (w 0x1aa403e802e8313 0x6a602485fa80fb 0xa2c50440938126 0x2403d8185083e)))) (q (q (q (w 0xa20e5c6d90086 0x3e407a8407002e 0x3040a482d3047a 0x54c14281810126) (w 0xb5c0ed81ca802f 0x3e617d80c105a6 0xd520c0c7b50be1 0x18220e5c36906ce)) (q (w 0x72c03781fb030e 0xb1c0f181d703c2 0x40436c80430542 0x3e4145818504b2) (w 0xf7402c85f3002e 0x30440a875d05c6 0xbec04388d3088e 0x24c0a481530752))) (q (q (w 0x82c0e5806e83af 0x75c16a81df03ba 0x20541ee82e3088e 0x614043875d11a6) (w 0xbec36c80430752 0x52400b80f90516 0x5e0a980930182 0x1be21288c70f39)) (q (w 0x1b6402180170011 0x54c04982fb0292 0x3e649e8a8e802f 0x24c00b85cf0db1) (w 0x2d7200bc14902a6 0x5243d6814500c6 0x5c35d409381a2 0x52423086ba82a7)))))))) (q (q (q (q (q (q (q (w 0x4e20e5c093002e 0xd0a0ebc093002e 0x4e40e58093002e 0x20f20e5c093002e) (w 0x4e435d81ab0806 0xc5c04980170292 0x281c10041cb8396 0xe6c17a41db83fe)) (q (w 0x1404a845d12e6 0x75c20180c501ee 0x117204ac1cb0292 0x3f407b80950136) (w 0x5240eb80c50806 0x24c35d81cb000a 0x5c0a64093802e 0x26e00b815a812b))) (q (q (w 0x2692062c3df005d 0x3de04980090292 0x52407b81170281 0x26c00b89c90182) (w 0x9601282e28137 0x1fa422e88eb12e5 0x1d8c2dc8b7881fb 0x5244d280930012)) (q (w 0x75e0a48a5c8397 0x100c08b805107f1 0x110c4d284630012 0x55a028c0930292) (w 0x24e0a48461002e 0x146049805103ad 0x24e3ba88e90b19 0x24c4b986e50395)))) (q (q (q (w 0x2a0c3ba803b07f2 0x52407b81170b72 0x21c469405180a2 0x22d40a080430232) (w 0x52402880950182 0x32c3ad40438136 0x6ac2e0867c80a3 0x5c02185f70272)) (q (w 0x24e00b80430d76 0x6aa04ac04302a5 0x5c04dc13902da 0x5e04a80930086) (w 0x10e12c8aa90e39 0x2972049c4730969 0x27a42f8409581fa 0xdbc1728b9481ef))) (q (q (w 0x68207ec373089e 0x1644c8898d12be 0x55e111824882a7 0x244a0e5c4cd056d) (w 0x161c134853304da 0x227c32083330aee 0x75e05080c70d1a 0x15dc0d781c70585)) (q (w 0x1a340eb8641054a 0x18cc050865502aa 0x4a612c812883af 0x43c063835f07a1) (w 0x1ec20efc665072a 0x19320f0c6b115a2 0x8f632381ff899a 0x612142c2a90e05))))) (q (q (q (q (w 0x8d45b1428b845e 0x4c45983c4846b 0x163c218839509fe 0xa965b185a50baa) (w 0xb1e2f881ed0c75 0xbd65748bb112e1 0x36602c820b01b1 0x1afa0d2c2bd0349)) (q (w 0x2cc1ca810f085a 0xaf62fc871707ca 0x6120abc0b302ad 0xf9c15242fb8596) (w 0x63426e8636861b 0x193a0c6c62d0c72 0x2ed218bc64d098e 0x2cc0ef431d8166))) (q (q (w 0xaa42d885f283bf 0x76e0ed899a8687 0x19921a3c2830f05 0x17c21aaca231682) (w 0x8bc0ed43678d3e 0xa9c2d841db832e 0xdfe09983ce86d3 0x196c32882a90f81)) (q (w 0xe7604e869e8737 0xd721e0c06d11f5 0x20721e9c67312ee 0x15bc04b887504b2) (w 0x1f841eec68d0a8e 0x76a1fcc4d10be2 0x4cc1fc809d0782 0x13442f8819706ae)))) (q (q (q (w 0xfe608785428783 0x192c203c2a90b61 0x195220fc10f07f2 0x43c1e9841f0a86) (w 0xf4e09983cf0782 0x43c154839d07b9 0x2ab41b08426873b 0x14dc2cf85c10d72)) (q (w 0xe6c0a885710c2e 0xd86087865b0ca2 0xd841a1c10f0685 0x107e2e0861c87bb) (w 0x14b42c4842d8c16 0x43c1b083dd0c8a 0x4cc1e783d30782 0xf062a1864a86c3))) (q (q (w 0x46e1c1811b1025 0x191a062c0c50bf1 0xf4e32986650436 0xb0e2e5857f0585) (w 0x191a1eec3e70639 0xb1c154839d0b62 0x4cc32980850cca 0x7b41ce85f08883)) (q (w 0x17c2221c65b073b 0x205c145444783da 0x65c3a18793045a 0xa2e3f0844705ee) (w 0x195430589e1083d 0xe541e3830d073a 0x110c087828b0bf2 0x842145c3610882)))))) (q (q (q (q (q (w 0x1ae434686b100ae 0x19441cd85710a6e 0x1d3c3054211821e 0xbdc2f9852d080e) (w 0x78432243c7805e 0x8441e385f90686 0xd84220828b021e 0x846050860a83c3)) (q (w 0x1432145c8e3106d 0x80c24289150d2a 0xd0e27f84ed09d2 0x1a4c48a88310a19) (w 0x148c2f385e30afe 0x13fc1548343096e 0x4cc1e781e08687 0x17dc26481e18bfe))) (q (q (w 0xf1e02b822686c3 0x15c32084c303b5 0x43c162812b0aee 0xf9c01785f88257) (w 0x2c5415e42c587be 0x17e41ca831d064a 0xaf632882230ce6 0x17ec4c580c509b9)) (q (w 0x784300888b0be6 0x912062c39d06c2 0xbdc1bd41e193f6 0x88c0f0437b805e) (w 0x78601785f30806 0x7842fc87f90be5 0xe741b0810f1116 0x7864ea80c5818a)))) (q (q (q (w 0x4cc01f816d0271 0xfe06281e106c2 0x222c566877d107d 0x17cc11180170bf2) (w 0x17e401f85f30166 0xf1a01fc0c5002e 0x1f6017807d07be 0x1f434c83731271)) (q (w 0x151c285819a80fb 0x31618e86b1108a 0x115201fc03f0be9 0xf1a09cc375087a) (w 0xd5433c419b86e6 0xfbc1bb41e19682 0x4e609c87ef0b0e 0x65e0cb83410011))) (q (q (w 0x17c21a0c98b0bfd 0x264c01541918322 0xd86593852286ab 0x17e41aa81ff07a5) (w 0x179c13183e70afe 0x17c42b987790daa 0xaa411884ff0cc2 0xfc0ffc7db0862)) (q (w 0x80c57380b086ab 0x89443a40b1922a 0x15e42b686e90e36 0xe8a112c2a90aee) (w 0x2c3401983090662 0x17744428b6308aa 0x15c42b6859f0b56 0x93411280b10736))))) (q (q (q (q (w 0xd5c01f8431021e 0x19dc26785f10552 0x9bc2ae40b1807e 0x1de401881c712de) (w 0x93418f8759044a 0xaa427f810f0862 0x2c61aa80b103da 0x6f42a682031609)) (q (w 0x15cc3ac85e70372 0x71e2f882a909fe 0x21d42b685dd06c1 0xaa4021821f0d6e) (w 0x1844137826b04b2 0x1ada021c67304e2 0x1bec17d43318552 0x80c57380090982))) (q (q (w 0x184402181b10662 0x13fc1aa825904e2 0x101c32581c7086e 0x19bc267810f0be2) (w 0x13540588673007e 0x74424385ba8087 0x1c6c34985230a1e 0x15dc2bc857b0ada)) (q (w 0x10dc21a80431226 0x13fc26a810f038e 0x19bc26782a90ce6 0x2332021c03f0162) (w 0x10e01f80430162 0x2c631285c10c25 0x2b320d8c03111e5 0x244416042fb93f6)))) (q (q (q (w 0x43c21581c68663 0xe0c1a183df0f96 0x184c26684cf0c1a 0x7420e3c4d504e2) (w 0x143c18585bb021e 0xe9419e856d0d26 0x1de419885770af6 0x13540e382851226)) (q (w 0xd0a0e3c2a909fe 0x4941fe42719636 0xcf421582710706 0x15e438d85230a4a) (w 0xaa427f84d5122a 0xa72092c26f04d6 0x19841d881370362 0x2cdc24e430b8266))) (q (q (w 0x112c506809d0776 0x148c2f3854d0d1a 0x13bc1ef84b7097a 0x13fc1a184ed04e2) (w 0xd5610182590552 0xc2e2a685390615 0x179c2918b290a49 0x4941aa83830616)) (q (w 0xaa427f84d50266 0x9ac01f8043038e 0x17f2092c60104de 0x143c0e882210912) (w 0x15b434983b10536 0x15ec215833d0f96 0xcc41ef83a50aee 0x49414289130ef2))))))) (q (q (q (q (q (q (w 0x13fc15481c70b82 0x10c01f81330c02 0x10e2fa803f0cfe 0x14840578031116d) (w 0x4d409b829f1076 0x153429c859f0bba 0x10c42e585c90baa 0x114c18488b08063)) (q (w 0xc242dd412588aa 0x3ae07585f0838f 0x10c4016892f0bc1 0x131c1bf85fe805b) (w 0x10e021803f0bfa 0x23fc16e877712e1 0xe844168895097a 0x25c4106877683a3))) (q (q (w 0x11ec2de8905105a 0x9dc53b42218916 0x156c202890a84d7 0xc26202890c84df) (w 0xc42140c2810df5 0x152a175c51d05d6 0xeb4225430b89fa 0xf5c22e880d012a)) (q (w 0x1a3404ac09d120e 0x23bc1eb43118802 0x183414784090a96 0x274059809f0bf2) (w 0xfec1de43558446 0x540c54361805e 0x115c2298391060a 0x55c0d1869b0792)))) (q (q (q (w 0x190429a87090b4a 0x2cc3c288290a92 0x2b1c12440158446 0x1992006c00d001e) (w 0x119c4ed400f8c62 0x23a209cc5b70272 0xa920c5c7ab02de 0x113402c86510e2e)) (q (w 0xdd61ee8678860b 0x3402d800110dd 0x2cc1ab801500ae 0xf9c15e40018446) (w 0xc141ba84cb0002 0xd5c22680590bf2 0x14b403e86148003 0xbdc017810f0cf2))) (q (q (w 0x20dc1c78324801b 0x1be200ac4cb06ae 0x1a3202dc02f0626 0x9242b4807d8a6e) (w 0x2b0c51689af030e 0x238c40d805b0962 0x17c43c98015013a 0x1194111800d0996)) (q (w 0xbc17b83790be6 0x113423580590002 0x1a343b588188003 0x43c335400d889a) (w 0x17e422680590e2e 0x16e109812e802b 0x2cc5d742bd8166 0x562fc8015060b))))) (q (q (q (q (w 0x1aa44a2851116c9 0xc8421885e08627 0x274006800700d6 0xbc1ef81330626) (w 0x11c210400d802a 0x1d9c41b83ab0f4e 0x2740974047805e 0x11340068213008e)) (q (w 0x16400a85f30002 0x3600388e28003 0x62200ac16b0b7d 0x9742d782ad0ad6) (w 0x220c22986d50062 0x88c332843113fe 0x9765c5868c80d7 0xdd609984d1010a))) (q (q (w 0x4cc042846b00d5 0x191c11183750152 0x402c85f109a2 0x5ac01e802480d7) (w 0x7c414f402587ae 0xfc4038857102d7 0xe3c012861f0866 0xf7c47688e107ae)) (q (w 0x27405480af00d6 0x14b42fc860d06ea 0x1994042822307ba 0x17c42688b570c8e) (w 0x96000813300b2 0x164323810f0781 0x135c331406b889a 0x43c0d3843106ba)))) (q (q (q (w 0xf9c0ef40af8002 0x2400385d883e3 0xe3c1eb88570176 0xd743328b9900de) (w 0xf7c0f885f90862 0x4cc0878223015e 0x1832003c00100d6 0x27c2cf85ab0656)) (q (w 0x1be087886d05a2 0x43c3b588c905a1 0x84c226806f0106 0x2be1fc8b9880df) (w 0xb4404e859f01e1 0x20c087876b10da 0x17e403783df015e 0x4035844d057a))) (q (q (w 0x601280070426 0x17143e0851f1351 0x1ac444f85470ade 0x1c9c059810f072a) (w 0x18440068622800f 0x43c339852d0b12 0x1c2fc831306f6 0x1e00087270266)) (q (w 0x160a006c23905a5 0xc1c2338333074a 0xf4419280c7113e 0x2cc0878395063a) (w 0x1ae1118357004b 0x14b41c7828b0c21 0xdec0878673064a 0xbdc1bc879308ca)))))) (q (q (q (q (q (w 0x11ac111806b0bf2 0x1c9c00381e506ae 0x2cc097406b8002 0x11c04585ea80df) (w 0x43c436809d013e 0x1c9c03785f905ee 0x1e003806b0426 0x77a023c0010bf5)) (q (w 0x1ae0878223018a 0x2344fd84110489 0x1be111813302de 0x22e04a840313f5) (w 0x17e403785ed0902 0x274c111810f00d6 0x1c00089d100b2 0x1c9c003806a8003))) (q (q (w 0x1be045837480d7 0x17c4109808b10d9 0x1ac2fc810f00de 0x1c02387270446) (w 0x66c49c40018002 0x14c4f9836107be 0xc142fc802f05ee 0x132c338864f021e)) (q (w 0x942fc40078be2 0x89a023c22303ca 0x2440c2406b821e 0x1c44311820b124a) (w 0x184435c8103013e 0x244a4806b021e 0xd2402b806706e6 0x10243c98939069a)))) (q (q (q (w 0x14c4f9836107be 0x88c023802f05ee 0x1ebc1ab846b0e4e 0x1e0008059000e) (w 0x17e431380b30901 0x193c26d837b108e 0x402c85f10996 0x88c0124067800e)) (q (w 0x7941ab846b0e4e 0x1c07485f900ce 0xa3c18540078002 0x27c1aa860d0062) (w 0x96111810f0152 0x11c0128b450acd 0x274c4e8843106ba 0x43c5ab85f100b2))) (q (q (w 0x15bc2738674804b 0xf7c2a3835f0856 0x1ac41e880c7113e 0x4cc1ca80b3063a) (w 0x2082018c223021e 0xdc52a820100da 0x61415081b9030e 0x82c3e0829f0492)) (q (w 0x1524388856f0a6a 0x1004188808b0a8e 0x88c01280310bf2 0x274c2358133021e) (w 0x2d5c2f887af00b2 0x192a003c001000e 0x151c2e28b7f175e 0x1d1413982090d1a))))) (q (q (q (q (w 0x35c09980590bf2 0x38c01388f908ca 0x1c146848b00b2 0x2df430640258002) (w 0xdd4059809f0bf2 0x16426886470446 0x11e07185f0806f 0x1c2458025006e)) (q (w 0x10e445540018002 0x189c012c395000f 0x19e0d48000806f 0x68c11481c90ab9) (w 0x1f0414f84290066 0x14e439d813b159a 0x165c2c8854d0ad6 0x2cc1ef871912a2))) (q (q (w 0x17cc11180170bf2 0x5244e14033821e 0x10ac2e3860080db 0x17e40a4803308ba) (w 0x79402c85f3002e 0x1be000806716aa 0x1b40ba828f1231 0x19c037803308ba)) (q (w 0x5240998b5503ca 0xe2a036c00100b2 0xb3a037c45f1022 0x8fc2fd406d80da) (w 0x15bc0b5813a811b 0x2562b485650a6e 0x7f40c281e3065d 0xa640dc8ac303f6)))) (q (q (q (w 0x96456685650ade 0xb5440382d70542 0x88c26885f10426 0x10ac087873c8153) (w 0xe0c36b845f07be 0x5c2fc80b30292 0xc6a057c0590be6 0x2540ab81ef03e6)) (q (w 0x197204ac2230166 0x117416889730b3e 0x17c401982130dca 0x2a40578085012a) (w 0x17cc05981490266 0x400b85f900b2 0x1ad2000c06700da 0x19fa033c37112fa))) (q (q (w 0x2c2f6406d8002 0x2e2a1860d0106 0x2c3b6837316b5 0x14dc2d5813700ae) (w 0x88c43682d1013e 0x43c036821300b2 0xbf42e9400b8e4e 0x5416440858daa)) (q (w 0x88c09984cf0c26 0x2c03685f1013e 0x88c087825d0002 0x1642f9800b0be2) (w 0x2e2fd80490bf6 0xf6450782f91261 0x12ec2018a05021a 0x27ec48385f902da))))))))) (q (q (q (q (q (q (q (q (w 0x17cc005809d0166 0xa84431404980b2 0x151c2b781850f82 0x5c413c868d021e) (w 0x99c2e840958016 0x61428187fa8153 0x83c4f988690802 0x17ac087886d0152)) (q (w 0x12404a82230016 0x14c204ac00101b2 0xccc01c83a5060e 0x31c44f83d1053e) (w 0x151c18e83950ade 0x2542fc810f026a 0xc5c02483570446 0x431f800100b2))) (q (q (w 0x1c9a01cc00113e2 0x260c19d404993f6 0xe0c02c8213163a 0xe0c2eb8048812b) (w 0x11f2024c00b0072 0x924150825903de 0x88c3e082fb053e 0x15242b785350be6)) (q (w 0x175c02481350a8e 0x43c02c800b0706 0x12540e240498072 0x2542768a1d042a) (w 0x402484bd064e 0x12601c800b0706 0xc62fc80310015 0x22c330805b0be1)))) (q (q (q (w 0x17cc018800b0002 0xc601c804900b2 0xe601880af0015 0x117416b84eb1341) (w 0x17c4019821301b2 0x2c03680390cc2 0x16401880010292 0x2e10983b48003)) (q (w 0xc605a885b16fd 0x154a019c0010bdd 0x61201cc5b90f46 0x22ec004404981ca) (w 0xf9c009405b93d2 0x111411b8a8a80db 0x285c3b784830e42 0x51408c8a910046))) (q (q (w 0x1a44f488bb00b6 0x22e02c863f0db6 0x2561bc84ad0fad 0x36c41a84af10f5) (w 0x79402c809500fe 0x5142ef89e90db6 0x70c272409580d2 0x22e408c889d065a)) (q (w 0x2543d78185100e 0x1b6c03489e90bbe 0x2a62dc8008812b 0x22e045809516a9) (w 0x16c1098a170289 0x71a057c05900d2 0x1154115833f03a6 0x16ac2ee811f08a6))))) (q (q (q (q (w 0x15c42b683930a82 0x299c0a785a31156 0x93a05ac4310c4a 0x2bba057c08b015e) (w 0x1a410985df01da 0x32c4a481408177 0x31617b893b0012 0x1e401e894d129d)) (q (w 0x50420d8a43013a 0x16e400481150752 0xc34314403d8bf2 0x1dac1ca82231156) (w 0xf62fc8357007a 0x280c2508b19150d 0x2b3c3a2819d0a7e 0x1e602c87af0916))) (q (q (w 0xf601980c50079 0x173431180390c21 0xf433983950b12 0x2ec06285f900f2) (w 0xe6019808b015e 0xf62b5853916bd 0x88c01e85a11595 0x50c1b881010642)) (q (w 0x19401185f9013a 0x17c401c84a30f5a 0xcc04580af0176 0x3444eb40398e4e) (w 0x1e601c89f0807b 0x364109884905ad 0x3e40c1868e8117 0x3162d58bc0815f)))) (q (q (q (w 0xb5c16a89590db9 0x22ec06c82131136 0x16401986610be2 0xb540c7823081a3) (w 0x10c42f882130116 0x1f6c06885f90cc2 0x4fa03cc03900f2 0x2745a28119157e)) (q (w 0x2403189d70286 0x7d2031cb570be2 0x1624332408b8b9e 0x17fc33384c90bda) (w 0x17b40808a2a81a3 0x22a42ab809d030e 0x3440048897113a 0x22c5ab82230be2))) (q (q (w 0x36e00080390e52 0x26a2072c43103c1 0x3942d285d5066e 0x36e01c80db0bf2) (w 0x32c26484750289 0x3965ab85f10bfe 0x1c8439c82871179 0x2740c381010892)) (q (w 0x2444b889d0aae 0x2d5c11185f101ca 0x39600087290116 0x291445583a90c3d) (w 0xe542ff84c90026 0x1742ef807e81db 0x18c44b89b90aae 0x10c411185f101da)))))) (q (q (q (q (q (w 0x36c07285f916ae 0x11ac00080590e52 0x18e2fd803900f2 0x186404280831111) (w 0x1e4426885890be2 0x43178ba10c72 0x4e42688af280ff 0x18a427f861f0646)) (q (w 0x168c14f842701aa 0x169c29c86e90e36 0x88c22985af0b4a 0x21c1eb83df0ed6) (w 0x199c06581410202 0x65444140858012 0x2a06ac6651732 0x35426885f11152))) (q (q (w 0x22c04288970182 0x18c03c807f08d6 0x84c3dd407f8072 0x1994218806c810b) (w 0xa540418b3e80db 0x172c5bf8465003e 0x964150885d0b5e 0x84c16b880705aa)) (q (w 0x17e403684d10be2 0x11ac01c805900fe 0xb4a00fc07900c6 0x14fc0c2828710f2) (w 0x17e2036c8df0916 0x1844004859b0cce 0x17c404280831152 0x13fc2c4862309a2)))) (q (q (q (w 0x7c319865f0ce6 0xe4000806300da 0x27f416b401f80f2 0x15d401cc0590426) (w 0x7c2f940638426 0xbc344401f80b2 0x14e4456406d87be 0x1c6c2d286e90b5e)) (q (w 0x17b403689170b4e 0x1ba43154079898e 0x17e452189170b4a 0x1e62f6843100f2) (w 0x17b403c85890cf1 0x1fe4f9836080f3 0x20e21883510c41 0x17f403f85f90026))) (q (q (w 0x131c2f880690446 0x17fc21883570996 0xcc0b0816500f2 0x18f403f4079803e) (w 0xe5446684cb0bf2 0x1dac2c488ab0ce6 0x1e433886230446 0xd5c00f803302c2)) (q (w 0x3063ef85f080f3 0x36e5cc84c90d15 0xd4a072c5a30c3d 0x16bc29c80e50992) (w 0x584111843108aa 0x1e400f8033168a 0xdcc15d40798bf6 0x1a40dc876d0532))))) (q (q (q (q (w 0xabc2f882130e46 0x27dc11184cf087e 0x59403c80590d12 0x1cca072c01f02c2) (w 0xb4400481010196 0x133c2f882131176 0x135402c85ab016a 0x32e5b184a30446)) (q (w 0x2d45bf84710789 0xf342d285c90b1e 0x17e4076c43108a6 0x1e426a80e50196) (w 0xcc0b281610446 0xca40ae40cb803e 0x59406582310546 0x32e00f803302c2))) (q (q (w 0x1da2072c8ad0c05 0x133c05a406980d2 0x13540a980690be2 0x17e2078c16102ca) (w 0xf7c11180f10106 0xcc0b0816500f2 0x2d2041c0cb003e 0x1a42f884cf0446)) (q (w 0x164146808b0342 0x5840b2807909aa 0x1a6065801f0066 0x1a42fc822301d9) (w 0x59403c84d50106 0x1a600f803302c2 0xe3c30f83df0409 0x4f43e884cd07b6)))) (q (q (q (w 0x17c41118769016a 0x22c18081a10cc2 0x135402c8309051a 0xcc0b0816500f2) (w 0x20e03480cb003e 0x245c076c1cb11b5 0x6e414c85710b56 0x1cd43d282a1118a)) (q (w 0x88c10980d91092 0x1a404186610be2 0x5840b2807900b2 0x1a6065801f0066) (w 0x1a1a026c2130099 0x12b427d87d7071e 0x1754026899f08ca 0x22c21884530b4a))) (q (q (w 0x59402c82f700da 0x290c009404d88d6 0x594111804d0bf2 0x1a4218835708d6) (w 0x13603c8033003e 0xb3410a82f50309 0x12b425087f1144a 0x38c3d780d711f2)) (q (w 0x59402c804d0916 0xcc03c8069003e 0x24ac3c780e4809b 0x1a4c2f8821305a2) (w 0x134429c86e90e36 0x16942d385a90b56 0x5945e080d50b5e 0x1e4026801f02c2))))))) (q (q (q (q (q (q (w 0xabc29240838066 0x134427e871b0c3e 0xb3422a8ae90b4e 0x128444a8a2506e6) (w 0x1ebc2f888f90862 0x134041848b01c6 0x164019816100d2 0x290a00fc079003e)) (q (w 0x11bc287404d80da 0x1a611184ff135a 0x1b6a00fc01f0bf5 0xeda036c05b1142) (w 0x1c8402a82e3056a 0x1b417887ad142e 0x16c06c88bb0e8e 0x1faa03cc16900b2))) (q (q (w 0x5a420084910c86 0x26c445c8a308107 0x194024408b8be2 0x21645c982170896) (w 0x24fc336888d08be 0xe0c18c86d70dbe 0x12a42cc404982d2 0xe403182d7036a)) (q (w 0xcd201cc1690426 0x2c3a031c8e91556 0x1984032c3830e8a 0x2c1c2f88a0d0d02) (w 0xcc0b48039075e 0x18540b685ec8197 0x136c27f859b0e7e 0x2542f884cb0cf2)))) (q (q (q (w 0x5a402c837b0bf2 0x3660f2819c81ab 0x17c2071c1c10be1 0x1742f840e58332) (w 0x18603085f080bb 0x1dda078c1e5033d 0x1ffc2f840f983ca 0x43644e85f08207)) (q (w 0x17c208fc1e50f9d 0x7944d9412f9332 0x4de4f785f0826b 0x17c209cc7950be1) (w 0x23942f8413b8e66 0x50e4c285f0827f 0x17c20a9ca350be1 0x7dc2f841578f7a))) (q (q (w 0x47608e85f082c3 0x17c20b2c1e51005 0x127c2f8416b840e 0x5c639885f082df) (w 0x8620baca2f0be1 0x2d442f8418f83ca 0x66636d85f0832b 0x17c20cdcae50be1)) (q (w 0xae42f8419d8f32 0x11602285f0833f 0x17c2082c1050be1 0x13942f841a18ec6) (w 0x6a642e85f08347 0x17c20dac22d0be1 0x11442f8417782ee 0x70e26f85f08383))))) (q (q (q (q (w 0x17c20e2c20d0be1 0x91c2f841c99132 0x74e3c985f08397 0x17c2091c1230be1) (w 0x20d42f841df9176 0x78e44d85f083c3 0x6fa0f8c8f50be1 0xb742f841bf83ca)) (q (w 0x6ce0d985f083e7 0x17c20fac3470be1 0x9542f841f784a2 0x7f60f282c683f7) (w 0x17c2100c9d70be1 0x1d1c2f84207845e 0x6e00d85f08413 0x17c2105c3ff0be1))) (q (q (w 0x3742f8420d8de6 0x2e00585f081bb 0x17c201ec03d0be1 0x79405740bb8176) (w 0x79614085f0815f 0x17c20edc1db0be1 0x16c2f84197832e 0x83e29e85f080b7)) (q (w 0x17c2033c0670be1 0x264c2f840418082 0x25604a85f08427 0x17c2042c0850be1) (w 0x1b42f8412b8256 0x1e603c85f080db 0x17e201cc0390be1 0x1e444d44215802e)))) (q (q (q (w 0x17e02f8a9a842f 0xea410cc1a10011 0x8fc4e8422793be 0x7e046801e8453) (w 0x236268823f0cbd 0x17ca115c46516fd 0x1e200fc059003e 0x1e600f89f116ce)) (q (w 0x434157810b15f1 0x82c00485ed112e 0x88c0b480d103c6 0x47402040d196ae) (w 0x341b5404196ae 0x149408082a1024e 0x1bc02a842b084a 0x4740d08041083a))) (q (q (w 0x1c2cf85dd0bda 0x13e41ca85c90baa 0x2d5c19b80d10bf2 0x1e400f816901aa) (w 0x2192006c2230066 0x17e40458395000e 0x7c0b480950106 0x211c01b85f88083)) (q (w 0x1042658b5701d2 0x88c006801f00f2 0x124330400d8066 0xcc006801f0072) (w 0x1d3425e80928073 0x293c20983b31266 0xe0c446845f0dae 0x1f1c177847e8083)))))) (q (q (q (q (q (w 0x104542848d0fe2 0x1dc438580af01b2 0x1641bd83830176 0xcba024c01f02d2) (w 0x6540da80e3097e 0xb5c2e0804f0dba 0x5a44b1880705aa 0xbfc16d404f803e)) (q (w 0x13c00582950316 0xb5c4038761070e 0x5a402c8963010a 0x1832005c049003e) (w 0x62c00a85f90b36 0x19944ff85890c3e 0xe4024800b09a2 0x2e00f8033001a))) (q (q (w 0x134448587eb0c5d 0x122c023802712fe 0x4006800b0196 0x17ba000c727003e) (w 0x852005c0010086 0xaa45d087790846 0x5600085f4801b 0x24b200fc15f0419)) (q (w 0x277c05540338002 0x2dc447403980b6 0x1264ef8009008f 0x2c3201cc0390be9) (w 0xaa42bc871b09fe 0x13e2fd80150436 0x5240244059847e 0x9040ef80ab0093)))) (q (q (q (w 0x16433784cf0caa 0x18040058001009e 0x6ac2e082d8809f 0x277c3e281f680b3) (w 0x17045b785f880df 0xdc203cc16300c6 0x840118b6d0966 0x9040b183f500b6)) (q (w 0x865b389f10f92 0x8e1c187c9061d 0x1a42fe405b8b16 0x15dc2ea856304c6) (w 0xaa44c3857b0d26 0x840364069802a 0x1a40a4804f0482 0x1832010c9f10016))) (q (q (w 0x16a036c61f0b82 0x1a401085fd0292 0x13d2010c04f0016 0x133c010404f8002) (w 0x1ba010c6010bfa 0x1244e4405b82be 0x1a611980c28093 0x4ea037c4d90399)) (q (w 0x15dc04e856d0d46 0x20e1548913173a 0x213a042c0010135 0x435d408b82c6) (w 0x1844e280668127 0x5842764067865a 0x25625e837d064e 0x3aa055c2610a51))))) (q (q (q (q (w 0x2be3ae800911c6 0x15b4218857712b9 0x2de0a8861110ea 0x2ee2dd856d1415) (w 0x169412c88c30249 0x151c32082450e36 0x182c2188923013e 0x2dc0008655021e)) (q (w 0xce405d409f8446 0x8d4429857707e6 0xaa413088d506b2 0x18b431984310c0a) (w 0xb8c1cf80af013e 0x1354000830911fe 0x8433f80950446 0x195204fc24100ce))) (q (q (w 0x1bbc43a40af975e 0x2cc05740b78d62 0x88c05b40cb8c5a 0x15dc2ee80fe81a3) (w 0x3562b8856d0b56 0x17e406580d10bdd 0x195a04fc001013e 0x27c06cc4cf0f52)) (q (w 0xfa42c9409f8002 0x7c3058b6f01d7 0x7c4cb40ff8c3a 0x47632a86230106) (w 0x23fc004805105c5 0x4ea092c12f0612 0xa6408081b90e6e 0x3fc06a82a90f82)))) (q (q (q (w 0x1c3e482410862 0x1c08e8223072a 0x4942fc8223072a 0x90400081df012a) (w 0x27e04f80210cfe 0x9f419c8501038d 0x6ec0e6831f0e5e 0x10c406a829903d2)) (q (w 0x195c33782230552 0x1354000809f099e 0x1aea04fc0210cfe 0x27a01cc1490072) (w 0x27c01c8bab047e 0x142201cc0010482 0x1f204fc62d0166 0x1f042f785710166))) (q (q (w 0x274413407d95ae 0x88c03e82450bf2 0xee41d6851b04b2 0x25d417187d9021e) (w 0x1fb43e5890d0bde 0xe0c04a8b0f0292 0x4010867f0072 0x52c450885080fb)) (q (w 0x2cc09283028167 0x1f40458143141a 0x1f2c1c1824100ce 0xe401080950fda) (w 0x406c40678cfe 0x192059c06700fb 0x2bb206cc149002e 0x7ac304411d882a)))))))) (q (q (q (q (q (q (w 0x53c30980c304c2 0x1f6408e84cf0cae 0x19c00080b30116 0x8433f803901b2) (w 0x29c5ce40218bee 0x1f0c010403984c2 0x2c4266806c8043 0x1b604e814080cf)) (q (w 0x18e431983e70319 0x2ce0c686328163 0x2cc097877f0391 0xbc17b83df03a6) (w 0x2dbc07e8abe8167 0xb9c00f80e10c16 0x196c32a83e70026 0x3663e483570482))) (q (q (w 0x1d4c15384e10185 0xb1412586291256 0x3f62fc83950002 0x170c102898b0c51) (w 0x3f62fc839501fa 0x19cc31184f306d1 0x38404140fd81fa 0x2c406c80fd003e)) (q (w 0x8401f846b0bf2 0x90405980010482 0x2c60008021007e 0x4010803f0bdd) (w 0x16e0bb805a8167 0xf40af817712b1 0x36c4e840d982be 0x69c26e85fe81b7)))) (q (q (q (w 0x90406c80e101b6 0x42c2d840db93a2 0x69c2f682a701fb 0x2c4059872b01b6) (w 0xd040d340db8002 0x2c42fc872b13a2 0x2562058c0db0002 0xf60b1803d0342)) (q (w 0xf42f68589034d 0x2c4010837b0166 0x85c2f4821a807b 0xfc31686390bf2) (w 0x36e01e80010042 0x29c0a081670c19 0x16c41a78101013a 0x29e13186f70c3e))) (q (q (w 0x83c07284b31399 0xa12072c0f70012 0x2aca007c1a7001e 0x132430a86830e0e) (w 0x3940d38227001e 0x3e12081630342 0x132435980fd0c4d 0x3c04181a7014e)) (q (w 0x7c003861a801f 0x1e7c13181a7072a 0x36c11185f5001e 0x17e405880010042) (w 0x32007c241007a 0x66a006c6390f22 0x12c4e2810d0346 0x12e0cc80e5007b))))) (q (q (q (q (w 0x1c4a053c2011071 0x69c11383370b36 0xcdc45385ec8163 0x2cc02580b1072a) (w 0x3c10a81490042 0x18e424d800c801f 0x2ea006c62d0482 0x15dc1d283f7067a)) (q (w 0xaa414283310ef2 0x170430287910436 0x12e111863909aa 0x157c4a3817b15b1) (w 0x44058c52f0ab2 0x41c2b1856d0d82 0xd3c2d885770212 0x12c30c82a70b5a))) (q (q (w 0x164111863908d6 0x18e424d862d001a 0x4010803f0482 0x3142be400d801e) (w 0x1e7201fc0d90436 0x175419e803500ee 0x1de41fb80a30ada 0xa145ce85770662)) (q (w 0x86c27f82a9080e 0x88c06c803f0c22 0x5cc142403f84c6 0x88c01f85f90436) (w 0x1d4058403f84c6 0x26b456680350022 0x16c42bb85630ada 0xfc3ec8011930e)))) (q (q (q (w 0x4010846b04c6 0xfe00a800d0446 0x1802025c6a10349 0x684024403f807e) (w 0x401f815b0292 0x1c34305403f801a 0x126070865b00f2 0x101c5ce810100d9)) (q (w 0xe430b406d82c6 0x3842fc804900da 0x9040b185c100c6 0x17d4131801080c7) (w 0x88c010846b0fb2 0x3c006803f00c6 0x1c6c45640118002 0x15dc2bc856d0dd2))) (q (q (w 0x18c31482a70582 0x3401f80110cb6 0x17e2036c001001e 0x1c1c7839511a6) (w 0x196c314806d0f3e 0x411180630022 0x4601f800d001e 0x1872024c5c10091)) (q (w 0x90432d80490b12 0x29c0a04049842a 0x442031c1a1013a 0x119c33285b505d2) (w 0xf2c5bf87b10736 0x15942ca856f0b8a 0x3840318acd0ad2 0xafa031c2410b82)))))) (q (q (q (q (q (w 0x1b62bf81a90406 0x180413187b10b96 0x8c02480630fb2 0xfc0088149042a) (w 0x4010846b001a 0x3e5a9800d801e 0x15ac29c81e70d85 0x622008c2a90afe)) (q (w 0x16bc2d2856b0baa 0x15145b182ab055a 0xb14111846b09fe 0x196c00686550eaa) (w 0x10b2011c0010042 0x13fc39f803f8b36 0x8c3aa837b0bf2 0x4010865b0446))) (q (q (w 0x1b02011c00f001a 0x158c2b6829903de 0x41e985770552 0xa12024c4d10482) (w 0x18e131802f07be 0x441e185cb0f39 0x18c2fc8285173a 0x88c01082630092)) (q (w 0x7a43d94063801a 0xbc1ef892116c6 0x1de15484d10cca 0x172c2b680350061) (w 0x2e740088577015a 0xc615482231226 0x14cc15884b904f9 0x16d42db85510b02)))) (q (q (q (w 0x24540be8454806b 0x17542bf85ab0bba 0x119c5bf85cb0b92 0xc412f825b006a) (w 0xc600983e107ca 0x19cc03b85f912ee 0x84235822300c6 0xd600684d10046)) (q (w 0xaa4138842b0ef1 0x88c024838309fe 0x8c007800d04c6 0x17043144049806a) (w 0xe5401c80070c2e 0x1994111837b0bf2 0x8c26880350092 0x8e007800d0042))) (q (q (w 0x1ec201ac23f0ca9 0x85413180110b96 0x4011800d006a 0xd411f8672806b) (w 0x162401f40358046 0x172c27c403f89fe 0xfc13184ff0022 0xd43008223042a)) (q (w 0x34000800f0046 0x102401789d0801b 0x2ac308800d0042 0x88c0008655021e) (w 0x461328894801f 0x22011c29110f9 0x8cc161403581ee 0x2dc218822b0c6e))))) (q (q (w 0xfe15482230bf2 0x32c01f80b70c65 0x12d201fc2230bf2 0xcb40e9804508f2) (w 0x2dda022c9c502ae 0x1ba024c185082e 0x18dc5d0853b0466 0xaa41ca80b70c66)) (q (w 0x18e11180010196 0x552037c21d08ed 0xb8c03780630092 0x12b425981751202) (w 0x3402985f90642 0x24c0010042 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,193),(3,5503336477),(5,2031774),(6,2031671),(7,72543814286549472495534111),(8,75264524664630714815856844),(9,30831187482902893676838944),(10,64),(11,1761313),(12,136903090692231),(13,12282028078),(14,5050877131127955068161976922521756),(15,932332544577445934),(16,1884215),(17,9187564043225642926233),(18,5838880797),(19,1121528813870391503),(21,1035928528602734689),(22,7637591610991302664214),(23,127008090284239),(24,2069045967748595682937755295670304),(25,15436726336),(26,7637672709876570177582),(27,1080949679992791090),(28,391848905400385561),(30,932332544443113518),(31,594279833662350883063100530720),(32,72846304040967188610547865),(33,16644571167),(34,594282554003667907814225961006),(35,67706930168806900073914401),(36,594278926340751843637074518062),(37,13023694081354495303726),(38,9150593980686123450457),(39,15435563055),(40,972895731307503763),(41,1121523315238363340),(44,8892344059007882240033),(45,87421711753262),(46,87420772114478),(47,1035945575932223627),(48,113809051181102),(50,9187564039926974111904),(51,8892366595151181873176),(52,279803768724115273412065361946),(53,3579064711049474465806),(54,15975173134797358161966),(56,3394570222326268510222),(57,13023815696137291300893),(62,126454440779808),(63,1121523315238363278),(64,4543789635498434097596882393235481),(65,62567777522437265224482848),(66,123708950954017),(68,116010826260627),(69,1121520016166215837),(70,123159127121953),(72,66497856869814173953056908),(73,15033679905),(74,1085493967926698030),(75,292764764252397590),(76,4462655056206179551408873255616652),(77,1013423728498032673),(79,58034268927008491373518880),(84,7637672709877845344390),(87,67706929839991892352426006),(90,69518990516451414794190880),(91,3210026233041166532639),(94,1121528812326723753),(96,936862535503831086),(97,2398346975799675191322),(99,369335853522346006),(101,67706930159760112427130912),(102,972895731307700371),(104,391848905400385567),(106,11622570216076721266720),(107,1121528813870309583),(110,8892371074009517080622),(113,11611234350),(115,100616522227758),(116,1121523315909517519),(117,3579082729296274595862),(118,8486511197884494577753),(120,1035920284480225327),(123,932333094467428398),(124,864792845160382511),(127,281785704974228127845566352821443547627548),(129,932356186828955694),(130,453139555655469755976649883694),(134,91270136553518),(141,1085494518890553551),(143,8486326515111373619247),(144,8302007727251003113627),(145,1049463518418526254),(148,55915217504139753480732694),(149,571983608904422013840878993439),(150,1008927826995937430),(154,8486326515111373692975),(155,95118897037358),(156,113809252540462),(157,932332544376094766),(159,7637780809463175921710),(161,936862535235395630),(166,105563586494497),(168,35737819144217),(169,576949579437753851419110195246),(172,129361814882671981649723418),(173,123158188490785),(174,126457662898204),(178,8486326530504804843567),(181,1085468126920122414),(182,123708950945945),(183,1080990368298786862),(184,716157013214715950),(186,1121523315976249390),(192,87420973473838),(199,864788446711185455),(200,100615381377070),(202,1085466477518241838),(203,8523224524999825080366),(204,932333094467485742),(206,932345738851180590),(207,69823103863554297612517422),(208,720663362090917934),(210,11584848043605150277678),(215,270239069534150678),(216,1918682085339187970063),(217,9187564043223428407342),(218,132502762340398),(219,15637487750),(222,277326376492069245704430944282),(223,7600882804521855770671),(224,94912114613740613661024302),(225,2880342351894699334834248227225626),(226,9187564043225642967086),(229,571996610391470020605115818030),(230,436893148682518560),(231,7708107958820469602575515224457222),(232,616566985868155844889344065728),(233,113812742168622),(234,1013410532143898771),(235,37222278495856540699520239841665679385),(236,172634801668146),(237,1040432129304018990),(240,1040424983082360878),(242,136901479964718),(246,35737282281503),(248,716158662482157614),(249,75264524642108867851436078),(250,9187518980837264793646),(252,97317987409966),(253,55314997849946225621712942),(254,927847079508967455),(255,74961887327300494339612704),(256,720663361621123118),(259,1040432131384459310),(260,8301967191002844487726),(263,1040445326933155886),(264,7084234319280879165463),(265,118209782013998),(266,704545),(268,5903674262249270198318),(272,75264524642109967228846272),(274,1445708812874424351),(276,131956429406241),(277,203424885563447),(280,136354878570616),(286,126457663111222),(287,794657),(294,436882151351509006),(299,1013410532143874201),(308,1441187618443493401),(309,1121514516997644435),(311,1121528813870358743),(317,131956831944768),(322,544983937785987104),(324,1121530462130839705),(338,4464548963385917161504),(345,522465389893115933),(347,8486511197880870289497),(354,1040445321497026649),(357,100617461899411),(359,1966286),(365,1085494517078237230),(373,616566985831226327944771764408),(377,1121523315238314134),(388,136905372655817),(394,118211393020039),(398,396364599655661599),(402,3615931176500825800735),(417,8892267458776856535072),(418,1040432131183132718),(421,1067469673812541582),(428,436893148682584096),(429,53332220239951),(433,8302003220902328230038),(435,571983612040409045365218869274),(438,1085491219147604110),(448,1121528814205788361),(459,9187564032779745624237),(462,1040432123598864415),(464,1121528813870252205),(467,968387732626915470),(471,1121528813467205789),(473,1085495068377948360),(479,8523224525001301680266),(487,1085473073916026911),(488,26297162157928485549760538),(490,75264192533088968766881824),(506,1013397337870090382),(508,53331615809567),(517,414378998500769818),(519,9187564043225039036569),(523,136903761952921),(535,126457662865432),(541,9150296712868308394014),(556,67706930173310499835543699),(566,824257149643587731),(571,932341891298746414),(585,1396198901304148006),(587,74961333740315296645193758),(588,932345739991900206),(597,131956831666206),(617,1765472633426133038),(634,126456722620463),(642,8523364149783822516363),(649,1121523862846480534),(651,75264192533143952200892568),(659,62266763696777452448907295),(661,8486466158039661658246),(668,3547451),(682,3219811),(685,1121528813870358728),(688,1121496924475826326),(689,3383607),(694,3383611),(703,3547457),(706,116010759012502),(713,3579082729849721454614),(714,3514711),(718,1670888794243072032),(719,3514715),(721,21072592925),(745,36574286124867380446691360),(746,3383667),(749,8892267432936789508125),(754,1121530462734835865),(775,864779649812242496),(800,3383583),(816,15436726319),(822,114363102126219),(831,1966310),(843,824246153520562329),(850,8486470661086043586694),(851,1884366),(860,157232310509582),(861,123158188507169),(866,132506722082992),(867,118211527385238),(868,8892366588004559020166),(871,1121523864993988761),(879,1085491219147391136),(883,104881067035475740861923354),(888,1116998273120706712),(890,87421711769734),(891,927847086824210493),(892,1040449725382910154),(894,67705712620638843091812430),(905,131955221004312),(909,3416445),(916,131955221053470),(917,131955221332032),(919,29319845722916825407553568),(927,8120582173),(930,1121528812729393357),(938,113262583087151),(942,118211795427475),(944,1085491219214500000),(949,15033663581),(956,4280058992004488953888),(963,98967926169768),(968,136350046003230),(971,824246153117778054),(979,132505379938511),(987,1013430876934234265),(991,132503232192558),(992,172627352543258),(996,113810124955694),(997,1085491220020134095),(1001,8486470663288824971398),(1002,5050916748232006472816148891484312),(1004,12886179901),(1005,126458871267424),(1008,1499200),(1009,131954281717937),(1011,134704738697416),(1014,136904298930380),(1018,136904768684244),(1029,132506252378321),(1041,127007620407462),(1049,188031051685958),(1051,1040449725517127830),(1056,3579082729849385910298),(1057,103916131229846),(1062,1085494518957400233),(1075,136903627563161),(1077,75264118786712700137881800),(1081,85772108046369),(1082,172627688046623),(1083,190221686292511),(1084,136904768463029),(1088,1008892086558916695),(1098,1121528814205984976),(1103,414376247842562070),(1105,75264524642039040540418080),(1106,238056146214944),(1110,208930431516701),(1119,9187564043226314358990),(1126,131956832206944),(1127,132503030833198),(1128,1008927826593300680),(1133,8265105228602035347534),(1142,127008090284233),(1147,12766263914870369878098),(1149,100616455241874),(1150,127005875232903),(1151,136903762043084),(1152,1121523315976560841),(1153,16711819465),(1156,136904768725208),(1157,1121528813870358744),(1158,136905372664009),(1161,175926222979104),(1162,175926222913568),(1165,85221950218374),(1166,1121528812863414441),(1167,75264524664630714949877933),(1172,1121530462130856089),(1173,136349911810075),(1174,126457663193152),(1176,547234787217611054777789235334),(1180,114363102503110),(1186,1040449725315334290),(1193,3247018787734728941582),(1194,828762947488833683),(1195,175934276116512),(1197,123159598211278),(1203,824246703410585742),(1205,190221686292509),(1208,1121528813870317752),(1210,1013428677374443677),(1215,1121528813937500377),(1223,1687665),(1243,614085967264501865862002835606),(1245,824246153319137418),(1246,828762947891486858),(1250,11476754478),(1251,1035947225669755014),(1252,123158188458017),(1254,932338592495231022),(1256,131956429406304),(1262,3579082729849721454618),(1264,8120844317),(1265,8120885277),(1266,64987511270063823201181838),(1274,131951864963100),(1280,67706930164301651246252182),(1286,14832705692),(1294,129757808771242),(1298,1121528814205984944),(1310,1121520014622720153),(1319,1085491218744606873),(1321,4280058992004220321821),(1324,9187446934790850674869),(1330,128106460790951),(1342,824246703410618515),(1344,96768432914478),(1348,824246703410593945),(1353,66497856869815823421874316),(1354,932345738918355079),(1362,1121528813869990061),(1376,74961665925842512922214550),(1378,136904768422068),(1390,3763581696333763412039),(1391,1121520014622711961),(1392,1040432681274515591),(1396,1121530463808970936),(1411,1121528813467697312),(1415,1121520016233693344),(1424,132503030800430),(1429,1121530463808970977),(1432,1687599),(1433,96768164479022),(1434,96768433111086),(1436,1121528813870096557),(1438,123159127523375),(1442,131956429406289),(1443,7084234324780115484736),(1446,6789226065277897228334),(1447,1040432130646196270),(1449,1966127),(1459,16108011567),(1460,113260167282715),(1462,93469629595694),(1463,7084369463005371957271),(1469,66498779238544706291048588),(1471,203416228519991),(1479,1884207),(1488,123155906273310),(1495,436896994758483990),(1497,127005875298350),(1498,396364598112149526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394478 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1812031c4170511 0x140c0318039016e 0x5d448082e3030a 0x14c2fc803f0196) (w 0xbbc1c6403f8446 0x3401f81030182 0xfe01080490002 0xfc0a480350d75)) (q (w 0x40228049041e 0x1a201ac4c50042 0x10c429385ff021e 0x44e8872b0e52) (w 0x48c0e58170807f 0xf5417180510012 0x2da2024c8ff11da 0xe4389805b13ea))) (q (q (w 0x6e40f080490bf2 0x168c3e082990202 0x1cac21882a901aa 0x4111803f13a2) (w 0x8a401a8021001a 0xdcc0354035806a 0x1be400783df00ae 0x34010802f00fe)) (q (w 0x17e405b80ca801f 0xc9c00085ef001e 0x3fa01fc0350446 0x20ca024c6550c1e) (w 0x29942b887f50b2a 0x8740dc8b330532 0x1461728175096a 0x144257847916d9)))) (q (q (q (w 0xe5400380490552 0x17e4022800901ee 0x1f24081807f0696 0x9040008223007e) (w 0xc9c10782e1001a 0x56a01ac021006a 0x7e35d89c9003e 0x73201ac001006a)) (q (w 0x2d1422a83590096 0x42fa89d10862 0xd601a8229007f 0x132c32c81ed0c6d) (w 0xc62188030808b 0x8a01acb530069 0x2e844514023882e 0x406580d10c66))) (q (q (w 0xd400680d70bf2 0x69448a40498042 0x15fc29c85f50106 0x15542338b7f0b96) (w 0x11ac000804909a6 0x35c2fc835709aa 0x7c0108035001a 0xfe4329401f8002)) (q (w 0x126000862d0caa 0x1b3a025c4311145 0x18442fc857712ae 0x21d40a880b70ada) (w 0x122c024804b0c66 0x7c0068021006a 0x21e454940498446 0x16e20481f280a3))))) (q (q (q (q (w 0x60443c834d0121 0x2db406e81d111fe 0x188c08081b9038a 0x1f0414c81c1030e) (w 0x158c2b68243115a 0xb042d085e70aee 0x16c308826100da 0xaa4111848b04de)) (q (w 0x289445285ca80b7 0x17e445f84a10456 0x1242fa804b00b6 0x3401a80210002) (w 0x1440ad4049803e 0x240c468834d1392 0x12bc44a801101ba 0x52400b88bf0942))) (q (q (w 0x122c000801f0092 0x460068021006a 0x182c5b7843101d5 0xc4308401f8caa) (w 0x17e4011801f0072 0x41ab80d70e8a 0x3401a846b0482 0x197a00fc0110042)) (q (w 0x7c3aa84d10096 0xd400680210002 0x8c4e4401f8022 0x7c04680170e8a) (w 0x8400080350022 0x3c2f74011801a 0x14c49c87c906ca 0x3401082f700fe)))) (q (q (q (w 0x17bc06885f8801f 0x4ea007c00f002a 0x15dc08085630926 0x80c0c389150186) (w 0x1f2423b8b6d0552 0x38c00a8223001e 0x1672007cb530022 0x432a822b0862)) (q (w 0x15dc2ea8b7e802f 0x17e42328017122a 0x35c1b9891f0406 0x3c1d084bf154a) (w 0x44010800d0482 0x3c5a9803e801f 0x1dac3978b3c803f 0x17e409880170fb2))) (q (q (w 0xa4c20480f301de 0x1fd428383df15d2 0x233c0ee855b12b6 0xdcc481891f0406) (w 0xe8425f8aa51672 0x4007801f0916 0x60c010800d0482 0x862007c01102fe)) (q (w 0x188c04981e101ee 0x88c11f8395000e 0x524008802101c6 0x56a00bc00f042a) (w 0x7742ad89c916f6 0x2a9459c89030f4e 0x400b8b530742 0x5240088021001a)))))) (q (q (q (q (q (w 0x8a40074017801e 0x3bc574401f802e 0x256c09885070fea 0x7742ad89c902b6) (w 0xe845528b391206 0x52400b801f0916 0x40088183001e 0xf42007c021001a)) (q (w 0xc9421a843715ba 0x27c1ca831d021e 0xd5c23580010c5a 0x3400780e90bf2) (w 0x1862008c2230042 0x18141ca816d000e 0x17e40088039016e 0x84006800f01d2))) (q (q (w 0x1c30e40118446 0x943014007872a 0xe4041825915be 0x88c008808b000e) (w 0x3c07485f90002 0x112003c021001a 0xda008c0070002 0x88c008808b0996)) (q (w 0x3c07485f9000e 0x2422003c021001a 0x11740e9810d14ca 0x66404587ed0232) (w 0x2145a9820901ee 0x3400780070292 0x3401080270482 0x461678007801e)))) (q (q (q (w 0x28940c284a102e9 0x25c411d81c5154a 0x122c007897f1656 0x5e010800d0022) (w 0x5c26881fd0c5d 0x2892003c001000e 0x145c3ea81ad0942 0x25c43fa80070f6e)) (q (w 0x44245897f1212 0x3c01082410002 0x24245834007801a 0x524008848b12fe) (w 0x84006800f000e 0x40218790800f 0x60402389c8801b 0x174004400f8292))) (q (q (w 0x5e0b183ae8023 0x7e00083cf0bdd 0x7ea010c8cf072d 0x39c24c81370fc6) (w 0x1f2400081150012 0x1c2f940238276 0x126408289cc804b 0xe001800501ce)) (q (w 0x76a002c1f10045 0x1f240128023833a 0x11b2018c67f0016 0x274540825301c6) (w 0x244c016820304b2 0x9341128057122a 0x9ec00482a90862 0x79400c80010956))))) (q (q (q (q (w 0x2334012803102de 0x4fc1418178805b 0x6740a2800502de 0x401687c9004a) (w 0x9dc0cb40058062 0x2d3c59989c50f0e 0x4aa016cbb303ca 0x6140718b350406)) (q (w 0x9dc2f787e11766 0xb4030819704b2 0x1401281e50032 0x6401640358062) (w 0x1401a87c9004a 0x6740a240058062 0x3e35d800f0063 0x142f981490002))) (q (q (w 0x5240074005800e 0xc63e48030801f 0x15dc32086b90bdd 0x1840cb82591226) (w 0x1f84005802d00ae 0xb633f80250036 0xb4011c7c90045 0x26a016c0250cfe)) (q (w 0x52400280010062 0x16003802d0be6 0xb8a016c30914b1 0xd618488ff019a) (w 0xe0428c87e70a39 0x14ac25984a702a6 0x640ca8277005a 0xd409c402d812a)))) (q (q (q (w 0x3ea01bc025000a 0x2b1428381b7011e 0x105c49482cb0172 0x10c403840398506) (w 0x17e42f7810f072a 0xb402b8095006e 0x14012800b03ca 0xfac1f181d6807f)) (q (w 0x17e4308839512a6 0x18cc00480370072 0x25400c8001007e 0x794016806100ae) (w 0xde00280250016 0x1f2c4ba801d05c5 0xe0c3f68b0f121a 0x40058095006e))) (q (q (w 0x116200ec025000a 0x4ec01880090eba 0x6741d382ed05c6 0x4ec01e83150f92) (w 0x1cc3144037833a 0xfe01581c308aa 0x176a022c8810ce5 0xac01f862906e6)) (q (w 0x1f643b58015008a 0x2429581150642 0x4043e480050002 0x17e40ce813b007a) (w 0x6740018025003a 0x26da001c025003a 0xbb404382e113ca 0xe9c0048037027e))))))) (q (q (q (q (q (q (w 0x1f240008003062a 0x740ce813b007a 0xb7c0904003804a 0xc9c1b189c70606) (w 0xe0c00d836d0286 0x140ce813b0006 0xe00e87c9004a 0x1f2400181e50059)) (q (w 0xe0128005003a 0xf7c21587cb1741 0x7615482850ef2 0x96421d8ae1033d) (w 0x1f8431c800d003a 0xc00280010086 0xc0128023004a 0x6144678aa4801b))) (q (q (w 0x3400ec1b303ca 0xe0128003000a 0x524007803100b1 0x17cc00280010fc2) (w 0x2d9c001c0070006 0x360278002800b 0xa007cb8f0005 0x2244a2402396a6)) (q (w 0x174c069883704b2 0x13fc15284310bf2 0x3c162800b06ae 0x15442180908057) (w 0x4b40bc86f1052e 0x64c0a0893901e6 0x161404480870f4e 0x20dc1d58505128a)))) (q (q (q (w 0x417b802f01a6 0x92016c00b001e 0x29f437e402b8056 0x1842017c15f12ce) (w 0xaa427f802f0102 0x40158655008a 0x2c01685f911fa 0xd5c0128023001e)) (q (w 0xbe37a86968057 0xbc47b892b0dcd 0xaa4009804d017e 0x196c3398431072a) (w 0x23f401685f90056 0x2c23583570002 0xae00780250046 0x1e1a016ca7d0151))) (q (q (w 0xefc36f804104fe 0xe0c33681670596 0xe544f0861c805f 0xde4f186028063) (w 0xc401b83ed0685 0x17e4004802f03aa 0x8c1c1811b0cda 0xac005800111fa)) (q (w 0xae300800f004a 0x52454a802d02b5 0xbc37880f8805b 0x1b7c3368009077e) (w 0x2a5400180230706 0x1c2f9802d0292 0x4007800b0056 0xae03e8002801f))))) (q (q (q (q (w 0x103c1ce8211015d 0x8c01580d70bf2 0x17bc000800f004a 0x3c013802a805f) (w 0x24c015c023005e 0x13d2015c02b010a 0x8c001800101ae 0x103c5a3402f801e)) (q (w 0x17e426786570026 0xd5c0008431005e 0x3c01180250006 0x13b40c78a1c805f) (w 0xc9c25e837d017a 0x35c069811f006a 0xac00c80030002 0xe415b4031801e))) (q (q (w 0x243a284310026 0xc1ab805f099e 0xac01885f90032 0x12c0078023004a) (w 0x17ec0078023005e 0x15b42d186248027 0x5942bb84cf043e 0xdbc12c813d0582)) (q (w 0x24340788303137a 0x1d1403287ed123a 0x433680310fb2 0x6400b83830006) (w 0x3c012802b001a 0x4a001c013000a 0x8c0078003004e 0x21cc1418a3c8007)))) (q (q (q (w 0xb43f081490116 0xac00180070be6 0x1a92001c001001e 0x84c06988fb1766) (w 0xc01940058006 0x3e0678190801b 0x60400480cf07e9 0x4e0b181d50342)) (q (w 0x2400cc0cf0401 0xc4c740238342 0x255448d40278bfe 0xae1418a8912ce) (w 0x259c5a683bf0269 0x1a5c08b8283017e 0x40ad89c914fa 0xb600385f30292))) (q (q (w 0x4e00380130be5 0xbe00180070479 0x43c04e86e710ed 0x17e45d782a9072a) (w 0x1f6c01788670862 0x17e2018c003001a 0x179443384fd0566 0xc40068067005e)) (q (w 0x37c013800b0006 0xa7413681b0801b 0x3541348913122a 0x10c4126810f044a) (w 0x5421787db0552 0xc6006800b0006 0x43c175809d0251 0x21ac180838507b6)))))) (q (q (q (q (q (w 0xbc00d890d0552 0x2c01380030802 0x116a019c0150062 0x10ac28e84b509c6) (w 0x227c1ef82590642 0x2ed404b81b9018e 0x11a415481af072a 0xcc2fc842f0142)) (q (w 0x34013800b0006 0xc33080150062 0x742f9400d8bde 0x7f400ec027000e) (w 0x3400580030002 0x360018b308017 0x9a005c00b0bdd 0x24b2005c00b003e))) (q (q (w 0x7e001800103fe 0x256c4118ac105fd 0x9fc42684a509e2 0x1efc0b582db091e) (w 0x3241038585030a 0x6d408681970012 0x2c47e80270006 0x3400f80251766)) (q (w 0x8e53e8022803f 0x202c20689310f6d 0x2fc0b38a4f0ec2 0x7c009800a8063) (w 0xe5424b85f88027 0x1cfc4f08a53043e 0xc0ae84ff0872 0x15b40ec816a803f)))) (q (q (q (w 0xd142bb8185043e 0x96406482c1040e 0x4343ec81970012 0x2ecc47e8001036a) (w 0x940998015003e 0x7e01380130016 0x2ecc1b3810d0f2d 0x8c4153810b0036)) (q (w 0x4c00f86290ca2 0x2c0018007002a 0x17ca009c0031662 0x52400580070046) (w 0x6c000815a8037 0x1ec13a80f4803f 0x2c8408c81850052 0x259c018805d119e))) (q (q (w 0x21cc05f8257149e 0x6400d8015003e 0x17cc0a4800b004e 0x1a9a003c0070026) (w 0x3400340138006 0x360af802a800f 0xe241ed85150d89 0x7e401086c90d8e)) (q (w 0xe642c281851376 0x1f4c13581150112 0xc069800503e2 0x9400781e5003a) (w 0x2c0038027002e 0x15fc38d81ce8033 0x169c03a8113014a 0x114c42085930b5e))))) (q (q (q (q (w 0x642fc80ed072a 0x10c400682a9085e 0x1f6c00a802f001e 0x5c0168003003a) (w 0x66003800b004e 0x2ce44ad88d10131 0x144c01d81850742 0x122c1798193028e)) (q (w 0x2408f88fb022e 0xc0df802701a6 0x256c20c87f48013 0x88425088951206) (w 0x3400480130916 0x1c01380170002 0x640058003004a 0x2447e80128013))) (q (q (w 0xa6a004c00b004a 0x1bdc3b58b6901aa 0xc000865f0ca6 0x135426680b4801b) (w 0x2fc2b0821f001a 0x9c56f81f5005a 0x1c00480250506 0xa0c56f85fb0016)) (q (w 0x360058007004a 0x143e980871401 0x3c001800101a6 0x1dac5b489dc802f) (w 0x5c2fc800311b6 0xd6a00cc025089a 0x5c2fc801901da 0x94001844d005a)))) (q (q (q (w 0x34003800b0012 0x202c01040178bf6 0x100413580cd030a 0x940f28027000a) (w 0x42002c0070016 0x80c0ac8a810192 0x25ac0dc81bd0b3e 0xe5421c810b0816)) (q (w 0xc00a815d054e 0x94007802709aa 0x142fc800b0012 0x24000814d002e) (w 0x16003801d001a 0x10e432f897f07a9 0x134430f86f70096 0x122c00180010eaa))) (q (w 0x1c00480050026 0x28341d94001804e 0x5240168b071216 0x24009848b0002) (w 0x58027000e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h8 h55 h59 h61 h72 h95 h117 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u29 := (R (R (R Z3902 u8 8) u72 72) u93 93)
  have u45 := (R (R (R Z3908 u8 8) u72 72) u109 109)
  have u57 := (R (R (R Z3915 u8 8) u72 72) u121 121)
  have u62 := (R (R (R Z3917 u8 8) u72 72) u126 126)
  have good : Claims4 f s2394478 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1181 u95 95) u119 119),Z2255,(R (R Z3916 u8 8) u72 72)⟩,⟨(R u65 Z446 65),Z1429,(R (R Z2645 u119 119) u123 123),(R u65 Z446 65)⟩,⟨Z618,(R Z1795 u97 97),(R u62 (R u57 Z2971 57) 62),Z618⟩,⟨(R u82 Z907 82),Z2043,Z3620,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 (R u29 Z1242 29) 57),Z2275,Z3950⟩,⟨Z519,Z1500,(R u125 (R u117 Z2731 117) 125),Z519⟩,⟨Z701,Z1852,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z701⟩,⟨(R Z967 u81 81),(R u34 Z2122 34),Z3741,(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),Z1341,Z2368,Z4030⟩,⟨Z545,(R (R Z1629 u31 31) u64 64),(R u117 Z2789 117),Z545⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1932 98),Z3456,(R (R Z773 u95 95) u111 111)⟩,⟨(R u117 Z1053 117),Z2170,Z3823,(R u117 Z1053 117)⟩⟩,⟨⟨Z342,Z1400,(R (R Z2486 u111 111) u128 128),Z4108⟩,⟨Z581,(R u98 Z1739 98),(R u55 Z2869 55),Z581⟩,⟨Z806,(R u55 Z1974 55),Z3525,Z806⟩,⟨(R u82 Z1119 82),Z2224,Z3875,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1191,Z2259,Z3923⟩,⟨(R u65 Z452 65),Z1436,Z2656,(R u65 Z452 65)⟩,⟨(R u29 Z626 29),(R u34 Z1810 34),Z3071,(R u29 Z626 29)⟩,⟨Z922,(R Z2059 u72 72),Z3651,Z922⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u18 Z1299 18),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3959⟩,⟨Z524,(R u62 (R u29 Z1504 29) 62),(R u125 (R u117 Z2735 117) 125),Z524⟩,⟨Z719,Z1882,Z3317,Z719⟩,⟨(R u82 Z998 82),(R u34 Z2137 34),Z3760,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1367 u31 31) u59 59),(R (R Z2379 u109 109) u126 126),Z4039⟩,⟨Z550,Z1644,(R u63 (R u55 Z2814 55) 63),Z550⟩,⟨Z777,(R u98 Z1942 98),Z3463,Z777⟩,⟨(R u18 Z1081 18),(R (R Z2195 u47 47) u59 59),Z3840,(R u18 Z1081 18)⟩⟩,⟨⟨Z346,Z1406,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z4118⟩,⟨Z599,Z1764,(R (R Z2906 u119 119) u128 128),Z599⟩,⟨Z813,Z1997,Z3578,Z813⟩,⟨(R u55 Z1133 55),Z2230,Z3881,(R u55 Z1133 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1215,Z2266,Z3931⟩,⟨Z491,Z1440,Z2681,Z491⟩,⟨(R u45 (R u29 Z637 29) 45),(R u98 Z1828 98),(R (R Z3094 u59 59) u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨Z951,(R u57 Z2067 57),Z3718,Z951⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1319 82),(R u62 (R u45 Z2332 45) 62),Z3970⟩,⟨Z530,(R u62 Z1513 62),(R u117 Z2745 117),Z530⟩,⟨Z723,(R u34 Z1906 34),Z3327,Z723⟩,⟨(R u82 Z1009 82),(R u98 Z2152 98),Z3765,(R u82 Z1009 82)⟩⟩,⟨⟨Z282,(R (R Z1389 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z4048⟩,⟨Z556,(R (R Z1654 u95 95) u128 128),(R u63 (R u55 Z2826 55) 63),Z556⟩,⟨Z783,(R u98 Z1949 98),Z3491,Z783⟩,⟨(R u18 Z1094 18),Z2211,Z3859,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z408 1),Z1413,(R u55 Z2606 55),Z4137⟩,⟨Z608,Z1779,(R Z2911 u128 128),Z608⟩,⟨Z822,(R (R Z2010 u111 111) u119 119),Z3595,Z822⟩,⟨(R u55 Z1145 55),Z2240,(R (R Z3900 u8 8) u72 72),(R u55 Z1145 55)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1229 u72 72),Z2271,Z3940⟩,⟨(R Z509 u66 66),(R (R (R u29 Z1469 29) u31 31) u61 61),(R Z2695 u114 114),(R Z509 u66 66)⟩,⟨(R (R Z669 u93 93) u109 109),(R u98 Z1839 98),(R (R Z3119 u123 123) u128 128),(R (R Z669 u93 93) u109 109)⟩,⟨Z962,Z2094,Z3733,Z962⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1328 82),(R u62 (R u45 Z2339 45) 62),Z3979⟩,⟨Z541,(R (R Z1551 u93 93) u126 126),(R u62 Z2773 62),Z541⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1917 34),Z3339,(R (R Z749 u31 31) u47 47)⟩,⟨Z1023,(R u98 Z2160 98),Z3813,Z1023⟩⟩,⟨⟨Z320,Z1394,Z2479,Z4075⟩,⟨Z560,(R u34 Z1719 34),(R u55 Z2862 55),Z560⟩,⟨Z790,(R u55 Z1961 55),Z3505,Z790⟩,⟨(R u82 Z1109 82),(R Z2220 u123 123),Z3866,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z434 65),Z1425,Z2636,Z4163⟩,⟨Z614,Z1790,(R (R (R u57 Z2935 57) u59 59) u61 61),Z614⟩,⟨(R Z829 u72 72),Z2019,Z3615,(R Z829 u72 72)⟩,⟨Z1161,Z2250,(R (R Z3907 u8 8) u72 72),Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1182,Z2256,Z3918⟩,⟨(R u65 Z447 65),Z1430,(R (R Z2646 u119 119) u123 123),(R u65 Z447 65)⟩,⟨(R u29 Z621 29),(R Z1796 u97 97),Z3007,(R u29 Z621 29)⟩,⟨(R u82 Z910 82),Z2045,Z3632,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 (R u29 Z1248 29) 57),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3952⟩,⟨Z520,(R u29 Z1501 29),(R u117 Z2732 117),Z520⟩,⟨Z703,(R u45 Z1867 45),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z703⟩,⟨(R u18 Z972 18),(R u34 Z2125 34),Z3756,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1363 u31 31) u59 59),Z2370,Z4032⟩,⟨Z546,(R (R Z1630 u31 31) u64 64),Z2795,Z546⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1936 98),Z3458,(R (R Z774 u95 95) u111 111)⟩,⟨(R u117 Z1065 117),Z2174,Z3833,(R u117 Z1065 117)⟩⟩,⟨⟨Z343,Z1401,(R Z2487 u128 128),Z4110⟩,⟨Z594,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2897,Z594⟩,⟨Z807,Z1985,Z3572,Z807⟩,⟨(R u82 Z1120 82),Z2227,Z3876,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1210,Z2261,Z3925⟩,⟨(R Z483 u2 2),Z1437,Z2678,(R Z483 u2 2)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u34 Z1813 34),Z3087,(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z940 u17 17),(R Z2060 u72 72),Z3661,(R Z940 u17 17)⟩⟩,⟨⟨Z194,(R u18 Z1302 18),Z2329,Z3964⟩,⟨Z525,(R u62 (R u29 Z1507 29) 62),(R u117 Z2736 117),Z525⟩,⟨Z720,(R u117 Z1888 117),Z3318,Z720⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3762,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1375,(R (R Z2380 u109 109) u126 126),Z4041⟩,⟨Z551,Z1646,(R u63 (R u55 Z2815 55) 63),Z551⟩,⟨Z778,(R u98 Z1943 98),Z3465,Z778⟩,⟨(R u18 Z1083 18),(R (R Z2196 u47 47) u59 59),Z3841,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z347 u72 72),Z1407,Z2594,Z4120⟩,⟨Z600,(R Z1769 u33 33),(R (R Z2907 u119 119) u128 128),Z600⟩,⟨Z815,(R (R Z2005 u111 111) u119 119),Z3579,Z815⟩,⟨(R u55 Z1136 55),Z2232,(R (R Z3895 u8 8) u72 72),(R u55 Z1136 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1217,Z2267,Z3934⟩,⟨Z497,Z1441,Z2682,Z497⟩,⟨(R u45 (R u29 Z638 29) 45),(R u98 Z1836 98),(R (R Z3096 u59 59) u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨Z952,(R u57 (R u45 Z2070 45) 57),Z3719,Z952⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1322 82),(R u45 Z2333 45),Z3972⟩,⟨Z531,(R u62 Z1516 62),(R u125 (R u117 Z2746 117) 125),Z531⟩,⟨Z724,(R u34 Z1910 34),Z3328,Z724⟩,⟨(R u82 Z1010 82),(R u98 Z2154 98),Z3767,(R u82 Z1010 82)⟩⟩,⟨⟨Z293,(R (R Z1390 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z4067⟩,⟨Z557,(R (R Z1655 u95 95) u128 128),(R u55 (R Z2829 u53 53) 55),Z557⟩,⟨Z784,(R u98 Z1950 98),Z3493,Z784⟩,⟨(R u18 Z1095 18),(R (R Z2217 u111 111) u123 123),Z3860,(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z415 1),Z1421,Z2623,Z4139⟩,⟨Z610,Z1780,(R u57 Z2922 57),Z610⟩,⟨(R Z824 u72 72),Z2011,Z3596,(R Z824 u72 72)⟩,⟨(R u55 Z1148 55),Z2241,(R (R Z3901 u8 8) u72 72),(R u55 Z1148 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1231 u72 72),Z2272,Z3944⟩,⟨(R Z510 u66 66),(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z2696 u114 114),(R Z510 u66 66)⟩,⟨(R (R Z670 u93 93) u109 109),(R u98 Z1840 98),(R (R Z3120 u123 123) u128 128),(R (R Z670 u93 93) u109 109)⟩,⟨Z963,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3735,Z963⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1329 82),(R u62 Z2341 62),Z4019⟩,⟨Z542,Z1606,(R (R Z2776 u50 50) u53 53),Z542⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1918 34),Z3341,(R (R Z750 u31 31) u47 47)⟩,⟨(R u29 Z1025 29),(R u98 Z2161 98),Z3816,(R u29 Z1025 29)⟩⟩,⟨⟨(R Z323 u8 8),Z1395,(R (R Z2482 u111 111) u128 128),Z4077⟩,⟨Z562,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u55 Z2863 55),Z562⟩,⟨Z793,(R u55 Z1964 55),Z3506,Z793⟩,⟨(R u82 Z1113 82),(R (R Z2221 u111 111) u123 123),Z3868,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z437 65),Z1426,(R (R Z2641 u119 119) u123 123),(R u65 Z437 65)⟩,⟨Z615,Z1791,(R (R (R u57 Z2938 57) u59 59) u61 61),Z615⟩,⟨(R u18 Z890 18),Z2039,Z3616,(R u18 Z890 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2252,(R (R Z3909 u8 8) u72 72),(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1184,Z2257,Z3919⟩,⟨(R u65 Z449 65),Z1432,Z2647,(R u65 Z449 65)⟩,⟨(R u45 Z622 45),(R u34 Z1800 34),(R (R (R Z3013 u114 114) u121 121) u126 126),(R u45 Z622 45)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2051,Z3639,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z130 65),Z1264,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3955⟩,⟨Z521,(R u29 Z1502 29),(R u117 Z2733 117),Z521⟩,⟨Z716,(R (R Z1875 u33 33) u53 53),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z716⟩,⟨(R u18 Z981 18),(R u34 Z2128 34),Z3758,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1364 u31 31) u59 59),(R (R Z2376 u109 109) u126 126),Z4035⟩,⟨Z547,(R (R Z1631 u31 31) u64 64),(R (R Z2805 u114 114) u126 126),Z547⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1937 98),Z3460,(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1070 u81 81) u93 93),(R (R Z2191 u47 47) u59 59),Z3835,(R (R Z1070 u81 81) u93 93)⟩⟩,⟨⟨Z344,Z1403,Z2488,Z4112⟩,⟨Z595,Z1746,Z2901,Z595⟩,⟨Z809,Z1988,Z3574,Z809⟩,⟨Z1129,Z2228,Z3878,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1212,Z2262,Z3928⟩,⟨Z486,Z1438,Z2679,Z486⟩,⟨(R u29 Z630 29),(R u98 Z1826 98),(R (R Z3092 u59 59) u64 64),(R u29 Z630 29)⟩,⟨Z948,(R Z2063 u72 72),Z3670,Z948⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1303 18),(R u45 Z2330 45),Z3966⟩,⟨Z528,(R u62 (R u29 Z1509 29) 62),(R u125 (R u117 Z2743 117) 125),Z528⟩,⟨Z721,(R u117 Z1894 117),Z3321,Z721⟩,⟨(R u82 Z1007 82),(R u98 Z2148 98),Z3763,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1381,Z2435,Z4044⟩,⟨Z554,Z1649,(R u63 (R u55 Z2823 55) 63),Z554⟩,⟨Z780,(R u98 Z1944 98),Z3467,Z780⟩,⟨(R u18 Z1088 18),Z2200,Z3854,(R u18 Z1088 18)⟩⟩,⟨⟨(R Z348 u72 72),Z1411,(R u55 Z2595 55),Z4122⟩,⟨Z601,Z1777,(R (R Z2909 u119 119) u128 128),Z601⟩,⟨Z816,(R (R Z2008 u111 111) u119 119),Z3589,Z816⟩,⟨(R u55 Z1139 55),Z2233,(R (R Z3896 u8 8) u72 72),(R u55 Z1139 55)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1223,Z2268,Z3936⟩,⟨Z498,Z1444,Z2690,Z498⟩,⟨Z645,(R u98 Z1837 98),Z3117,Z645⟩,⟨Z960,(R u57 (R u45 Z2076 45) 57),Z3722,Z960⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1323 82),(R u62 (R u45 Z2335 45) 62),Z3975⟩,⟨Z532,Z1538,(R (R u117 Z2749 117) u119 119),Z532⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1911 34),Z3333,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1011 82),(R u98 Z2157 98),Z3773,(R u82 Z1011 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z1392 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z4070⟩,⟨Z558,(R (R Z1656 u95 95) u128 128),Z2859,Z558⟩,⟨Z787,Z1955,Z3495,Z787⟩,⟨(R u82 Z1103 82),(R Z2218 u111 111),Z3861,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1423,Z2624,Z4154⟩,⟨Z612,Z1781,(R (R (R u57 Z2933 57) u59 59) u61 61),Z612⟩,⟨(R Z825 u72 72),Z2013,Z3613,(R Z825 u72 72)⟩,⟨Z1156,Z2242,(R (R Z3903 u8 8) u72 72),Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1234 u72 72),Z2273,Z3946⟩,⟨Z512,(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z2697 u114 114),Z512⟩,⟨Z694,(R u98 Z1841 98),(R (R Z3122 u123 123) u128 128),Z694⟩,⟨(R Z964 u81 81),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3737,(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1331 82),(R u62 Z2343 62),Z4025⟩,⟨Z543,Z1617,(R u117 Z2782 117),Z543⟩,⟨Z755,(R u34 Z1922 34),Z3385,Z755⟩,⟨(R (R Z1046 u17 17) u53 53),(R u98 Z2163 98),Z3817,(R (R Z1046 u17 17) u53 53)⟩⟩,⟨⟨Z340,Z1398,(R (R Z2484 u111 111) u128 128),Z4103⟩,⟨Z564,(R u98 Z1735 98),(R u55 Z2865 55),Z564⟩,⟨Z796,(R u55 Z1968 55),Z3521,Z796⟩,⟨(R u82 Z1114 82),(R (R Z2222 u111 111) u123 123),Z3873,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1427,(R (R Z2642 u119 119) u123 123),(R u65 Z440 65)⟩,⟨Z616,Z1792,Z2965,Z616⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2040,Z3618,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2253,(R (R Z3912 u8 8) u72 72),(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1187,Z2258,Z3922⟩,⟨(R u65 Z450 65),Z1433,Z2655,(R u65 Z450 65)⟩,⟨(R u29 Z624 29),(R u34 Z1801 34),(R (R (R Z3016 u114 114) u121 121) u126 126),(R u29 Z624 29)⟩,⟨Z917,Z2054,Z3641,Z917⟩⟩,⟨⟨(R (R Z188 u66 66) u72 72),(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3957⟩,⟨Z522,(R u29 Z1503 29),(R u125 (R u117 Z2734 117) 125),Z522⟩,⟨Z718,(R u117 Z1881 117),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z718⟩,⟨(R u82 Z997 82),(R u34 Z2132 34),Z3759,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1366 u31 31) u59 59),(R (R Z2378 u109 109) u126 126),Z4038⟩,⟨Z548,Z1643,(R u63 (R u55 Z2811 55) 63),Z548⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1938 98),Z3462,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1077 18),(R (R Z2193 u47 47) u59 59),Z3837,(R u18 Z1077 18)⟩⟩,⟨⟨Z345,Z1404,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4115⟩,⟨Z598,Z1754,Z2904,Z598⟩,⟨Z810,Z1991,Z3575,Z810⟩,⟨Z1130,Z2229,Z3879,Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1213,Z2265,Z3929⟩,⟨Z489,Z1439,Z2680,Z489⟩,⟨(R u45 (R u29 Z634 29) 45),(R u98 Z1827 98),(R (R Z3093 u59 59) u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z950,Z2064,Z3716,Z950⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1316 82),(R u45 Z2331 45),Z3969⟩,⟨Z529,(R u62 (R u29 Z1510 29) 62),(R u125 (R u117 Z2744 117) 125),Z529⟩,⟨Z722,(R (R Z1900 u97 97) u109 109),Z3325,Z722⟩,⟨(R u82 Z1008 82),(R u98 Z2151 98),Z3764,(R u82 Z1008 82)⟩⟩,⟨⟨Z281,(R Z1388 u95 95),Z2446,Z4046⟩,⟨Z555,(R Z1653 u95 95),(R u63 (R u55 Z2824 55) 63),Z555⟩,⟨Z781,(R u98 Z1948 98),Z3488,Z781⟩,⟨(R u18 Z1089 18),Z2205,Z3858,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z349 u72 72),Z1412,Z2598,Z4135⟩,⟨Z607,Z1778,(R (R Z2910 u119 119) u128 128),Z607⟩,⟨Z819,(R (R Z2009 u111 111) u119 119),Z3591,Z819⟩,⟨(R u55 Z1142 55),Z2235,(R (R Z3897 u8 8) u72 72),(R u55 Z1142 55)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1226,Z2269,Z3938⟩,⟨Z501,Z1446,Z2691,Z501⟩,⟨Z646,(R u98 Z1838 98),(R (R Z3118 u123 123) u128 128),Z646⟩,⟨Z961,(R u57 Z2080 57),Z3724,Z961⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1325 82),(R u62 (R u45 Z2337 45) 62),Z3977⟩,⟨Z539,Z1540,Z2753,Z539⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1916 34),Z3337,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1012 82),(R u98 Z2158 98),Z3774,(R u82 Z1012 82)⟩⟩,⟨⟨Z300,(R (R Z1393 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z4073⟩,⟨Z559,(R (R Z1657 u95 95) u128 128),(R u55 Z2860 55),Z559⟩,⟨Z789,Z1958,Z3496,Z789⟩,⟨(R u82 Z1107 82),(R (R Z2219 u111 111) u123 123),Z3864,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1424,Z2630,Z4156⟩,⟨Z613,Z1789,(R (R (R u57 Z2934 57) u59 59) u61 61),Z613⟩,⟨(R Z828 u72 72),Z2016,Z3614,(R Z828 u72 72)⟩,⟨Z1158,Z2243,(R (R Z3906 u8 8) u72 72),Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1235,Z2274,Z3949⟩,⟨Z518,(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2699 u114 114),Z518⟩,⟨Z695,Z1850,(R u62 Z3196 62),Z695⟩,⟨(R Z966 u81 81),Z2117,Z3739,(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1332 82),(R u62 Z2345 62),Z4028⟩,⟨Z544,(R (R Z1628 u31 31) u64 64),(R u117 Z2783 117),Z544⟩,⟨(R Z771 u95 95),(R u34 Z1924 34),Z3417,(R Z771 u95 95)⟩,⟨Z1052,Z2166,Z3820,Z1052⟩⟩,⟨⟨Z341,Z1399,(R (R Z2485 u111 111) u128 128),Z4105⟩,⟨Z565,(R u98 Z1736 98),(R u55 Z2866 55),Z565⟩,⟨Z804,(R u55 Z1970 55),Z3524,Z804⟩,⟨(R u82 Z1115 82),Z2223,Z3874,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z443 65),Z1428,(R Z2643 u119 119),(R u65 Z443 65)⟩,⟨Z617,(R Z1794 u97 97),(R u62 (R u57 Z2966 57) 62),Z617⟩,⟨(R u82 Z906 82),Z2042,Z3619,(R u82 Z906 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2254,(R (R Z3914 u8 8) u72 72),(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
